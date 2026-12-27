import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s16293 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8486529214475047567450) (lf 57349) (lf 57349)) (lf 16711688377) (lf 58830516477995) (lf 9150593952646429409308)) (node (node (lf 5436088337) (lf 6051198665889813790732) (lf 5436088337) (lf 5436088337)) (lf 954873085387358340) (lf 1941725) (lf 1035953265466703912)) (node (node (lf 2214846487) (lf 101166076264484) (lf 2214846487) (lf 2214846487)) (lf 6510223377) (lf 3244351) (lf 8486403093894271664182)) (node (lf 102266125508770) (lf 15101305045) (lf 1117009263874179083) (lf 1026926274868330560))) (node (node (node (lf 106663500726404) (lf 138002265882650) (lf 106663500726404) (lf 106663500726404)) (lf 12953559197) (lf 1933488) (lf 1116987273641295912)) (node (node (lf 14295474325) (lf 101164465209356) (lf 14295474325) (lf 14295474325)) (lf 57729259987013) (lf 3318163) (lf 7822284272944942678060)) (node (node (lf 1335331) (lf 891803992664358950) (lf 1335331) (lf 1335331)) (lf 119311307415701) (lf 3318163) (lf 8486484158687564480566)) (node (lf 8707655931444491223180) (lf 6778806307) (lf 1117019159478976523) (lf 954873077937373256))) (node (node (node (lf 13221798021) (lf 138002265931850) (lf 13221798021) (lf 13221798021)) (lf 4362469408) (lf 1859795) (lf 1035930175722176552)) (node (node (lf 14564139159) (lf 101164465651724) (lf 14564139159) (lf 14564139159)) (lf 57729796874249) (lf 3293455) (lf 981879282807259180)) (node (node (lf 6778363941) (lf 1071965575314260038) (lf 6778363941) (lf 6778363941)) (lf 53332287348809) (lf 1008892084880637963) (lf 9150449853951027707962)) (node (lf 35737416605713) (lf 1099008066820014244) (lf 9150359765465805717532) (lf 1026937269984608340))) (node (node (node (lf 80999653353768227677749252) (lf 891813890416492552) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 15235342531) (lf 7986667575) (lf 981901273039798312)) (node (node (lf 15944730714125) (lf 909818389160312858) (lf 15944730714125) (lf 15944730714125)) (lf 5436432453) (lf 3244321) (lf 8043618185729653817398)) (node (lf 26940786663461) (lf 16711950553) (lf 864791188308672523) (lf 9150611983537613340730)) (node (lf 409636) (lf 1108016365720617126) (lf 8412616103305648078876) (lf 1117009263874359380)))) (node (node (node (node (lf 548869) (lf 8486529217773582450784) (lf 548869) (lf 548869)) (lf 34088820293674) (lf 1941733) (lf 1035913683316555804)) (node (node (lf 1812111379) (lf 828743704692031500) (lf 1812111379) (lf 1812111379)) (lf 1630279) (lf 966766) (lf 136347495776296)) (node (node (lf 4228112407) (lf 999910178957115428) (lf 4228112407) (lf 4228112407)) (lf 6107603027) (lf 3227975) (lf 8265096208204882935862)) (node (lf 24741897609229) (lf 1835231) (lf 7114244107) (lf 8265123235300205346880))) (node (node (node (lf 2483101701) (lf 1103489671851704356) (lf 2483101701) (lf 2483101701)) (lf 4362592315) (lf 811091) (lf 954863182198259752)) (node (node (lf 10256777031044682629126) (lf 1071933684510310412) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 44535120453641) (lf 3227913) (lf 9150449846254446313516)) (node (node (lf 11208532131) (lf 909820590197129258) (lf 11208532131) (lf 11208532131)) (lf 9003002017000365523092) (lf 3309935) (lf 8486511180285328752694)) (node (lf 1450151) (lf 15369789603) (lf 864776894657396764) (lf 1008916274136924232))) (node (node (node (lf 581639) (lf 138004683014254) (lf 581639) (lf 581639)) (lf 869299194305118368) (lf 2040053) (lf 105558888153128)) (node (node (lf 12416458889) (lf 891813891221798932) (lf 12416458889) (lf 12416458889)) (lf 119310502125705) (lf 3162391) (lf 94565114232876)) (node (node (lf 94569074278532) (lf 107759119499332) (lf 94569074278532) (lf 94569074278532)) (lf 66526963769429) (lf 105557411561483) (lf 8412616119798322495546)) (node (lf 1450157) (lf 57731273252903) (lf 8043600157037493141532) (lf 8265123246295321624660))) (node (node (node (lf 94568470126724) (lf 882780299124572168) (lf 94568470126724) (lf 94568470126724)) (lf 6778560579) (lf 2039929) (lf 116555346772008)) (node (node (lf 15944663597068) (lf 111063023042586) (lf 15944663597068) (lf 15944663597068)) (lf 5369315396) (lf 3227943) (lf 9150422830154240180278)) (node (lf 57727649128487) (lf 6107578442) (lf 1035930175722176523) (lf 900825484362317888)) (node (lf 1499191) (lf 57731273498665) (lf 8412670146501176623132) (lf 1117012562409111638)))) (node (node (node (node (lf 548899) (lf 1117018059967381604) (lf 548899) (lf 548899)) (lf 9224227824150620029098) (lf 7449960551) (lf 864785690750451752)) (node (node (lf 945853788350218387) (lf 7453151215494289850380) (lf 945853788350218387) (lf 945853788350218387)) (lf 98531217821735768226848774) (lf 3162371) (lf 8264961094718503436332)) (node (node (lf 10625756950164884652048) (lf 882806693175001126) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 14295916691) (lf 3195211) (lf 9150539923744552026166)) (node (lf 26391299309580) (lf 6510280784) (lf 119853881704459) (lf 9150566950839874437184))) (node (node (node (lf 9463472261) (lf 138000118448170) (lf 9463472261) (lf 9463472261)) (lf 11732417495893935570974) (lf 2007267) (lf 1026920777309929512)) (node (node (lf 10134659209) (lf 7969732107153134878732) (lf 10134659209) (lf 10134659209)) (lf 48933703852101) (lf 3178765) (lf 8486403088396713525292)) (node (node (lf 12013887651) (lf 891817192172601406) (lf 12013887651) (lf 12013887651)) (lf 48934106488855) (lf 3219847) (lf 1026920777712959542)) (node (lf 1564843) (lf 57731139018789) (lf 981870486713860124) (lf 1117002666804428872))) (node (node (node (lf 9740205152083120300038) (lf 7453223270889304653832) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 4765294659) (lf 991351) (lf 1116998268757737512)) (node (node (lf 972878685320413320) (lf 828753600967917590) (lf 972878685320413320) (lf 972878685320413320)) (lf 118760746287240) (lf 3326231) (lf 8412724198492798189612)) (node (node (lf 125355869642884) (lf 972886378143219782) (lf 125355869642884) (lf 125355869642884)) (lf 123709622493385) (lf 125351036780555) (lf 1035930175722405946)) (node (lf 450611) (lf 127008828350631) (lf 8264979100320919928860) (lf 8412724220483030745172))) (node (node (node (lf 1140957193) (lf 7969885227341442498568) (lf 1140957193) (lf 1140957193)) (lf 6778691653) (lf 136905708437688) (lf 126450683002920)) (node (node (lf 121506572181645) (lf 882806692772347936) (lf 121506572181645) (lf 121506572181645)) (lf 5436465227) (lf 3244331) (lf 8265006136212335362102)) (node (lf 57727112224777) (lf 50033282596890) (lf 981890277923356683) (lf 954868679890862144)) (node (lf 531458844581576742) (lf 66527500738633) (lf 1008892084881113116) (lf 1117015860944044118)))) (node (node (node (node (lf 1597573) (lf 1130484879725854732) (lf 1597573) (lf 1597573)) (lf 12953559227) (lf 1949932) (lf 981879282806915112)) (node (node (lf 5704491029) (lf 666609717644263436) (lf 5704491029) (lf 5704491029)) (lf 15436677319) (lf 3252619) (lf 7379535393577343860780)) (node (node (lf 15100813469) (lf 972878685722574886) (lf 15100813469) (lf 15100813469)) (lf 48384216547348) (lf 3342673) (lf 100062672371766)) (node (lf 97318390243469) (lf 123709823844512) (lf 125351439925259) (lf 1026926275271098432))) (node (node (node (lf 11074117765) (lf 138003608895536) (lf 11074117765) (lf 11074117765)) (lf 1581121) (lf 2023651) (lf 864793387331960872)) (node (node (lf 12416458903) (lf 7453250294686092181516) (lf 12416458903) (lf 12416458903)) (lf 48933166948361) (lf 3162383) (lf 8265096202707324796972)) (node (node (lf 6778298403) (lf 107764488405060) (lf 6778298403) (lf 6778298403)) (lf 1777753) (lf 900805692213133323) (lf 1116992771199942710)) (node (lf 1958079) (lf 57181383196708) (lf 1116978477548240924) (lf 9150611991234194735176))) (node (node (node (lf 352267) (lf 828759097586614280) (lf 352267) (lf 352267)) (lf 13624713411) (lf 974951) (lf 1026930672914726952)) (node (node (lf 85232590957989897410068490) (lf 972859989864153110) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 99740291233317385788735498) (lf 3277083) (lf 9150611975841031946284)) (node (lf 10847144912192706764806) (lf 14564368585) (lf 1026915279751708683) (lf 8412724206189379584058)) (node (lf 3959873587) (lf 1108016365720846534) (lf 8486367050803601473564) (lf 8486529211176512684116))) (node (node (node (lf 2214731785) (lf 972852293282758664) (lf 2214731785) (lf 2214731785)) (lf 125908377215173) (lf 2056379) (lf 1117012562409111592)) (node (node (lf 990895282853224588) (lf 7453250307880231714852) (lf 990895282853224588) (lf 990895282853224588)) (lf 7449731147) (lf 3178801) (lf 7822320307239519846454)) (node (lf 10994520700901422022666) (lf 1126020867820241098) (lf 116554004594699) (lf 954868681233039424)) (node (lf 9076653868811560468630) (lf 13282128667113555558440) (lf 8265123215508996046876) (lf 1117019159478976598))))) (node (node (node (node (node (lf 90117) (lf 9150612001129799385178) (lf 90117) (lf 90117)) (lf 136352328261814) (lf 60480320979018) (lf 8486529180390187106332)) (node (node (lf 5436219409) (lf 6124985642184786214924) (lf 5436219409) (lf 5436219409)) (lf 1026930679425286276) (lf 1941693) (lf 125351439925288)) (node (node (lf 4228128799) (lf 122058140057636) (lf 4228128799) (lf 4228128799)) (lf 12396644407632502259728) (lf 3309887) (lf 9150485880549023481910)) (node (lf 1417261) (lf 15101304989) (lf 119852807929867) (lf 1035933474257289280))) (node (node (node (lf 1089541) (lf 16846143514) (lf 1089541) (lf 1089541)) (lf 12684992669) (lf 974947) (lf 837769590141796392)) (node (node (lf 14295408773) (lf 891789696731136012) (lf 14295408773) (lf 14295408773)) (lf 40136939708425) (lf 3350935) (lf 8043645201829859950636)) (node (node (lf 2617548835) (lf 828759099868315690) (lf 2617548835) (lf 2617548835)) (lf 9003002018649834406084) (lf 3228009) (lf 981884781439172662)) (node (lf 8707709976289488486540) (lf 7181492323) (lf 136347495776267) (lf 8265096218100487585864))) (node (node (node (lf 73735) (lf 138003609108554) (lf 73735) (lf 73735)) (lf 106115691389105) (lf 1859763) (lf 1116994970222805032)) (node (node (lf 10805747849) (lf 101164465848332) (lf 10805747849) (lf 10805747849)) (lf 57730333745161) (lf 3326223) (lf 1008900880974135340)) (node (node (lf 55528357404677) (lf 14899675216) (lf 55528357404677) (lf 55528357404677)) (lf 66526963769431) (lf 1035913683047514123) (lf 7822320309438543102010)) (node (lf 1369121227708629008) (lf 1892455) (lf 7379517370382741323804) (lf 1035944469373567060))) (node (node (node (lf 10470137988) (lf 101164197216264) (lf 10470137988) (lf 10470137988)) (lf 14161633475) (lf 16712130791) (lf 1008922871206674472)) (node (node (lf 18143888187405) (lf 909820588183601178) (lf 18143888187405) (lf 18143888187405)) (lf 5436432397) (lf 3277089) (lf 8264979114614571089974)) (node (lf 22542605918217) (lf 16711885001) (lf 864793387331960843) (lf 9150620990736868098106)) (node (lf 409620) (lf 9076870067985174806694) (lf 9150485866255372320796) (lf 1008926169741606998)))) (node (node (node (node (lf 286731) (lf 9150612004428334268512) (lf 286731) (lf 286731)) (lf 34088820293658) (lf 1941677) (lf 9150620974244193681436)) (node (node (lf 1812127763) (lf 7010429357724455305228) (lf 1812127763) (lf 1812127763)) (lf 56630687899719) (lf 7919747134) (lf 7822239236948668891180)) (node (node (lf 1318945) (lf 828755801064947750) (lf 1318945) (lf 1318945)) (lf 6107619411) (lf 3260743) (lf 8412670160794827784246)) (node (lf 26941055082509) (lf 1827034) (lf 1008926169741606923) (lf 8412697187890150195264))) (node (node (node (lf 4630585349) (lf 134702523793446) (lf 4630585349) (lf 4630585349)) (lf 4362592311) (lf 811059) (lf 100061329932328)) (node (node (lf 12282159251) (lf 828750301761896460) (lf 12282159251) (lf 12282159251)) (lf 57730333745223) (lf 3260681) (lf 7822320301741961707564)) (node (node (lf 11476967587) (lf 101166881570864) (lf 11476967587) (lf 11476967587)) (lf 9003002018649834291348) (lf 3342703) (lf 1008906379203444790)) (node (lf 1564849) (lf 15504007363) (lf 900805692213231644) (lf 1026930672914841672))) (node (node (node (lf 9740061023700435124228) (lf 5460866824533992112136) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 869299194305052832) (lf 2007269) (lf 981890277923356712)) (node (node (lf 14563942537) (lf 101165002522644) (lf 14563942537) (lf 14563942537)) (lf 119310502109321) (lf 3227927) (lf 1116987273641639980)) (node (node (lf 125355869642914) (lf 972885278631592004) (lf 125355869642914) (lf 125355869642914)) (lf 66526426865737) (lf 116553870016523) (lf 9150485882748046737466)) (node (lf 1581233) (lf 61029808136231) (lf 8412535038512355262492) (lf 8412697198885266473044))) (node (node (node (lf 253969) (lf 7969876220142187741192) (lf 253969) (lf 253969)) (lf 5704851525) (lf 8121139304) (lf 1117009263874179112)) (node (node (lf 17594132365324) (lf 909831583300042778) (lf 17594132365324) (lf 17594132365324)) (lf 5369315340) (lf 3309863) (lf 7379562420672666271798)) (node (lf 57727112241161) (lf 6107578394) (lf 102261695397899) (lf 8043681241621995257920)) (node (lf 34638307680295) (lf 66527500755017) (lf 954848890023739420) (lf 1026943867054456918)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117019159479009382) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1126004373065261234) (lf 7449960527) (lf 900814488306286632)) (node (node (lf 1220629) (lf 666609716033650700) (lf 1220629) (lf 1220629)) (lf 13423403202) (lf 3187075) (lf 8412535047308448284716)) (node (node (lf 87046201075363972919820304) (lf 891813892429758502) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 1744981) (lf 3178833) (lf 1008906378532274230)) (node (lf 24741830492172) (lf 6510280736) (lf 1117012562409111563) (lf 8412724209487914467392))) (node (node (node (lf 11074084997) (lf 138003608846378) (lf 11074084997) (lf 11074084997)) (lf 106115691405495) (lf 2007251) (lf 1035927976698888232)) (node (node (lf 12416376981) (lf 828753600296828940) (lf 12416376981) (lf 12416376981)) (lf 57729796874309) (lf 3195149) (lf 9150485875051465343020)) (node (node (lf 1351717) (lf 104465953325118) (lf 1351717) (lf 1351717)) (lf 47834326425623) (lf 85764591550475) (lf 9150611981338590085174)) (node (lf 1958059) (lf 57181383442500) (lf 1008892084880736284) (lf 8412724213885960978504))) (node (node (node (lf 13422895236) (lf 999889286356828168) (lf 13422895236) (lf 13422895236)) (lf 5033730115) (lf 8121147495) (lf 954873077803057192)) (node (node (lf 50031738724379) (lf 882806692101259286) (lf 50031738724379) (lf 50031738724379)) (lf 1663051) (lf 3162395) (lf 1008900881645305900)) (node (node (lf 56628540153895) (lf 118754235842640) (lf 56628540153895) (lf 56628540153895)) (lf 136904298930389) (lf 819749693805658123) (lf 1116994970223034426)) (node (lf 483379) (lf 135805726941383) (lf 9150422815860589019164) (lf 8486511196778003169364))) (node (node (node (lf 2214731789) (lf 891787499989942280) (lf 2214731789) (lf 2214731789)) (lf 6778560517) (lf 1121531563521802424) (lf 7114244136)) (node (node (lf 846764701413179532) (lf 101165807829024) (lf 846764701413179532) (lf 846764701413179532)) (lf 5436465223) (lf 3260715) (lf 8412580088802280210486)) (node (lf 57727649128457) (lf 122610245066955) (lf 105560230330379) (lf 8043735284817523802176)) (node (lf 531458844581576726) (lf 66527500738601) (lf 1026906483659030556) (lf 1035953265466703958)))) (node (node (node (node (lf 1335443) (lf 137999849668634) (lf 1335443) (lf 1335443)) (lf 12685107373) (lf 15973843120) (lf 1008900880973791272)) (node (node (lf 10182981046450943836164) (lf 8781316788803793485836) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 15436669122) (lf 3260675) (lf 8264979109117012951084)) (node (node (lf 123708011454621) (lf 122058140074022) (lf 123708011454621) (lf 123708011454621)) (lf 46734747664404) (lf 3178841) (lf 1116992771199778870)) (node (lf 130304007577741) (lf 1859683) (lf 1117018059967332359) (lf 9150611986836148224064))) (node (node (node (lf 13221601413) (lf 138001460625470) (lf 13221601413) (lf 13221601413)) (lf 35738356162593) (lf 2023635) (lf 900822184887795752)) (node (node (lf 14563942551) (lf 828759097855049740) (lf 14563942551) (lf 14563942551)) (lf 57729259970569) (lf 3211535) (lf 8412670155297269645356)) (node (node (lf 3020234789) (lf 108863999836230) (lf 3020234789) (lf 3020234789)) (lf 53332287348821) (lf 954848888546885643) (lf 8265006138411358617658)) (node (lf 1450033) (lf 1099008066820260036) (lf 774704903586414620) (lf 9150620998433449492552))) (node (node (node (lf 614411) (lf 7453277314084833198088) (lf 614411) (lf 614411)) (lf 14161584323) (lf 974935) (lf 1035937872303685672)) (node (node (lf 1286173) (lf 101165807435802) (lf 1286173) (lf 1286173)) (lf 1663170) (lf 3293467) (lf 9150620983040286703660)) (node (lf 10847144912192639614982) (lf 16711885013) (lf 94565113888779) (lf 8486511182484352008250)) (node (lf 12550856883) (lf 1108016365720846502) (lf 9150449837458353291292) (lf 1026937270387376212))) (node (node (node (lf 3288473609) (lf 5534689831825006821388) (lf 3288473609) (lf 3288473609)) (lf 117111478853765) (lf 2056429) (lf 1026943867054456872)) (node (node (lf 990895282651824268) (lf 828759099465662500) (lf 990895282651824268) (lf 990895282651824268)) (lf 7449731143) (lf 3244337) (lf 900819986804178998)) (node (lf 10994736873683535806474) (lf 15101305051) (lf 981901273039798283) (lf 9150539929242110165056)) (node (lf 12953526455) (lf 13282196222757367775272) (lf 8412697168098940895260) (lf 136347495776342))))) (node (node (node (node (node (lf 155653) (lf 9150621008329054142554) (lf 155653) (lf 155653)) (lf 1531963) (lf 60480320978986) (lf 1026906484061798428)) (node (node (lf 1204243) (lf 6272559594774731063308) (lf 1204243) (lf 1204243)) (lf 1026937276495052932) (lf 1810621) (lf 1117018059967332392)) (node (node (lf 2080595991) (lf 101166076461092) (lf 2080595991) (lf 2080595991)) (lf 1728595) (lf 3350935) (lf 954863182332723254)) (node (lf 26941055131685) (lf 14832803997) (lf 123151745466379) (lf 105560230510656))) (node (node (node (lf 872488965) (lf 138004682096666) (lf 872488965) (lf 872488965)) (lf 1564735) (lf 974931) (lf 864791188308672552)) (node (node (lf 954848892909928580) (lf 909804095509053452) (lf 954848892909928580) (lf 954848892909928580)) (lf 48933703852103) (lf 3178761) (lf 8412580083304722071596)) (node (node (lf 2885984291) (lf 7453277332776530870314) (lf 2885984291) (lf 2885984291)) (lf 9003002018649834406036) (lf 3309929) (lf 9150566945342316298294)) (node (lf 8707709976289488437388) (lf 15504023779) (lf 774704900767809564) (lf 8412670170690432434248))) (node (node (node (lf 188423) (lf 16846143568) (lf 188423) (lf 188423)) (lf 106115691389089) (lf 1728691) (lf 900825483422728232)) (node (node (lf 12416360585) (lf 828753600833699860) (lf 12416360585) (lf 12416360585)) (lf 119310502125765) (lf 3178773) (lf 1026915279752052780)) (node (node (lf 125905692565667) (lf 12348883024) (lf 125905692565667) (lf 125905692565667)) (lf 66526426882121) (lf 1116978477548142603) (lf 900822185827434554)) (node (lf 1369129474381414416) (lf 61029942616135) (lf 7822239228152575868956) (lf 116555346788436))) (node (node (node (lf 11543879812) (lf 122058139828232) (lf 11543879812) (lf 11543879812)) (lf 15235375299) (lf 16712130743) (lf 1026937269984591912)) (node (node (lf 17594132414484) (lf 122057199534106) (lf 17594132414484) (lf 17594132414484)) (lf 5033730061) (lf 3162407) (lf 8412553067204515938358)) (node (lf 57727112241189) (lf 1794139) (lf 981886979388424203) (lf 1116994970223198266)) (node (lf 3355738132) (lf 66527500755045) (lf 954848888681562140) (lf 1026940568519524438)))) (node (node (node (node (lf 548875) (lf 1117015860944126048) (lf 548875) (lf 548875)) (lf 34088820228122) (lf 15906676909) (lf 1116978477548781596)) (node (node (lf 12013723795) (lf 7231790286609372577804) (lf 12013723795) (lf 12013723795)) (lf 98530627489893313900199942) (lf 966718) (lf 819749695953223724)) (node (node (lf 53328528777233) (lf 828759099599880230) (lf 53328528777233) (lf 53328528777233)) (lf 14698586323) (lf 3293511) (lf 8486457137089800208438)) (node (lf 216197523944275980) (lf 1843297) (lf 1026940568519524363) (lf 8486484164185122619456))) (node (node (node (lf 1409392645) (lf 138001058676774) (lf 1409392645) (lf 1409392645)) (lf 4362592287) (lf 679987) (lf 981884780365135912)) (node (node (lf 12215050386) (lf 6125057699778824273932) (lf 12215050386) (lf 12215050386)) (lf 48933166964745) (lf 3293449) (lf 900814489246040108)) (node (node (lf 12013838499) (lf 101166881767472) (lf 12013838499) (lf 12013838499)) (lf 48934106587207) (lf 3252619) (lf 9150593966940080570422)) (node (lf 1958065) (lf 15504007331) (lf 954848888546983964) (lf 1035937872303800392))) (node (node (node (lf 9740205138888510980100) (lf 828743704423596040) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 869298094524989600) (lf 2007253) (lf 1026926274868150312)) (node (node (lf 14564139145) (lf 101165002719252) (lf 14564139145) (lf 14564139145)) (lf 118760746303684) (lf 3277079) (lf 8265123224305089069100)) (node (node (lf 1026915284114751620) (lf 972886377069412422) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 66526963769417) (lf 123151745089547) (lf 9150539925943575281722)) (node (lf 12953460909) (lf 4353900032388126785574) (lf 8486322014807327686684) (lf 8486484175180238897236))) (node (node (node (lf 647199) (lf 882780300735184904) (lf 647199) (lf 647199)) (lf 6778593349) (lf 8121139288) (lf 123151745466408)) (node (node (lf 103914654638221) (lf 828753601639006240) (lf 103914654638221) (lf 103914654638221)) (lf 4966613004) (lf 3326247) (lf 7822284278442500816950)) (node (lf 26940786647049) (lf 6107512858) (lf 1116994970222805003) (lf 8412616123096857378880)) (node (lf 34638307581975) (lf 66527500754985) (lf 9150539909450900865052) (lf 1035951066443415638)))) (node (node (node (node (lf 1204357) (lf 138001058430984) (lf 1204357) (lf 1204357)) (lf 1126004373065261226) (lf 1648378493627318350) (lf 954857684640038952)) (node (node (lf 1946329107) (lf 7969660049559096819724) (lf 1946329107) (lf 1946329107)) (lf 126457260597442) (lf 3195139) (lf 819749697295401004)) (node (node (lf 10625756967207516225552) (lf 909828290939273254) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 48933972254741) (lf 3244369) (lf 1026920777310191670)) (node (lf 26391299260428) (lf 6510215200) (lf 1035951066443415563) (lf 9150593972437638709312))) (node (node (node (lf 13221568645) (lf 1130514568956166192) (lf 13221568645) (lf 13221568645)) (lf 12953575611) (lf 2007219) (lf 100062672109608)) (node (node (lf 14563860629) (lf 999890386136907788) (lf 14563860629) (lf 14563860629)) (lf 44535120437257) (lf 3244301) (lf 954857684774584364)) (node (node (lf 3020202019) (lf 891820490707484740) (lf 3020202019) (lf 3020202019)) (lf 531473140380483606) (lf 774704900767711243) (lf 1035927976967716918)) (node (lf 1564839) (lf 57181383442468) (lf 1026906483658653724) (lf 8486529204579442917448))) (node (node (node (lf 106507) (lf 828753600028393480) (lf 106507) (lf 106507)) (lf 5033746499) (lf 8121147479) (lf 109956934729768)) (node (node (lf 85231410240267290920763402) (lf 101165136740374) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 7181262915) (lf 3195163) (lf 9150593961442522431532)) (node (lf 10846928731713944436742) (lf 15101272277) (lf 864785690750451723) (lf 981886980462428218)) (node (lf 417827) (lf 131407143297191) (lf 8043645193033766928412) (lf 1008922871877861460))) (node (node (node (lf 3288473613) (lf 972852292208951304) (lf 3288473613) (lf 3288473613)) (lf 117111478853827) (lf 136905573990584) (lf 136347495612456)) (node (node (lf 990879889489035404) (lf 828753601907441700) (lf 990879889489035404) (lf 990879889489035404)) (lf 7449747535) (lf 3309867) (lf 8486367065097252634678)) (node (lf 1400875) (lf 9224371956933029675210) (lf 981894675969933323) (lf 8412670166292385923136)) (node (lf 101717107859607) (lf 57731139051561) (lf 85769021210652) (lf 125351439925334)))) (node (node (node (node (lf 1597587) (lf 138000118136858) (lf 1597587) (lf 1597587)) (lf 12685107357) (lf 15973843120) (lf 1026915279751708712)) (node (node (lf 14295408787) (lf 747674506507796492) (lf 14295408787) (lf 14295408787)) (lf 1646665) (lf 3285391) (lf 9150422824656682041388)) (node (node (lf 15101075617) (lf 101166210678822) (lf 15101075617) (lf 15101075617)) (lf 48384216432660) (lf 3227993) (lf 8265123229802647207990)) (node (lf 6936768500368374268044) (lf 6913040483) (lf 1117018059967332363) (lf 9150620994035402981440))) (node (node (node (lf 11074183301) (lf 138003609010238) (lf 11074183301) (lf 11074183301)) (lf 4362584112) (lf 2023603) (lf 1008908577555300392)) (node (node (lf 12416376969) (lf 882806691430170636) (lf 12416376969) (lf 12416376969)) (lf 57730333810761) (lf 3244303) (lf 954857686116761644)) (node (node (lf 55528357437477) (lf 122059079745606) (lf 55528357437477) (lf 55528357437477)) (lf 48934106603593) (lf 85767678558219) (lf 8412580091001303466042)) (node (lf 35737416605737) (lf 1099008066820260004) (lf 8412490002516081475612) (lf 981901273039814740))) (node (node (node (lf 1155085) (lf 855785093397463048) (lf 1155085) (lf 1155085)) (lf 13624729795) (lf 974903) (lf 1117002666804314152)) (node (node (lf 18143888236565) (lf 909817289648668698) (lf 18143888236565) (lf 18143888236565)) (lf 1786059) (lf 3178785) (lf 1116987273641803820)) (node (lf 15503646887) (lf 136904298930377) (lf 1116987273641295883) (lf 9150593969139103825978)) (node (lf 12282388643) (lf 1071983720075411622) (lf 7822320292945868685340) (lf 9150611997831264501844))) (node (node (node (lf 5435957257) (lf 666609712409772044) (lf 5435957257) (lf 5435957257)) (lf 125908377182341) (lf 2007277) (lf 1035951066443415592)) (node (node (lf 8117414157133615890572) (lf 7453277329477995986980) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 6510223439) (lf 3260721) (lf 8265042165009354391606)) (node (lf 10994736881380117200906) (lf 14832853205) (lf 1026937269984591883) (lf 981890277923536960)) (node (lf 136902151184567) (lf 61030076801099) (lf 9150566931048665137180) (lf 8412724223781565628506))))) (node (node (node (node (node (lf 286725) (lf 1117012562409242714) (lf 286725) (lf 286725)) (lf 34638576050203) (lf 58830449360938) (lf 9150611967044938924060)) (node (node (lf 1543675923) (lf 6493920523659648335884) (lf 1543675923) (lf 1543675923)) (lf 1026937276696404100) (lf 1126034063100707004) (lf 1117019159478976552)) (node (node (lf 4228112411) (lf 909817290051633188) (lf 4228112411) (lf 4228112411)) (lf 5839167571) (lf 3162439) (lf 8043735279319965663286)) (node (lf 26941055131661) (lf 15034212570) (lf 126450683002891) (lf 1116998268757917760))) (node (node (node (lf 1409359877) (lf 1130514567882424352) (lf 1409359877) (lf 1409359877)) (lf 35738356244535) (lf 974899) (lf 900819985864507432)) (node (node (lf 10256632915856606773254) (lf 122055186137100) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 57729796874311) (lf 3211529) (lf 864785693569187884)) (node (node (lf 2886000675) (lf 8781505956480817807402) (lf 2886000675) (lf 2886000675)) (lf 9002984002601856041108) (lf 3285391) (lf 8412724203990356328502)) (node (lf 1450155) (lf 15369789635) (lf 819740897712603164) (lf 9150539933640156676168))) (node (node (node (lf 319495) (lf 138004682096720) (lf 319495) (lf 319495)) (lf 869299194305118384) (lf 9224480056518695862450) (lf 954868679756480552)) (node (node (lf 14563844233) (lf 855785094202769428) (lf 14563844233) (lf 14563844233)) (lf 110514274869385) (lf 3195157) (lf 1035922479141011500)) (node (node (lf 125905692565637) (lf 972885277557784644) (lf 125905692565637) (lf 125905692565637)) (lf 53332287332425) (lf 94560953106443) (lf 8265042167208377647162)) (node (lf 1369129474381381648) (lf 61029942616103) (lf 819740899860201500) (lf 1117009263874195540))) (node (node (node (lf 11544002701) (lf 101164197412872) (lf 11544002701) (lf 11544002701)) (lf 1613893) (lf 16577781943) (lf 1035944469373550632)) (node (node (lf 17594132414476) (lf 104465953177626) (lf 17594132414476) (lf 17594132414476)) (lf 5436383245) (lf 3211559) (lf 8486340043499488362550)) (node (lf 26940786663433) (lf 50033349713947) (lf 1026922976333217803) (lf 7822320312737077985344)) (node (lf 294932) (lf 57731273498697) (lf 8265096193911231774748) (lf 119853881704534)))) (node (node (node (node (lf 548883) (lf 9150621013826612281444) (lf 548883) (lf 548883)) (lf 32438948806682) (lf 1957999) (lf 819749693805658152)) (node (node (lf 14161207443) (lf 7305577262904345001996) (lf 14161207443) (lf 14161207443)) (lf 98531217785703672605851654) (lf 901182) (lf 8043600165833586163756)) (node (node (lf 53330676293661) (lf 855785095410728998) (lf 53330676293661) (lf 53330676293661)) (lf 14295916739) (lf 3342663) (lf 954863183674900534)) (node (lf 26391299309604) (lf 53332287299617) (lf 1035947767908483083) (lf 981890278997311552))) (node (node (node (lf 4630683653) (lf 138003608813606) (lf 4630683653) (lf 4630683653)) (lf 4228341815) (lf 64877763379250) (lf 1008906378532012072)) (node (node (lf 10805764245) (lf 828752500785184780) (lf 10805764245) (lf 10805764245)) (lf 57729259986953) (lf 3326217) (lf 8412616112101741101100)) (node (node (lf 15235063971) (lf 882809992917844030) (lf 15235063971) (lf 15235063971)) (lf 48934106587159) (lf 3187075) (lf 8486529194683838267446)) (node (lf 1400999) (lf 1876069) (lf 85767678656540) (lf 109958277021768))) (node (node (node (lf 79791760605864921497911300) (lf 828752500516749320) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1597507) (lf 2023543) (lf 1035933474257109032)) (node (node (lf 828750302433935496) (lf 909808493958610964) (lf 828750302433935496) (lf 828750302433935496)) (lf 118760746303624) (lf 3293463) (lf 9150566939844758159404)) (node (node (lf 125355399856260) (lf 108858631127110) (lf 125355399856260) (lf 125355399856260)) (lf 12691792317210438565960) (lf 125351036780551) (lf 1008908577555529786)) (node (lf 1466419) (lf 131407143526599) (lf 9150404801462079504412) (lf 9150566961834990714964))) (node (node (node (lf 9961593097067841011718) (lf 891787498379329544) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 55531042054213) (lf 136905708437720) (lf 125351037157416)) (node (node (lf 121506840682637) (lf 855785095008075808) (lf 121506840682637) (lf 121506840682637)) (lf 5369266188) (lf 3195179) (lf 8043645207327418089526)) (node (lf 57727649128485) (lf 50033282596890) (lf 954868679756480523) (lf 9150485886046581620800)) (node (lf 65425170161703) (lf 57731273269289) (lf 981870486714236956) (lf 123152416637014)))) (node (node (node (node (lf 1335429) (lf 1103463281961631756) (lf 1335429) (lf 1335429)) (lf 1126003273486450858) (lf 1958119) (lf 94563771711528)) (node (node (lf 1946329093) (lf 999880490532110348) (lf 1946329093) (lf 1946329093)) (lf 126457260597442) (lf 3227907) (lf 9150404810258172526636)) (node (node (lf 12953329821) (lf 101166210482214) (lf 12953329821) (lf 12953329821)) (lf 48384216547396) (lf 3293521) (lf 1035927976699150390)) (node (lf 97318390292621) (lf 123709958095064) (lf 1035953265466703883) (lf 8486529200181396406336))) (node (node (node (lf 10000375941) (lf 138000521101360) (lf 10000375941) (lf 10000375941)) (lf 105565935583414) (lf 2056439) (lf 1116992771199516712)) (node (node (lf 10805764233) (lf 828755799320117260) (lf 10805764233) (lf 10805764233)) (lf 57730333745221) (lf 3293453) (lf 8043735273822407524396)) (node (node (lf 55528357404707) (lf 107764488208452) (lf 55528357404707) (lf 55528357404707)) (lf 531472590289027094) (lf 864776894657298443) (lf 9150620988537844842550)) (node (lf 1958055) (lf 55531914428452) (lf 85769020833820) (lf 1026930673317609544))) (node (node (node (lf 221195) (lf 7453250292487068925960) (lf 221195) (lf 221195)) (lf 13356277955) (lf 8121147447) (lf 1008916274136809512)) (node (node (lf 85232590831888008332066826) (lf 891795196571336726) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 7181393995) (lf 3244315) (lf 8486529189186280128556)) (node (lf 10847144904496058220550) (lf 136903762026697) (lf 1008900880973791243) (lf 9150566947541339553850)) (node (lf 417811) (lf 135805189808295) (lf 8412580074508629049372) (lf 9150593983432754987092))) (node (node (node (lf 5435957261) (lf 74773770665992) (lf 5435957261) (lf 5435957261)) (lf 125908377182403) (lf 2056411) (lf 1026940568519524392)) (node (node (lf 990895282853224596) (lf 828755800930730020) (lf 990895282853224596) (lf 990895282853224596)) (lf 5302214727) (lf 3326251) (lf 9150449851752004452406)) (node (lf 58827831877675) (lf 1126021967399051474) (lf 1026930672914726923) (lf 8486457142587358347328)) (node (lf 9076653869361651925158) (lf 66527500509225) (lf 1116978477548617756) (lf 1117018059967332438)))) (node (node (node (node (lf 1597603) (lf 138001997414426) (lf 1597603) (lf 1597603)) (lf 12953559213) (lf 1949872) (lf 94565113888808)) (node (node (lf 117108525670547) (lf 765688905285713932) (lf 117108525670547) (lf 117108525670547)) (lf 44535120453701) (lf 3293443) (lf 7379562415175108132908)) (node (node (lf 123158188531868) (lf 1071957877524906022) (lf 123158188531868) (lf 123158188531868)) (lf 119311307530437) (lf 3277145) (lf 8412697182392592056374)) (node (lf 8707709976289488486564) (lf 7181475939) (lf 126450951569419) (lf 1116998268758081600))) (node (node (node (lf 13221666949) (lf 138003609075782) (lf 13221666949) (lf 13221666949)) (lf 4362584096) (lf 2056419) (lf 1026922976333217832)) (node (node (lf 14563860617) (lf 909828289194442764) (lf 14563860617) (lf 14563860617)) (lf 48933703852041) (lf 3260687) (lf 9150539918246993887276)) (node (node (lf 6778331173) (lf 108864000032838) (lf 6778331173) (lf 6778331173)) (lf 66526426882133) (lf 981870486713761803) (lf 8486367067296275890234)) (node (lf 26941055115281) (lf 9003074083391570215076) (lf 774704904928591900) (lf 1008922871206690900))) (node (node (node (lf 3020136461) (lf 882806691161735176) (lf 3020136461) (lf 3020136461)) (lf 14161600707) (lf 7986798647) (lf 116554004594728)) (node (node (lf 18143888236557) (lf 101166210138138) (lf 18143888236557) (lf 18143888236557)) (lf 14631395522) (lf 3211553) (lf 7379535399074901999670)) (node (lf 126456052375714) (lf 15101272265) (lf 837769590141796363) (lf 8486529196882861523002)) (node (lf 12282388627) (lf 1108012517094375590) (lf 900805693153017884) (lf 9150621005030519259220))) (node (node (node (lf 3288604689) (lf 5903624713299868942348) (lf 3288604689) (lf 3288604689)) (lf 1026937276696404162) (lf 2007229) (lf 1117015860944044072)) (node (node (lf 2214846491) (lf 882806693040783396) (lf 2214846491) (lf 2214846491)) (lf 6510223433) (lf 3309873) (lf 8412616117599299239990)) (node (lf 12550774955) (lf 14832853149) (lf 1035944469373550603) (lf 1008911876090413120)) (node (lf 16711622839) (lf 61030076604459) (lf 8412724189696705167388) (lf 9150593986731289870426))))))
set_option maxRecDepth 524288 in
private def p16293 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21c600a81489093095c1628292908f00ec03141eb851e07ac027484581c60182421c3c5082912ce03084b30221210608481ed014d20fe01d8064879f0f3c1e98446907b0e14243425f84c2097c22344bd80b2081c25e483b933e055a257c2bf009a12bc2888302907300dc0324837806e018a419c03903320192418c2510519137e1e18294896712cc26f482f878e1052411c1d3041120561c781108eab02a4097849a8a63095c149452f803e0a0a296c449090d14ae28c89a08a530c5404d452784ae0a6a25ac3c30535068601c8062833b0684241819c81df018425a89af009503b607680ef090d0456021811482a3011c0a844938092124a0bcc05902f11496224895c8a4711e44384521807a0522285c2bf0a15013e021804e8097010c025404d80860132028c04300a10556023815482f701640bd40d780ae035a06cc05701b10a3e024828e80c30154030428d80920a32148c0490521056e023815a82af011c0ab4159808e0562054c0450151029e02280a682fb01640be44978a5a125a28fc52d0a451476296851c8a3314bc4d544918a5e1242282c5050a55144628285188a07148429445018a421492271c5270a3d127e29384e28027127c009449b8936004a24bc4970025124624880128463081c083823089e7118c23743bd88960ef2109c47904250c96226832486ef11dc1bb437988ee0de21bac47706e90eee22583ba8783112c1e043bf88960efa195c44d06550c9e2268326864711341914329889a0ca2238c44908e111ce2248472842b11e410a421188f20842277c46312d5136612e8292822b0e3c15f8114895312a429684fb134503d610f819e81e703d424280f281ab0164083820709b20352275c161038513660be84f309b113a6290850289ab011c08389dd09aa265a270c9d909d51356274852d0a01134e29784d2800b001440a44bf8252053225ec9b702f912ee019805286cf0d9c21741ef83de26ea037c4bf00dd12e61af839885b30c2c4ac41ef835a2642002c005135a208a0f5c50709490016002807b00fa20dc0d581eb000a01ec03e82d908ee11e441b883b108e1384103875507fe07ba16cc00500fa01ec0d68836800b26ec0d4800483df26a44204005835626b442289ad097a07bc002883c83df11dc17881ee800b12f40d6883f08ee21bc02b8107008601bc25d85310a2207ac00284b909de0b6442444b9853a093c1494005897614c426a84b90a5e129408381eb00ae010c2778207000a036216cc2d910851426021806f097214bc252804f000e0542277c1a7106512f641e82f300ae010c083806f035a12f42968509097214bc252884905520bcc27789e7079620ba0f5c9ad03d513860d38830822b0144270811489df010c4f041eb83d62642200c3fd085d07ae23b82dd10860d9c4f280570086211403e82f1035a06dc0dc81b3107220bc41e883302ce049c083806f097612f4298852d09de13a40be8997080207aa4f3c04305520a3a4f1c9e300dd0016002804c93cb27940dc883c93cb081c0d9883293c712f44d7804e93c3002402644c3898601ba16cc3ff05b112660218498935712e403741ef9356210a0f5c1ef03d610ba0a8c15102ad277e11486228497073412549dd840e08c24d1c23b038d1256009806f1346125227ac52109e9276e083805713b5143e282850e93b708c406a850313b3148426d49d7897601ba0bcc20702f12756185836a93a706f412049d1845208f2279c52709e5082e0e982290415273e0188062939b0ce44e5c45108d9272604981e2938f04641cc49c583a6270e09d81e083e3115c23581f102d208f24e0c1bb081e106a260c4c100dd26fe0e981e2937b116c24641d983b208bc10544c7898e14c425349bb88f610824dcc1d303c126de03789a309dd26d629684e889c313844d7c52d095126a623b82dc896714c42594995932a070a272c53109dd128e02389ae8943143c03784a30985124e27284eb09261284252850d135126ce25e806e893301bc25c84bd092612642528509135326a402749b18a5a14224d7c12702ad26b623b838a935721bc41f449d893a01ba265c52d0995127624e84be89ff128427f49a980120a3a264c52f0991264e03789930949133629384d8893b127426680a6933f267c27249a78a5e13924d2c53109a9141e2978506934714c425d49a189ba04424cfc52f0949267626f899b8a62131a4ccc4a109d50546275806f094213020a5c14b002e05424cbc12702a9265603784f9132714bc25c499188f610624c7c257052d263600c898b803e05224c4c4590915261e228846a930b1124100847093070d6c224820108e511be224835708dd2606228848c92ff06ec11e497d88ca25ee22481ff08e125e6096802092ef1174246497586c625aa4b9c481083125c6087823e92df0d0c362496d85fe0e424b5c44908dd25a6110848692cf112c1dd84810645259622e822b03e1258e19e8961860e0c5a438c2130362257a437c25d05bd0aae1558875054e21c2155c50b10ee0aac437421788f2086c10b495f88f2085a439c21f090d142e15e82a510e50006004800500020bcc1528331051a02a4285812f8a4e1332096c12d025e111a4aec46f08c60a6a4adc419035a108223ac44908e9256616b836892af0b5c1b7431188ae11b2187c30f062200824aac30b06d1) (ReplayFast.packedGroup 6 0x11b419f85ba93c309c44c882ed031229522ccc37f043a166242dc339151d1216454809910b612144f0895e95530cfc1a487ea954f05040f34403874610442014a97952e2a02552c1bb08412a8e10c81db0466084a550c14114a922a60d388a8953f017c0c94a9d80be0bb252dc85105b6007c132825914b50dde10d837702fe2a722f2c3430bc925fe4bf8420953b072416d81a30032018a54dc27115330264216c1e3085a0c6a54bc40f08312a5612c82da8b0f04fc2c34a93867e17ca548c1cd08412a3e183831894fb29f44054a31813228c42364a8d860e09c418b4a8b88f2076c4fc4a89821e0e4a543c25d05b50dde1bf8376950b0744185842e950708ac38345f1867e17c2540c39f08050fae1fb83eb0d01276623c89d8908711544214a7f86861f0253ec33b0fed29ee21681e094f31174115848a94d30cfc3f745f5867e17d24d1c3a5124924a608780ea924b118c1ec450b8132285a155c2ab0a1523f61f9846a91f300640a748e184521d82219c0990afd0dde1bb843308ee27621dfc9bd0fed051e0a383be91bb026418e40e5821e039245cc053019d22a60d9841a908b0c6421681e290870d0c23644b380e612ca25ec1070979045603e811480c301fc03048258106071a410c2fb1085207e016884486e30c2c1b8481d80fe268a40dc37d14d110de02b847700b62084437881f00b220740d7881b0366209421f843714f122960188052913f0b7416d830d04b20ca244ec2dd10b70b6c131837690af0f2c003485180320b6a2ccc377088a257a2c8c05700b2083a2adc01f05b5066e02a80590336156c2048a770b31066e02a8059113a21440cd8133032616420cdc05b00b2015445c8409081623e444f819b125200c442b817110b5227e02c805b11f21024205892500aa016402d88b900ca00c442b816d10b52146205889d10a2015c02a805b114921460d7840900ae016c03280310072069c47088dd10a2216e2a881410a8d214642d885102ce23f242dc16102c6216a44ec40b0906015c02a805905b6007c00c826504ba2274032889e91470e8c203489d80ae01540d78181036206cc03282131152228c44e843d14f30f2c1f185428b23102c204899f0ab1156e205855a8b13016c2c489550b2129de0a0819294eb0d441cb4a7383b607da538c45b091129be1f4813d0b0d124e094815e800f001c2494a6d824e056a052c03d014929561388a00929b0e0419242ab929a0aaa285c94d10ee142c43c494d94aa2532535c2710fbd03be01280ee829b04ac0a64a69861a0dda533c3ad0041299610c895e81df01c40774a6394c604ec09f85bc94c716940a085b4850f0e0c1434a6183a210ba52fc3cb02ad0186071806094bb0c2418b42438486108252dc149077d01860c5806094b310245164a57824e054252ac2ad055e0aa44a94a5383162652528c1db0425253e21381e2929b253415f82c112a125364a682c3129d0f861d283bc87bb0f8421c83dc949f0a8c49b4a4d889627b2525c4510911292609f89b890c305041dc41eb926a2182003c011000e07aa51fc21d147d291e20483ba948b087c0e6824c926b0aa415a8934948711940fe8470948308ac4bb4a3f86fe03da51ec37f090d28ee0b3816311f528e61d283de8927124c0ab4a1383b613de10d82128247048c0ab41bf84b20b7a0bdc05b07fe049c0bd8157142613b20bdc1bf02f613dc509c505082906fe0df8a13082928de13282da93e708644f94a3588f208642434a33873e0eca518c425063128be241848101f220e641c80f6945b0e941dd4a2b80be0bba514c13d037a0652513c22b047d01a601d8068944b242c48a83ff123d288e1ad8472907720ec0274a21922e287e1708910916f062c45b4a1d88c611c250dc36108e528660a089b8942f07440f14a15812603ea509c503098128461cf83b4941f02640f14a0d85ae101a505c30d06f128261178980940f045c1244a058cca09b43294a0380b21302500c39f076d27fe17182e1111927f618489588a5300bc29444c785720c54263804c93f7021c045887c898f131c04d49f98756119c22349f785f60f1414749f5880a08940ba82108847108c244419b833601924f9c23303b608424f8c2e1072116861b084748b3f08942cf458f823a0e041cc4587873a0ed22bfc30706760c622b4c381090d150e2c3805700aa15a42a180e90126016c4f8836d0afe26ac2c7458780aa15a42a1805701d2161c2d0835b013215fa4f8c5690b2a150a2b4c05b00ae15a41b6858e8b2f0c3419145698ad20dfc23b85968ad3015c02c821d041e15a22cbc5870b4211242cb848693df102421049ed8812121a4f5c449050f088c205848684ff09fc00c828693d3010414349cd83a207824d5c37d061a0c924d0c30d06510836114820c8b2b015c02a89ac8b0f26842ca84510b0e11b24d0c9a1139a26ac4e38542935726844d5839893cf106420784889357015c02a89aa93cb0dfc1bb496784f2259a4f0c1cf03c527761d483a70041161e1a1858693b3086c24349bb88aa11b24dbc33901420c924d6c09901d126ae08580e693530cfc23649a180ae016c1bd83810b1e0dbc2bf441d839a1072107c1d3041d267e02d80591321265e02b8055021e039a2cfc10b0491165e02d80590812165c2cf8991873e101a1b7c30906dd257602d82f90a31)) (q (ReplayFast.packedGroup 6 0x1234365842703250ff618689e4842b0844568821d0a461f7440883fd088a073c22181db0e66117410a88030612101c2008422842b1ccc22e8811043a0dfc1bc86050912203c2078a8704290ff629183bf84222b441df43679006101c21183fd06ce1fda1dfc21d042608941df46a3835e22a2291c211043a2ba429186dd0d9e0e7c20383670d95148e108821d0a462aac56e87388a472a84291467d888a279218dc48d084a0c6a291c211043a1afc0a089cd0e22076c291448f87e618a2214c3e507e619f2122ca01062a079a108cad1048a0844368842903fa123c3934429848a2b4410886d10f261a8c33d81bd085208f2351c211048a2b443938211048a2b44368848f90362732108c24504221b4c0a089cd0e56123c3f744f3844a26f2108cae9073e091410881fd09e60b643618713028211740e882d7085e278418287bf070a2a02279c39f0d9a1f8c38e814108b60744351838509e610ba351c1d1085e1a8c279c3070f91084612284f308ca084411289bd0d86050452a8a010f7e09b423787a889e70914574839f0d9213cc3618abb0d2113ce1228ae9028213cc4e682d90e251b263c4877f0de2116c54244f395561c72122cad109e607f41228aef043a1cd2351c1d10ed60c14540424589e6091438c86a28d8304fc55946a38d4607f410e87230d911a8e0fe821d15961a8c3608aa10f791a8e35189a88f1f0cec4b04719870a1c623b5c1d108c210ba122c4f3089208744f2843b088a084c12284708e6b1234391c2250ce51c664c1843b15d91b264de89770e311a8e19d8a8c8ce7080450344f395d22b44279821d0ce61a8c10e8acb0fea290457989bc8d471f9422d848d044a08ac108871e8ce71e64565878a89e713cc10e86a315962904391871903b6257c0ba86730d92050434f4723843a116c4de8aaf12aa122411281af06ce103c108839b073a084c39a843d07b51a7e0de818e86cf116c4de89d50d3e0d9a353c46312f51a8e10e86a315961a9a351c21d15961e140a089bd044a2b1c109469f844a073c10944f395d213cc34f86c108b61234112822b04221a3a34fca410d3e1f9c24787228d3f2a8434f831f870a285418f8aec8d3f1ef4247870689e71e3c351877d02820e7c22d848d044a181452a82110f1a1dcc3b584f30d3d2abe55789bc891f10a44de44238846123c561840495e70894108873095e3099c1db4aef88b6117438a41938282064a576c0a106b60c924a7c94f09192bae09f89cc95d308744f28a97888a148a4f2c38913c9282e0a081e08ed70bfc13682e914020b4c0a086a10d460e14505469f8ed61d9c34f86eb06fe0c340a08a9695cf2734572c13b0cb128d61388a5c848b0dfc1228a2f1469279e22d89e6935326a435b4ae386c62afa4c5c04113160a02570c4590f592b4610e8ad10812148c1de81cf0266078256fca410e392b7636e81db04260894246842703c204ec34449a98e0e07440f0813b0cc1115622a89a895b710241f04ad988a2123456bc22504252b5620483c095a70784213846c95a3110c2914acf80ba0bba07dc385014220fc07d4acd843a148a565c2d7080d28561c28a1493130e8c20889f5131127b610e844b08f227b2564c38501420d641954ac7839e0782562c4090a590c7e21d831f12d522a611988a887bf0a4c1ef4429844a0842203c36908521094203848d158705d4557421188ca076c10e8210942b0d6c561419383ca064c02e8a1494e704ec4e64211842206bc53942cd93e608cc166418b8316079a561c0a106552b061ad8abf840211d24ecc40b13b12af60a08a8094e707fc5394abb845626f230dc141027e186a55cc1a908352ade392822b0f210f8e0a0813f0c410856291843d07c606bc0da82148487090c16e4ab587e21912559c1410c312ac610a8175080d2abe1128214954b043c1204a9783a22a060f28a81076d2a4e1a287ea903704ec33d42439036090a545c10f0b760902540c26701260ca252dc10f144d1f161a187c4930b06f411e492588121062454c1fb14e51076205841c8f8f0c2c3e3489d828204fc308477588161062304c39f14c21a42302c4110beb1164244424384860b722f5c13b0cc9100e1b184748487100c12141fd83b627cc119846503fa06bc0fb459988c62612242c22b0919100e240889c86ef074422f842e85db29fc3e842cd835e29ca131c4491469090e454859906ee1214121826314b617a2131c2d3152e17aa121c37714b60ddc24282430d7a017c3ed8141154a0652121c37714b61214454837705a62a1c166840305da098c12181411502103c20d81bb04cb017c0ca424384321f743ec846308e2090c10a426385a6100c1768605150e1f743ec877508920b6c131826515162494556870a85db0b4c54b86ba859b1144304805f05da17d4133846d08d60ce415b82cd0f49182635d845108d60fcc30a460580be17d60a08a81032a16fe20785bb8376107a242c8a90b320ddc24285bb0b7e17d452d86048beb050413885f50c1a0edc214839d062e182419c84ee8beb0edc21485f5062d16ee1bb8a5b06ee22a42cc848505a616ec5498aaf043208d611a8214955f2a1c16989e10bae181c20184490c060b6c231826304ca2a2c1ec85cb155b103c53c4a9385a62a5c2de45bb8b322a4c2dd4aab82822732549c9e11526272a2ddc59908a2) (ReplayFast.packedGroup 6 0x215e1638a7e9077016452b482581922222410c1691131093e1e582fb010612fc4258889019a032444a887f10ce0a9428a89b1049e0a3a008c3cb05f626c44da828f0022297a286c895019a222225fc08302ce0aa442b4151878e05a40a8805710f905460a881270362221211dc87f0206002e0dc888a8007000c005883a806b01444254009854e2b1c5658009104a05cc4258889019221fc0b48883036a222c081808305e601244d889b300b22b42004c00902e605a44258889110603240da887f001b08ec4454009878a0a9c04182f300920024147850d1362140428183f907f620844cf80351365002604183c5054e0bcc024800d00120a4428689b10a0226cc1fd8035845a2602004c00d01060bcc02480091366116c116848c8013094444680110012020c56581c303060f1415389af136a147c027815707f2212c44183af006a12fc440818515a306bc4424acb854e13ec4d88ac793ee093e127825505b6224255ec889157302f4060884b055a2252559c87f11c303fc43e473d817a222237ac8e10f351bce37a86f3045e1cf237ac22b04521b92373c6f5045608a43734aaf8ef602642ed48cf9542233c172889295430b9c1708890951b09444fb486785e60e3c15283028033006414a484f8816256a3fcc08709391b360208284895f01f425741718ff20fcc3384165867e1eaa0b1c165120a24740b1886682cb05c40b58165109d05c647a817110a91a4634886cc950b22743264a8188b62b8253fc03500a528b65168ada94eb0e0c08c84b894cf09040dd897b083d29861a88398949708a44de4a3b8452122a493c177124d28be21e844307b128b609989b89437133406c43b191020ec444649278822249a06fc0df022114b6205852c90370fcc4c34147881a09f40a346d183ae02540f1439792e60e5a30dc61b10361b421dcc13f0771282e21581e091ef01f447b45b3813216ca23ec47d12b5281e0db8ab891b70e7c530483d889a088c41e452f802e14ba450c40d07791cfe22580ed081a20fa243c44d08ee0df424340318062019201fc03f0645038e07188db1141038e07188a08deb1cfc11786f490af0bec42b43b384da0eca455c35312d5228645580dd1141236e07088da93b704fc09d8692805300a44ed49e382e6014227ec49f09f9278604580a893bf022c06b49db82da012a012c0250099077e1c081de829300cc0a78149081a0eea40ac0811029275612e829a81eb102c07a49c9870229d24c5c4771315092e10f824a9377010c4f149b7804e022406e807901ae21c402649a9811203fc06b44c7804e131a4c5c37f0a59260e13c8a4692f7103c5254061881209e4516402d805a0182496c38515d9207e039881e828b10340a2459786fa165a491c46503fe286a24ec045093923de15a802b009919f633e80fa8317062c1204281807e0a0245bc355129922a620b841e874f10ec21e809084ef0e9c13b83ba8da71b4c1e04871934a129a0a2c3a9028a0ef20d2c1c903491826304833f06961da233ec479043a19f242cc18510451fd609d863c8fdf05d441147eb845226123f3c40907791f8e49188b711ed1f262048a5913160f823e3c9ef035a2492095c12b030103e611080f88f5305dc0c7420f82ee083a3bfc01b10e11dae04380a88ecf07340d24735837a19e2395c229047d1c8e16d83788c73197417f867e83bb119c0ee84468c4b18e44ef862482c305844278a3b11e91ad63bd82290e99077e1aa839883bb07740ef416182c21ad20efc1df004118e6115822f0c711c663b182290f391b4e14083a7077905860b6816110a91b36433892d02ce247204fc385061e008404f83248d7b08a410446b5921a28ec42c421188a20842348c691121a05ac42c469582a62592348c16902e6215233ec383090d18263b383450ee1118621d83228847050436d43bf86120c1c3be4367959a11e407d8383086a087424380fb023228ba10ac36109dd084622d845d0e35064e18487c681f7085419c80fb15a2064c108880b06ce11140e781e301262aa43e8838506490d9e07d8ad10326087436187ea842b03ec56881930422202c4dd87ea832703ec1088ad10326204410a83430fe9085656880fb03261fd4568821101f6064c4dd8810832708541fe819301f62b4410e884315961f9210ac19301f62b444e58aa914fd064e56880fb042208740c9844513ca0d9a0c9c3bf01f703ec0c982150da6076c555872a842b064c2228215070a26dc2308215070a03ec0c981db039e111421183110d21085635a821501f6064c0ed867d0d2a1ae434886cd08ae0c243044695848a2aac38440fb8326111435e8385136e064c07d871903b6073c0f081410d291c6635e838501f6064c2228211080e1b7235ec0fb0326076c10a86b506921c3c55586bc8e2702244ed46f193920c92291c30b0c2d108e1cf8abc81f7108c1c28461073e064c0ed81cf088a2af42918343069a03ea211c4610326076c0e78a0b0846148a33ec67d03251186108839f0326076c37886970d96118433e8a850d9d1bc60c981cf14151b261d58a668d872b5c4de42458282091235ac9cb042903ee10e86ad01f62b2234ac3110d29148e4dd83110d19108e1a183490d69064e0c9821d15b1101e0a0840183ce0784049842b15e20ca20c9c215070a084410e895f02ea08741098225137a))) (q (q (ReplayFast.packedGroup 6 0x226c00881ad110d0046441889902d2004444783c90012226c412887f036606e4442888b0032128a036c00904750046004889b035a221c44c882510fe06dc0d981b9110622144458169024e00441e18157003326d427d881c8023209443f8009113606e444581030366221402c81ad110e22640db888302d2011c4178893103a13e428c82f113aa2242004c899001600241e383c51106223c4498019110200cc09480110041006644c800907860f14447889305ea14141e38883035e2214412887f00320a741648895071e0c0c28b84ff0352221c0b78af280330064029400991261434004854300da223c28282fb0092209443f88670a222acc261400980da223c44c8009110e103c0d483dc80db2264005806d010a221c0b4816f1106220401981290042095c1308148810b209443f81a7035222140d5888300b2049c39e888b008e21ec08181ed1126056c28289b5025901b604288830b7e01b2042c82510fe238444c882510fe0214443882f011a20744458aef02a10236023800b09f613e44da895d02ae048c4488121110209740198020810b069c44281ab111602140f68ad0810b021425184e709ca049c1148af902f9021626a887c803b0a6c008c25704ba27fa006c167105e26bc028400b90fa023444d801d1106004443d810500ae0034447808507ae224c179849d03da002a046c01d110600344478091003a220c008887b0356222c0f683d7011902461278886811b0034046888e803b0074417806d8352221a00ec01d0122006c0aa806c8123003444782fb0475023617d806d802221ec02b8105010a127200ec011001a06dc1d38a2f07b21104048400d802221ec0fa808d1106004443d800d03da222c10383c3003a01b442581ab0362221c442882f02ce20ea046c06d10960074006801110f601140d481af1132221c44281b5105e05cc4458109011a280c11384ff038d01b6006801110f6209443f810100da02f4445406d802221ec412887f0202007444988990a0a06e40d581b51136221c0a88882803b01b400e888a80db01b4006801110f602f60f689fb110500760dc80bc801b0074149829d02f604bc255800d10960364443882f13c500360bd84d10a22209416382c910fe224c44688951542003406c888682f7004443d817b03eb041443e417b802221ec04280a681b3004443d8085035a06a40d581a71136220c445888511320f1c5368999099e2102046c08d110e03640bcc1a911050366008887b03da049c046888702120164022801d01b213c44d9817d082604560d6889a811b023443e40d9936a12d4536408d802221ec0848085011a03641b283b1010a004443d8109011a03641b281151106011400e829b078605ec20b889a822b004443d8109008a04545018503003a2bdc44d8207078621bc44883ff082905560f4815e822b007457b889b05f20ec2046c01110f6042402c8045099a01bc0468883003a0a6c1ea80bd95de226a046c4db09d213d426b89b5024e07b40bc8155037a08c2008c01d011a111c008889b035a221c0db8883022a06e4445882f111202f44258ab901720144254887e822b059c57d408d8022226c0db88830366221409381ad110e20bc0dc888b10fa023c0468819102e0f0c1e7888f113205a444b84e102ad00460088887034e06a4442888303ea139c08a83c3119e128a08ac1f50022221c0d48883008e21f425f805707a2275c39e8889109601e408a4207803a0a6a0fac87d0022221c0d5888b034e221410381a91106049c25f8085003a13944d2817d01b20ffc16f4011811e023400e8819102e004444181f5111e0dcc14d41f58022220c417873d10960bec260888910fa12fc02b801b03ea057c1e18ab9093113060b9889880232084008424f849e224a008caef008e20bc25f887d00ae130427f899909da222c008884b104a207443f4011897e011c43e805713660074284888f157a0042284c29b05260f0c14e850889db06c4442812714be13b444744bf90fa01b407f810710fe222c0dc8825035606d444d884b110e220c0b384ed111e12fc44944ed89da226251bc89107862752467cae115f5225e0838085003a081c41d80d905ee0b7e1b282df1121111e14d888e87af141444943d3878e22621e8c2fb05f22bc21d8c86f11210dce1e883d7088d08ee0db889a825b0bd44d94115817221fa006c505001a219c447400d912e097414e838f0672206440b82d1158e0bd444d8a3710de00341b9888105360f4c0968148801b042c08a823b0019045644c816f02660a74163888d0762002c40e84fb0a3e0fe41e188ce801b212c0b681b9001a045257ec07900992b6656c83988a0b01f40408504919f275446749ff93fe2242418c29f10612bee39e884a95b31204210482f80fe01ec282c87f104a212a014c07b005113b60d881b5110a220c0938ad902ae13b4282882f15f30ffc543889095ef0f5414d4af5853a0aec14a825711192b661e38ad893f7224c0d7888500b206a444381b71136011404182f513ae269444b838b06ca21f44fd820701b105ee17c817a95e706140e14af19122275444749e393c62262577c2f511252bb6081851895d301644d94ae182d6226256ec2f305e20bd444788911136105c4ea4ad98372226a568c73d10f52b2e1e48898809f01f40274ac781060c0a52bc18509d5) (ReplayFast.packedGroup 6 0xc5e0b28a5904ce0c5a13ec04f04f90d164e686f885f30d1432f427d8f9205920e3c0070c620fdc37f403d800e189c1f88630807300e401e80fc830f0be41d540a3814622da00ac01504fa071c13b844b0776110421f8439030d0d0e1ed83ad06860ef21edc349067e1fb41f6866c877b1f4c1f68662875b1f0c1f6865e834717c42f341a18342068a003c007072f1024168c97b0831071e1e083bd04fa27720b8c47908250576034803105a105660ba8a9e800f001c0b881c704f605640ae80f908fa0e5c08583ad07da272c3f9833f0fb20e044ec89d30dad0eb600381c70d021814341439789720ca6240895a838f05c41f2800707e6193c07c815902ba076c1af826115ae12820aec0070652103c0b8845102ba071c1f6879714761d7a0e3c00702e20ca4207815d08a218fc51d864c82bb11441f283f30c8228ec3274159800e05740ac8007038d0576003815c8653001c0b88419083e102c0d381bb03560ca41cb83ed0f2e27443af43978c7e193434086830c3a08a4493432987ca0fcc32089d10c9d071e42181c684f71e5c1f6864c83f3047425c41cb82ba071c421815882bb10a4421815c82b3056433d417192f605c20e3c66f07da1fca0b8c1cb083d057623483e502e105661f6880881f3071c1f581c7087a1962005c00b139503862d98662815720e407c400781c2001c0558159081e1144112848a82b30d64233815d03560f6c20d8328815725ec070800702ba119c1ed827b088207e40ac80ab0d91001e0ae8417000e02e60d5841e800f03841cb897b08ce0f6c13d8007071207e405c897309710e5e070845108da0e5c005c00b07560fcc17643ab8cbe0d0c331400b95520cfc1a4800a872f0d7c20b839681c325ec0704329875a11041d580a306490386233815d01c105964e5832907ba0fcc0b243dd8caa0cfc32940e187ba09ec1ed843f0862038201fc03f0649128611f823d021606ec56c432987ee0fc41a58664830f061c194434d869a0fc4549401d8466007224ec3430cdd12664b8876c892b0c1c04c831888e72b9c35743d388e628241e9416582ca1e9220dc48108350f4e3a4845107a511ce37f881b0c4d11ae57386fe88a726e43a544478e96292432e444382d203ea21ec3ed0f6910960a0861286ab0e141aa89c688270a1c1b34317862e10942364377873a0dda1ffc361138d0fae1f983e50cb50f5e10e8a3c87ab1e9c13887b887a723f431d430186021252032c28700c90f461be89a086a722ac1a9843b12990f3e10e8a508763088c0cf43a7870229821b9c385065501de21c843b06ae259a03ac0751182020c45d407580ea01dc4954327830a22ba181c30b0ee50bee08c838300690be619f83490cd90b7e17a8302840f07fc2328a228097081c438804a853702640f341f7835e06c40fb42958276190a025c02700f2012a13dc43d08860f6a130c48312b5097e1a0896c84bb114c1f6846a849f093c1f983f70ed9093e55a864c84931ddc208877884770374395422f845e26f2118c22f12ed028e04e80a30041037e07f80de844f03fc4db420f8102219a0acc35902b10246218809080db07fc036407185e620c2012c071004903d60e680f4840f03744d441eb881607aa0d2c40b034907d61aa858e83d7087c3b341c787e20faa0c3c03d12f1037e03980de82fb04144f0417b80ea294a0bcc1eb1275024621c8443087e02420b7c66907e61f6a0b5ca5d13e20da20b4c40b1079059e23189a3036e28e20adc2d10a4e0b3a0acc0a304f60c9a0abc0d306d5055604980f682a3102c4394149889a15a2096c3ef02a62482094c4810731006610f8018814b1dfc0524127827e048e50583b4810b012404241158202044202ec05d030e1f8a070c25f0525036650280d904d6196206cc271140902f640a899d0a51002610f80088123097c14b408d827e079a042ca8d05f61282036c36308ca11ca027c40b152100d611180f68057102c210401d8432092200cc1cd048d00460e98141041e05dc53b80e103c9003613c83270882291a005c3f30cd900262058486800f110c21c81f68007001c44780091096004400c888302ce000c005887b0212222c0d88885105e003425284ad134e13fc25181c314ae0f0c0c18881131a0a6a005c893000e223c0088019110600244258167001602b40f4800d094a269c0ac83c3003900364498007111e002442580110032220c0b3882f009e0144446829d0a61000e4498035000e223c0088019110600244258167105e0034446802b056a26ec001805b146d00360368885006a001c44780110032220c004884b02ce20bc0218257001a26cc02d88910366226c04283c300060a7426c40858032220c1e98542801b001c447800d052501b64498035000e223c0088019110600244258167105e010c02c883b13660f0c4d7804f111a095c14a800d8012212c008801911060a74006404f80560ad4027403595ba224a003c8930022006444180091096059c41782a905e62b2c0034019836e16ec008c887113205e400883c702290046004884b002205ac0bc4011835a002442580110352220c1ee81a7110a0f5c25189a7094a0144004884b05760b0c4468849112900460bc81ad1136002442581a7110a0f5c25189a7094a006444782fb00210066004884b15ea002401a4011855e001a004c06d0012)) (q (ReplayFast.packedGroup 6 0xf540a486ad0bbe019c02f8003014a22b20a4c6ad0bbe121c0a48067070e017c45a43d5877e1da404c8ac10f4109761de825d0f590f261df804f0ed107761df8769009e0ed43d5840908960ef43d686ad0f5e19f41d1841103ba1d121dfc3bd0f5a0efc1de8a81091608ac37d897d07910efe20887ae876b0ef43d6839d0caa04fc1f483b4877b0ef420783bf0df629e43b4816f0b321ec21e9c9b90e890f260b787b0877b19541de83bf82de1a9c3d843bd924a1bec57587aa877704ec3d442ab86b613ba068c0d105550eb632882290c850eae024805b05ee26ca1d4c89d150a04ec352414d8bd61aea095c13f084900e61d48383025611e410e8a4d029a046401c43a981f604aa1cbc1bd04c90e2e2088488812302444c783ba87030b5c48443558c1a02643f04351813219aa1a6c6bf013217021a5c13f14210d1e19d83470ca90d2622d83930b3e12321a2c14107690afe1a389608027004c15f407b810601ec4314343803e23e20aac155137d0cfe13381c786a2071a04fc381013d0c0e02f8a288543024c45b416586fa059203bc07708dd0216150808480230734008401d83f60072119c23306050c5e35189f2800f001c4c341c78b2e071a188c22104f10c3e20883a303b90c0e0fd80188157046c1c1822101550c06135896085f31cd436742ed90060b5c40842df8eba1d3419d875285ab1afc365833b0da90ade15b871085a329f43ee42b7856e1c6a161c05f0d950afe53487d485771fec406833b0fc10ae64058607021e1e6a15bc33b0e59061e0c3867f0cea0cec33542b3851604b2155c6010bda0cec2fb424f849e0f5213ec7f70fba15fc405419180be064213dc5dd04e2178213cc4771479093e136826b0fb909164c782aa839709140e582c3056e0af443442458396091415c82b110ed091643682bf129108ee13789628397072c11d82b3056a21e211dc8750576254a0f8c1f110a9085e10b83c70792250210bc913078a247a101c2e7118507c648982a9122d072e4a58947058221aa0bcc1790396293c43141dd82ee10120e5c935053e217a0e3c38b13910596186816504b20de20d1c9f90d9207720d0c20b047626fa0bdc269060105be0058986812f0efc04b4165861a1c8a0abc4790885051623c83d6826b020c16f40fd87060ffa02ec1bb00b903e603f8aec81a3068c1a485e4814701540bd409786061dc2034c175042d01861858156807b024c1e84015823a0342009c3490f89004610f840b034203d2005c00b08160b42006caa905d9002e3e3800d002a29d40068011001603ec00989808017005400580970019004e00386f307ca1b9a005c00d002a29d4005400d8f8e00f4008800d002a001c234820300c2272c19c815d002608ac250403d802a003419481f8801b00f4008801513960ce400681ca80c309ec1f283f30c9d004e0518012801b260c13c800d0752148456a403d93960d0c008c015002229d400a80690022018407c80fb007a260207cc01500d2004404bc221070a2b240508117107e03f204ac409089625a2034c011002a29d41cb800a807b001c31283f30de5004600a801100c2296456d806902660294003803d139a1a2c22a868c807b00f4539800705f2171422a85c6807b001c4e685a704fa18a2008c011002600f404a83f30d4a074411581f0812b004c22b85a50c3a187c46d81d108da283c0f18339012900f60088013002a00f404b83f30b7a074450786bb139a051c4b7861a812f00f419c80110026115c2d2861d0c3e07441cf81e3141e10bc04ac0930c2a26ac2918618807b00441888013800e1a4c1f9860e802311a400380110406005401e833902ba028c5398007002211a41018015007a0ce40ae80a302960f0c14e80f90b6a15442a7868307f2074402f850103c6283c4578093012a025c3328135002626ac16a82dd117d03e6003801108d2080c00a803d0672057455580a38296001c07c83f313b6028c2e540f98b4e18c40a080a380be22ba01ec311002a028c01e401181f200445398015028a051c555849d0cf5051e08e83a6828b05142db850b02dd05160a28aab0cc90516122850b0b6903e61888011807a001c00883f313b6172c54f81e1137205d40e78a650dc900462d386310282004454f81e10c4605d40e78a648147052c00380f901460d640ae8147028a169a0a3c00713b62b4a0a2c6310282017c45840f9800e28c45318a550b95028e003848f0e1500f6003873107e618d200ac7c701f200540b280a3070a00f404fc44d13b100560e3800702ca028c1c2803d07a60e942068145002a228413b8133013e0ce41888316814700f412783a502ca05140a3830f081a09dc051803d049e001c0e383a5114204cc4e686fd10861bea18bc9b90dbd093e0038165038e00f418b840b07a6086c23c8149049e013c01e431788160f4c10d84790292170c37e83170dd6043c533431792f6107201ec7c700790be613281bb13dd093e127822b05f20fcc32b89710b550be62f084990f6500f60e3803d05f20fcc53986ae85f319645558612807b001c0e386ff07e600f20e3c84f072e05940e382f906aa0d3217cc3f1038e0af415b83f70c3a28ac2da41c786220fc40e3427d80be0264001416582ca001c56d813304fa272c1a283f705f109f60b2827d0812001c18b834b067e10643048aad0df5) (ReplayFast.packedGroup 6 0x864be800f82de1f5a000c03511da009448880010086245c018891505c622cc423882d04ae00ec0108855053a003c462802700fa0134253899b01b6237c044809b0626018a021c9170062245450f853100010086000885700c9000600089170062245417080af1221000601a88ed000202ec01083d31166245c01d80431221008648d805110aa00d4476811912262464156806b0002023c00788c5004e00c448a891304aa012402d88df122e022403e8043009a2444252825b09220484010406b93ca0e1a031c73f0509014601a88ed016e00064688917001e23140438031122a244c12a8049006a23b402d82e305c222cc488883f11be0414028807d0106215448680cb032e066448c890b11ea0cc400081250ea9014608289130062245402884cb07550146082800f118a00c448a891305ee012401a88ed00b61dac1988919019621540f88027009a06fc252404380620ed201ac031122a00d41788916806b00d4028804300c6245a021c06b121e040c018891500b6003c46280b110aa010c013807913262bf2058c025122201ac48780511232215c4898049122e040c018891500b602041c7852b01b6211a035c0511232003c4628917071e01ac1d2885480d7014448c89170372247c031838f00d6244c018891504aa24744fb89b10a2a083a035c1b9123e00c448a80bd0356243409a851705c2140c488841504ae0b1c26f406392320a7415882a5122214c4489405180c6014403583d3016207c205ec031037206c451240b9903a03e427c40b1914a22ca035c0631226003c462806b10aa009c03c804d094a02c407f88de816300c448a82f70092016c28c406b80ca29fc028c065053a00c448a80631226095417b8049001e2314165891710aa24740408027009a01442528507051e085c0dc890f02062ba40d9890a80cb2444012c0310049018e01889151092288201bc379070d00c6018803587a622ca018c91700c623b401b800f118a0194018891310de13641b282c911be089c42a403180d6215401889cf00c6003c01a807386fe0b72035c917152a244403188ed001e231416988f7094a141c269807111be022407f80dd12aa035a032ca9512220a7414f84d91225018e01b891700c6019448989d50176234454a891110aa23dc4d7891710aa01f4021806b121e042445483dd034e2ba4485406b837202e2032c03707be0bcc54a891100c6215447b89af00fa010c46f8057020a26ca031c0cb006f214454a8911001e231446f808907a622cc48c806301b614a426284d3006e23b416e836501ae01ac08284c711a202dc42a4037801e231448c88df011203fc05e8916804b0ed448b400f806e05f448b80df1226019448c803705e60a9403985150a2626bc41b88b3004a215405880c311a223b41988101001d01ce06f8073022a01940d682cf050106b606f891300ca2464061820f11d9045601b8259122a02be42383be80e70c4c489811510aa019448c82a500e602bc45941158626244c0328919054a0bcc1f6838d07ae0d3c28d851d123a141c28a8ac7052224340d6821681bf245c03988b305c60eea039c037106d0196039891700ca24441908065122200dc423828107b622ca039c35f07d901961f58037905a20ac1f68073116600dc032407387da0e341e4891100e6215408a88ed01be0e0c1cc884903e1045603983c91222036c46f83bd10aa245c08a891c837f041428c4115820a0b0401282e3094a245426989df06ca06fa039c3e5122e0fb41e4891100e6031c48c80db071a215c48982a505e60f5408081150662003c26e407380e6046447643bb950e2452054c78307d21e02007c50709920a3400780a881bf0094255849f01bd014642a89af004a014445986911066058a0bec83712220eec48b40af804a12ac24f817d0662234405788ed071e037a0bec0250956138c25284c9069e0e3c47680af02fa23421f6c38912350fae41b83ba82fb05f446f43e5818623b21efc0bb11a10f7617a81ad123d0f6e171825912290f5e19883d5816223421e9c91705c624541738a951221037e06f88de8017002c1fd43c985ce245a1dfc2e311650ef605788d087770b9c45943b585c224521d3c21d03b6257c0ba869e8413284c1128970828b0eec34382090f3a051430586db037a04ec1324145876a1d8c1d380fb0816204c0ab87df08fa0ed43b1814513fa20121d3c3a7044a0ed43b182090f3a0f3c1158736874f08243ce83bd101e08fc08583bb0846078421583b714d609b41d387ba877b0e0c1da89ed0ec509764dc8133047a208c0dd817504b90ed64dc82090f3a08a44118133077a06ec0ba81850db609741da43bd841227443ce43bb84121e741dd8225077a08ac5098736877b0eec1048718877708243ce840b12fd0ed6305820903421e72104c04f0db6082439b8a730d0d082655187630412045c0fd8221049a06ec0e686db0d0e0eec409420984121b6c551876303a60ed2104caa30ec600460e981fb002200640ba822504110ed64e18686848b08ac31341cb848a072a1d8c5cf01321c421d2c027095d097620583b083bb0d941c341b787c60526342813b0db102961ad865280cf0e9423183df036e0a4c4d140038caa0f24356813b07a60f24356813b03ba177c1df8769076a1eac20483bd0f5a11e410c825d0f62290c37d8a0702a6)))) (q (q (q (ReplayFast.packedGroup 6 0x56622681708123056438180a503a21acc4e1809082b3178c05286b3013604ec0c6876f08a60294359815913e5063605286b3013604ec1cb85e2814b0294092c7c7088e01da052c04f014a076c09240a58436084c11280a483131f1c3e0405d8106017202ac0cd00a905fe4ac881082fb02e419d878680af1f8c02b8327117505ee114816784c202da0b0c40d12b504d609681350f0625f45208716826b19c4027813513861b1a09ac12d03a2074c38b81fd0ea104b60b78144822b050409140b981721ddc12485f48173191c05c816f0ef502e650e80b90d4229cc0ff86ec8173102c4f38770801f003c05c4041801e0102057c00f015d0216007808481fb003c24d40e9801e1242039c00f098501be007806e80cf003c24b405d801e265202dc271027e045421583b680b31ffc5528790804f1c7c40080270ced015e3f1805d031223ea02ac94514fe24e44528202807b202433d81530e4d00e601c8828806b0fa42c3400f82de00f40078549007a003c0748561006a29cc2aa403d80b600d402a803d132e155a01ec055006a00f43e385591246154c575854680ab016c02c80670216043c2a6805b00ae01540ef89ad0a95019e02d805700aa039a02dc067001e14dc01a85350a66016602a8059037a04ec0c6403581fa016c039803480b700f403985890f8e015c02d8059133e228c2c6854306de118c455857c81fb01cc033805700b603f41b6853e81fb265c039800f00ae016c1b6857081d325f401e4073801e015c02c807301d215ac106857281d301cc02d80590b221f1c4c8856680e701cc10d80e9007a019c21b805700aa14b41bd837d0a8226b401240e980ce265c29e840b13cd01ce10d8067001e015c02a85370816121c4d6856e80cf00f400780fd00ce03ec074807300ae016c0ff88e881d301cc02b805b046e04b4074855f045623aa074c0e9025b015c2b181d90ac101ce1c4807281d3016402b820c80e7019c039855b030101ce02b805911c9019e039806700ae01544534073825a0e1a033c0670816015c02d805900e6238c0cb842080cf088c205898b00ae01640338571041a1592007c00f007a01ae1b08abe807b00f44cf85a2807b1f1c2ce400f801e00f42c9806780ae016c1b6403d807a2afc1ad857b06c615d40358582807b2afc1ad805700b60dbc4aa8578806b015c02d858b06e21612007c05700aa00d42248abf007a0d6c007819b062226b42a0403d807a2afc22480670336098c18880e906c614f4035853881d30dfc1be853a80cf086455f83390336121c2ca8201069215e201ec05b00b216442b589910ace290c2af845d15c6019c1c58542806b00d42c8856c806b00f42a2803501f500f602b805502c215744d6858101d204d401e41618b2a00242c0413584ce016c54e412d86fe11dc4f541258e0629043b741198ca216e4087867e822b04fc0f240dd827e0372084c0f5004d041610f852c81f3088433940f5836a06a412340df8132172a06ec13b0d89035e1a0839080e711e403989ea81870e741a240bd86860a5a05bc23d137206ec09987ef033d02c620489e6815f0bf40bd409b8136024418f80b10cae194c1a38003015e18ec04d8091016e292c32240b7844208041a440b1813603f404840af800602bc4de809b043a024411282450ce61912057c97d0121026e048809b12fa189a04dc09b14821912052c9bd0005026e00185ab014a194c04c885b0135029604d80910626029204dcabf012305bc32e407780ee1bfc04d847280ef024403b876c8123290404887a50aee02bc3d98041000502be52086ff000e248c3dc409181221db40588007040e1ee2048c09b0d5e11ac03bc0770e9207f4048409b81361bfc22e80af0eda1224207841c8163290437f40af81361bfc115845d0816122c4e0823c813701dc3a481db0436026c3da84590f6e10441d189f50915026e35380070f7101de048809b0dfe01dc521876c80ef196403b8229130a0974357409b845e000a03bc5e100ee06843b64077812226e403b8133039a07ac07a8659114a06bc1008160812305bc3dc407795ca1aba033ca590162059a01dc0670dc6026c01d8ae314821cea033c03b000e01b43ae403b80ee024401d80b70eb500ee3a380c3078600ec3a3874f05320a2c49f81ff139a1b8a01dc0af026602f4048840900ce088c1e086d300760692057c067004a1d1c057833d0e9d030e1f7863c815f019c01285d1013202ba05ec7f50d3502be03380250e8e09ac033831d0049019e03380778eba1d1c31e83f7130d019e048840904ee25f4033807681231d1c3ac826d0c7a0fd41dc407780ee1d64057863c80ef1d6c371840900ee1d1c048874f051618f4503812c816f13bc52c8167058a02c612b8066815f2bac371409b82de1d72047c2c30bed01f609f867880f31afc1a6842c80d709ac4b1406589fa0712031c69d04521aa2028c989102101364ed860f028218c2021c47f086a257a020c45b060e0cec1c98a8f07221224246810301020bd43fc8334806b08640bf823480630894509402782a60002010c04105060d5c366401380260aea007c0211486003a012c00f12fa0086384866300422bac3e84021804204cc0124021801e008435c840b0e12198c1f087e715aa1f4c503843912ea1e8c4c782b30f7d00964e687088043198c0108a730e11) (ReplayFast.packedGroup 6 0x5bc34b418d82de176a0c5c16f0ba506160b7864282ff05bc365417982de19d20b9c16f0c4105c60b7865082b305bc31b415182de17da0a4c16f0cd5051e0b785ec828b05bc3f0829b0c1904ae1bd809a81cb013c0b786dd025600340a080e513721d92095c16f01621fea092c16f101a054400340e58f8e05bc1b38113001a1b74072880d024a000c0a3816f0fc20d5402d412584da0fd4430411382de1a22072c16f0dba0e3407d860d01ca27cc0ba868902762a7a072c16f0e721a240b78a730db902f61f38002813b05bc3e382710019025e186800680fb053404c8a6280df0f44003406586ea001a01fc35d157d0036032806f001a00fc3b0817104621cca037c60700de1f7404c803f02b101be032800d03ea1e6a032c0650fee202c01f876103a6097c117804100061f741be830d06b21bc201fc03f00c900360068065800e1fdc185817e80a3062c494403f80ca181c037803f0fba026413e403f80de202c01f83590fee097c001403f86fa0c34006879b08ee26ac01f8093013a086450b81e30e66073c03e805080df00343cd81f500ca181c037837b001a07e43cd406f8fba093c54c405180a20512006c0970256081411c80650c0e166c40582b9017a08b43fb845b06ca0e4c1ca84890672003417a824113561b44041809300de286c07240bd80ca08e415c823e812f1d840928065812e0194095879a80cb019404bc097029203ec3b040ab85fe000a032c239015608e40b8873303a2060c08d8383071a036c05e824b039a025c11282dd05da117441a882700fe07cc0808065022505c63cd8171015702ac3cd4171823607ec5224149829226e20b5ca3f000d05664df876082a30c240b5412b8d0a0dec095809b0db205244e683970e660e9c303412b8ec208e437a89850db211dc03681258342181a04bc2610816025a082c26b000503b6136800281531e143e3878101da1924054812681db0e7c07a8463020a03b41db410584e209b405c846f000503d60b7878681db04fc32440bd88fa054204bc47d04f101f623e81a280db11f4143403588fa03b2013c9d1030a1af2003c7c7004e01f43c5807d004e001c03680b8800f025c03e80270dde00d4003835b125a13bc18283770f1901b6013807d0efa01b411d8002804f00d40038221004e2b0433984f30f79009e036800304d60c4c01a80070442025c08b8201049a1f1c13f81cd143a052c07a80270d8223fa05bc1790005025e01a8a4300fa192c04b878d00da000c01a892303fe1f1c3c5813f0efa0e1c145893d017a240a04bc6a7006901b63e3803515c601b405b807d0dde00d4003836312ea13bc21d878d125a025c1bb406d80da00d205bc07d006a2b8c3c5407d948200d44be807c814b09c4084407d80fa00d4316813f000e04241338271142a1c1a03eca4100fa0292048c229016d01f603e8923006901f603e87c7020a00d40488341040e0c043e54105806a11944ba800280fb1f1c3fe403582de00d4401807d006a200c082826d0213282c1db4105900e00d4401839f0006001c0f38a55076e024c3e7826706b20dca06fc26704da071c001403582c200d202cc22904b900d623e8007081219f43ab8035145a051201ac6cf0eae0c3c403400780b21f1c0b780351006248c052836109de200422f8485000d00d602c800702de00d433c8923148218b201ac16f006a17f409f805901be000c403829b073e1f3c19f83b681bf0fd40934035800e0164491836109de00d45208720800f05bc02c80070f22248c37787c70f162bac32540cd84de000a04dc47d13b1016606680590f8e026c2fd80df14821c7a06fc7c70ffa081c3e584330121026e02c897d0136172457585b081370164066809b01322b7c4b88a5b15060d6c31684ef006a1c8204dc0cd142e1c74087892912e226fc0f1818b044a026a066c0070baa1e2406680b9013215fc3be40cd800e01643e3878b040e192c57586ee80b3001c02c816f0f21016602c816f0ffd01660b785fd000e0164066875705f217f4003897104122ada066c16f14961fa2008c10f15120af41ca400781be004400380cc81bf290c066401181be033408280110ead041606f82330199037e0668aa30eae1b3c4e28678819b05bc0668725009e1b3c5398678819b2afc1b087c7019a037c08287e5086617ea082cac10f8e1f2a06fcac104022b8c00180df0e0e28743e683e701861adc10f81090cc1037e0668ae300062afc19c826f11ba0afc2f740cd958217e438e850b004902963e3871e8137073c37084f70d1d02463e387e480ef037c385407382de06da021c16f049d003600682d08073143c03940038072279c00140398906120423d80390086026c052812b075e052c240812703ce26e404981e10856073c1db827100ee02440ca826505ce0b94483889f0e862b3413d4091814a120c24086ab0d322a5c200407784e2099c0528077013605cc04886ab037a02e2048c0a502560ebc0a58481007210041a9832b07a210ec1c38471019a214a03bc0770906120423d803901360414092852d0d6202445398700824b120c240847b00720fa402141058b3200e203bc0390f8e01dc240847b020a04ac0a5820112090296241803908f612042964091948600e2021cac500ed00e60b780a50d6602443e380770282049407d8159049e09fc0b880390085)) (q (ReplayFast.packedGroup 6 0x3fe101803a813f05ec0694059805601fc069819703fe016404f407f81a601fc07f81ad0056065c02c820881ff1f1c006809d02f901fe06987c7001a07f45248205071a027411480ff06360264089807e81ff1f1c0068a49071a036c4dc814100ff1cac4e8820b00fe03fc0e184fd022107f63e3800d013a088c3e3811b001a004c1cf81fd076d088e04e8a990212062c0a0802b00f1034e11181f10f8e003406989b88447027401587c7034e00340bec141021102760be809d0171086e03981e682fb05f408d809d032e08a402c81ad130a0522109c22f0081080e10181f88227062c08981d3004d080e55d804082fb027410181490f8e05f40064211821e274c0a442098342051a0bdc40b02f5080e015840b02f6083c3e3800d03ce07f609f8184834b04f4109417d835a02e4181814682c329040d941139372083c0f34007812e04bc1ac832304ea001a050ca1703f901464a18865034a24f2003c2db000d00ae0b0800d014200ac02880090226076454d802482270284089818d028e2904095c04102a1044e050811302562a2405c8203108904ae05480511482082411a411394e2103c0898a8b02f9044e5448495017100260158051012e04bc004811301260c9419c8359013702ac1c840518256026a015c01300560584006821b00a1064e1088193085d08764c4812c8427280400941b5925e06d449841f7801a06065198012826307dc0988180841f062c04c8196823b29ec1b5411b81420d9a07dc0a101f503de4aa80a8814305840068013073e02840a2821d0056084c222800705a62ac2050c161001a0874009802b00a30b5c1cf8ab0808701444f9403f860a255c04b401d81420bea00ac0f703ea010c01f8015044e007410740e3823626e200ac043023a0d7c0fa803f003a03dc0a3809303f600544e780e2841f013c0dec1bd029100760fa80f7008600fc0f2811d041e0074113804f14e608c2107c09903ea03dc021803f03ca013c11889c5031503a607484b083cb08cc0f240438f8e01ac027814b01ee07d41188073001a09fc02188ff155607ec113411b835a04ec0a440f78442024c08d838301ed076e1ec812c80cb04bc03241cb827e00320e3c13f0211071604b812f064906fe0df80bd02de18c20dfc63302ca1cba0deca73035906e614e828e836f0a74146400b853a002a001c2a7000506d61518002834b0aa4001419f856a000a0bac2af000505be1f7800282cb0fd400141598516000a0aac3410005001e1bc8006828b0dfc003412f86fa001a095c37b000d049623b8006815f09cc05741138056078c0e784f681fb073408781a681eb04d430b80c30cdd03ce09780fc81cb072c00140d783a607440cc409f813e0092069c13f02e101460288012813f02e44b88146805700ac0dd8225009e08f44de80f480db05640c2822f02f101461cf81751419004606b80028013004400981eb0012014400340118f8e003400881f300da0c341be8401027e06c2008c7c7002600340188239073e027c001825f0021027e00987c7001a00c41cf8359013e05942cb401181ea07cc0a880110765027e009821b000e014403680f502a22834561897080db001c034c2d90025014616c81f28063013c018815700a206d40f8822f01510146111840b00a202440fc40519482292c0cc403188161f1c009800d073e013c01883fd05b2001a018c223002603d404881f903b60ff400380691419004e01880e5038a01440e3801300b2067a009c01300a2071c1c2809b0061014607281c50062004c0d0819f013e03940e281b70372043c53885bf048100c601881c7034a03940e287c7001a0c0c089403181ca07141b3819f045226f40db401380da06940728051038a071c01880070342067c09581bf00a2083c009884480db01440a2813b0225014607281c500da06f4115805101a60692036c051034a03940e2806d033e0f3c11280d3930a044a036c0e5038a1fac089405181ca07140b78031000e11dc03681e9037e06e402081b6806306fc0aa80e5038a00c40d2805101f6067c11489b910b208f2018c249037203940e280f3038e034c4b88031033d03ce124836501ca071407982250452284c0cf40f381ca07140dc823f129e042c049812501e60e3c18a8ace849303940b781c480a303940e281550372071c107810f00a1055607281c502aa0924114819f04961f1c006424b834a05041b3814484930694123c7c7001a05040f084270919055607281c502aa05be52081bc82ab05540cf81db04361b0c0db415581ca071406981c704c20e0c395810b02a9034e06980e504160712006c16f001909160b78294847705bc16a423582de0ada0bec16f02f908ce0b78350823305bc08c408f82de023a03cc16f00f1018e0b78062846305bc1a6422782de0ec210fc16f0759085e0b78638841f05bc1aa420d82de0f8a103c16f05bd080e0b78aae83ff05bc35a419382de064a0fec16f0e3507e60b7875283e705bc3f841f182de1d020f5c16f0f2907960b785b883b305bc30041cd82de17020e3c16f0c1907160b7879e837f05bc3f041bd82de1ce20dcc16f101906de0b787fa836b05bc37b41b382de1c420d8c16f0cfd06b60b786be835305bc36a41a782de1aa20d2c16f0db9068e0b7872c833f05bc3b2419b82de1a720ccc16f0dd1065e0b7874c832b) (ReplayFast.packedGroup 6 0x1c2c01fc70d07d200fa022c97d000500c60188188807f005405c8a41024e18a2018c0150062009405c803f14821c1201fc923000500c632f8015000602e40878a270e0a11944ba802782ca049a00cc34b0e1d00560018201000601140248003008a009c571802b002a199c3e380190cca185405e80c2802b000c00a804515c600c43e3803e802b013c0228015142d013e0018045004e01ac55f8339009e015c00a8a8f0049015e02780450062009c02b86290866169a02bca43000500fe0018abf067200fa027c003008a01260138ae300622afc19c85af0cbe237406687c70cdd01163e3800300d62b8c0158031004e01240278057008a05bc09a86030fb210cc4044057800601ac013861b01ba05342bf802700f90126024804f02950126001813f15c60124013827f11fd01260018ae301d90116027814b1209005600a8031004e0382021c84d119205d4466403f92c210cc06685b4807703d433780bd026900e6066831c806f09fc06c89368063000c11080f9022e06ac126401989e60062015ca1d0005009e5608002803b0a5c05b401b82be006c0564013931e24bc0cf8932802313bc001400d942e18c2005c47500050026001896b08c60392003c5a9027e175a001c7c7000e004c185845b00220024005811b0062000c00689bd14960da41b5822b045a018c12281e7066e022401340138012002c08d800d02fe28640fc400b8012003400980730015004e003800d003a00c4185836b08b6000c19b808b12aa004c116822b004f01140a08aa702120784017825303aa03cc053401d80620024006817f011e28a40bc401380260026008802b006e00440158031000e01a400e4007804e001c004803900220034032821e8073002401bc037137a07e201bc0310026102c0b34009801a00240a080ed02110026013800902360034106800a806300440548031005607c4006845b091a26e409f821e8063003400881a70062046c50c81f080630034008818d034e02a4538840f028216ec132401d845207e2007c1550725000e00e8003001e00c4013401d8006003c00e8026801f0034001811b001e00dc01381f902820e14144840714e2048c21d8441081e0f140ed4037801e2864006400f8022000c08d81a70336292c0bf4003800600440158037031a07c40e98011004e02a40f18061012604bc04b8325001e0ce41ac809b03d500de001840b002200ac01b82610122062a01bc1a100060044015800d004e07e40c281cb00d2016a007c02703a60a840f14003802600440068003034e08b400881cd034e012401386d1001604e400780370482042c07e81df035100de09f8049006e0bbc17482f7014500de02482f300b9003e008802701be06a407e80af0729002e008802702fe042402d80df12aa06a417080fd0729000e009800d004e000c0a8814100b607840be895505b2075c0ea82e5023a035453b400380260044024800d004e017c001826701be03b4134800f05d60bcc00580e701d6041c049806f12aa03dc0388241038200e2007c00d0022009c00180df04d203b402f801305ee0b8400580e7020e0e540f581f30482070453880850229002e0088049020604641818a6f027a07ac0dc8a9f021a26c45744003802601240068037020606945158a9d05e6020412a800f03222ba44d8851f03020bcc00181b700160f1453840378026003402f8049002206945158a9d05e6095407380eb020e022401b8143026e019c01d824102e100ee04183aa806f28ac54f8265076e280404183a10979004e12389bd02fd004601381f5004e013c3e3807302960044009803f007607740978097006d00ee1c0803a807f0e2412140118022010c06b89c300d900463e3804f00e600fc02c804308ce00440dd8317002609940c781770315004602c87c7004e013c0a5803f0022010c233835903f6057402b82cd026100fe07d804f0f8e010c039803f00f227145398198807f009c02787c700e600341c2801301f6036c021823900f207a401389c503f2116c203848d03ce1c4c01f407993720612008c7c7001a0044032c16501da07da021c04f02fe02c4013804f001a05cc0398aeb00b626e40ca80430335016e0978097080100460bc81b1042e004202cc12d0c0a004a01dc09700c9009e013804f00b2016c07d803b01c6065a01dc05b004e013c01d8125028a0254009800d00e6295201dc05900b603ec01d802703f6035c02781e1026601cc3f3839b0325016e013803b00b607ec013804f00f202842bf81bd036501e602c8027009e06c40d48a730345016e013804f007608c40fd822714e6079202cc7c7004e013c03c403b80b200ec09d8027009e01cc20489e702fd00ee01d8027009e01640f3807f046229cc4e18219044e073c166801308ce087201dc05b004e088407d89b9007607e4103834880ff26e4107405b80fe01643e38027002a016c006407f8f8e009c00a804f001a2a9c0d64059804e013c02c87c700f3005410d4059829205e418380270362061c18c834904420792013c0d300fe01e402c809d03a626e404f80270359027e4dc81d3013e2584013823a813f009c0bf407981a601fc03c811b01fe065a03cc07f01a6027403c816115320544068896080f30164069807f013a01e404f80250422051a04fc1e9153204ac0ec405981a601fc02c809f0056))) (q (q (ReplayFast.packedGroup 5 0xfa400d840f0eea016a00dcaab002f074420880170d2a1f1c036401794821f1c034401583a22592000c0c10001004e0598000801b0314000400b81920002003ca4100ce029403240059482001a000c0450016016401580010016006c05f81ef016a012414c87c7001a00140218015028a01f40a58162801b00340028001001602ec05a80bf02d6018c040885d11ce231c02588ee801b002c02487c7067200cc03b800c800b002c01f81dd000202fc015829900a1000e0a2807c800300ac0058059000200e400187c7002e0074002801f0026036447f804d00f62aec01d401382ae018c04080130105007e3e38047001500163e3800501b6060c205816900fa09fc06c885f004203c400f402190be001406d80ef019e00d445e401d80021f1c00e401f81de22f200bc0010f8e005c00ec34300161f1c010801c802f00043e3816302be007c297801c8003002c02480030072016406588a50f8e09fc014802501b612ec02980170046057c000803d04e2234c47888bd11fe04040a084b2805302ac0144039801601243e38003011201fc50b800d005e0234042808708661c52006c00b067200cc01c800c80ff0224015800b0672024c03f8015006601de04c85af0b6a01560668960802b00040058015005e01dc0df80cd00aa24e44f48162802b054c520801480ff000c0af807f002e22e2044c0590015021e50b8726810b17cc2bf85fe8027004c42e4083836a2172035c32906490056033809900d5001e00a80068007168400140218042000a040c0150c4901fe00a811e80fb27ac001407b802a0ea203cc975000501d6237800280e725ac001407188c6000a037c357000501b600a879880d700542ec4069802a1932033c0150171019600a85d680c7005411b4061802a1e4a02fc0150f2d017600a864e80b70054308405986c6000a023c04904fd00de00785e88067003c2d6402f801e1712016c015015100a600184030f8e000c0168001008e00a4005835b13d20d0c0a589370526060c49d80b704a202fc06388a5019600cc46a88cb118223cc0a78087005e207c09080e8805b000c0148a1d000625f424940298f8e000c480800b06c200a430d800b06720e42014c9010016060c0e4892b0052230403a819d006e218c06380cb119623cc01684b7035e13fc2758000806f05b401b4029830622944318029095a13fc0b6807b038500de001800b06b600da02bc003025e025c19182750a4901261ad8002807f0d8400140318556000a007c031008a012400a80250172043c0078015000602e452086290f8e1c2c4ba8463007d013e10a80028093005405c8a410006011431487c7042a) (ReplayFast.packedGroup 4 0x24385400f801218a2002c009008a003c002802e802701140038009001a013c5208012800f002401b8045000e142c00bc001002d001e02285cb000b00240028006803700045208632801b0114005800c800300042fa4003824a000a006ca7100590026018801b00120124006806a801300740248008803b01bc0ad401b88760124039400b8016006c038801100f20ce4024801d148200b402a8066803b006c0278011009201c403c800b148201840168067020a1e3a00dc00b00360004520805e8037002c000801b1482017200dcaeb0017000400580178e5e013c393801100921c54020870a80170004207800b00e2004402780790092004e00980270c5201043154013804e18ba005c633027e002c0df8126801704d400587290082042438682670025002e02c84190252002c0ad4015809e0044024807100f2009c31186290c5e084c3154001808a000420880150f8e18d41f48730802b00042088635000210443e381270e61004e037807506521182000ca41002a0f2c1e38459078625dc0f68001066e00b2000c01d005a007c185829911ae004c00081c4802b005400b801b017a0e7422c802d02b20f3200dc01700360ddc00fc02d06160c1c033806f038a015c009801f12a20cbc46b401f86660cb446c401d80ce0c1c016401b802e)) (q (ReplayFast.packedGroup 2 0xd9c0068a41008a0052003c007001a2904022801c800f003400380451482003a003c00d02ca29040228008800300340008007008a290400f4007808a0034005800714f2005a003c00d019a071c022801a800b00340038045000a004c00c8099011a006a00cc00114821732004c0090031007e004870c803b) (ReplayFast.packedGroup 1 0x7c7000201140058079089e1222000c7c70002011400b8a4100190006003800100220ce40028009146a000a004c001000a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16293 : (runProg 6 (evenMask 217) (s16293,get4 s16293 0) p16293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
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
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h46 h47 h54 h63 h64 h76 h77 h84 h87 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u23 := (R u87 Z1129 87)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s16293 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5823,(R u1 Z3 1),(R u1 Z3 1)⟩,(R u76 Z1439 76),Z2738,Z5040⟩,⟨⟨(R u7 Z343 7),Z6887,(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1760 u102 102),(R u126 Z3207 126),(R Z5178 u84 84)⟩,⟨⟨(R u7 Z710 7),(R (R Z7526 u28 28) u104 104),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u38 Z2045 38),Z3609,Z5449⟩,⟨(R (R Z1074 u69 69) u117 117),(R u126 Z2386 126),Z4583,(R Z5619 u107 107)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z6272 u77 77),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u126 Z1542 126),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z5071 u84 84)⟩,⟨⟨(R u76 Z479 76),(R (R Z6922 u28 28) u77 77),(R u76 Z479 76),(R u76 Z479 76)⟩,Z1821,Z3326,Z5237⟩,⟨⟨Z811,(R Z7616 u116 116),Z811,Z811⟩,Z2177,Z3756,Z5483⟩,⟨Z1125,(R u57 Z2516 57),Z4703,(R Z5663 u107 107)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6656 u104 104),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u121 Z2961 121),(R Z5110 u84 84)⟩,⟨⟨(R u76 Z582 76),(R (R Z6996 u28 28) u104 104),(R u76 Z582 76),(R u76 Z582 76)⟩,Z1837,Z3388,(R Z5277 u107 107)⟩,⟨⟨(R u26 Z882 26),(R Z7753 u28 28),(R u26 Z882 26),(R u26 Z882 26)⟩,Z2247,Z4095,Z5519⟩,⟨Z1196,(R Z2612 u116 116),Z4935,(R Z5755 u107 107)⟩⟩,⟨⟨⟨Z268,(R Z6841 u28 28),Z268,Z268⟩,(R u65 Z1701 65),(R u57 Z3034 57),(R Z5149 u84 84)⟩,⟨⟨Z657,(R Z7326 u77 77),Z657,Z657⟩,(R u38 Z1925 38),Z3471,Z5423⟩,⟨Z971,(R u76 Z2287 76),Z4319,Z5575⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R Z2664 u116 116),Z4996,(R Z5784 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z5838,(R u1 Z7 1),(R u1 Z7 1)⟩,(R (R (R Z1469 u30 30) u61 61) u157 157),(R u126 (R u120 Z2809 120) 126),(R Z5047 u117 117)⟩,⟨⟨(R u1 Z392 1),(R Z6891 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1765,(R (R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64) u191 191),(R (R Z5188 u84 84) u117 117)⟩,⟨⟨(R u7 Z722 7),(R Z7554 u47 47),(R u7 Z722 7),(R u7 Z722 7)⟩,(R u57 Z2089 57),Z3645,Z5466⟩,⟨Z1082,(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),(R (R Z4607 u107 107) u117 117),Z5625⟩⟩,⟨⟨⟨(R u1 Z38 1),Z6370,(R u1 Z38 1),(R u1 Z38 1)⟩,(R u63 Z1557 63),(R u57 Z2945 57),(R Z5092 u84 84)⟩,⟨⟨(R Z515 u12 12),(R Z6931 u77 77),(R Z515 u12 12),(R Z515 u12 12)⟩,Z1825,Z3353,Z5245⟩,⟨⟨(R u65 Z840 65),(R Z7676 u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2187,Z3824,Z5489⟩,⟨(R u87 (R u71 Z1161 71) 87),(R u121 Z2542 121),(R Z4908 u84 84),(R Z5673 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z6708 u47 47),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1655 u128 128),(R u126 (R u121 Z2992 121) 126),(R (R Z5118 u84 84) u107 107)⟩,⟨⟨(R u76 Z589 76),(R Z7130 u28 28),(R u76 Z589 76),(R u76 Z589 76)⟩,Z1853,Z3422,(R (R Z5281 u107 107) u117 117)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z7810 u104 104) u116 116),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2254,(R Z4139 u84 84),Z5526⟩,⟨(R u120 (R u87 Z1212 87) 120),Z2623,Z4958,Z5761⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z6858 u104 104),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R u38 Z1718 38),Z3071,(R (R Z5153 u84 84) u117 117)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z7356 u28 28) u77 77),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166),Z3501,Z5429⟩,⟨Z977,(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),Z4403,(R Z5589 u107 107)⟩,⟨Z1341,Z2670,Z5015,(R Z5794 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5858 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1495,(R u63 Z2836 63),(R Z5060 u84 84)⟩,⟨⟨(R Z436 u77 77),Z6895,(R Z436 u77 77),(R Z436 u77 77)⟩,Z1790,Z3317,Z5215⟩,⟨⟨(R Z780 u12 12),(R Z7589 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u121 Z2119 121),Z3663,Z5471⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R Z4635 u117 117),Z5630⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6476 u104 104),(R u65 Z62 65),(R u65 Z62 65)⟩,(R Z1574 u23 23),(R u121 Z2951 121),(R Z5096 u84 84)⟩,⟨⟨(R u76 Z574 76),Z6955,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1829,Z3372,Z5253⟩,⟨⟨(R u65 Z854 65),(R Z7734 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2198,Z3868,(R Z5495 u117 117)⟩,⟨(R u87 (R u71 Z1169 71) 87),Z2576,(R Z4913 u84 84),(R Z5678 u107 107)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z6800,(R Z166 u12 12),(R Z166 u12 12)⟩,(R u1 Z1663 1),(R u63 (R u57 Z3019 57) 63),(R Z5125 u84 84)⟩,⟨⟨(R u76 Z598 76),(R Z7217 u28 28),(R u76 Z598 76),(R u76 Z598 76)⟩,(R (R Z1870 u104 104) u116 116),Z3430,Z5292⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7828 u116 116),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2279,(R Z4167 u84 84),(R Z5554 u107 107)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z2655,Z4972,Z5768⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6865,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u38 Z1729 38),(R (R Z3119 u116 116) u128 128),(R (R Z5160 u84 84) u107 107)⟩,⟨⟨Z696,(R Z7445 u28 28),Z696,Z696⟩,(R u7 Z1981 7),Z3521,Z5436⟩,⟨Z986,(R (R (R Z2321 u47 47) u61 61) u173 173),Z4439,(R Z5608 u107 107)⟩,⟨(R (R Z1363 u28 28) u155 155),Z2680,(R Z5022 u107 107),(R Z5800 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6032,(R u65 Z23 65),(R u65 Z23 65)⟩,(R u126 Z1530 126),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z5065 u84 84)⟩,⟨⟨(R u26 Z459 26),(R Z6899 u116 116),(R u26 Z459 26),(R u26 Z459 26)⟩,(R (R (R Z1816 u67 67) u103 103) u107 107),Z3322,Z5223⟩,⟨⟨(R u76 Z797 76),(R Z7593 u28 28),(R u76 Z797 76),(R u76 Z797 76)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3696,(R (R Z5477 u107 107) u117 117)⟩,⟨Z1114,(R (R Z2506 u104 104) u128 128),(R Z4679 u117 117),(R Z5639 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6524 u47 47),(R u65 Z67 65),(R u65 Z67 65)⟩,Z1606,(R u121 Z2955 121),(R Z5102 u84 84)⟩,⟨⟨(R u76 Z578 76),Z6976,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1833,Z3382,Z5270⟩,⟨⟨(R u26 Z873 26),(R (R Z7746 u28 28) u116 116),(R u26 Z873 26),(R u26 Z873 26)⟩,Z2242,Z4075,(R Z5504 u117 117)⟩,⟨(R u87 (R u71 Z1175 71) 87),(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z4919 u84 84),Z5696⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6829 u28 28),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u65 Z1692 65),(R u63 (R u57 Z3029 57) 63),(R Z5132 u84 84)⟩,⟨⟨Z625,(R Z7288 u116 116),Z625,Z625⟩,Z1897,Z3446,Z5301⟩,⟨(R Z942 u23 23),(R u76 Z2283 76),Z4231,Z5566⟩,⟨(R u57 Z1248 57),(R Z2660 u116 116),Z4986,Z5774⟩⟩,⟨⟨⟨(R u7 Z339 7),(R Z6879 u116 116),(R u7 Z339 7),(R u7 Z339 7)⟩,Z1752,(R u126 (R u121 Z3157 121) 126),(R Z5170 u84 84)⟩,⟨⟨(R Z702 u77 77),Z7506,(R Z702 u77 77),(R Z702 u77 77)⟩,(R u7 Z1993 7),Z3545,Z5444⟩,⟨(R Z1044 u23 23),(R Z2346 u77 77),(R Z4555 u107 107),(R Z5613 u117 117)⟩,⟨Z1393,(R Z2689 u56 56),Z5029,(R Z5809 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5826,(R u1 Z4 1),(R u1 Z4 1)⟩,(R (R Z1442 u84 84) u90 90),(R (R (R Z2740 u54 54) u61 61) u181 181),Z5042⟩,⟨⟨(R u7 Z344 7),Z6888,(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1761 u102 102),(R u126 Z3208 126),(R (R Z5179 u84 84) u117 117)⟩,⟨⟨(R u7 Z713 7),(R (R Z7528 u28 28) u47 47),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z2055 u56 56),Z3611,Z5452⟩,⟨Z1076,(R u126 Z2390 126),(R Z4591 u107 107),(R Z5620 u107 107)⟩⟩,⟨⟨⟨Z35,(R (R Z6284 u47 47) u77 77),Z35,Z35⟩,(R u126 Z1546 126),(R u57 Z2939 57),(R Z5088 u84 84)⟩,⟨⟨(R u76 Z481 76),(R Z6925 u77 77),(R u76 Z481 76),(R u76 Z481 76)⟩,Z1822,Z3328,Z5239⟩,⟨⟨(R u1 Z814 1),(R Z7633 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2183,Z3795,(R Z5484 u117 117)⟩,⟨Z1126,(R u57 Z2518 57),(R Z4715 u117 117),Z5665⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6664 u47 47),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1637,(R u121 Z2962 121),(R Z5113 u84 84)⟩,⟨⟨(R u76 Z583 76),(R (R Z6999 u28 28) u116 116),(R u76 Z583 76),(R u76 Z583 76)⟩,Z1838,Z3390,(R Z5278 u107 107)⟩,⟨⟨Z883,(R (R (R Z7760 u28 28) u47 47) u104 104),Z883,Z883⟩,Z2248,Z4103,Z5522⟩,⟨(R (R Z1205 u23 23) u56 56),Z2613,Z4954,(R Z5756 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R (R Z6843 u28 28) u104 104),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,(R u65 Z1703 65),(R u121 Z3046 121),(R Z5150 u84 84)⟩,⟨⟨Z663,(R Z7337 u77 77),Z663,Z663⟩,(R u38 Z1928 38),Z3472,Z5424⟩,⟨Z973,(R u76 Z2288 76),Z4371,Z5579⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z2665,Z5000,(R Z5789 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5841,(R u1 Z13 1),(R u1 Z13 1)⟩,(R (R (R Z1470 u30 30) u61 61) u157 157),(R u126 (R u120 Z2813 120) 126),Z5049⟩,⟨⟨(R u1 Z398 1),Z6892,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1773,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),Z5212⟩,⟨⟨Z758,(R Z7568 u28 28),Z758,Z758⟩,(R u57 Z2095 57),Z3647,Z5467⟩,⟨Z1088,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z4623,Z5626⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6410 u28 28),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u63 Z1560 63),(R u57 Z2946 57),(R (R Z5093 u84 84) u107 107)⟩,⟨⟨(R u76 Z522 76),(R Z6936 u28 28),(R u76 Z522 76),(R u76 Z522 76)⟩,Z1826,Z3355,Z5248⟩,⟨⟨(R u65 Z843 65),(R (R Z7692 u28 28) u104 104),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2188,Z3825,(R Z5490 u117 117)⟩,⟨(R u87 (R u71 Z1163 71) 87),(R u121 Z2547 121),(R Z4909 u84 84),(R Z5674 u107 107)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z6713,(R Z162 u12 12),(R Z162 u12 12)⟩,(R Z1656 u128 128),(R u126 (R u121 Z2996 121) 126),(R Z5119 u84 84)⟩,⟨⟨(R u76 Z590 76),(R (R Z7132 u28 28) u104 104),(R u76 Z590 76),(R u76 Z590 76)⟩,Z1859,Z3425,(R Z5283 u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7813 u116 116),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2256,(R Z4151 u84 84),Z5530⟩,⟨(R u120 (R u87 Z1217 87) 120),Z2632,Z4960,Z5762⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6859,(R u7 Z304 7),(R u7 Z304 7)⟩,(R u38 Z1723 38),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z5155 u84 84)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z7364 u77 77),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,(R (R (R (R u38 Z1948 38) u46 46) u54 54) u166 166),Z3505,Z5431⟩,⟨Z980,(R (R (R (R Z2318 u46 46) u47 47) u61 61) u173 173),(R Z4407 u117 117),Z5590⟩,⟨Z1352,Z2674,(R Z5017 u117 117),(R Z5796 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5864 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,(R Z1496 u77 77),(R u63 Z2839 63),(R Z5061 u84 84)⟩,⟨⟨Z440,(R Z6896 u104 104),Z440,Z440⟩,(R (R (R Z1813 u67 67) u103 103) u107 107),Z3318,Z5216⟩,⟨⟨Z782,(R Z7590 u28 28),Z782,Z782⟩,Z2136,Z3689,(R Z5474 u107 107)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),Z4643,Z5632⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6484 u47 47),(R u65 Z64 65),(R u65 Z64 65)⟩,Z1580,(R u121 Z2952 121),(R Z5097 u84 84)⟩,⟨⟨(R u76 Z575 76),(R Z6961 u28 28),(R u76 Z575 76),(R u76 Z575 76)⟩,Z1830,Z3373,Z5256⟩,⟨⟨Z864,(R (R Z7736 u28 28) u104 104),Z864,Z864⟩,Z2204,(R Z4051 u84 84),Z5497⟩,⟨(R u87 (R u71 Z1171 71) 87),(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4914 u84 84),Z5687⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R Z6803 u47 47),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,(R u1 Z1666 1),(R u57 Z3020 57),(R Z5128 u84 84)⟩,⟨⟨Z609,(R Z7249 u28 28),Z609,Z609⟩,Z1871,Z3441,(R Z5294 u117 117)⟩,⟨⟨Z926,(R (R Z7844 u104 104) u116 116),Z926,Z926⟩,Z2280,Z4195,(R Z5557 u107 107)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2656,Z4977,Z5769⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6867 u116 116),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u38 Z1731 38),(R Z3120 u128 128),(R (R (R Z5161 u84 84) u107 107) u117 117)⟩,⟨⟨(R Z699 u77 77),(R (R Z7448 u28 28) u104 104),(R Z699 u77 77),(R Z699 u77 77)⟩,(R u7 Z1984 7),Z3522,Z5437⟩,⟨Z989,Z2332,(R Z4455 u117 117),Z5609⟩,⟨(R (R Z1364 u28 28) u155 155),Z2681,(R Z5023 u107 107),(R Z5802 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6244 u77 77),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u126 Z1535 126),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z5066 u84 84)⟩,⟨⟨(R Z462 u12 12),Z6900,(R Z462 u12 12),(R Z462 u12 12)⟩,(R (R (R Z1817 u67 67) u103 103) u107 107),Z3323,Z5228⟩,⟨⟨Z800,(R (R Z7594 u28 28) u47 47),Z800,Z800⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3725,(R Z5479 u107 107)⟩,⟨Z1118,Z2507,Z4685,Z5641⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6584 u104 104),(R u65 Z68 65),(R u65 Z68 65)⟩,Z1614,(R u121 Z2956 121),(R Z5103 u84 84)⟩,⟨⟨(R u76 Z579 76),(R Z6982 u28 28),(R u76 Z579 76),(R u76 Z579 76)⟩,Z1834,Z3384,Z5271⟩,⟨⟨(R u26 Z875 26),(R (R Z7749 u28 28) u104 104),(R u26 Z875 26),(R u26 Z875 26)⟩,Z2243,Z4083,Z5514⟩,⟨Z1182,(R Z2607 u116 116),(R Z4928 u107 107),Z5700⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6833,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u65 Z1694 65),(R u63 (R u57 Z3030 57) 63),(R Z5133 u84 84)⟩,⟨⟨Z652,(R (R Z7297 u28 28) u77 77),Z652,Z652⟩,(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),Z3447,Z5305⟩,⟨(R Z943 u23 23),(R u76 Z2284 76),(R Z4239 u117 117),Z5567⟩,⟨(R u121 Z1274 121),(R Z2661 u116 116),Z4989,(R Z5775 u117 117)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6884,(R u7 Z340 7),(R u7 Z340 7)⟩,Z1753,(R u126 Z3197 126),(R Z5172 u84 84)⟩,⟨⟨(R Z703 u77 77),(R Z7512 u28 28),(R Z703 u77 77),(R Z703 u77 77)⟩,(R u7 Z1996 7),Z3547,(R Z5445 u107 107)⟩,⟨(R Z1046 u23 23),(R u126 Z2377 126),Z4559,Z5615⟩,⟨(R u76 Z1426 76),(R Z2691 u56 56),Z5030,(R (R Z5812 u107 107) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5830,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1447,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z5043 u117 117)⟩,⟨⟨Z387,Z6889,Z387,Z387⟩,(R Z1763 u102 102),(R u126 Z3209 126),(R Z5181 u84 84)⟩,⟨⟨(R u7 Z716 7),(R (R Z7529 u28 28) u116 116),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2083,Z3613,(R Z5464 u107 107)⟩,⟨Z1077,(R u126 Z2393 126),(R Z4595 u107 107),(R (R Z5621 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6292 u77 77),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1553,(R u57 Z2940 57),(R Z5089 u84 84)⟩,⟨⟨(R Z491 u90 90),(R Z6926 u77 77),(R Z491 u90 90),(R Z491 u90 90)⟩,Z1823,Z3351,Z5241⟩,⟨⟨(R u1 Z817 1),Z7637,(R u1 Z817 1),(R u1 Z817 1)⟩,Z2185,Z3799,Z5486⟩,⟨Z1128,(R u121 Z2535 121),(R Z4904 u84 84),Z5666⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z6680 u47 47) u104 104),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1638,(R u121 Z2963 121),(R Z5115 u84 84)⟩,⟨⟨(R u76 Z586 76),(R Z7097 u28 28),(R u76 Z586 76),(R u76 Z586 76)⟩,Z1846,Z3412,(R Z5279 u107 107)⟩,⟨⟨Z897,(R (R (R Z7761 u28 28) u104 104) u116 116),Z897,Z897⟩,Z2250,Z4115,(R Z5523 u107 107)⟩,⟨(R (R Z1206 u23 23) u56 56),Z2619,Z4956,(R (R Z5757 u107 107) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R (R Z6845 u28 28) u47 47),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,(R u65 Z1704 65),(R u121 Z3048 121),(R Z5151 u84 84)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z7340 u47 47) u77 77),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,(R u38 Z1931 38),Z3498,Z5425⟩,⟨Z974,Z2295,Z4391,(R Z5582 u117 117)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z2668,(R Z5012 u107 107),(R Z5790 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5848 u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,(R (R (R Z1471 u30 30) u61 61) u157 157),(R u126 Z2816 126),(R Z5052 u117 117)⟩,⟨⟨(R u65 Z427 65),Z6893,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1787,(R (R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64) u191 191),(R Z5213 u107 107)⟩,⟨⟨Z773,(R Z7578 u28 28),Z773,Z773⟩,(R u121 Z2115 121),Z3649,Z5468⟩,⟨(R (R Z1097 u30 30) u150 150),Z2454,Z4627,Z5627⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6412 u28 28),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u63 Z1563 63),(R u57 Z2947 57),(R Z5094 u84 84)⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),Z6946,(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,Z1827,Z3357,(R Z5249 u107 107)⟩,⟨⟨(R u65 Z845 65),(R (R Z7695 u28 28) u116 116),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2191,Z3854,Z5492⟩,⟨(R u87 (R u71 Z1165 71) 87),(R u121 Z2548 121),(R Z4911 u84 84),(R Z5675 u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z6738 u28 28),(R Z163 u12 12),(R Z163 u12 12)⟩,(R Z1658 u128 128),(R u126 (R u121 Z2997 121) 126),(R Z5121 u84 84)⟩,⟨⟨(R u76 Z592 76),(R (R Z7135 u28 28) u116 116),(R u76 Z592 76),(R u76 Z592 76)⟩,(R (R Z1865 u104 104) u116 116),Z3427,Z5285⟩,⟨⟨(R Z913 u84 84),(R Z7823 u104 104),(R Z913 u84 84),(R Z913 u84 84)⟩,Z2259,(R Z4163 u84 84),Z5549⟩,⟨(R u120 Z1223 120),(R Z2637 u179 179),Z4961,Z5763⟩⟩,⟨⟨⟨(R u7 Z315 7),(R Z6861 u116 116),(R u7 Z315 7),(R u7 Z315 7)⟩,(R u38 Z1724 38),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z5158 u84 84) u107 107)⟩,⟨⟨Z692,(R Z7413 u28 28),Z692,Z692⟩,(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166),Z3506,Z5433⟩,⟨Z982,(R (R (R (R Z2319 u46 46) u47 47) u61 61) u173 173),Z4415,Z5592⟩,⟨Z1358,Z2675,Z5019,(R Z5797 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5992 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z1497 u77 77),(R (R Z2848 u23 23) u56 56),(R Z5063 u84 84)⟩,⟨⟨(R u26 Z446 26),Z6897,(R u26 Z446 26),(R u26 Z446 26)⟩,(R (R Z1814 u67 67) u103 103),Z3319,(R Z5218 u117 117)⟩,⟨⟨(R Z783 u12 12),(R Z7591 u28 28),(R Z783 u12 12),(R Z783 u12 12)⟩,Z2151,Z3691,(R Z5475 u107 107)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),Z4655,Z5636⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6512,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u87 Z1581 87),(R u121 Z2953 121),(R (R Z5098 u84 84) u117 117)⟩,⟨⟨(R u76 Z576 76),(R Z6968 u47 47),(R u76 Z576 76),(R u76 Z576 76)⟩,Z1831,Z3375,(R Z5268 u107 107)⟩,⟨⟨(R u26 Z869 26),(R Z7741 u28 28),(R u26 Z869 26),(R u26 Z869 26)⟩,(R (R Z2212 u47 47) u171 171),Z4055,(R Z5499 u117 117)⟩,⟨(R u87 (R u71 Z1172 71) 87),(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4915 u84 84),Z5693⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z6808 u28 28),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u1 Z1672 1),(R u57 Z3021 57),(R (R Z5129 u84 84) u107 107)⟩,⟨⟨Z620,(R (R Z7252 u28 28) u104 104),Z620,Z620⟩,(R u38 Z1877 38),Z3443,Z5296⟩,⟨(R Z938 u23 23),(R u76 Z2281 76),Z4203,(R Z5562 u117 117)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z2658,Z4983,(R Z5770 u117 117)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z6874 u104 104),(R u7 Z337 7),(R u7 Z337 7)⟩,Z1740,(R (R Z3123 u116 116) u128 128),(R (R Z5163 u84 84) u107 107)⟩,⟨⟨(R Z700 u77 77),(R Z7491 u28 28),(R Z700 u77 77),(R Z700 u77 77)⟩,(R u7 Z1987 7),Z3524,Z5438⟩,⟨Z1023,Z2342,Z4483,Z5611⟩,⟨Z1375,Z2682,(R (R Z5025 u107 107) u117 117),(R (R Z5803 u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6248 u77 77),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u126 Z1536 126),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z5067 u84 84)⟩,⟨⟨(R u76 Z470 76),(R Z6919 u77 77),(R u76 Z470 76),(R u76 Z470 76)⟩,Z1818,Z3324,Z5233⟩,⟨⟨(R u76 Z803 76),(R (R Z7595 u28 28) u116 116),(R u76 Z803 76),(R u76 Z803 76)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3727,Z5481⟩,⟨Z1123,(R u57 Z2509 57),Z4687,Z5645⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6592 u47 47),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u121 Z2957 121),(R Z5108 u84 84)⟩,⟨⟨(R u76 Z580 76),(R Z6993 u28 28),(R u76 Z580 76),(R u76 Z580 76)⟩,Z1835,Z3385,(R Z5273 u117 117)⟩,⟨⟨Z877,(R (R Z7751 u28 28) u47 47),Z877,Z877⟩,Z2244,(R Z4087 u107 107),Z5515⟩,⟨Z1193,(R Z2608 u116 116),Z4931,(R Z5753 u107 107)⟩⟩,⟨⟨⟨Z247,(R Z6839 u28 28),Z247,Z247⟩,(R u65 Z1698 65),(R u63 (R u57 Z3031 57) 63),(R Z5136 u84 84)⟩,⟨⟨Z653,(R Z7314 u77 77),Z653,Z653⟩,(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),Z3469,(R Z5308 u117 117)⟩,⟨(R u87 Z961 87),Z2285,Z4247,Z5570⟩,⟨(R u121 Z1276 121),(R Z2662 u116 116),Z4992,Z5777⟩⟩,⟨⟨⟨(R u7 Z341 7),(R Z6885 u77 77),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1758,(R u126 Z3204 126),(R Z5173 u84 84)⟩,⟨⟨Z704,Z7516,Z704,Z704⟩,(R u38 Z2032 38),Z3548,Z5447⟩,⟨(R Z1049 u23 23),(R u126 Z2380 126),Z4567,(R Z5617 u107 107)⟩,⟨Z1427,Z2731,Z5034,Z5817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5833 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1461,(R (R (R Z2744 u54 54) u61 61) u181 181),Z5045⟩,⟨⟨(R u1 Z389 1),Z6890,(R u1 Z389 1),(R u1 Z389 1)⟩,(R Z1764 u102 102),(R (R u126 Z3210 126) u128 128),(R Z5185 u84 84)⟩,⟨⟨(R u7 Z719 7),(R Z7552 u104 104),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u57 Z2086 57),Z3642,Z5465⟩,⟨Z1079,(R (R (R Z2450 u79 79) u107 107) u127 127),(R Z4603 u107 107),(R Z5623 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6328,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1554,(R u57 Z2941 57),(R Z5090 u84 84)⟩,⟨⟨(R Z514 u12 12),(R (R Z6929 u47 47) u77 77),(R Z514 u12 12),(R Z514 u12 12)⟩,Z1824,Z3352,(R Z5243 u117 117)⟩,⟨⟨(R u1 Z823 1),Z7659,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2186,Z3823,Z5488⟩,⟨(R u87 (R u71 Z1158 71) 87),(R u121 Z2541 121),(R Z4906 u84 84),Z5670⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6688 u104 104),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1654 u128 128),(R u121 Z2964 121),(R Z5117 u84 84)⟩,⟨⟨(R u76 Z587 76),(R Z7128 u28 28),(R u76 Z587 76),(R u76 Z587 76)⟩,Z1848,Z3413,(R Z5280 u107 107)⟩,⟨⟨Z909,(R Z7808 u104 104),Z909,Z909⟩,Z2253,(R Z4123 u84 84),Z5525⟩,⟨(R (R Z1207 u23 23) u56 56),Z2620,(R Z4957 u107 107),(R Z5759 u107 107)⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z6846 u28 28) u116 116),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,Z1712,(R u121 Z3059 121),(R Z5152 u84 84)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z7353 u28 28) u77 77),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,(R u38 Z1937 38),Z3500,Z5426⟩,⟨Z976,Z2313,Z4399,Z5588⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z2669,Z5014,(R (R Z5792 u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5855,(R u1 Z16 1),(R u1 Z16 1)⟩,(R (R (R Z1472 u30 30) u61 61) u157 157),Z2825,(R Z5058 u84 84)⟩,⟨⟨(R u65 Z428 65),Z6894,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1788,(R (R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64) u191 191),Z5214⟩,⟨⟨Z774,(R Z7588 u28 28),Z774,Z774⟩,(R u121 Z2117 121),Z3651,(R Z5469 u117 117)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z2472,Z4631,(R Z5628 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6440 u47 47),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u63 Z1566 63),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z5095 u84 84)⟩,⟨⟨(R u76 Z573 76),(R Z6949 u28 28),(R u76 Z573 76),(R u76 Z573 76)⟩,Z1828,Z3359,Z5252⟩,⟨⟨(R u65 Z847 65),(R Z7733 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2193,Z3866,Z5494⟩,⟨(R u87 (R u71 Z1167 71) 87),Z2560,(R (R Z4912 u84 84) u107 107),(R (R Z5676 u107 107) u117 117)⟩⟩,⟨⟨⟨Z164,(R Z6796 u28 28),Z164,Z164⟩,Z1659,Z3018,(R Z5122 u84 84)⟩,⟨⟨(R u76 Z593 76),(R Z7158 u104 104),(R u76 Z593 76),(R u76 Z593 76)⟩,(R (R Z1869 u104 104) u116 116),Z3428,Z5290⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z7825 u104 104) u116 116),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R Z2264 u12 12),(R Z4165 u84 84),(R Z5552 u107 107)⟩,⟨Z1235,Z2651,Z4964,Z5766⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),(R Z6864 u104 104),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,Z1726,(R (R Z3118 u116 116) u128 128),(R (R Z5159 u84 84) u107 107)⟩,⟨⟨Z693,(R Z7444 u28 28),Z693,Z693⟩,(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166),Z3519,Z5435⟩,⟨Z983,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4431,Z5596⟩,⟨Z1359,Z2676,(R Z5021 u107 107),(R (R Z5798 u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6030,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1498 u77 77),(R u120 (R u87 Z2858 87) 120),(R (R Z5064 u84 84) u107 107)⟩,⟨⟨(R u26 Z457 26),(R Z6898 u47 47),(R u26 Z457 26),(R u26 Z457 26)⟩,(R (R Z1815 u67 67) u107 107),Z3321,Z5220⟩,⟨⟨(R u76 Z796 76),(R (R Z7592 u28 28) u104 104),(R u76 Z796 76),(R u76 Z796 76)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3694,(R Z5476 u107 107)⟩,⟨Z1105,(R (R Z2501 u104 104) u128 128),Z4675,Z5638⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6516 u104 104),(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R Z1602 u79 79) u127 127),(R u121 Z2954 121),(R Z5100 u84 84)⟩,⟨⟨(R u76 Z577 76),(R Z6972 u28 28),(R u76 Z577 76),(R u76 Z577 76)⟩,Z1832,Z3378,Z5269⟩,⟨⟨Z871,(R (R Z7743 u28 28) u104 104),Z871,Z871⟩,(R (R Z2215 u47 47) u171 171),Z4071,Z5501⟩,⟨(R u87 (R u71 Z1174 71) 87),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4917 u84 84) u117 117),(R Z5694 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6823,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u65 Z1689 65),(R u57 Z3022 57),(R Z5131 u84 84)⟩,⟨⟨Z621,(R Z7276 u116 116),Z621,Z621⟩,(R u38 Z1879 38),Z3445,Z5298⟩,⟨(R Z940 u23 23),Z2282,Z4227,Z5564⟩,⟨(R u57 (R u26 Z1245 26) 57),Z2659,Z4985,Z5772⟩⟩,⟨⟨⟨(R u7 Z338 7),(R (R Z6876 u104 104) u116 116),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1746,(R u126 (R u121 Z3156 121) 126),(R Z5166 u84 84)⟩,⟨⟨(R Z701 u77 77),(R Z7502 u28 28),(R Z701 u77 77),(R Z701 u77 77)⟩,(R u7 Z1990 7),Z3525,Z5441⟩,⟨Z1032,(R Z2344 u77 77),Z4491,Z5612⟩,⟨Z1389,Z2686,(R Z5027 u107 107),(R Z5805 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6268 u77 77),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u126 Z1541 126),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R Z5069 u84 84) u117 117)⟩,⟨⟨Z473,(R Z6920 u77 77),Z473,Z473⟩,Z1819,Z3325,Z5235⟩,⟨⟨(R (R Z808 u72 72) u79 79),(R Z7596 u28 28),(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,Z2164,Z3729,Z5482⟩,⟨Z1124,(R u57 Z2512 57),(R Z4695 u117 117),(R Z5648 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6644 u47 47),(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u121 Z2958 121),(R Z5109 u84 84)⟩,⟨⟨(R u76 Z581 76),(R Z6995 u28 28),(R u76 Z581 76),(R u76 Z581 76)⟩,Z1836,Z3386,Z5275⟩,⟨⟨(R u26 Z879 26),(R (R Z7752 u28 28) u116 116),(R u26 Z879 26),(R u26 Z879 26)⟩,Z2245,Z4091,Z5516⟩,⟨Z1194,Z2611,(R Z4933 u117 117),(R Z5754 u107 107)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z6840 u28 28),(R u38 Z267 38),(R u38 Z267 38)⟩,(R u65 Z1700 65),(R u57 Z3033 57),(R (R Z5148 u84 84) u107 107)⟩,⟨⟨Z654,(R (R Z7322 u28 28) u77 77),Z654,Z654⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),Z3470,Z5419⟩,⟨(R (R Z967 u67 67) u84 84),(R u76 Z2286 76),Z4315,Z5572⟩,⟨(R u121 Z1277 121),(R Z2663 u116 116),(R Z4993 u107 107),Z5781⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6886,(R u7 Z342 7),(R u7 Z342 7)⟩,(R Z1759 u102 102),(R u126 Z3206 126),(R Z5176 u84 84)⟩,⟨⟨(R u7 Z707 7),(R Z7523 u28 28),(R u7 Z707 7),(R u7 Z707 7)⟩,(R u38 Z2041 38),Z3550,Z5448⟩,⟨(R u87 Z1051 87),(R u126 Z2384 126),Z4571,(R Z5618 u107 107)⟩,⟨(R u76 Z1430 76),Z2735,Z5036,Z5821⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16293 ok16293)
