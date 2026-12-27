import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1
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
private def s28690 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7114014727) (lf 57349) (lf 57349)) (node (lf 6644097059) (lf 1117002666804592712) (lf 6644097059) (lf 6644097059)) (node (lf 7181393995) (lf 666607518621007880) (lf 7181393995) (lf 7181393995)) (node (lf 1121531563521802424) (lf 101166076461092) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1269899) (lf 1117019160485757030) (lf 1269899) (lf 1269899)) (node (lf 26941055131661) (lf 1130522262853320712) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106488855) (lf 999917873659576328) (lf 48934106488855) (lf 48934106488855)) (node (lf 3227943) (lf 891820485338775620) (lf 3227943) (lf 3227943))) (node (node (lf 46731190509573) (lf 9150404810258172526636) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638307680295) (lf 1130500273828397082) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101321377) (lf 855785093665898508) (lf 15101321377) (lf 15101321377)) (lf 3490139)) (node (node (lf 1286173) (lf 981884781439172662) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 1130514568956166192) (lf 15235326147) (lf 15235326147)) (node (lf 1941677) (lf 891795196571336726) (lf 1941677) (lf 1941677)) (lf 981870490002604060))) (node (node (node (lf 1335431) (lf 116557292945492) (lf 1335431) (lf 1335431)) (node (lf 6778363941) (lf 9150611997831264501844) (lf 6778363941) (lf 6778363941)) (node (lf 1695823) (lf 6125039683181291503624) (lf 1695823) (lf 1695823)) (node (lf 210014640652350) (lf 891813892429758502) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 647199) (lf 7822239228152575868956) (lf 647199) (lf 647199)) (node (lf 130303739076749) (lf 1130500272888872972) (lf 130303739076749) (lf 130303739076749)) (node (lf 12691900403601495457864) (lf 999880490532110348) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 3309873)) (node (node (lf 10256777044239291965446) (lf 8043735273822407524396) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 7010591510958326464662) (lf 1130507970812559392) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 57731139018789) (lf 7231817312605183361044) (lf 57731139018789) (lf 57731139018789)) (lf 3441003)) (node (node (lf 103914386137229) (lf 1026930672914726970) (lf 103914386137229) (lf 103914386137229)) (node (lf 125907571875973) (lf 138004682702958) (lf 125907571875973) (lf 125907571875973)) (node (lf 974947) (lf 7305658335394219212826) (lf 974947) (lf 974947)) (lf 954857688331354156))) (node (node (node (lf 4630618117) (lf 126450683002891) (lf 4630618117) (lf 4630618117)) (node (lf 127005875364007) (lf 136347495776342) (lf 127005875364007) (lf 127005875364007)) (node (lf 1843407) (lf 828753600028393480) (lf 1843407) (lf 1843407)) (node (lf 3178765) (lf 828759099868315690) (lf 3178765) (lf 3178765))) (node (node (lf 1695919) (lf 8412616103305648078876) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 1103478675661520916) (lf 7449468967) (lf 7449468967)) (node (lf 122610379350171) (lf 7969687071156861091852) (lf 122610379350171) (lf 122610379350171)) (lf 3277119)) (node (node (lf 12416458901) (lf 1026915280154820652) (lf 12416458901) (lf 12416458901)) (node (lf 1548445) (lf 1130514568150859812) (lf 1548445) (lf 1548445)) (node (lf 131407143526567) (lf 747678908983590932) (lf 131407143526567) (lf 131407143526567)) (lf 3473785)) (node (node (lf 10805829783) (lf 1035951066443415610) (lf 10805829783) (lf 10805829783)) (node (lf 98531217821735768159698950) (lf 138003609075782) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056403) (lf 828753601639006240) (lf 2056403) (lf 2056403)) (lf 900819990092513334))) (node (node (node (lf 319495) (lf 1026943867054456843) (lf 319495) (lf 319495)) (node (lf 1333122667527847972) (lf 1130485978969063432) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 1744981) (lf 999895883426693128) (lf 1744981) (lf 1744981)) (node (lf 3277079) (lf 122058542874686) (lf 3277079) (lf 3277079))) (node (node (lf 11879587985) (lf 981870487788011548) (lf 11879587985) (lf 11879587985)) (node (lf 11879686289) (lf 138001058545686) (lf 11879686289) (lf 11879686289)) (node (lf 123710025195679) (lf 6272640659568023879692) (lf 123710025195679) (lf 123710025195679)) (lf 3375445)) (node (node (lf 32437539397651) (lf 8486403093894271664182) (lf 32437539397651) (lf 32437539397651)) (node (lf 12685090993) (lf 1130522264866586662) (lf 12685090993) (lf 12685090993)) (node (lf 8121032777) (lf 693636812966674454) (lf 8121032777) (lf 8121032777)) (lf 3506559)) (node (node (lf 1297089471455658000) (lf 1026930672914841672) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 12101532535098123534404) (lf 5682227753418909384712) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 974903) (lf 828755800930730020) (lf 974903) (lf 974903)) (lf 109960223064122)))) (node (node (node (node (lf 286731) (lf 136348502523962) (lf 286731) (lf 286731)) (node (lf 11476967587) (lf 1035944469373567060) (lf 11476967587) (lf 11476967587)) (node (lf 981897982089117834) (lf 7305586267904576503816) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2056429) (lf 122056797388836) (lf 2056429) (lf 2056429))) (node (node (lf 3020038157) (lf 136348770959466) (lf 3020038157) (lf 3020038157)) (node (lf 59926403915789) (lf 137997836943368) (lf 59926403915789) (lf 59926403915789)) (node (lf 1777753) (lf 5682263784414951669772) (lf 1777753) (lf 1777753)) (node (lf 3162411) (lf 909835983359918150) (lf 3162411) (lf 3162411))) (node (node (lf 10537312403) (lf 1008900880973905964) (lf 10537312403) (lf 10537312403)) (node (lf 11437512784544503578646) (lf 1130512368456482842) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1013431976714764448) (lf 891789699013197836) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3408225)) (node (node (lf 18143888187405) (lf 1008906379203444790) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 134701986414640) (lf 15235375299) (lf 15235375299)) (node (lf 7449960527) (lf 6272613645666841002010) (lf 7449960527) (lf 7449960527)) (lf 1035913683047514123))) (node (node (node (lf 1597579) (lf 1026937272333533268) (lf 1597579) (lf 1597579)) (node (lf 125905692565637) (lf 1026940568519524438) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695947) (lf 720650714149552136) (lf 1695947) (lf 1695947)) (node (lf 3195139) (lf 101166210678822) (lf 3195139) (lf 3195139))) (node (node (lf 1187975) (lf 819740901202378780) (lf 1187975) (lf 1187975)) (node (lf 8707709976289488486540) (lf 1130512367516958732) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564368585) (lf 6051207673089068548108) (lf 14564368585) (lf 14564368585)) (lf 3473717)) (node (node (lf 819742003734659206) (lf 9150539918246993887276) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653869361651826838) (lf 1130522264463933472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13134568226422339960868) (lf 6125039689778361270292) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3211631)) (node (node (lf 8117414157133615939732) (lf 1008922871206674490) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1026930679425286276) (lf 1130522266477199422) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 679987) (lf 7969786158045244817434) (lf 679987) (lf 679987)) (lf 981879286095626284))) (node (node (node (lf 11074084997) (lf 136348770959446) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981531652230) (lf 1035947768177016922) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 123159128375440) (lf 999890385868472328) (lf 123159128375440) (lf 123159128375440)) (node (lf 3162383) (lf 855785095679164458) (lf 3162383) (lf 3162383))) (node (node (lf 2214731789) (lf 954848888681562140) (lf 2214731789) (lf 2214731789)) (node (lf 12819243183) (lf 1130514567077117972) (lf 12819243183) (lf 12819243183)) (node (lf 9224371956933029675162) (lf 828750301761896460) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3178821)) (node (node (lf 14564139157) (lf 1116987273641803820) (lf 14564139157) (lf 14564139157)) (node (lf 4228341807) (lf 134701181108260) (lf 4228341807) (lf 4228341807)) (node (lf 1071983720075411622) (lf 7969885233938512265236) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3219847)) (node (node (lf 12819095707) (lf 125351439925306) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177416278150) (lf 138003609108554) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1728691) (lf 792721502327144480) (lf 1728691) (lf 1728691)) (lf 100064886964278))) (node (node (node (lf 1368199) (lf 123152416636939) (lf 1368199) (lf 1368199)) (node (lf 58827831877675) (lf 1130493675550572552) (lf 58827831877675) (lf 58827831877675)) (node (lf 1531272257522515988) (lf 122058139828232) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3195163) (lf 122059079745606) (lf 3195163) (lf 3195163))) (node (node (lf 1543675923) (lf 8486529180390187106332) (lf 1543675923) (lf 1543675923)) (node (lf 450611) (lf 1130514567211335702) (lf 450611) (lf 450611)) (node (lf 1008928926708908190) (lf 7453232280287582666764) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3539285)) (node (node (lf 85231410240267290920763402) (lf 8043735279319965663286) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466222612656) (lf 1130500274902138922) (lf 104466222612656) (lf 104466222612656)) (node (lf 13355938164705535475786) (lf 6272631657866327261206) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 136348502523915)) (node (node (lf 10805813393) (lf 8412697192288196706376) (lf 10805813393) (lf 10805813393)) (node (lf 14564270279) (lf 7231754255613330292744) (lf 14564270279) (lf 14564270279)) (node (lf 16712130791) (lf 7969759141945038684196) (lf 16712130791) (lf 16712130791)) (lf 9060401210)))) (node (node (node (node (lf 548899) (lf 954873081225707592) (lf 548899) (lf 548899)) (node (lf 12013854883) (lf 8486484175180238897236) (lf 12013854883) (lf 12013854883)) (node (lf 981897982089117834) (lf 6051225685288554807304) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007261) (lf 828759099599880230) (lf 2007261) (lf 2007261))) (node (node (lf 95118293082253) (lf 7822194192156302082076) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 1130485979237498892) (lf 97318390292645) (lf 97318390292645)) (node (lf 53332287348809) (lf 6272559594774731063308) (lf 53332287348809) (lf 53332287348809)) (node (lf 3309867) (lf 122059079090246) (lf 3309867) (lf 3309867))) (node (node (lf 14295474325) (lf 7822320301741961707564) (lf 14295474325) (lf 14295474325)) (node (lf 105015777091735) (lf 137999044902938) (lf 105015777091735) (lf 105015777091735)) (node (lf 7181492323) (lf 5682272796012252938260) (lf 7181492323) (lf 7181492323)) (lf 3162467)) (node (node (lf 88521223397517) (lf 9150611981338590085174) (lf 88521223397517) (lf 88521223397517)) (node (lf 6778593349) (lf 134703329247300) (lf 6778593349) (lf 6778593349)) (node (lf 16040911055) (lf 7305631313796454940698) (lf 16040911055) (lf 16040911055)) (lf 1116978477548142603))) (node (node (node (lf 7158066364012550996100) (lf 1117009264881107028) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125355399856260) (lf 1035951066443415638) (lf 125355399856260) (lf 125355399856260)) (node (lf 13893198023) (lf 828752500516749320) (lf 13893198023) (lf 13893198023)) (node (lf 3285391) (lf 7969885243834116915238) (lf 3285391) (lf 3285391))) (node (node (lf 1302667) (lf 981870486714007580) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 1130534357749841932) (lf 3288719403) (lf 3288719403)) (node (lf 16711885001) (lf 6125012663782550487052) (lf 16711885001) (lf 16711885001)) (lf 3408183)) (node (node (lf 14563860629) (lf 94565114232876) (lf 14563860629) (lf 14563860629)) (node (lf 16711622839) (lf 1130494776941264932) (lf 16711622839) (lf 16711622839)) (node (lf 1099004218327990436) (lf 7231844334202947633172) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359091)) (node (node (lf 1302559) (lf 123151745466426) (lf 1302559) (lf 1302559)) (node (lf 47834058006599) (lf 1130534361105285182) (lf 47834058006599) (lf 47834058006599)) (node (lf 2007267) (lf 972878684917268506) (lf 2007267) (lf 2007267)) (lf 1035922479140667403))) (node (node (node (lf 13221601413) (lf 1035947767908483083) (lf 13221601413) (lf 13221601413)) (node (lf 7046750245) (lf 1035951066711900256) (lf 7046750245) (lf 7046750245)) (node (lf 6107619411) (lf 7453250292487068925960) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 999910179359768618) (lf 3293455) (lf 3293455))) (node (node (lf 3288604689) (lf 1008892084881113116) (lf 3288604689) (lf 3288604689)) (node (lf 16040452267) (lf 137998642249748) (lf 16040452267) (lf 16040452267)) (node (lf 15101305051) (lf 7969714092754625363980) (lf 15101305051) (lf 15101305051)) (lf 3260743)) (node (node (lf 14564139145) (lf 1026920777309962294) (lf 14564139145) (lf 14564139145)) (node (lf 12819292319) (lf 1130500274633703462) (lf 12819292319) (lf 12819292319)) (node (lf 66527500755045) (lf 972858890352525332) (lf 66527500755045) (lf 66527500755045)) (lf 3441021)) (node (node (lf 14966841503) (lf 136347495776314) (lf 14966841503) (lf 14966841503)) (node (lf 40136939708425) (lf 138003609223256) (lf 40136939708425) (lf 40136939708425)) (node (lf 2007253) (lf 6494001601647080685604) (lf 2007253) (lf 2007253)) (lf 1035927978913873974))) (node (node (node (lf 13490069641) (lf 1035953265466703883) (lf 13490069641) (lf 13490069641)) (node (lf 90068884532267570048622602) (lf 138001058430984) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 121510599237781) (lf 7969876220142187741192) (lf 121510599237781) (lf 121510599237781)) (node (lf 3490077) (lf 111063023288394) (lf 3490077) (lf 3490077))) (node (node (lf 10403094675) (lf 1116978477548781596) (lf 10403094675) (lf 10403094675)) (node (lf 3959840787) (lf 137998776467478) (lf 3959840787) (lf 3959840787)) (node (lf 23623114840) (lf 7010528436916257636364) (lf 23623114840) (lf 23623114840)) (lf 3490135)) (node (node (lf 87421711769747) (lf 9150539923744552026166) (lf 87421711769747) (lf 87421711769747)) (node (lf 103366442483872) (lf 1130514568553513002) (lf 103366442483872) (lf 103366442483872)) (node (lf 1941613) (lf 7305658333195195957270) (lf 1941613) (lf 1941613)) (lf 85765799510027)) (node (node (lf 15100813469) (lf 8486511190180933402696) (lf 15100813469) (lf 15100813469)) (node (lf 13490495625) (lf 5682263782215928414216) (lf 13490495625) (lf 13490495625)) (node (lf 2039929) (lf 7010555471708161441828) (lf 2039929) (lf 2039929)) (lf 119852807700491)))) (node (node (node (node (lf 1204357) (lf 1026930675263766600) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 1008922871877861460) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 182523896823820) (lf 7010456377123196321800) (lf 182523896823820) (lf 182523896823820)) (node (lf 1810621) (lf 999895885439959078) (lf 1810621) (lf 1810621))) (node (node (lf 774704907479523466) (lf 774704904928591900) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 97318390243469) (lf 1103472078054785036) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526963769429) (lf 7231790286609372577804) (lf 66526963769429) (lf 66526963769429)) (node (lf 3457325) (lf 130856782774376) (lf 3457325) (lf 3457325))) (node (node (lf 1237015) (lf 8412616112101741101100) (lf 1237015) (lf 1237015)) (node (lf 100617327796375) (lf 1130494776672829472) (lf 100617327796375) (lf 100617327796375)) (node (lf 15369789603) (lf 6125012668180596998164) (lf 15369789603) (lf 15369789603)) (lf 3506533)) (node (node (lf 103914654638229) (lf 954873077803057210) (lf 103914654638229) (lf 103914654638229)) (node (lf 125907571876035) (lf 134704671424600) (lf 125907571876035) (lf 125907571876035)) (node (lf 16040960177) (lf 6493992588950267789338) (lf 16040960177) (lf 16040960177)) (lf 94561892663307))) (node (node (node (lf 2483101701) (lf 123154362794070) (lf 2483101701) (lf 2483101701)) (node (lf 3691307043) (lf 125351439925334) (lf 3691307043) (lf 3691307043)) (node (lf 16040714439) (lf 7969732104954111623176) (lf 16040714439) (lf 16040714439)) (node (lf 3178761) (lf 8781559997477323096102) (lf 3178761) (lf 3178761))) (node (node (lf 1433735) (lf 1116978477548388380) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 1130491477332590612) (lf 3154468903) (lf 3154468903)) (node (lf 190221619183690) (lf 7010456379322219577356) (lf 190221619183690) (lf 190221619183690)) (lf 3473723)) (node (node (lf 12416376969) (lf 9150566939844758159404) (lf 12416376969) (lf 12416376969)) (node (lf 1414164371814629418) (lf 138001058660388) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 61029942616135) (lf 6125057704176870785044) (lf 61029942616135) (lf 61029942616135)) (lf 3375481)) (node (node (lf 2080595991) (lf 1035947767908483130) (lf 2080595991) (lf 2080595991)) (node (lf 98530627489893313900199942) (lf 138003609059396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023651) (lf 999917874867535898) (lf 2023651) (lf 2023651)) (lf 1116987273641295883))) (node (node (node (lf 7231862348606289805445) (lf 1117012563415990362) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288637449) (lf 1117018059967381604) (lf 3288637449) (lf 3288637449)) (node (lf 14295916691) (lf 7010555456314998652936) (lf 14295916691) (lf 14295916691)) (node (lf 3227925) (lf 855780693203468336) (lf 3227925) (lf 3227925))) (node (node (lf 1187981) (lf 1116978477548617756) (lf 1187981) (lf 1187981)) (node (lf 1450033) (lf 1103472078725873686) (lf 1450033) (lf 1450033)) (node (lf 15101304989) (lf 7010501415318493364236) (lf 15101304989) (lf 15101304989)) (lf 3195211)) (node (node (lf 972878684649324680) (lf 7822320307239519846454) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12819341473) (lf 1103490771497566246) (lf 12819341473) (lf 12819341473)) (node (lf 7047274569) (lf 6493947550754970746902) (lf 7047274569) (lf 7047274569)) (lf 3359103)) (node (node (lf 10625756950164884652048) (lf 8486457146985404858440) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57730333745221) (lf 16846143592) (lf 57730333745221) (lf 57730333745221)) (node (lf 8121147479) (lf 7453232293481722200100) (lf 8121147479) (lf 8121147479)) (lf 100062672109579))) (node (node (node (lf 221195) (lf 1117018059967332363) (lf 221195) (lf 221195)) (node (lf 94569476931722) (lf 1103490769484300296) (lf 94569476931722) (lf 94569476931722)) (node (lf 9003002018649834406036) (lf 7969885227341442498568) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244321) (lf 130856783380590) (lf 3244321) (lf 3244321))) (node (node (lf 7748434236364146507923) (lf 8043600165833586163756) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 20669939732) (lf 1130493676758532122) (lf 20669939732) (lf 20669939732)) (node (lf 15101321437) (lf 7010555458514021908492) (lf 15101321437) (lf 15101321437)) (lf 3359067)) (node (node (lf 8043492070650799079562) (lf 1116992771199778870) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033746499) (lf 134702523875376) (lf 5033746499) (lf 5033746499)) (node (lf 893029) (lf 7969786155846221561878) (lf 893029) (lf 893029)) (lf 954848891969896476)) (node (node (lf 2617548835) (lf 1026930673317609544) (lf 2617548835) (lf 2617548835)) (node (lf 6107553867) (lf 828743704423596040) (lf 6107553867) (lf 6107553867)) (node (lf 206716307046488) (lf 792723701350400036) (lf 206716307046488) (lf 206716307046488)) (lf 125353654517818))))) (node (node (node (node (node (lf 90117) (lf 9060565050) (lf 90117) (lf 90117)) (node (lf 3422904355) (lf 981901273039814740) (lf 3422904355) (lf 3422904355)) (node (lf 58829979639883) (lf 5682272789415183171592) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905573990584) (lf 891802893152731172) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 1400971) (lf 1117019159478976523) (lf 1400971) (lf 1400971)) (node (lf 24741897609229) (lf 134705073684488) (lf 24741897609229) (lf 24741897609229)) (node (lf 47834326425623) (lf 972852293282758664) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260711) (lf 999917877686108228) (lf 3260711) (lf 3260711))) (node (node (lf 5704491029) (lf 900814488306401324) (lf 5704491029) (lf 5704491029)) (node (lf 34638307680279) (lf 138001058578458) (lf 34638307680279) (lf 34638307680279)) (node (lf 15101305049) (lf 122058139861004) (lf 15101305049) (lf 15101305049)) (lf 3539291)) (node (node (lf 18143888236565) (lf 9150566945342316298294) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 1103500667773452336) (lf 13624729795) (lf 13624729795)) (node (lf 15906676909) (lf 999917874599100438) (lf 15906676909) (lf 15906676909)) (lf 1008892084880637963))) (node (node (node (lf 1597575) (lf 116554004594699) (lf 1597575) (lf 1597575)) (node (lf 827429) (lf 1035944469642133588) (lf 827429) (lf 827429)) (node (lf 5302214727) (lf 6493974564656153624584) (lf 5302214727) (lf 5302214727)) (node (lf 25636552766) (lf 909828290939273254) (lf 25636552766) (lf 25636552766))) (node (node (lf 647215) (lf 819740899860201500) (lf 647215) (lf 647215)) (node (lf 6936768500368374268044) (lf 138001058463756) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 136904298930389) (lf 666609717644263436) (lf 136904298930389) (lf 136904298930389)) (lf 3375413)) (node (node (lf 84023517546408279781031942) (lf 8265096202707324796972) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925158) (lf 1130511269347491872) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 13134568226422340206660) (lf 7305604288900155785236) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3457387)) (node (node (lf 121506572181645) (lf 109958276907066) (lf 121506572181645) (lf 121506572181645)) (node (lf 125908377182341) (lf 1130511271360757822) (lf 125908377182341) (lf 125908377182341)) (node (lf 974931) (lf 6494019610548032061466) (lf 974931) (lf 974931)) (lf 94567060389932))) (node (node (node (lf 4630683653) (lf 7114244107) (lf 4630683653) (lf 4630683653)) (node (lf 819750800901554310) (lf 8486529214475047567450) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1843401) (lf 7305658325498614562824) (lf 1843401) (lf 1843401)) (node (lf 3195149) (lf 7305703380186586021930) (lf 3195149) (lf 3195149))) (node (node (lf 7600842271574581133446) (lf 8486403079600620503068) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 1130500273425743892) (lf 7449600047) (lf 7449600047)) (node (lf 122610245066907) (lf 6051252709085342334988) (lf 122610245066907) (lf 122610245066907)) (lf 3309887)) (node (node (lf 14563942549) (lf 9150611975841031946284) (lf 14563942549) (lf 14563942549)) (node (lf 12684992669) (lf 1103500666968145956) (lf 12684992669) (lf 12684992669)) (node (lf 131407143297191) (lf 792714905257377812) (lf 131407143297191) (lf 131407143297191)) (lf 3506553)) (node (node (lf 12819112095) (lf 123152416636986) (lf 12819112095) (lf 12819112095)) (node (lf 927851487757353094) (lf 134703462809670) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2056371) (lf 7305658338692754096160) (lf 2056371) (lf 2056371)) (lf 954863185621057590))) (node (node (node (lf 581639) (lf 1035951068658057312) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 1130488177992351752) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 792708308187611144) (lf 46734814781461) (lf 46734814781461)) (node (lf 3293463) (lf 1071961177267748926) (lf 3293463) (lf 3293463))) (node (node (lf 1319057) (lf 9150566931048665137180) (lf 1319057) (lf 1319057)) (node (lf 1450157) (lf 1130507970141470742) (lf 1450157) (lf 1450157)) (node (lf 123160269373646) (lf 6494001588452941152268) (lf 123160269373646) (lf 123160269373646)) (lf 3391829)) (node (node (lf 50029725442067) (lf 900819988146356278) (lf 50029725442067) (lf 50029725442067)) (node (lf 12685090977) (lf 138003608813606) (lf 12685090977) (lf 12685090977)) (node (lf 61030211084363) (lf 7010483406417541988374) (lf 61030211084363) (lf 61030211084363)) (lf 3539327)) (node (node (lf 10805829789) (lf 1035937872303800392) (lf 10805829789) (lf 10805829789)) (node (lf 13490512069) (lf 5903588682303826657288) (lf 13490512069) (lf 13490512069)) (node (lf 7986798679) (lf 7010528450110397169700) (lf 7986798679) (lf 7986798679)) (lf 109955995090955)))) (node (node (node (node (lf 548875) (lf 136347495383051) (lf 548875) (lf 548875)) (node (lf 12013838499) (lf 116555346788436) (lf 12013838499) (lf 12013838499)) (node (lf 113263322349706) (lf 999881589775319048) (lf 113263322349706) (lf 113263322349706)) (node (lf 2056413) (lf 828755801064947750) (lf 2056413) (lf 2056413))) (node (node (lf 3020005381) (lf 6715389547731715719196) (lf 3020005381) (lf 3020005381)) (node (lf 11068532859376786292772) (lf 1130534357481406472) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 53332287348821) (lf 5903624713299868942348) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195179) (lf 8781560015069509140550) (lf 3195179) (lf 3195179))) (node (node (lf 14295408787) (lf 1026915279751823404) (lf 14295408787) (lf 14295408787)) (node (lf 11437512780695877238806) (lf 1130514567479771162) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1859683) (lf 909804097522712588) (lf 1859683) (lf 1859683)) (lf 3440993)) (node (node (lf 1279039888305635340) (lf 9150593966940080570422) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8338874188302428700867) (lf 138000521297968) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7449960495) (lf 828750302701420570) (lf 7449960495) (lf 7449960495)) (lf 85769020735495))) (node (node (node (lf 1335443) (lf 1035944469373550603) (lf 1335443) (lf 1335443)) (node (lf 94569074278532) (lf 1035947767908483158) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695943) (lf 6125057697579801018376) (lf 1695943) (lf 1695943)) (node (lf 3219847) (lf 1071957877524906022) (lf 3219847) (lf 3219847))) (node (node (lf 1302673) (lf 9150404801462079504412) (lf 1302673) (lf 1302673)) (node (lf 8707709974640019669132) (lf 1130514566540247052) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16711885013) (lf 6272568601973985820684) (lf 16711885013) (lf 16711885013)) (lf 3506485)) (node (node (lf 10805764245) (lf 1008900880974135340) (lf 10805764245) (lf 10805764245)) (node (lf 9076653868811560468630) (lf 138003608764448) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 125909316706469) (lf 6272613642368306118676) (lf 125909316706469) (lf 125909316706469)) (lf 3285391)) (node (node (lf 8117414157133615939724) (lf 116555346772026) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8412670170696942895236) (lf 138003609010238) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1666396739890462770) (lf 792718203792261146) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1008900883859898412))) (node (node (node (lf 13221568645) (lf 1008926169741606923) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 1117012562409242714) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1728595) (lf 747672311913824264) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 909828291207708714) (lf 3211535) (lf 3211535))) (node (node (lf 3288473613) (lf 8265096193911231774748) (lf 3288473613) (lf 3288473613)) (node (lf 16040468655) (lf 1103500665894404116) (lf 16040468655) (lf 16040468655)) (node (lf 9224371956933029609626) (lf 7010483400919983849484) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195205)) (node (node (lf 12416458889) (lf 900819985864540214) (lf 12416458889) (lf 12416458889)) (node (lf 4228341791) (lf 137999715991588) (lf 4228341791) (lf 4228341791)) (node (lf 1108012517094375590) (lf 999907978860085268) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3375485)) (node (node (lf 14966579355) (lf 1117018059967332410) (lf 14966579355) (lf 14966579355)) (node (lf 1646665) (lf 138002266128458) (lf 1646665) (lf 1646665)) (node (lf 9224480056518695862450) (lf 999907979665391648) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 981884783653765174))) (node (node (node (lf 1630343) (lf 123154631311456) (lf 1630343) (lf 1630343)) (node (lf 58827831894059) (lf 1130494775062216712) (lf 58827831894059) (lf 58827831894059)) (node (lf 1531270608053633044) (lf 101164197412872) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3244315) (lf 108864000032838) (lf 3244315) (lf 3244315))) (node (node (lf 1812111379) (lf 9150611967044938924060) (lf 1812111379) (lf 1812111379)) (node (lf 483379) (lf 1130522263792844822) (lf 483379) (lf 483379)) (node (lf 123160269275294) (lf 999890386136907788) (lf 123160269275294) (lf 123160269275294)) (lf 3359063)) (node (node (lf 85232590831888008332066826) (lf 8265096208204882935862) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466222612640) (lf 138001058709546) (lf 104466222612640) (lf 104466222612640)) (node (lf 13355938164705535475754) (lf 6493992586751244533782) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 774704907143184412)) (node (node (lf 1319069) (lf 8486484168583169130568) (lf 1319069) (lf 1319069)) (node (lf 13490512009) (lf 7305541231908302716936) (lf 13490512009) (lf 13490512009)) (node (lf 16712130743) (lf 999892586770808868) (lf 16712130743) (lf 16712130743)) (lf 5771837451)))) (node (node (node (node (lf 77978150488493595035746308) (lf 109960223178824) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15235080355) (lf 9150566961834990714964) (lf 15235080355) (lf 15235080355)) (node (lf 5033730061) (lf 6272586614173472079880) (lf 5033730061) (lf 5033730061)) (node (lf 2007229) (lf 7305703377987562766374) (lf 2007229) (lf 2007229))) (node (node (lf 6346382602072256233604) (lf 774704903586414620) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 97318390292621) (lf 1103466580496564236) (lf 97318390292621) (lf 97318390292621)) (node (lf 66526963769431) (lf 6493920523659648335884) (lf 66526963769431) (lf 66526963769431)) (node (lf 3375405) (lf 1071978770393317446) (lf 3375405) (lf 3375405))) (node (node (lf 14295408773) (lf 900814489246040108) (lf 14295408773) (lf 14295408773)) (node (lf 101717107859607) (lf 1130534358689366042) (lf 101717107859607) (lf 101717107859607)) (node (lf 106993846205060452603936802) (lf 6051207677487115059220) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3391845)) (node (node (lf 86322065875085) (lf 1035927976967716918) (lf 86322065875085) (lf 86322065875085)) (node (lf 55531042054213) (lf 134703463465030) (lf 55531042054213) (lf 55531042054213)) (node (lf 16040911023) (lf 7969714100451206758426) (lf 16040911023) (lf 16040911023)) (lf 1116978478823964700))) (node (node (node (lf 1089541) (lf 1117009263874179083) (lf 1089541) (lf 1089541)) (node (lf 1026915284114751620) (lf 123152416637014) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14966972619) (lf 7010501413119470108680) (lf 14966972619) (lf 14966972619)) (node (lf 3293443) (lf 999907980068044838) (lf 3293443) (lf 3293443))) (node (node (lf 1433739) (lf 1008892084880883740) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 1130485979774369812) (lf 3288719399) (lf 3288719399)) (node (lf 1117015867454554312) (lf 6272586616372495335436) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3359035)) (node (node (lf 10805764233) (lf 1116987273641639980) (lf 10805764233) (lf 10805764233)) (node (lf 2039993) (lf 1103475378200330276) (lf 2039993) (lf 2039993)) (node (lf 9003074083391570215076) (lf 7305631310497920057364) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3391859)) (node (node (lf 2214846491) (lf 126450683002938) (lf 2214846491) (lf 2214846491)) (node (lf 56630151028807) (lf 1103490773510832196) (lf 56630151028807) (lf 56630151028807)) (node (lf 2007251) (lf 122058139975706) (lf 2007251) (lf 2007251)) (lf 1035922481624170540))) (node (node (node (lf 11074183301) (lf 1035947770391609434) (lf 11074183301) (lf 11074183301)) (node (lf 3288653833) (lf 1117015860944126048) (lf 3288653833) (lf 3288653833)) (node (lf 6107586579) (lf 7969759126551875895304) (lf 6107586579) (lf 6107586579)) (node (lf 3326223) (lf 909820590197129258) (lf 3326223) (lf 3326223))) (node (node (lf 9731940489) (lf 1026906483659030556) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 1130534358286712852) (lf 12819226791) (lf 12819226791)) (node (lf 14832853205) (lf 6125057699778824273932) (lf 14832853205) (lf 14832853205)) (lf 3293511)) (node (node (lf 828750302433935496) (lf 1035927976698921014) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015575691422) (lf 134702523793446) (lf 105015575691422) (lf 105015575691422)) (node (lf 57731273498697) (lf 122055723646996) (lf 57731273498697) (lf 57731273498697)) (lf 3473789)) (node (node (lf 8191210140627843104918) (lf 954873077937373256) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57730333745223) (lf 134704670769240) (lf 57730333745223) (lf 57730333745223)) (node (lf 2023543) (lf 828753601907441700) (lf 2023543) (lf 2023543)) (lf 1035927979182309430))) (node (node (node (lf 900799099506311300) (lf 125351439925259) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 1130507969201946632) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 119311307415701) (lf 999906878543134728) (lf 119311307415701) (lf 119311307415701)) (node (lf 3522845) (lf 122060287705176) (lf 3522845) (lf 3522845))) (node (node (lf 10403111059) (lf 7379517379178834346028) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 1130534358420930582) (lf 12282388643) (lf 12282388643)) (node (lf 193520556769312) (lf 7453250294686092181516) (lf 193520556769312) (lf 193520556769312)) (lf 3227993)) (node (node (lf 120407194837147) (lf 1008906378532274230) (lf 120407194837147) (lf 120407194837147)) (node (lf 1597507) (lf 138003608846378) (lf 1597507) (lf 1597507)) (node (lf 7315742821) (lf 999890386807996438) (lf 7315742821) (lf 7315742821)) (lf 85771235573788)) (node (node (lf 1319057) (lf 1008916274808094792) (lf 1319057) (lf 1319057)) (node (lf 14564270217) (lf 5903624711100845686792) (lf 14564270217) (lf 14564270217)) (node (lf 1693419988264484952) (lf 7305703376888051138596) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 119856096297018)))) (node (node (node (node (lf 1335429) (lf 1035937872303685643) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 9150593983432754987092) (lf 1351717) (lf 1351717)) (node (lf 182526178574348) (lf 7305604282303086018568) (lf 182526178574348) (lf 182526178574348)) (node (lf 1126034063100707004) (lf 792724800862027814) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 774704907278172292) (lf 9150359765465805717532) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 130304007577765) (lf 1130493675819008012) (lf 130304007577765) (lf 130304007577765)) (node (lf 66526426865737) (lf 7305577262904345001996) (lf 66526426865737) (lf 66526426865737)) (lf 3506477)) (node (node (lf 47832447049751) (lf 8486403088396713525292) (lf 47832447049751) (lf 47832447049751)) (node (lf 105015642742935) (lf 1130496975696117792) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504007363) (lf 6272586620770541846548) (lf 15504007363) (lf 15504007363)) (lf 3539301)) (node (node (lf 121506840682645) (lf 109956934729786) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377182403) (lf 16846143672) (lf 125908377182403) (lf 125908377182403)) (node (lf 1958065) (lf 7305649328194964455450) (lf 1958065) (lf 1958065)) (lf 94567328596012))) (node (node (node (lf 4630585349) (lf 123151745466379) (lf 4630585349) (lf 4630585349)) (node (lf 6912663591) (lf 1117018059967332438) (lf 6912663591) (lf 6912663591)) (node (lf 16040845519) (lf 738665112659066888) (lf 16040845519) (lf 16040845519)) (node (lf 3211529) (lf 999917875672842278) (lf 3211529) (lf 3211529))) (node (node (lf 1695879) (lf 7822320292945868685340) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 1103472078591655956) (lf 4228243499) (lf 4228243499)) (node (lf 190221619183642) (lf 7231817308207136849932) (lf 190221619183642) (lf 190221619183642)) (lf 3506491)) (node (node (lf 14563860617) (lf 8412724198492798189612) (lf 14563860617) (lf 14563860617)) (node (lf 1414164371814629402) (lf 1130507971080994852) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 61029942616103) (lf 6494001592850987663380) (lf 61029942616103) (lf 61029942616103)) (lf 3408249)) (node (node (lf 4228112411) (lf 119853881704506) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 134703328591940) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2023635) (lf 972862188887408666) (lf 2023635) (lf 2023635)) (lf 1116987274916986924))) (node (node (node (lf 1105927) (lf 1117012562409111563) (lf 1105927) (lf 1105927)) (node (lf 7046832165) (lf 1117019159479009382) (lf 7046832165) (lf 7046832165)) (node (lf 14698569923) (lf 7305703361494888349704) (lf 14698569923) (lf 14698569923)) (node (lf 3162391) (lf 891809490222497840) (lf 3162391) (lf 3162391))) (node (node (lf 10805715081) (lf 8265123215508996046876) (lf 10805715081) (lf 10805715081)) (node (lf 1369121227842879504) (lf 1130493676490096662) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14832803997) (lf 7453223273088327909388) (lf 14832803997) (lf 14832803997)) (lf 3440973)) (node (node (lf 972878685320429704) (lf 900819986804178998) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12819308721) (lf 1130512369261789222) (lf 12819308721) (lf 12819308721)) (node (lf 66527500738633) (lf 7010456384819777716246) (lf 66527500738633) (lf 66527500738633)) (lf 3383707)) (node (node (lf 1297089471455674396) (lf 954873079279550536) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 48933166948361) (lf 138004683014254) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121147447) (lf 7969741127546529169444) (lf 8121147447) (lf 8121147447)) (lf 100064887128118))) (node (node (node (lf 352267) (lf 1117018061242564708) (lf 352267) (lf 352267)) (node (lf 95668988559498) (lf 1130512367248523272) (lf 95668988559498) (lf 95668988559498)) (node (lf 9002984002601856041108) (lf 999907978054778888) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277089) (lf 891817186803892286) (lf 3277089) (lf 3277089))) (node (node (lf 1220629) (lf 8412535047308448284716) (lf 1220629) (lf 1220629)) (node (lf 169328146415636) (lf 1130494776270176282) (lf 169328146415636) (lf 169328146415636)) (node (lf 123710025212065) (lf 7453277316283856453644) (lf 123710025212065) (lf 123710025212065)) (lf 3391835)) (node (node (lf 981871590655615114) (lf 8265123229802647207990) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 13356277955) (lf 138001058758704) (lf 13356277955) (lf 13356277955)) (node (lf 7315693613) (lf 792716004769005590) (lf 7315693613) (lf 7315693613)) (lf 954848892238331932)) (node (node (lf 2885984291) (lf 9150611991234194735176) (lf 2885984291) (lf 2885984291)) (node (lf 7181295691) (lf 7305577260705321746440) (lf 7181295691) (lf 7181295691)) (node (lf 136905708437720) (lf 882806693040783396) (lf 136905708437720) (lf 136905708437720)) (lf 126452897726522))))) (node (node (node (node (node (lf 548869) (lf 7114014731) (lf 548869) (lf 548869)) (node (lf 6644129827) (lf 1008922871206690900) (lf 6644129827) (lf 6644129827)) (node (lf 58829979607107) (lf 6051207670890045292552) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056411) (lf 999917875538624548) (lf 2056411) (lf 2056411))) (node (node (lf 1663115) (lf 136348502524010) (lf 1663115) (lf 1663115)) (node (lf 59926403964965) (lf 138003608567816) (lf 59926403964965) (lf 59926403964965)) (node (lf 12618104419557713788998) (lf 1071931485487693832) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3309863) (lf 972885278631592004) (lf 3309863) (lf 3309863))) (node (node (lf 5704425477) (lf 94563771826220) (lf 5704425477) (lf 5704425477)) (node (lf 34638307581975) (lf 1130507970409906202) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101304993) (lf 101164465848332) (lf 15101304993) (lf 15101304993)) (lf 3318163)) (node (node (lf 18143888236557) (lf 8412724203990356328502) (lf 18143888236557) (lf 18143888236557)) (node (lf 14161600707) (lf 134705074012208) (lf 14161600707) (lf 14161600707)) (node (lf 1957999) (lf 6051252716781923729434) (lf 1957999) (lf 1957999)) (lf 1026906486276390940))) (node (node (node (lf 1204363) (lf 981901273039798283) (lf 1204363) (lf 1204363)) (node (lf 6778363941) (lf 1117009263874359380) (lf 6778363941) (lf 6778363941)) (node (lf 7449731147) (lf 7305631303900850290696) (lf 7449731147) (lf 7449731147)) (node (lf 3162371) (lf 972878685722574886) (lf 3162371) (lf 3162371))) (node (node (lf 81605370723245044590002182) (lf 8043600157037493141532) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8707709976289488486564) (lf 1130507969470382092) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15101272277) (lf 8781316788803793485836) (lf 15101272277) (lf 15101272277)) (lf 3391797)) (node (node (lf 12282159251) (lf 8412670155297269645356) (lf 12282159251) (lf 12282159251)) (node (lf 9076653869361651925142) (lf 1130512368859136032) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13134568226422340206628) (lf 7969687075554907602964) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3506539)) (node (node (lf 6936696433977169445004) (lf 1117002666804314170) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1026937276696404162) (lf 1130512370872401982) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 974899) (lf 828755800259641370) (lf 974899) (lf 974899)) (lf 94567328825388))) (node (node (node (lf 9463472261) (lf 9329000534) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583015338118) (lf 1026940568922259546) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1646737) (lf 7453232278088559411208) (lf 1646737) (lf 1646737)) (node (lf 3244301) (lf 7453277332776530870314) (lf 3244301) (lf 3244301))) (node (node (lf 1187857) (lf 900805694495195164) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 1130507970007253012) (lf 11879702699) (lf 11879702699)) (node (lf 122610245001371) (lf 6125039685380314759180) (lf 122610245001371) (lf 122610245001371)) (lf 3350935)) (node (node (lf 12416360585) (lf 1035922479409578028) (lf 12416360585) (lf 12416360585)) (node (lf 1564735) (lf 134705073913892) (lf 1564735) (lf 1564735)) (node (lf 1108016365720846534) (lf 972878684514615316) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3539321)) (node (node (lf 14966595743) (lf 1117015860944044090) (lf 14966595743) (lf 14966595743)) (node (lf 8486430125394151096454) (lf 138001997692998) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859795) (lf 999890387479085088) (lf 1859795) (lf 1859795)) (lf 954863185889493046))) (node (node (node (lf 1122439) (lf 1035951066443415563) (lf 1122439) (lf 1122439)) (node (lf 58827026571307) (lf 1130491476527284232) (lf 58827026571307) (lf 58827026571307)) (node (lf 48933972254741) (lf 882806691161735176) (lf 48933972254741) (lf 48933972254741)) (node (lf 3326231) (lf 122058945527876) (lf 3326231) (lf 3326231))) (node (node (lf 1450129) (lf 8412724189696705167388) (lf 1450129) (lf 1450129)) (node (lf 11879686289) (lf 1130511268676403222) (lf 11879686289) (lf 11879686289)) (node (lf 1008928926708908190) (lf 828753600296828940) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3424597)) (node (node (lf 50031738724379) (lf 9150485880549023481910) (lf 50031738724379) (lf 50031738724379)) (node (lf 12685025441) (lf 137999850209318) (lf 12685025441) (lf 12685025441)) (node (lf 61030076801099) (lf 999887088273063958) (lf 61030076801099) (lf 61030076801099)) (lf 85771235328007)) (node (node (lf 10805829789) (lf 109958277021768) (lf 10805829789) (lf 10805829789)) (node (lf 119310502125765) (lf 6124949611188743929864) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798647) (lf 7305676355290286866468) (lf 7986798647) (lf 7986798647)) (lf 116553870163979)))) (node (node (node (node (lf 286739) (lf 136348770959418) (lf 286739) (lf 286739)) (node (lf 15235063971) (lf 1117009263874195540) (lf 15235063971) (lf 15235063971)) (node (lf 119860593516682) (lf 675614717875765256) (lf 119860593516682) (lf 119860593516682)) (node (lf 2056381) (lf 7453250308979743342630) (lf 2056381) (lf 2056381))) (node (node (lf 3020136461) (lf 774704901707366428) (lf 3020136461) (lf 3020136461)) (node (lf 11068532857727317475340) (lf 1103463281961631756) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 48934106603593) (lf 6051198665889813790732) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244331) (lf 999917877820325958) (lf 3244331) (lf 3244331))) (node (node (lf 117108525670547) (lf 94565114003500) (lf 117108525670547) (lf 117108525670547)) (node (lf 101717107957927) (lf 1130522264061280282) (lf 101717107957927) (lf 101717107957927)) (node (lf 6913040483) (lf 8781559983183671934988) (lf 6913040483) (lf 6913040483)) (lf 3490145)) (node (node (lf 1279038238836817932) (lf 8486529194683838267446) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1613893) (lf 1130534360165761072) (lf 1613893) (lf 1613893)) (node (lf 7449927759) (lf 7010483408616565243930) (lf 7449927759) (lf 7449927759)) (lf 85771235967004))) (node (node (node (lf 1597587) (lf 116555346771979) (lf 1597587) (lf 1597587)) (node (lf 125355869642914) (lf 1117012562409111638) (lf 125355869642914) (lf 125355869642914)) (node (lf 1827023) (lf 6272631650169745866760) (lf 1827023) (lf 1827023)) (node (lf 3227907) (lf 855775195645329446) (lf 3227907) (lf 3227907))) (node (node (lf 1433745) (lf 900805692213379100) (lf 1433745) (lf 1433745)) (node (lf 8707709976289488437388) (lf 138003608600588) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15101272265) (lf 828744804203675660) (lf 15101272265) (lf 15101272265)) (lf 3522869)) (node (node (lf 10134659209) (lf 1026915279752052780) (lf 10134659209) (lf 10134659209)) (node (lf 1515703) (lf 137999447556128) (lf 1515703) (lf 1515703)) (node (lf 1099008066820260036) (lf 828750302298767380) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3309935)) (node (node (lf 8117414155484147122316) (lf 1117009263874179130) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026937276696404100) (lf 134702925938750) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2023669) (lf 855785094605422618) (lf 2023669) (lf 2023669)) (lf 1026915279751708683))) (node (node (node (lf 10000375941) (lf 1026940571136852058) (lf 10000375941) (lf 10000375941)) (node (lf 3288653861) (lf 8486529217773582450784) (lf 3288653861) (lf 3288653861)) (node (lf 5839167571) (lf 6494019600652427411464) (lf 5839167571) (lf 5839167571)) (node (lf 3244303) (lf 122058140106794) (lf 3244303) (lf 3244303))) (node (node (lf 2214731785) (lf 9150539909450900865052) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 138003608666132) (lf 11745452199) (lf 11745452199)) (node (lf 9224362949183415074970) (lf 7231844329804901122060) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162439)) (node (node (lf 14563942537) (lf 981884780365168694) (lf 14563942537) (lf 14563942537)) (node (lf 11732412989545260630046) (lf 1130534359360454692) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1108016365720617126) (lf 891794097059708948) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3391869)) (node (node (lf 12819095703) (lf 126450951569466) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964805) (lf 1130534361910591562) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040053) (lf 891800694129475616) (lf 2040053) (lf 2040053)) (lf 1008906381149601846))) (node (node (node (lf 1122313) (lf 1117015861950873696) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 1130496974085505032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1531272257522401300) (lf 855758702970912776) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293467) (lf 1071965575314260038) (lf 3293467) (lf 3293467))) (node (node (lf 1812127763) (lf 1035913683316555804) (lf 1812127763) (lf 1812127763)) (node (lf 417827) (lf 138003608682518) (lf 417827) (lf 417827)) (node (lf 122610177917086) (lf 747674510937079820) (lf 122610177917086) (lf 122610177917086)) (lf 3408215)) (node (node (lf 85232590957989897477251082) (lf 8486457137089800208438) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 104466222547104) (lf 1130507971483648042) (lf 104466222547104) (lf 104466222547104)) (node (lf 13355929156955920744490) (lf 738672809240461334) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 819740903148535836)) (node (node (lf 15100813469) (lf 9150566955237920948296) (lf 15100813469) (lf 15100813469)) (node (lf 119310502125705) (lf 630578721601978376) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577781943) (lf 765702103586127908) (lf 16577781943) (lf 16577781943)) (lf 9328836666)))) (node (node (node (node (lf 1106053) (lf 981894675969933323) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 8412724220483030745172) (lf 12013887651) (lf 12013887651)) (node (lf 7315431437) (lf 6493947543058389352456) (lf 7315431437) (lf 7315431437)) (node (lf 1941725) (lf 7453277330577507614758) (lf 1941725) (lf 1941725))) (node (node (lf 702640716170477700) (lf 8043555121041219354652) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 95119232770189) (lf 1130488178260787212) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526426882121) (lf 828743704692031500) (lf 66526426882121) (lf 66526426882121)) (node (lf 3391789) (lf 122059347525706) (lf 3391789) (lf 3391789))) (node (node (lf 117108525670533) (lf 8043681230626878980140) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 1103472079396962336) (lf 135802102669479) (lf 135802102669479)) (node (lf 15504023779) (lf 999881590580625428) (lf 15504023779) (lf 15504023779)) (lf 3424613)) (node (node (lf 103914386186389) (lf 9150620988537844842550) (lf 103914386186389) (lf 103914386186389)) (node (lf 6778691653) (lf 138001998348358) (lf 6778691653) (lf 6778691653)) (node (lf 131407076245678) (lf 6125057707475405668378) (lf 131407076245678) (lf 131407076245678)) (lf 819749699241558060))) (node (node (node (lf 872488965) (lf 1117009265149542484) (lf 872488965) (lf 872488965)) (node (lf 125355869642884) (lf 1117015860944044118) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040714443) (lf 7305649318299359805448) (lf 16040714443) (lf 16040714443)) (node (lf 3318163) (lf 891803992664358950) (lf 3318163) (lf 3318163))) (node (node (lf 1695883) (lf 1035913683047759900) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 1103466581033435156) (lf 4228259887) (lf 4228259887)) (node (lf 1794139) (lf 6493947545257412608012) (lf 1794139) (lf 1794139)) (lf 3391803)) (node (node (lf 12416458903) (lf 8486484153190006341676) (lf 12416458903) (lf 12416458903)) (node (lf 34638576115739) (lf 1130496975964553252) (lf 34638576115739) (lf 34638576115739)) (node (lf 1099008066820014244) (lf 7969714097152671875092) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3424627)) (node (node (lf 2214846487) (lf 7114244154) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 1130514570298343492) (lf 56630687899719) (lf 56630687899719)) (node (lf 2007219) (lf 101165405372442) (lf 2007219) (lf 2007219)) (lf 94565113888779))) (node (node (node (lf 13221666949) (lf 119853881704459) (lf 13221666949) (lf 13221666949)) (node (lf 7046832167) (lf 1035953265735155812) (lf 7046832167) (lf 7046832167)) (node (lf 14698586323) (lf 765686710423339016) (lf 14698586323) (lf 14698586323)) (node (lf 3178773) (lf 882806693846089776) (lf 3178773) (lf 3178773))) (node (node (lf 10805715085) (lf 1035913683047989276) (lf 10805715085) (lf 10805715085)) (node (lf 16040452263) (lf 1130488178931875862) (lf 16040452263) (lf 16040452263)) (node (lf 14832853149) (lf 6272631652368769122316) (lf 14832853149) (lf 14832853149)) (lf 3342663)) (node (node (lf 972865490509791368) (lf 100062672142390) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12819341497) (lf 138001058676774) (lf 12819341497) (lf 12819341497)) (node (lf 7047274597) (lf 5903651740395191353366) (lf 7047274597) (lf 7047274597)) (lf 3506557)) (node (node (lf 1318945) (lf 8265096218100487585864) (lf 1318945) (lf 1318945)) (node (lf 48933166964745) (lf 1130534362850115672) (lf 48933166964745) (lf 48933166964745)) (node (lf 991351) (lf 7010510435711887654948) (lf 991351) (lf 991351)) (lf 100062672109575))) (node (node (node (lf 1138699) (lf 125353654567012) (lf 1138699) (lf 1138699)) (node (lf 783720904639398026) (lf 1103489669972656136) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510330671253) (lf 882780300735184904) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178785) (lf 118759604682840) (lf 3178785) (lf 3178785))) (node (node (lf 14161207443) (lf 7822239236948668891180) (lf 14161207443) (lf 14161207443)) (node (lf 12282388627) (lf 1103469879971020826) (lf 12282388627) (lf 12282388627)) (node (lf 23623114784) (lf 7969759128750899150860) (lf 23623114784) (lf 23623114784)) (lf 3277145)) (node (node (lf 120407060603027) (lf 1035927976699150390) (lf 120407060603027) (lf 120407060603027)) (node (lf 4765294659) (lf 138000118644778) (lf 4765294659) (lf 4765294659)) (node (lf 893035) (lf 7453250300183650320406) (lf 893035) (lf 893035)) (lf 900805696441352220)) (node (node (lf 1843361) (lf 9150593976835685220424) (lf 1843361) (lf 1843361)) (node (lf 972888033719779464) (lf 6124985639985762959368) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 206716307161192) (lf 7453277329477995986980) (lf 206716307161192) (lf 206716307161192)) (lf 123154631229498)))) (node (node (node (node (lf 1597573) (lf 109958276907019) (lf 1597573) (lf 1597573)) (node (lf 303139) (lf 8486529211176512684116) (lf 303139) (lf 303139)) (node (lf 1495254454881517580) (lf 7969687068957837836296) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 7986864191) (lf 855785095410728998) (lf 7986864191) (lf 7986864191))) (node (node (lf 253969) (lf 819740897981153308) (lf 253969) (lf 253969)) (node (lf 130304007577741) (lf 1130494775330652172) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526963769417) (lf 7453151215494289850380) (lf 66526963769417) (lf 66526963769417)) (lf 3522861)) (node (node (lf 10256632915856606773254) (lf 900814490588217388) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 135802505322647) (lf 1130500274231050272) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504007331) (lf 828747003763834900) (lf 15504007331) (lf 15504007331)) (lf 3359083)) (node (node (lf 103914654638221) (lf 981894675969933370) (lf 103914654638221) (lf 103914654638221)) (node (lf 125908377215173) (lf 16443179112) (lf 125908377215173) (lf 125908377215173)) (node (lf 1941681) (lf 6272640667264605274138) (lf 1941681) (lf 1941681)) (lf 900814492534374444))) (node (node (node (lf 1409392645) (lf 125353386082390) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 126450951569494) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 15101190345) (lf 6272640657369000624136) (lf 15101190345) (lf 15101190345)) (node (lf 3227913) (lf 972868785957175334) (lf 3227913) (lf 3227913))) (node (node (lf 1433759) (lf 900805693153017884) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 1130494775867523092) (lf 7449468971) (lf 7449468971)) (node (lf 190221619118106) (lf 7305604284502109274124) (lf 190221619118106) (lf 190221619118106)) (lf 3522875)) (node (node (lf 14564139159) (lf 1008900881645305900) (lf 14564139159) (lf 14564139159)) (node (lf 1414162721943142426) (lf 1103490771363348516) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731273252903) (lf 828753600833699860) (lf 57731273252903) (lf 57731273252903)) (lf 3424633)) (node (node (lf 4228112407) (lf 1117012562409111610) (lf 4228112407) (lf 4228112407)) (node (lf 98531217821732469624815622) (lf 1130514570432561222) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 2023603) (lf 6272631663363885400096) (lf 2023603) (lf 2023603)) (lf 100059450884107))) (node (node (node (lf 73735) (lf 1117012563684425818) (lf 73735) (lf 73735)) (node (lf 7046733833) (lf 1130480481410842632) (lf 7046733833) (lf 7046733833)) (node (lf 14698569875) (lf 7453277314084833198088) (lf 14698569875) (lf 14698569875)) (node (lf 3211543) (lf 999917876343930928) (lf 3211543) (lf 3211543))) (node (node (lf 11879456905) (lf 8412697168098940895260) (lf 11879456905) (lf 11879456905)) (node (lf 11879702701) (lf 1130494776001740822) (lf 11879702701) (lf 11879702701)) (node (lf 1008927827197329564) (lf 7969732107153134878732) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3457357)) (node (node (lf 972878685320413320) (lf 8265042165009354391606) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12819308705) (lf 1130514568285077542) (lf 12819308705) (lf 12819308705)) (node (lf 8121032805) (lf 7305604289999667413014) (lf 8121032805) (lf 8121032805)) (lf 3408255)) (node (node (lf 10625756950164884652048) (lf 9150539933640156676168) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 57729259970569) (lf 138004682096744) (lf 57729259970569) (lf 57729259970569)) (node (lf 974951) (lf 747687705076613156) (lf 974951) (lf 974951)) (lf 1116992772206690358))) (node (node (node (lf 614411) (lf 126450951569419) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 1130514566271811592) (lf 1417261) (lf 1417261)) (node (lf 9003002017000365523092) (lf 891787499989942280) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293473) (lf 7969885260326791331908) (lf 3293473) (lf 3293473))) (node (node (lf 46731190509587) (lf 8486322023603420708908) (lf 46731190509587) (lf 46731190509587)) (node (lf 20669825044) (lf 1103475377529241626) (lf 20669825044) (lf 20669825044)) (node (lf 15101321433) (lf 7969786150348663422988) (lf 15101321433) (lf 15101321433)) (lf 3440987)) (node (node (lf 981870491076804746) (lf 8412697182392592056374) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 13624713411) (lf 1130507971886301232) (lf 13624713411) (lf 13624713411)) (node (lf 892973) (lf 122058139942934) (lf 892973) (lf 892973)) (lf 85770967367708)) (node (node (lf 2886000675) (lf 1035937872572366920) (lf 2886000675) (lf 2886000675)) (node (lf 6107521091) (lf 7969660047360073564168) (lf 6107521091) (lf 6107521091)) (node (lf 136905708437688) (lf 891813892295540772) (lf 136905708437688) (lf 136905708437688)) (lf 126450682773515))))) (node (node (node (node (node (lf 155659) (lf 9329000506) (lf 155659) (lf 155659)) (node (lf 11208532131) (lf 1026937269984608340) (lf 11208532131) (lf 11208532131)) (node (lf 99740291233317385788735498) (lf 6493929528659879837704) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 3113068) (lf 972867686445547556) (lf 3113068) (lf 3113068))) (node (node (lf 1155085) (lf 136347495776267) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 134699302060040) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104419557713788950) (lf 5534689831825006821388) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3457321) (lf 122058944872516) (lf 3457321) (lf 3457321))) (node (node (lf 10182981046450943836164) (lf 981879282807029804) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11437512784544503578662) (lf 1130511268944838682) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101272225) (lf 7305793435686459179020) (lf 15101272225) (lf 15101272225)) (lf 3375457)) (node (node (lf 15944730714125) (lf 8486511180285328752694) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235342531) (lf 138003608895536) (lf 15235342531) (lf 15235342531)) (node (lf 7449960551) (lf 6125039693076896153626) (lf 7449960551) (lf 7449960551)) (lf 1035913685262712860))) (node (node (node (lf 1335435) (lf 1008922873824018516) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 1008926169741606998) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731143) (lf 999887087333539848) (lf 7449731143) (lf 7449731143)) (node (lf 3187075) (lf 122058140074022) (lf 3187075) (lf 3187075))) (node (node (lf 1187979) (lf 8486322014807327686684) (lf 1187979) (lf 1187979)) (node (lf 8707655931444491223180) (lf 1103490769752735756) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 136903762026697) (lf 5682272791614206427148) (lf 136903762026697) (lf 136903762026697)) (lf 3424565)) (node (node (lf 12282224791) (lf 954857686116761644) (lf 12282224791) (lf 12282224791)) (node (lf 9076626847213796245654) (lf 1130514567882424352) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 13134568224772871192612) (lf 6051252713483388846100) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3539307)) (node (node (lf 8117288054694580748428) (lf 981901273039798330) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 954873085387358340) (lf 1130514569895690302) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 811059) (lf 7305703371390492999706) (lf 811059) (lf 811059)) (lf 981879282806915083))) (node (node (node (lf 10000343173) (lf 136348502523990) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 9150612001129799385178) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1843345) (lf 7969741112153366380552) (lf 1843345) (lf 1843345)) (node (lf 3260685) (lf 7969786166841337839658) (lf 3260685) (lf 3260685))) (node (node (lf 1140957193) (lf 9150485866255372320796) (lf 1140957193) (lf 1140957193)) (node (lf 11879702695) (lf 1130512368053829652) (lf 11879702695) (lf 11879702695)) (node (lf 9224371956933029675210) (lf 6272613637970259607564) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3547567)) (node (node (lf 14563844233) (lf 9150620983040286703660) (lf 14563844233) (lf 14563844233)) (node (lf 4228341815) (lf 138003608797220) (lf 4228341815) (lf 4228341815)) (node (lf 1108016365720846502) (lf 101165002719252) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3187075)) (node (node (lf 10671579287) (lf 1035953265466703930) (lf 10671579287) (lf 10671579287)) (node (lf 1035937878814244998) (lf 1130534361642156102) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859763) (lf 747685506053357600) (lf 1859763) (lf 1859763)) (lf 100064618528822))) (node (node (node (lf 1237127) (lf 123154362876000) (lf 1237127) (lf 1237127)) (node (lf 32438613270563) (lf 1103472077786349576) (lf 32438613270563) (lf 32438613270563)) (node (lf 1531272257522516036) (lf 972878683709308936) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162395) (lf 107764488405060) (lf 3162395) (lf 3162395))) (node (node (lf 1204243) (lf 9150593952646429409308) (lf 1204243) (lf 1204243)) (node (lf 1450129) (lf 1130512368188047382) (lf 1450129) (lf 1450129)) (node (lf 123160269373598) (lf 7305658327697637818380) (lf 123160269373598) (lf 123160269373598)) (lf 3490133)) (node (node (lf 50031738740763) (lf 954863182332723254) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416589985) (lf 1130534359494672422) (lf 12416589985) (lf 12416589985)) (node (lf 61030076604459) (lf 6125057705276382412822) (lf 61030076604459) (lf 61030076604459)) (lf 100064886702087)) (node (node (lf 1319071) (lf 1117002666804428872) (lf 1319071) (lf 1319071)) (node (lf 110514274869385) (lf 6493884492663606050824) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986667575) (lf 7453250307880231714852) (lf 7986667575) (lf 7986667575)) (lf 116557561364538)))) (node (node (node (node (lf 548883) (lf 954873077803057159) (lf 548883) (lf 548883)) (node (lf 11476983971) (lf 8412697198885266473044) (lf 11476983971) (lf 11476983971)) (node (lf 119860392116362) (lf 5903651732698609958920) (lf 119860392116362) (lf 119860392116362)) (node (lf 2007277) (lf 765703203097755686) (lf 2007277) (lf 2007277))) (node (node (lf 80999653353768227677749252) (lf 7379472334386467536924) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068532859376786243596) (lf 1130484879725854732) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 66526426882133) (lf 6124985642184786214924) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260715) (lf 972886378143219782) (lf 3260715) (lf 3260715))) (node (node (lf 10537312389) (lf 1116987273641410604) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091751) (lf 138003608715290) (lf 105015777091751) (lf 105015777091751)) (node (lf 7181475939) (lf 999917873928011788) (lf 7181475939) (lf 7181475939)) (lf 3514795)) (node (node (lf 88521223397525) (lf 1026920777712959542) (lf 88521223397525) (lf 88521223397525)) (node (lf 5704851525) (lf 138001461477438) (lf 5704851525) (lf 5704851525)) (node (lf 13503516619794991923246) (lf 7231844337501482516506) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1116978478555529244))) (node (node (node (lf 1597603) (lf 116557561544788) (lf 1597603) (lf 1597603)) (node (lf 1026915284114751620) (lf 1026943867054456918) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1958095) (lf 6493992579054663139336) (lf 1958095) (lf 1958095)) (node (lf 3260675) (lf 7453376409769309945894) (lf 3260675) (lf 3260675))) (node (node (lf 1695889) (lf 85767678803996) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 137998105378828) (lf 1433647) (lf 1433647)) (node (lf 16711950553) (lf 6051225687487578062860) (lf 16711950553) (lf 16711950553)) (lf 3359031)) (node (node (lf 12416376981) (lf 1035922479141011500) (lf 12416376981) (lf 12416376981)) (node (lf 16711622839) (lf 1130534359092019232) (lf 16711622839) (lf 16711622839)) (node (lf 1099008066820260004) (lf 7010483405318030360596) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3482023)) (node (node (lf 8117414157133615890572) (lf 119852807929914) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630279) (lf 138001460822078) (lf 1630279) (lf 1630279)) (node (lf 2056437) (lf 891813891624452122) (lf 2056437) (lf 2056437)) (lf 1026915282369413164))) (node (node (node (lf 11074117765) (lf 1035947770123173978) (lf 11074117765) (lf 11074117765)) (node (lf 2617548809) (lf 9150612004428334268512) (lf 2617548809) (lf 2617548809)) (node (lf 6107603027) (lf 7305676339897124077576) (lf 6107603027) (lf 6107603027)) (node (lf 3260687) (lf 7453340383171314171946) (lf 3260687) (lf 3260687))) (node (node (lf 3288473609) (lf 981870486714236956) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 134700107366420) (lf 12819226795) (lf 12819226795)) (node (lf 9224371956382669815962) (lf 7305631306099873546252) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3227975)) (node (node (lf 14564139169) (lf 1008906378532044854) (lf 14564139169) (lf 14564139169)) (node (lf 12819292335) (lf 1130496976098770982) (lf 12819292335) (lf 12819292335)) (node (lf 9076870067985174806694) (lf 999917874464882708) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3416479)) (node (node (lf 14966579351) (lf 1117019159478976570) (lf 14966579351) (lf 14966579351)) (node (lf 57729259987013) (lf 134705074339928) (lf 57729259987013) (lf 57729259987013)) (node (lf 2007269) (lf 6272640672762163413028) (lf 2007269) (lf 2007269)) (lf 1008906381418037302))) (node (node (node (lf 9740205138888510980100) (lf 1117015862219309152) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 90068884478223274941366282) (lf 1130500272620437512) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117112149942421) (lf 7305793433487435923464) (lf 117112149942421) (lf 117112149942421)) (node (lf 3391773) (lf 122059348181066) (lf 3391773) (lf 3391773))) (node (node (lf 10134659219) (lf 9150620974244193681436) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 134700241584150) (lf 3959873587) (lf 3959873587)) (node (lf 1843297) (lf 828755799320117260) (lf 1843297) (lf 1843297)) (lf 3424599)) (node (node (lf 85232590957989897410068490) (lf 954863183674900534) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104465954111648) (lf 1130512369530224682) (lf 104465954111648) (lf 104465954111648)) (node (lf 13355938164155175485482) (lf 828753600967917590) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 819740903416971292)) (node (node (lf 10805813393) (lf 8412724213885960978504) (lf 10805813393) (lf 10805813393)) (node (lf 14564270277) (lf 5534689829625983565832) (lf 14564270277) (lf 14564270277)) (node (lf 136356019617974) (lf 828759099465662500) (lf 136356019617974) (lf 136356019617974)) (lf 119855827861562)))) (node (node (node (node (lf 1138821) (lf 1008916276754251848) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 8486511196778003169364) (lf 15235113123) (lf 15235113123)) (node (lf 182526178574404) (lf 828747002958528520) (lf 182526178574404) (lf 182526178574404)) (node (lf 1941693) (lf 7969786164642314584102) (lf 1941693) (lf 1941693))) (node (node (lf 774698310208405636) (lf 8412490002516081475612) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511141) (lf 1130491476795719692) (lf 103915728511141) (lf 103915728511141)) (node (lf 53332287332425) (lf 7010429357724455305228) (lf 53332287332425) (lf 53332287332425)) (node (lf 3440941) (lf 1071967769371410506) (lf 3440941) (lf 3440941))) (node (node (lf 954848892909928580) (lf 8265042159511796252716) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642841239) (lf 1130493677161185312) (lf 105015642841239) (lf 105015642841239)) (node (lf 15369789635) (lf 6051225691885624573972) (lf 15369789635) (lf 15369789635)) (lf 3457381)) (node (node (lf 88521223348365) (lf 1116992771199942710) (lf 88521223348365) (lf 88521223348365)) (node (lf 97926681115941660810297348) (lf 138002266783818) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958125) (lf 6272631660065350516762) (lf 1958125) (lf 1958125)) (lf 819749699509993516))) (node (node (node (lf 1409359877) (lf 119852807929867) (lf 1409359877) (lf 1409359877)) (node (lf 1368103) (lf 1035953265466703958) (lf 1368103) (lf 1368103)) (node (lf 14966972615) (lf 7453223270889304653832) (lf 14966972615) (lf 14966972615)) (node (lf 3383707) (lf 909818391173873702) (lf 3383707) (lf 3383707))) (node (node (lf 1302663) (lf 85769020981276) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 1130488178797658132) (lf 7449485359) (lf 7449485359)) (node (lf 50033349713947) (lf 828747003226963980) (lf 50033349713947) (lf 50033349713947)) (lf 3440955)) (node (node (lf 14563942551) (lf 981879283881033772) (lf 14563942551) (lf 14563942551)) (node (lf 34638576050203) (lf 134702523777060) (lf 34638576050203) (lf 34638576050203)) (node (lf 1892455) (lf 999887088138846228) (lf 1892455) (lf 1892455)) (lf 3252619)) (node (node (lf 4228128799) (lf 136347495612474) (lf 4228128799) (lf 4228128799)) (node (lf 56630687948871) (lf 1103500669115629636) (lf 56630687948871) (lf 56630687948871)) (node (lf 2056439) (lf 7969849208440028119066) (lf 2056439) (lf 2056439)) (lf 94567328989228))) (node (node (node (lf 13221798021) (lf 119856096428122) (lf 13221798021) (lf 13221798021)) (node (lf 7046750217) (lf 9150621013826612281444) (lf 7046750217) (lf 7046750217)) (node (lf 14295916739) (lf 828759097586614280) (lf 14295916739) (lf 14295916739)) (node (lf 3195157) (lf 101166881767472) (lf 3195157) (lf 3195157))) (node (node (lf 11879456909) (lf 85769021210652) (lf 11879456909) (lf 11879456909)) (node (lf 16040583343) (lf 1130491477466808342) (lf 16040583343) (lf 16040583343)) (node (lf 15101305045) (lf 828752500785184780) (lf 15101305045) (lf 15101305045)) (lf 3457353)) (node (node (lf 972878685320429716) (lf 1116992771199549494) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12819341489) (lf 1130507971215212582) (lf 12819341489) (lf 12819341489)) (node (lf 8121032807) (lf 6051225692985136201750) (lf 8121032807) (lf 8121032807)) (lf 3539325)) (node (node (lf 1297054836638056464) (lf 8412670170690432434248) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 57729259986953) (lf 16443490408) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121147495) (lf 7305658340891777351716) (lf 8121147495) (lf 8121147495)) (lf 100064618692662))) (node (node (node (lf 106507) (lf 1117018060974129252) (lf 106507) (lf 106507)) (node (lf 95669055742090) (lf 1130511267736879112) (lf 95669055742090) (lf 95669055742090)) (node (lf 9003002018649834406084) (lf 7453376393276635529224) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211553) (lf 14899675240) (lf 3211553) (lf 3211553))) (node (node (lf 14161240211) (lf 819749695953223724) (lf 14161240211) (lf 14161240211)) (node (lf 20669939748) (lf 1130491477735243802) (lf 20669939748) (lf 20669939748)) (node (lf 193520556769312) (lf 828759097855049740) (lf 193520556769312) (lf 193520556769312)) (lf 3342681)) (node (node (lf 711654513434574986) (lf 100062672371766) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5033730115) (lf 1130534359763107882) (lf 5033730115) (lf 5033730115)) (node (lf 7315742765) (lf 7305703369191469744150) (lf 7315742765) (lf 7315742765)) (lf 900805696709787676)) (node (node (lf 1335331) (lf 8486529204579442917448) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 6493920521460625080328) (lf 1663051) (lf 1663051)) (node (lf 206716307161176) (lf 7969786163542802956324) (lf 206716307161176) (lf 206716307161176)) (lf 125351036928011)))) (node (node (node (node (lf 1204359) (lf 1117002667811340360) (lf 1204359) (lf 1204359)) (node (lf 368677) (lf 1026937270387376212) (lf 368677) (lf 368677)) (node (lf 182526178525196) (lf 693629116385280008) (lf 182526178525196) (lf 182526178525196)) (node (lf 25636552814) (lf 882806693175001126) (lf 25636552814) (lf 25636552814))) (node (node (lf 385041) (lf 7379517370382741323804) (lf 385041) (lf 385041)) (node (lf 103915460010125) (lf 1130496974353940492) (lf 103915460010125) (lf 103915460010125)) (node (lf 12691792317210438565960) (lf 7969660049559096819724) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3211569)) (node (node (lf 10256777031044682629126) (lf 9150485875051465343020) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 135801968320663) (lf 138001058627616) (lf 135801968320663) (lf 135801968320663)) (node (lf 1876069) (lf 7010456383720266088468) (lf 1876069) (lf 1876069)) (lf 3391851)) (node (node (lf 121506840682637) (lf 1008916274136809530) (lf 121506840682637) (lf 121506840682637)) (node (lf 117111478853765) (lf 16845832296) (lf 117111478853765) (lf 117111478853765)) (node (lf 15973843120) (lf 828753601236353050) (lf 15973843120) (lf 15973843120)) (lf 954857684640038923))) (node (node (node (lf 2483134469) (lf 126452897726550) (lf 2483134469) (lf 2483134469)) (node (lf 127005875298467) (lf 1117019159478976598) (lf 127005875298467) (lf 127005875298467)) (node (lf 1695945) (lf 6494001586253917896712) (lf 1695945) (lf 1695945)) (node (lf 3260681) (lf 122056931606566) (lf 3260681) (lf 3260681))) (node (node (lf 1695903) (lf 8043681221830785957916) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 1130496974890811412) (lf 4228243495) (lf 4228243495)) (node (lf 1558295504352788506) (lf 7453178237092054122508) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244351)) (node (node (lf 10805747849) (lf 9150593961442522431532) (lf 10805747849) (lf 10805747849)) (node (lf 1548461) (lf 1130512369127571492) (lf 1548461) (lf 1548461)) (node (lf 61029808136231) (lf 999890386673778708) (lf 61029808136231) (lf 61029808136231)) (lf 3449251)) (node (node (lf 10805829787) (lf 1026943867054456890) (lf 10805829787) (lf 10805829787)) (node (lf 98531217821735768226848774) (lf 1103500669249847366) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 2056419) (lf 6494001599448057430048) (lf 2056419) (lf 2056419)) (lf 100064886734902))) (node (node (node (lf 188423) (lf 1026943869403299936) (lf 188423) (lf 188423)) (node (lf 7046832137) (lf 1130484879457419272) (lf 7046832137) (lf 7046832137)) (node (lf 981901281160872082) (lf 7969786148149640167432) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3227927) (lf 972874283515314224) (lf 3227927) (lf 3227927))) (node (node (lf 1187977) (lf 8486484144393913319452) (lf 1187977) (lf 1187977)) (node (lf 1450159) (lf 1130496975025029142) (lf 1450159) (lf 1450159)) (node (lf 123710025195727) (lf 999889286625263628) (lf 123710025195727) (lf 123710025195727)) (lf 3490125)) (node (node (lf 1269787) (lf 8412616117599299239990) (lf 1269787) (lf 1269787)) (node (lf 12819243169) (lf 1103500667102363686) (lf 12819243169) (lf 12819243169)) (node (lf 7047258185) (lf 7969687076654419230742) (lf 7047258185) (lf 7047258185)) (lf 3441023)) (node (node (lf 1297089471455674384) (lf 1008916274136924232) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 57730333745161) (lf 5460866824533992112136) (lf 57730333745161) (lf 57730333745161)) (node (lf 974935) (lf 6494019616045590200356) (lf 974935) (lf 974935)) (lf 1116992772475125814))) (node (node (node (lf 1155211) (lf 126453166194790) (lf 1155211) (lf 1155211)) (node (lf 26941055131685) (lf 1103500665089097736) (lf 26941055131685) (lf 26941055131685)) (node (lf 9003002018649834291348) (lf 8781541966586139164680) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211559) (lf 999907982081310788) (lf 3211559) (lf 3211559))) (node (node (lf 5704425491) (lf 819749697295401004) (lf 5704425491) (lf 5704425491)) (node (lf 1499191) (lf 1130496975293464602) (lf 1499191) (lf 1499191)) (node (lf 123710025179297) (lf 792710507210866700) (lf 123710025179297) (lf 123710025179297)) (lf 3473755)) (node (node (lf 981871590588432522) (lf 8486484158687564480566) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14161584323) (lf 1130512369932877872) (lf 14161584323) (lf 14161584323)) (node (lf 1941733) (lf 999907978994302998) (lf 1941733) (lf 1941733)) (lf 85771235803164)) (node (node (lf 3422871587) (lf 9150620998433449492552) (lf 3422871587) (lf 3422871587)) (node (lf 7181262915) (lf 999880490263674888) (lf 7181262915) (lf 7181262915)) (node (lf 1121531563521802424) (lf 972878685588357156) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 126453166161978))))))
set_option maxRecDepth 524288 in
private def p28690 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ea602780929f4f1d243454fa5886e3e3a7d1c60d0c1604cc7d0c12d03513e7e306860b008a011c0d64f9388523e4a7cec425084e2ef27cdc64d01493e6639b86ce9f2f01840318b5a9f2b07dc13d4f9380fe3e46302840c9f1f18142764f8d9e620b3c7c5c02b04f53e26167827a9f07064458e4f798c0a10942138b811dc62dfa7a0c0811e813d1e7718bc08c573d1c7b18f450bf618ac5b585fb1e8e18ac30683711ef217ec7a3862b1ec60b4c0e1835306362a8c57080691f0606e402f80cb05020af403d8f8901c6030c21086a09f1302143db8567172d3e0e58181eb1ead3de62fd8f470c562dea7b9c0850852030a315cf631e8a0b4c0348605061e0d741a98243016202fc0d881d1005e07dc10384111ee62e1c02f8b73179218ac13f828115353d1e16980691e8e081c7bc8f8303a22e6a318c63101493e1e39b865e9f0b197c39b864c8c6318c43274b9f973e29c27c1c2d31ece3d1c103807f00d2030c1228f818b7e16dc2158544973f097c5cf46a1814a194416d86358c6a1a827bfc56715d13df603c807b15fd3dd6027822a9e8f3d1c7ba4f778e8e196a7bac2d306a60c3c7bb80451ee93cfe0528f3f0c713d1e1698f4703a201a47bc8b9a9ef70b4c0348f79861e090a315c2bd00f610942b3826f0d1618ac32580a501a22caa7bbc60d0c120b4c03f8f71054a0d4c1878f6706e207ac0494f7596722dec12c8a709ee707440e68aec9e8f183430482d300fe3dc41528f469ecf183406a83709e8f006c790c07f01b2025a2fdc60d0c1217ec7b3807f1e423d0c1698f47054a3dc6107827a9edf088c5174f439e422d345b3825117b918c6318866102393c867908f429edb01fc04a4f49837204720c8c1911ead3d0e7a18f49165d3d0e7a181d51ece17ec14c860d1ed70d4c19683709ed31d243344f678bf63d1c7b1c60d0c120aa41568083059e3d8a7b2c2ad1ec7082413d46cd8e8e1b327b0c7490c9517ee2fd8ba09ebf1834305807f010206ac3c682690ee53d7606184211eb7075c0528f599e7e19d27abc6051ea702040bd4ad395a6061403f8ab09e9b18341a982c906e13c8e2e185b700ce01a41938f228bf70d742fd835b171917ee7a28b770bf609fc5a6828115623d347a98a8b1e420d4c1878f5584a62d9a7a9c04f00fe183430580d30456024c015814503523d460e48f309e9b02b40598f4516ee17ec1648b8d04fe2d341408ab1009e024c1698b67017a013c115802b1e623d34129814515153d3e330872b0d053d36306860b0352052c1298a8a9e97196c3a386388bf72e841ad8b8d1e4217ec1168b4d049a2d9c7a5830f06a53d2e2fd82d305922d9c5c6824d045a2d327a4c35d17413d1e1ad8ba09e8b020c7a246858c6a1a1238fc74f0e3d3d063028f409e8b0b3c13b422d845a006c11a4f438c0a03042768bda9e8303cc0bf4f3f8e8e1922569c181030606145698ab11e7b01340494f3b978e3b8c5e64f23816e02e41a945fb8c1217ec164859e8bf717ec7914f2b815602b41a94f2980d23c9e1698f25840e090a5eac06905a6081c12249159d5e17ca2fdc5fb0c1218142df85af0a5e14b45ea83ef08122454792891c97ab015c79d8bdd0b7e16dc1eb8bc7078a3ca42a345fb8c1216fc2db85af17aa3c9c795852f0a5a17ec5ee8057123e0f7c79dcecb15153ce6035837b078d3cde00e8f35805e08aa799c04b1d9518de3ac86370e971d2c3034f2b8c1218142df85b70b5e14b42fd8399129224e43dd840f1e493c9e7938f2a9e631814797c08102fd3cae7948bd50b7e16dc5798bdd0a8e1814795848117b62f1c0e88f2d886e13b2795c557125d3ace2ea8eb29e530c3c5d04f2786222e82792c40117993c8e1a98f2183a22f6a77ecefd0d65084610882130b953c7e2e683330bf93c762e684a70bf53c6e2e8861a9e3317543114f178e763c563a786a49e2717ac788c5cd066217f2787c5e3076a1212782c60709ea3c143a64f0d8bd6173419785fe841b08340184f0b8bc2188a784c75b0d5d3c1e27886e31e0b1d3c3844f03822206a2780c49312593bfe3ac8efd8eb61a8a76ac2f90d4f181c76a86a68e6b1cd42d546e58e7e1b9237cc75b0df13bee2e685fa8dc3121437086eb8eb61baa77cc73f0d4d3bde17382df01853bd61a0861a9de70b3413a4ef18be63bbe2788eed8e7a1cfc3854eeb8b9e14b430a84769dd31234773c44d08cd3b9600c802d074d3b8e042843107061042770c33f0c353b7e03583c29dbb1cac3304edb816a02ec0184ed98a523b5e30387151dab1cfc3a8420d841608342e54ed380d610c41e14ed18876030a68acd4f1a2a12046a546018bd21802767c02d022d180e2e686029d9b019406e807289cf13e430d4409810a0df420443c5885601ac1f1837b0789138e27380bf09c53b2e03280df1d930fc40394ec7838a140421684e89d8b019421583eb0789102621484089d8710ac1f583c29d8310042ba84b91d7f181c37c8ebd8eb61d2a75dc5f50a4a1cec389c74f0e253ae61458eb78c0e1a6439787529d6b100425f4eb38bea3ac63108eaf8e723ab63ad87589d5703dc0bc4ea98b8a16ec2a5854505aa090a753c561093a17e2752c5db0bed3a8e22b845900613a862d282f69d3f114425c4e9b89223a6a74ece9d12b612744b94e9d892612544ae42618476098274dc3b507c1) (ReplayFast.packedGroup 6 0xd241a58a648d1f00640228661835e05f21a5cab90c1616bc2e0833302a2265c23c8b2912de119424d8b2307e2258a1a4c0e90c1a12b41a2836b06020d2c1a487d90faa128c036811d06660554330899709121cac17585d50bee1a3c39d874f0d4a1ad417b833d043a087c13744a3895a0c0430284a3010203c40be8f31031e072c306834506d604441998149068e1abe4b7899712ee123c5e844a3895a0d1430684a306d205041b644a3895a0d141818a6301f60c043578b030666128a357c3470fad128e18084a3132e0bac17c86ad0d8e1d14814825d04ae2be45bd8afa89470c041a384ac8607183409f814506d50c06256834506060c0456a84a30c1a04bc095836a89470c043028ab7161e138c30585af0b82128c4d584a508f1128e306860b03ea06a408188b686030c0c40384ad068a18343028f41060222dc0bd817d015606fc00c80f106da2b5c559818915220b8c04943019e820c0c18080f11e620c2e0e58aec86030c0c7a089550bc2182c2d785c1060211e41858f7113a10c2e30284a309c62bb2180cf4106062acc4aa85e1095a26ac185830115c207ac19989d10d5e122424d846502aa268c1f88ae48d5f2bac2fb81510e7629843a7824f1f690c2e4d5830312aa1784174830b15c21abc199875b13a21ce47a685f6860725542f088070c0a26ec256834506063b2419989d11ee226ac2278f4d1e4e17da7b8c6051376182c2d785c108f212244da85f708a23c9e39d86fb09753b2630686051606406c1b54303895a201c1a2860d0c0a0c0c4e8833316063ffc1b54303895a255418283030bc2200c40383450c1a18147938f4d135604440858ec902fa1ab45818afb0d8e05140a0874514c60db48148b7b04ba2be27a6c48f13693c9e2fb873b0e9e1a94764c0fb05f12dee1638f24911b3bb427944ada03e223480c8b050c0a201c08c8b7b158a40940bf801902f6200c306860b0b5e17042568ba908f226ac2328ba31e4e270c0f681af02aa034c7644f27891626d2256c605171e12b42718baa895b12bc25689d1134615847b84b7b81e24094798488da03e200c403888d1e4e07241a982d3059240b47a68b5516f6093459c502da03e25544038803111a3c9c0e4835305920b5c16985bf0b6e189c11d90178a8e27327b8c33320562742793c6050c1a182c2d785c116062adc1ae81a9116e040c4d58479094a405a446c60d0c123f4c581835b16023c9c57c821f049a223457d82a505a63dc2793cfd306b62c047938afb04a60514531502ba0521d663ac87389f970bac10f8fcaa03f407c175833b0d7a1b1c3b1900712ed40a62ea85f49e9b3d34581902783860d7c7a88191005600647b1822a9e9b3d340e48b02a04b072c5d55023810218140bf817b0c1a182c015801901e208ac14c81ae8c4f189c5a850218eba1bee3a786faa03f3c2c3ae874f0d6a3ff280ec5850b3d406e0df81eb02f51cf639f873c8ca319440525019960a3d04571501789c62c3a80ac42d09d92b8657090139e822c0a808c6f10e1e1d82371c74f0dc5403e17582f8a01b10445d3500b84f62db2804c35b1605401e2ef8622a00b0bac17b5003974e10945d8500183920d4a7ffc1bf01e205fa341c68315a93d060e38f409ffb0bbc1a3833a9ff70bac19d47598eb61d6478c46578cae1d2431d4ff995fe159c5854ff7911a183416c837117363fd63028ec69fe710bc0614ff185620acc5a74311839a0c441a94fed84b22cc27e9c0f11ea1223616c8fd30c4e0b5c1ae83450c1a182c1998feb0392074444681a9021e051416c86271fda3fc412c8a889fe32d9416b8feb016e0c3c121820716953fb612d825f14d629a477fc207045522362c28fed111a226c1758eb30baa096c3108eff05ed3fb605580b11fda3cf45568b0f030a2caa7f7c25f16213cf605580b11e793fb604c8fe59fca3fb4547818315293fb60c48185156d3f9655c8af7030e2a5a7e9c3450c1a182c7e9858505ae0d747f2814506663fac0e481a91fde16141a28605049a3fb449c890f02ca3f9a7f7c89b1fdb09547594feb865a0d4a7f4cb27036a2ba27f3c2eb1f953f96129825515113ee67dc8ad503662b5a7f1c1b1163606cc0da8aff1e822b7a341c11d01da03a455b458d80c2193c34180a50b1a08f2344c7470d113f4e16c8fb695373f4c54d8a9e9fc307442764fdf8c0a2dc47718b6e9fbb07f429f823c9fb71cdc3404fd9823a2b7a7ebc0cf019629727e9c28705022cd27e7c6791f1b1cdc31e4f5b8c0a29f47718a7a8c4f17ec15b862b1faa3f3c7c68627039a3d041ae8afb163206cc09c812f14d62af402e81831eb5189e3158f8d1f9e181456e8627036a3f4c58c4f8d80ea01e403d8afb169e07247c64fcf81a23f3c58c46278c562b7402f85fb1faa0adc05286490c4e19d47eb835d16313f5e30281df09de138c5b14fd58c0a10942138b5d1dc62d6a7e9cec716c53f4602f80a51f0a048a7e7c0cf029629aa7e6c60509da2d8a7e5c2f71dfa0cea359c75b0d653f2629d853f17893f1e05f83529f8b18147e1c08508193f0606880cf14c93efe17b8fbd9e2e17d27ddc07f012d3ee60da81b915ed3ede304859e953709fc54d4fb58d4a0bda7d9c5c30b6e070c1ae832706a53ec65ae853f1779190e3a486429d7b16ac3038ebd0e613ebe31b86229f5b18dc78c4fab81b2)) (q (ReplayFast.packedGroup 6 0x419e7718bc8a01b00cc80d8b6d06163df405f80b100ba181401c81fb002609bc1b9856720193e767ce8bc708462f3282fcbab039e2b8a829c64901492dd680d825f16e92d2e0ea8b4b03a218340ea836ca083097c5e5500b84be2eba792d039056a2db25a5c033061601b45a58b9f1e4a0c4c18781d2806700cc5b18033201540fe067859b16393fb67f682c105862d5a7f6cb67057e2ec27a3c425084e16367a38bc8806700cc0e78add04ae2bc2019c0331fda163482f503d8c0a109421390408b1b0c2c12b8b1104ae093c1298305057e06c405f80bd00ba01e48338b1d207a40fc0fe8337069a1afc36087370e561a042c6823d20a62cba833c1c5201541962b38b6ca0bf02f408c803320c2417a831c2e31e8941860e281d116411cce3a787330b55417e5d58fb31655402e12b8bd8a01309f41364fed80662c640e28b62806700cc0e88b6303a22cd48224b6184ae2e2a59ac1d10cb70d6c5cd4647a0122c02019c0cd061606c402e80330c8e094c59a8b0516fa03b47c08ab30cb606040c287470d222a9431c806f094600e459d4b35836200cc32381d5017a02c402e860d057e093c12b8b6104ee3fb40768f811566197c0c081850e6e1afc1b6834d066e2a7c2518b349fdb0c2c5884b6183aa183455ec2e306d9191e01981d502320c2c0e981b1017a017457d8b5701da3e043238ab30cbe2a740c081830e6e2af435f8f3d1fda2d3c15d8337069900ce0ea81190616074c06681b1017a01740198afb16ae01e40768b550c8e2a74805818103062af479e827d1fda2d3c15d833720be128c5988149007207ec5b0826d0d1a1a2c39b87490c7a197c33b806f023e12440ef505f96a2097c5b24feda05e0a547f6500b8c8e2a741858afb019a06c405e80b1012e0cdc5a7827b205e08247f6cfed16a1191e1858afb00f203340d880bd016206140eb80970cf60cdc3958b4f0c8e09dc13e8035011d025e076807920b605a2019c1d5061603340d880bf017a02dc02e860d0c160c145828ba900f203b40198181035206ac0eb804d06da19e433d902f0e6e1cac5b6862d0c7a197c32782b9023e029404b806f00260f2c1d8837307862e9204bc0ab016200e404b8b3a80670c14348830b03aa04640e986050066138c277900a806702ac0588033006a0254552500b86162c1406681b100ba01bc31e87370cf2417c0ec4ba9817a02c40fb81fd20151a460ea81190616074c30283cb0d222e8c1ed8ba909fa138a348c30b160a03b40ea811903a603340d880bf01560174348811f0cb61d1c33a905f03b213bc224505f815602c482ec183030a2b1482c8aa48d2302fc05b860509c613f45d484810d222e9282dc6050cd21d2433b89ab9356076282cc04d0129414e29b8594969b2ddc1488b4ca08716545c64f91817e02c47c8430b8396410c1858b62a0730aec1588b7c8617406c829830b037e072c0e481b100ba2eac5958b73019a01ec15d9059014a192432687470e6e19d432f9038a0b3406c0e58b7300f602fc058860520ae2f247718411178200b41be842702fa2ee45ed818100760f447c98aad0b363ea41408b86a0af02fc05e8423084a2f045ed90558a861652829c1cb05fe410c5b18f25168e09745ec50518ace2f22827c05d00760f74037504d85862dda825cb3504ba2dd2792c0bd016e3c92824c543167e09745e24b4b84b2097c5a550478a6e0912822c253170d410e12b81cb17b141065938ee3164940fe58d8291162d40f60668b2ca07306c4058805d0c0a04740eb80e7207140ee12b8bae9eb302947ac81de86173d041855039830205f281bc2c920013d8600980a51ec218a281ad03516250a461048290a06b0cdc5bb503388222e02816c1bb00f240b2818c20905511b5636286d4a05f01fc1498276a05b0d340b486c30e0a19b2812c04f052a408e104822aa03f192c052501b81060c02551c181030a128c551429181060a4413c4fff85aa167a7f7c2e305513dee1038f7a9dff014c77f4fb5866e05a27d4c05d018e023c0378f8d0c893e06076811c9ee3114425d4f4d81c23d325bdc06916f53d360df8f31003e00ac7a080810b8616dc1af832b058e030c1228f278b223e02764c74f1f692ca679880f1035d2bae2568aeb16470204302901a95d705ec256806d065a2ae2572c5bf0b5e18242974ab99e82170c2db81531fa60c9255bc75d0d6b1d3c35a4ab380ba03340da81d7023a2a467c386788fab3fbc580443d8c0a138c21e84ec8d5f01ac215869186f60f0a256c17b065a2c0a251c07f01ae0a647d4434b86be2c021a4c1eb03510c0610782cd04f5076e57d8253160105ee18084ad068e18341a581d50c16128c0bd81a9156e12b41a2836b0b5e1704454810312de11e409e815115aa0d24531417b8d5e072c79880e7010218140bd8181095a0c041a58691068e1f540db811d0cb61d1c33a81db135713bc27146af895a0c04251834b0d220d1c7a0860d068a07541b5860b0b5e17045668349150a0ccc0a884790d5d1a461a38f4103aa1a44185860d068a0754811836c8d233d04306834506da2b6c10f82e311fd18ce34880130e0a18ca04bc299012d1f6616382428faf17d4352c6070e761d3c3a646878d521cbc343434b895a0c041a386050fb60d2c0f581e702f63b1c587434b894612b41a2860d06d62bdc55c8f4115ae) (ReplayFast.packedGroup 6 0x2f405f8161159217ec15e820506b62daa1b9cac5006608140b08f9101460c2c80d8f7d0362017405289ab06b617ec5ca8ad30c0a3b8c185803320363df40d8805d014a192c3a486d90c921d1c31c80a306e6101c5cb4373817e02dc02e8373000a0f0c1e5806e972b05845ca4ad38066406c5b549ab8c961d2436c868b0cd23df40d88605135605b40b5800f16e60cdc5d28bb11dc6101c5d34acd87d211224d5c1b1015602c40c08b730ca626ac82e8b209357181419b8aa9201226ea329cb2f17622b4c19b827d02de0034136463d8ca60292051c161061600cc80d8f7d036202fc05e805d0c0a028c0e181c517562b245b98f91014a192c3a4868b0c7a2f047718bdb17921b0619b82038ace080a31ec033017a02fc0b080a3038a1b02051c161006606c405f80bd0c0a2b340e881cf01462b244d58f3d0d1a3b8c82a9003066e2c9404b863c964b2bcc2128ae88d1b073c0e88161061600cc80d8f7d03622c9482d868c9e7b406c5b79055167d2b2656482bb057a2e9482a8bb09593406c5b68b6f20aa411a4d5c0a3159a073c0e88161061600cc80d8f7d036202fc05e805d0c0a029432587490cd21a2c3468ee320aa2afc4d58169001a03b41398f7f15e526ae56680a3157e19243a3867503a206c4302833713562c8255fc6490e8e19d4019901b20d62c6a346cae716de2e940768fb481472afc59680a30c7b40f459740a38066406c0b08b3f0146058c0b28181040a0c2c7be80bf016e01740c181851fbe10947e28ac915562ef42518f3d168209f401c81fb04da1a3439b862d0c7a004c037837307960f0a7efc3f917153cee39b862c967f3f7c2128b76957f2b340e8803320363cec55f8ac7a08e41d255fcacd1e7605940c08161040a0c2c019901b1efa06c405580b100ba181405286490c961d1c3a486750d1640345548ee3157e2cbc593856704e2023413e8099152d2afe0d8860509c613bc0ef4aa983022c940c18185158e2aa42518f3d157e2cfa806c30b0066406c7be81b100ba029432487470cea081482684a320953cee0c08161040a00cc05f80bd0b2a415459281851552128c8244acd82c20c2c019901b1efa06c402e8b731f223cec0e9900d0bf60af405286490e8e19d456681d716552b36185803320363df40b08f91036201745b98f3b03a640342fd82bd014a192c3a4868b0c0a06040b28acd1781403610280330616074c1ad8161017e02f482a8b949e7700cc0b08f9120362dcc1858f7d0362017430281cd17560cdc15d80a51e76192c3a486690d162b140b4800d04e62f045ed90099dc641427c8c6051782415c8334f3b830200cc80d816116e607345d582bb066e0c2c7be81b100ba1814052864b0e921a2c5628bc117b62b365958ee3030606145e48acd155a159c79e827d04e12e2e3028f3a958b058401980bf017a1b0682a8bc082c30c2c019901b1efa06c402e8b2d171605845898aff1f220af405241618d822cb4019901b0c0a40240b08ac5137640340e88b6d1762410c2b38ba6a01b18148048161158a26ec82c8b2d075e0c2c2df85b703a617ec2c3854513712b16804816120b21b040d88ac5201a0744830809715c54036804905917162cb4185803320363df40d8805d20d240340525069958a40248344ac5a012058c56250098d8240220b0c16120b21b045c58b2d061600cc80d8f7d0362017483980a5201a074483acb6d057a2ec2806c03320360c2c0e9900d0bf541ce36081b10c0a19243a3867520d226ac83050698c921d1c33a9059040a0c2c0d881d306b6075c58f50598d8204640e6905ea0870c2c019901b1efa2e2c0d8805d0d822cb45d88b6d057a029405f80bd016e02c4302841120860df45d141618d820584562900983aa1012562cac503a24022806c2bd16e54026562865b04092b160c086c117162cb4102830b0066406c7be81b100ba2db45d88b21057a060c0c280a5158a2a9432584a31e7a1d2459d827d0c521a2c8064f9197162cb4019830b017e02f405b80b10c0a41c4208904306fa2c1a55fc1fb20111b06185803320363df45c581b100ba2cb482380a50c921d1c33a8f9120e21b048348b1b209a41ac019901b015602c40c0818320b22afa360cb2d1f2241c419b830b0066406c7be8b8b0362017482380a50c9e1cac36083af017a02dc2df85b70a8a092417f834ca0e300cc80d830b20df2bac836cff91625101e2b38406a0d706c40eb504d8066406c58d830b15fe06c454f818503ad411e15d904ca087193439b86cf06e600bc02e83d1208e0eea819c2ff04852e2e59683af0066406c18581b1084e3e745898b770bf62f6c7c98bb1038a073c5588337165e2bcc0c28096965b166c1024405a0c22eac0e18b2a840b2cb41028b7d03a22e1a102c033165a02fc05e80b10c0a08147bc8b8d20aa2dfc211840d17010816019901b165a2da415d830b16020cdc7be81b1017e02f402e8605014a192c3a4868b17162dfc7718b8120aa2e342b389bb040709cc138861d096e0814101857d1d79004615d8337001e00440b7840504e52e2e185803320363df45968b69057606c402e80a50c9a1cdc36780bf016218145c583d720860eec1b983792065410e05f80bd0a6e14e48214b2d965a07145a5c25f17b12cb65a5825f165940f62128605207941a60e28b72a07b40f421381c50b19))) (q (q (ReplayFast.packedGroup 6 0x197c2158b38926b09cc32d82c7203601a416c816300223d1c04b9065157e03941b9893501853d1e216842f20b610ac5d246d9885e10ac5e342738022181436c8f470b3613b41394f478db210bc21682728db3196c80d807900ba1b642cd8ac720ba029236cc65b203601e402e842f158e029432587490db210bc32d901b085a3d1a833c5650ac63af249ac935174d419680d816300221814276905b8c0a2f045b98bdb1dc6416a82ec64b0e921b6432d901b002218142768f4782c601e45ed8b730d22101c5e44b399f022b9a203c379080d2a8e5b9843716dd1a060dd8baa8cb70044340865b0b360b242fd842506e63e747d28bc88cb72a8c34080111f1e196a58fc35b06be2c7a551c68106b60d7c55181b3163d2a8e7a386810bf60d6c5aa868106b60d7c03c805d05820294324824f0e8e2c7c59c86751546075a82cc1b316553d1e21d865b0d031a040088605202a2eaa49ac6050106419442b4853957e2d5c30285bf0b6e0ebc29f854f109e214c52489b901860b145b682dd04d224d2340c0110c0a1a0421084ed1e8d413630284211f863e727a3c6050b363d1c5ed468196961a02596c2e304ed1a065b186810b363fb40b18605209a3b8c596905920b70cdc82889baa0b301ac0088f94965b06ec03c805d014a192c3a4868b0cd2058c3028b2d01ca0cdc0fe87f302da09b4046818104fa0264558504d82c6004430285bf0b6e153c5e08bdb0a7e213c4dc83371f2b41345b94681885e3fb4340842b17811a062df85b7075e153c5b181bb00f20174052864d0e6e1a0406080b502c618145ed853f13720cdc1a38b731f2a08f282bc7490db1415604182c501854136162808304ee0b9617280c2a0972d3c3208a9ca0932a943208b6ca08f00b4207504597b214f45b14f6b957e0b5c00886050c1a3b1c7b54fdf814a3e1408f416382c618140088fdf09d9410e05286490c9a1d1c39b86390d9e01bc00283b8a0831814590cec7164140fe0af81b31f722c8481ec31b06a540be1648372a02f1814806c0850821402679180c29fbf10b40b14fc5856e0b045a84fb5860a3e4e2b389549f2301a416380c29eff18147638b1c952f18147638b1b0c822a5a7bacb770c822ac25b5c5bf0b6e2daa101c68b04053cf616a905497632e045cac25316b92e2e276843708762f1a101c337057601e41014b7f8c3a3af25b5c2cb00652d360088f8e9697004459fc60520292cb65bb808306022d9c1278b4c81472cb40518b6e965b0ebc21180a316e12c9615a82bf16a10816168820495a718140088803887613b20b1c1630d231814206c0850819058e3488bdb002216fc2db8bc902c6031406680cf018e2cac5c38aad06be01fc5d5864116e6159c19b880315a60b1c061842b178215145ec8b178a722732569cbdb16c62b4c29d8bd895a716fc2db901695932d8c5ed85bf0b6e2f042a786c18a7e2732320c2c5205d058e3488bc902c62eac139c27316c6196c31542738cb641120b1c69117b6109403c805d03760b0c052864b0e921a2c0b1901b0d822dca0b1c69117b6109403c81bb00ba0b0c052864b0e921a2c5b1816316e6159c19b81fd04e5058e5b1869117b6109403c81bb00ba0b0c05290450106192c3a486290c921d1c320807900ba0b14817827704f62ab413e81f7006a023c1fe816300252b1629c8b64881b10a420646278c4e2d521b9c0850c0a10a4072837308212afe2fd8bb08c6703340678633164d2aa621a8fc495432e1c4d5c25316c51a462cd8b4b170d1a3606780c71541194e77b835b1e4518ce1af8b808787166c8208b80840b020c13d80210c1a1824041827704f6030c104820486e7008c061430b84fe3fda102c0d90559058604182d104f600bc30284350821028e21785bf0b6e020c18082d10067152c2ca40118616004406780c700662c0454a8f930b3641c204fd01b16e5025e82a859b16fd00ce0f380328073141c22440338022033c0668b1d00660d6c58f4033802203340638a971f262c9c019901b1636025c59785670c0a2c8401c833707fa26ea01cc011019a031c54b8f93164e00cc80d8b1b012e2cbc2b380cf163a027c1858f7d16420cdc59581cf15ae03b401c8b17040e0a647ba403980ba00e40fd863304e5025e00880cd207d0046019830b017e02f4302816100222c24771905520e100460b0830b0066406c7be81b1017e02f402e80a3012e07040e181c515923e44052864b0e9219a434586d906e6415430283731dc62dcc102801101da05bc19b8baa840b2bcc1028bb086e72b9c5b78ba5040b03b419b816e812f028c0b0830b0066406c7be81b1017e02f402e860506e607440e78ac9165a08143468ee30786194c33487490c9602945929003066e26ec04b8589165d194e0b5816d01da0cdc57143c3817a02fc019816103a22b24185901b1efa06c402e8b3f157e0292102cb2d06e607440518161017e18140c083c3040a194c7719003066e26ec2c483fb1715194e7e28f9c840b06041e18b2d017a02fc019816106e6074456481cf01460814185901b1efa06c4055805d0c0a0294324864b0e8e1d2431c86690d161b6432989ab1dc60044076816f066e2c845d38691080e0014037401195c62ba4008840693572e9419b8aa887872cb405e80bf006605841b981d11592406c59f900c86e700cc80d8373158a) (ReplayFast.packedGroup 6 0x2afc16a8b25164e06d45908baa964f017458f80a4964b10842118f3d17492c7e02e864d0e6e197c819811c961f09b4019825316f900ce0198a498c0a02140088a49208e05fa524c0970022181421484ed161d26e62768bc8806700cc524901b1696025c4dc8aea963b159c5ed4a97952e2bca569cb8116d2159c5c64a49812e2924102842d15a5292613680331fda1f543028081002205fc073802b1e821a3452484ed00663fb413687d501023d043468605002205fc01580e714922c747e64a49818209ec52447d5812e2d2c5874033812e0044302842f00662c7c03482d51e7a2c240408f5702fe030c07887d4963f10bc008860509da2d8c58ec25304da2e1a561c0c30fab18343058ac2806710bc008860d0c1618143ea80811eae05fc00f80f100660b540618ac381c603640d74033885e1f54569826d0d1a00cc1688ac317612b4e04b80110c0a13b4102468d802203340678f830d192b0e1bc842300fa2c94008805d014a192c3a48629126a3f343028081002205fc07880e700ba07f4009803704a62b0a49ac93516d11f5613680970fa9076e04b81da80670ebc2df85b700652a8681c8f2516d10dce21d8b0e84db025c57580110c0a166c1b98b05157e02040bf802d04da159c4a6cba7082210cc5d5426d86e609b41628b6c86e70dcc008860509da0dcc04b80110c0a25340428411005a3cc4587494d8b360dcc04b8aeb002225343f782c513732dcc8288bda8fdf183430586050fdd1b6604b906e86e7025c5758011018226e480d837315421b621b9c0c10176166c80d83730c0a02d4008817f005609142df85b7075e1512555c07b1fa12a8e56f8ab316350dce04b8aeb00222c4c1b98ff8937310b44dc4aa19546159c1b9842b17792a762158b08937303040088373012e08142cd8fed018202d457580110c0a2a747a0817f0056039c13d8a49019a031c5b989b90ace2c9c0c88aaa953b025c5758b1315f63fe4148824f15f12926210809715d6017454e807b014a193439b865f1542159c5ae8a4915d12a8602e8af314922d9a54ec421018202d402e8301169e2b7c03e8305014a3e147ec4a978ace2b7a524c305023926e65978191156126ae5bb853f169d253604b8b0e909f0afc5a747ef81023d5c0bf801f01e2030c06b80e1035d189e366863884db025c0088605160a2db4040826c8603025c008860516162dc4136cf8b02fd08160de8aed1e822c3a04fcb7105222d0204bc011012e031406680cf013e08143468b1d00fe09b43158b6116a109b616b842f06ba4022102c09f012e033458f409f812e033c066826d012e027c0668163a0822eaa04fc01102c6025c18082c706e6027c0628605066e26ec3f98f91085a41440088163012e081406283010c0a1fcc7c8842d17b50c06180903b16ad0f0e5ab8abf0c0a16fc2db854f174a14fc5244301813e098c0b18097040a0334302833713760c041d78ee30786159c82d8ec7164d0f0e1028b67040a095c5ee43018c0a058c04f8337040a16fc2db854f1372081430281631376161c5b38097019a2cbc2e185b704762e844a681350655027e04b80cf019a027c136cf7f170d027e04b80c7019a2a5c04f8097018e412c0668a97040a3dd4008816304da0c045e0806b1f290c0630285bf0b6e0ebc29f854f109e3e52136c163040a16fc2db842b0a9e2f0429f826d07ae2f62136c605087e27aa102c097019e03140b180110c0a10bc2cd86270d1a2df403f83370fde030c16a8b51012e033c5b04097812e09b410283010bf618ac54e82531fa90c061028097002201b430686050b0a0b5c1a98301061e0dc47638b9f170d0c061a28f6b15410816136809702c61834302820506020f0c19b89bb0b1226ac5ed43c384da0c0430290031dc64132180c20504da10841808f3d15520f0c5d28423174d0f0e55481630c0a0cdc1e183fb13752abe2768baa8603025c3068605060226ae763836c860326ac5a6420584da025c0088205153a0c04213842516721636302858c86032ddc04183011ea92a767bc8b8c840b09b404b8011040a2b4c5b9420588420812313c20516d109b604b8b4d04da2a743158626953b09b45a6801100da0b5c1a98a9d061e2e7a54ec26d012e2a742c283451ed62d8a54ec253169919a67c78b7284db3d1c7d5807900ba2d3404b8a9d20363c94052864b0e921a2c3348b7520160b54034816300f2004430283370fe605bc006826d050210bc06180d904be2aba54eca9d1e8f025c7db4a9d9f562d3404b8f4720722a727a3c42f169a025c7a389349f5706ec0d990410d012a760b1807900ba1814052864b0e9219a4345825316ae0cdc3f9816f02da00340c0826d04fa0a0413f8a9d1f562cc25a6c0971f6e025c2178b4d170d189e12986269e8f0044102493584a62d3a32dcfed1f8a3d0a139cff105722d4204bc1630022181416c865b00d2406c1638273084224d404b8f47157e0394061858910ad3d1e0b1801120b62ce67d2904c926b0b1c1d783730b363e72139c65b058e004413981bb207e0d7c7fa868084e7196c163901b00d20b640b1815f00221834305860504e624d41af835305fe0c6c59c80970bf63d1c0728373018601fc42b81ab0ace1e04593818515553d1e0088b1b15be039407680c3156601fc0c28a9e967301e402e8aa30db20af4052864d0e6e)) (q (ReplayFast.packedGroup 6 0x12de2db85bf0a9e1834305860516ce2bcc5e3830517ba14f44a9897f206a059432081ab114d0cd62e185b704ca0cac01980bf16d60cd2132c033039e0992208c32b15d20c144a98337165a2dc2136c3050c560cdc56f416784da0cdc7c94163802229b419b861c806700440198083058a09ec010816314c603740618167075e2a720b3c1630b362c4c57d8b0b160a170c2df85b70a9e2c2429f841106562b54182856282c700cc04182c504f60084323803304c612dc8248291167600fc5ab80610b36400c5d380791fda020c162827b03ee2e941bc816715c603b40dc80130c521d2432580a50192058a0b3c01102ce29ca25bc03301060b1413d8021096e191e072842b0185059e0198083058a059c13d44b78066020c162827b0042163425b45638c0a25fc2008992896f2f242cd85b70822170c1958335812e16dc2df854f16c6181419a897f1f922f6a19ac4b717b63f244c989530aca158c19a8b7e882300cc04182c504f60084208858d81ca10f621680c2882300cc04182c504f6059c139434b9e7619120b3c02b0042170c2db8139064604a2019c5bf0b6e00cc1a584ad03761a045d38b5716da2afc7d285670a9e2e941e1853f02ce27321a5c411160a0d2c10244118d020d2e7d2826a80671814019859b095a16341a5843d155e10dc208443d8c0a10f47968bc8887b0ebc2e185b7065610f432386528cd30c145b34653875e10f430284ed012d191e21b8096887b0cdc30289550ace2e2c5ed434b8b1a166c25685b7002216fc2a7834b14e62e9c5ab8ba5157e019406e853f0ace0f0c4e68165175623b47cf843d00e50d2e2db859b0b7e153c2c684ad0b8600cc195833706962d745748bcd1f620c144a9434b8b1a166c2568b3f069518ae1828ae715e62a5c360461d802229ac5308fb5151516362cd84ad0b8616dc019832b0c0a2db45b88b4f15be0c141368f2d16e50c06022807284db2ddc30285bf0b6e2dbc2a789ab12a625fc4c98191866a12dc30e9066812f2d8c1828aec8067025c13684ad060204cc04b826d095a18ac3238fa5060200cc5d58fa5075e12b47be86530b1a0cdc7d28605084a159c40089bb04062cac3a4864b014a032455683eb0321194e7d28bda8c8f0c0409985b70b7e153c18080dd0c1a182c3238ba716ae2e9455f88530a7e159c4e681651f4223b2323c60513721814276834a895b41b4256463382722e5a315c26d012e10b4208c42b17922eac1a5cbdb066e159c5644301802216fc2db8a6b14e629f454583370ace2a147d2854f0d8229ea139c011150909b62178b6b1f4a09960088a8502722e6a04bc0970cd1076e7d080948323011406e806700e5025e2168b72806700cc15d82b916ad00ce4278b6c80232924019809700220b4c1a9830f203618343ea81db06e206447b182651fee409c54d4265812e00cc0ed862b00221f5404082d300d23d5c3068353061e0dc40f780c308762e1a0edc7d50066025c00882d306a60c6c17f901b06be1fbc1328273087617ea04bc0330022181404b808503b63d040bf802d0822030421983531f660bfc13940978066004430281db010205fc0158f890c0a076c040801102fe00640158f4104da00cc04b8aeb060217ec569826503223d8c7fb822b15350996132809715d63f8c2b38fe8860300cc0088f410c0a0b5c1a98fb305fe200c139c605010200440bf80e71eae06047a08aed15662caa135c43b16d50996019826504e609ac1808aa90c550c06019826504e609ac00882d306a60c6c17f901b010a18141af83011eae05fc55087ef0302039c21a8aa3057a17ea180c01104ca00cc139864704d509ce0198011069640bc346426b84ca0214008860504da076c0bf802d0822030421084350cb62532132c033012e2bac008860504e6406c169835305fe0c6c1328633069602047ab817f0d1a0604073835f0b362a8c2b385fa84cb00cc139801105a60d4c187901b0c1a0c041328f5704d60dce0f5837084d70994008803306a601b41af8ab884cb00cc008809715d61b6457f82b104d6099458083730ca60b8c3cd4301806609cc00882d306a60c3c034805d0c1a181449a80811eae05fc0738aa106e207bc06184211586029403d807d06012b0e019801105a60d4c17f805d0c9a1cdc32f811d006600441698353061e025c5704aa18c0a0204008817f01ce00ac7ab818100660b4c1a9831b05fe406c034805d06be1fbc55180af084201ec7ae80a5163e2b5a49ac03304e60044323c2d306a60c3c04b8b0284e700cc2e185b704e60d2c7a0868d0b1340dc1ad83268697033c0668033012e0d2c57b42738066004430285c30b6e1624157835305fe191c0408f411eae05fc7d98327030200ac073835b04f609cc55146478066025c57d82b30c8d162649a8033012e2bac55085890bf52a8649a84210c0a076c040801102fe007c7ab80331fa60b5c5614935812e2bac136803303b6253416782d715a617ec49a8567172925363028081002205fc073802b1eae06047a0803300ba0d4c7d9827b05fe2a8c03d80a50c9219343a387370cea197c0eb811d15ad076e0ed826d8066025c00885c30b6e0b241a9835b20260c9a019c097002218140198b05010205fc016894d012e00cc80c8b050c0a0204008817f01ce007c015826d0d1a2bac03e8b0f16ae406c5b68aa10ace) (ReplayFast.packedGroup 6 0x6ac04f8fa504d6153c2fd84ad0ace2d3c58d8a9f16de061429f840111bd027e0e0803306be027c595860d0c1606ac5b983011559027e019835f0696027c58d434b80660c0c2db85c3046a0c9c0e68f23059203741af905900fa2d8c5b98aad00c20ae40c280c91eb90c0e11a817a860306141718f5f0ed508d61ad803282ff1d1c333409f8ace166c7a140338066027c3068368819701dc0658287007e023a04fc17f0296027a0bfc60d00660db2052c0e9023900ce0528069006602043028235037e05fc0158f4d0fb108d6052806900663d042e185b7046a0c943ec802b1e62072c5cd4235814a0b1c18180dd00660c04034814502a201cc7a085af0b7e16dc304859b1d9608641f5852d0a8a08d45768bdb17822f645a38bd1177214e42408521146d0c0e05282c700d200cc0088a85043302040e5858c814b00cc59180a482f7004453840a5806602945d3801114e60204306860b0c0a05ec32082c504f600ac0be81af028a2e3a0bdc15f1e82170c2db832b02f62db42b3859b157d02960198f410b8616dc19580a5010218343058605043219041628302843300cc7a085c30b6e0cac2cd8fed0c1a08641b54301808e0e2a10cc0a501ba16bc2e185bf0c1205141a5821907163b2c29682e306010e2e040860d0c161814347430180ca057c0bd8f41010218142df85c100e63b2c1f584430716138c018820501ce2dcc1e18b5d15d20c1418043c396e62a5c2b3866906010d2e05281450b5e16fc30480491d9614b411ac0810c1a182c3028231046a00ac14c8660860709ec015817d060606ba180c5bf0b6e152c0b1811d0cbe1cdc35f834d04d223f447d90450aaa2f12136c2231d75058e02f806115b902960af817b0102004453e859b1516159c53682c504f600ac79881cb150900ce019901b02c62c2c25683011612108c1bc834b04da406c7be8b0515ee06dc1808b0900c62bfc15d8b0101a2029432687370cbe1b3c32487470cea0b540088a6300d2170c2db8405040e0f0c1218245064a14dc0ef813b07760f042488b0c880b2c0457c825b16210f0e1808b0900c60b540088a6300d2081c121814502720bfc341434b82c600cc80d81c18b3612b20b1c1c102c6027c0e0c60d03820db219ac12501f1080e05580af09d90706019901b00d200442d785bf0b6e1824163859b038229cc5d38b6d157e159c1a58ba50a8a2ebc12285390036081c7658b3b0a5e2e8c2908a548383166c01982c7203601a400885af0b7e16dc30481c114fa2dc45e6833706962ef42a28bcb048a14e400d82071d962d042978bb50a42271a0e0c59b066a00cc16380690c0a16fc2db820301ba0d2c2a2824500360704039434b81ba0fac039801d1d85080e80d8ac7058e01a400885af0c0a16fc3048a8b14da10942b383371376080c3a48729069629ec2c78a890a6e09141e2820714ee14b4534852113910d2e21280110b1e14e4544433597562f24019859b04e6406c306860b06d60d2c0d583348697037416380690b7e16dc0228073065a0fac2a28248860310e479e426d960600440a58a6284cb0b442ca419180ca06420e0c44309c50646024807282cf020c30686091eca09da019c033013e058e3028ec702962e6a04fc6051d8e09ca019c0330c1a0db204bc64f014900ce01980b1017a025c585859b095a190413d8a950036004453184131d962c1a04bc033017a02c400885bf0b6e059c04b8a730b36027c5b6827b005e09b204fc0970b36400c55f8fed00662d5c5d48ba7002229cc0b381b1015602dc2b38265013e41841f5830100c200445398079154a0324052864b0e921a2c039826f00920a0c59d409f83a60044539814b171d025e2e185b70b36025c5ae816306562ba41828191013e2f2a0c8cbcd0b7e16dc19b89550b0e151c4a94163812e00443198a7c812f166c0b38033017a02c4306860b0b8616fc2db81c10656025c0e281630c8209ec0d5802f04da00443028a6b14c2299452e8305030a22a420088a482c700cc04b81c50b8616dc0e0832b0b36059c05580b702c60fac18085c30b6e0cac0b1860d0c1606ac0c883370696159c45b83031fc90d2e5b38b2f15622bcc1828185113906463028b77169e2a7c56f8b1b060a0614452889d032222a204bc5c30b6e0704195859b02ce00cc05e80b10b7e025c13d802f04e609b62a38ec4812f2dcc19b809704d907062cd8167006602f405881c1039e09cc1f58fa30696006c022827b06690d2e05580b700e50cd65b9833717b62cac5568567030a22da136cb1d12a9027e128809e82cf01e401981b1017e3e5c5b58f9d1fda059c5d38b57157e2e945d4837904ca2b8c076826d0ace2db48248291167600fc00986290e92192c05280c9080909b62db8b57017e2dac55f8ba50a7e004453985bf0a9e183430583c3139a05945d588ed171e07140a281a884cb046482f41678b6e00cc05f8b6b0b7e153c05e80b10b86059c5ae8bcd1f6210440e78bc882cf00cc05f8b6b0b6e16fc2a78f9700f202f4058860d0c16170c132832b066a071425b816704c60a44320827704f606ac13e81f704da158c5ad8add1632412c598837901da061401f80c900260d2c0474563860a2b6c1288af084db09b42b18ac516b5158e7e4826d8c0a254c4bf8165114d059e2db85bf0a9e059c1368b5b169e2d9419b8567162d)))) (q (q (q (ReplayFast.packedGroup 6 0x1bf220cc41910ca2b1c26884d90dfa21443c486e5071e113c081846a883301f403b849716222b243c4838f08321b6c3728b17820611b2588c07d00ee1bfc36e838f08312c3e29685b91df5106e03c807d00ee2c3442884bd0dfe1b74562841a961b134c22a8478960f15cc5524b05872a1072581c45508f92b8e571873d158a18ba57cc07900ee2b52571caf910ca175457185f695f3110c2ea881b15f217da580c68f0dea15b21bfc5c50a5e14b402b837f074d2be624a884095ef01e403d8aac95e707c41b54af18e1213c2576c39d1dd52bae03c807d0896115425f885095d317542fb4ae78a32145c0184ae389262102570c455098d2abe03c807b155d0b9616e82e495bf1b6c56ec6e51dd2210256dc11108f12a5e2b88a9695af1aec3c4867115ab040c0c6469d8d3a0a32569c48f15412b1e03c807d09a2135c5634ac980f201f426d84d5158f2144548882a958b15d443e4ac38aee21f255fc57310f92ae62be87b095671a942f94ab18dba1bfa557c7fd155b0bac19e4aa98ae22a5c367874a954b01f403d8a94954708841464aa18d4a17da54fc1d506d52a7639e85f6953710b422380c2952f01f403d857f10e221f454ac50f0ad92a4622784be95170b3c8004a8980fa10943634a85803208aa540c0511ed929f60e280e3087929ee0c4808e94ef173c1184a7389b206ba538c03b07a20eec537c62700dd29b60e380f302ed199e261866691db023c47681d894d706f4182811c94d301447dd4a65896a1392531c42d09d5298626d861a870f0e1c1c285ca94bf067c7b64a5d87020e9a1b2c3650c35292603381cd018527361b0861a938f01347dd459d8b3a186a4dcc2bd1f3526ae0608448932700547b6497f809a3db24a9c0d7009e254a4aac2c903a216324a9c2991f7525360e888a4926b03bc09448fd80ae0e9a1e1c1cd00ce0f0a476c6430ced22de18e83170b95229616b8ed0913b10dc1e446458cb21912429c37b109f10dc76f472d9f1a19647c3872d00dd200617583388fdf1a3c36e841c8fb310ac76f47d59e9e08f23adc11f00273b7400942a1885611220d0c1a10c350a7e150829f0c351d5e06c81a31ed91d561bd8ede8ea70dec1d347518b9a186a3a7c465020d1d36010822a8e93013c7b647478b561a8a39fc0451ed90a9e21c80c285470a9c30b82a28e6f3b5c2934735809e03647b6473186f60eaa397c04d01351cb6083848d023d06760ce819f0c350e061c0837f0b951cae31b861e8e531afc391c70109e10ca60718448812b01340cb809486430c842de83288e3b01a4593471780aa3b3a203c07d080d1c560318fdc8e2301dc7d440a5836a0292323c06b0c8d1c3e029822a80df0174037426f80f609ba0b5c07902d505be03c816e877b018c1de43bb80c60eea047c077011d0ee603183b88783018c1e043bf80c60efa0b6c07902d908f6030823c8247017c091411f80be047a090c05f0241047602f811c84e301ec138470d8e7e1cd2377c73f0ddd1c1639f87148d331d3c34c46958e9e1a52337c74f0cdd18b639b862c8de71cdc37946598e6e1962289c7470a251b1e3a390528c4b1d1c31246bd8d8e1af2356c6c70d591a76363869c8ce71b1c33947018e1e1c3237bc70f0e011bc638786f08dcf1c3c37346df8e1e1b7a338c70f0ce11bd639787228dbb1cbc36e46d78e5e1b5a36cc72f0e2d16ae3ad85aa8d9f1d6c38e46c58d8a1bda365c7050e591b0e39586f48cf71cac33d46298e9218a2360c7490d95181e3ab86068d7f1d5430346998e9a181a347c7530c0d18be3a886068b571cc42d545138e22144a009c62f002518b631680128c5318a400946258c4a004a1a6c33703760aec1a6468d81da017c7a44169836605a2051c0a31f391a2e03487d88d0717a478e468181063bca300c5cd0c0119a60358ec2813701fc04d452f8b9e14ba121c0690485102e042840a881f0214207424b80d2092a123c069048d09160348244849301a4124427b810609ea13ac08304e909de041827684f3020c13c44798ba211e2264c6050991132e30284ca899b181426644c78c0a131a094c0670251024e03f8092813301fc04c452d8b9e14b229ac5cf0a6914c62e785308a67173c299447f8ba211fa23dc5d108f511de2e8847688fb174423e407380ca01ca2fec5cd0bf917fe2e685fe8ccf02047554179810205e20bbc08102ed05f6040817c899f181426743c780d60f1a1e4c06b0791027e1fb809e840b06ec102466180223d6a32fc5e91df5194e1c18ed28c9f0124766464d80222a2a325c011150119260088a7c8c83004453d4633802229da315c01114dd18760088a6c8bf700445354589802229a22b1c01114c913fe0088a60896f004452f44ad8022298a208c01114e510160088a8887870b5c7f9416980f203ac0c1816887170a341a5c6a906071cbc34c41a7867e0a920d2c1a70c320692180c1bb04d62a440eb426b837601841828f80812b01fc06a8094846b0ad416d41db89fe07060e284ea82771c14361409f8066170c2db809f1e82162204fc09f00660b2459a8352813f00cc8318303006616dc2e18235064e0d7c1a281c1013e183430581ab025a3f9417188990afa3eb4478813b1e1907062db85c3064e00cc06e807f008a0d7c306860b03b5027e01985b70b8608d419381cd06be183430586050b7e) (ReplayFast.packedGroup 6 0x9a43c68b5d011a2e045c3ccb1049e2f823c2c2ef06721aec338857f0f0a2134041808102ca06345c38b809737020c1108b8116ba09a46ef8c2d04a6373a5aecb5d0f192dfe03f808103d6069407d900f16e71ab45b94b7d8106087c5c08b75066e375461982531be12dd66f18d69060a373a5b9c57d0c0d2d862278468967711a422787ca90df021404084d316fd1aae5b8880d0fbe2dcc5b0879302ca217459d84d109a621bc41a82ef02060be435586e70fde212259dc80d16e22dcc5b0879302ca21743ef82ef016602c4042807f010213344248455106a2d5c08182f90d561b9c3f7886f03ea0d4c1a38b3a96c31f7c059802716ea090c5be8b9b16c21eea5cdc4d510ba021403f8083004e020413e870f034a0d744448b9784d210045cb8e4e96eb2dd43dd8b7d09aa217404280831112087c13484011bcd2e5e6ba83051c192e562348b8f85f22e3635686e8971732cc5c3c2871b452e0603f8083010232bc6cb82811b312dfe22a84cc96fb0d0403f808103d606aa5bac34100fe020c04082a305560d9c30a81aa96e72dd47e58b7296eb2dcc3ef80b3004e02045be8243043e2dd25bec27d16ef005c013822a96e71f7c3dd834716e52dd66ca83051aad2dbe5b783051a2235540c48ca696e70cfc03f80831fce086c11182ab0b0621ea5b8c0b1004a04a25b7c07f0102361c68c818919612db653b82aa96d716041544b6980fe020c0408cb31b12062468d4b67868e1f6a5b2c3470f952d8e00b802704612d8630c861500fe020c7f74b5d82ca215a59fc07f01022cfc59dcb3b1a5e061c6654b3f967e36325adc07f0102362c65b81891a392d5e0128017022d2d462bb87da969f0bac76a4b4d868e3eb2435c025002e174408b482f905e12644354b4b83d60daa5a3c7c509321f3a5a0c07f010213640f681aa967f347c0c48cb89677060c0c28c969673061c6684b35859a083c1224b31a09e3d2c08e4b2f858e2c9a596cf150d320a2417e4b2b8aee09a43a586b306712c9e10382448c4b3c841a18f6c83f301840fc8624964b097c7144b2381ae0a4c7dd40e181c22c860e180c2963f07140614b1b8a1e149a582c395071e206257cc6a51d4929be53783b895d7408425d4ae3889e3b02563c7010d7d2b1628084488e9f010c3a74ac381060b3c0614abf8812327232bc3db08ca195c0374aaf81d203b464446578cae041a554c5811f752a7e02f8fde952f015c01848838bda172a43ec2b103f609fc1374871884e14e41dd4865838e03cc094429d853a035c7dd4851868e3a947578622908325541b8482b868a2a7a40dc1f509ae2c7a3fec50d0a491fbe226848b08d11ec6226848b200e11a4372c6e50ebd1e2626b861a8db7135c23b456d8bd617f219ec0f102ed0bee19e86db0ce201e403b82fb0f12063407d86f700fa15b425e882b161a214236dc67100ee0bec3c48079031a2b8c44184ab020620aa2b6c2fb15f21e2219ecac50d7d0bee36d82fb0e4a2a5a17dc6db0ae20bec43284d90ada0cf4428807900fa01dc36f86f7152220ac5758477071a107236dc2fb10ca136457188830ada173477d85b71de90bee2b6833d10a201e403e84bd0dfa1bfc37286f505f620ac2278a970db621c457188831df621042dc848b0a5a0e3423346db867a214403e8079097a1bfc36e82fb105601dc2bc8b0485f701f403c833d10a212f437c856d09b60bec4388abf0e950bee17d857f073a11dc2e2852c8adb0cf44288ae3110615b425788648adb122403c807d097a106e37d8af08833115423b433d867a13543028418867b01e403e807700f6185c1a187b10ffa0bac19e86b906061bd42be828d04360894438852f10fa142c2b6441995c6220c2e68aa90c350bee20d80fb103601e403e807705f6106441584db09a61e2442884bd0e060eb6339818c85f70eb457188830b9a0bec3d8833f0db620ac23b85c115451b6e17d87b1067e206c57188830b9a1b6c428860515450bee56383ad15c6220c2e682fb105611dc3f785c1155d0bee17d8865083603ec40d8ae31106173436d8ac310a22c6c3028393155f186c2bf887085f72abc17d87b0963f14241b8895506d52abe40d8b21155e2b8c44185cd163e2a8a17dc81b16420eb420d80fb164621c43f782fb10551fbe23b8aeb0dfe0c0c3f742fb87260bea591cae311063bec40d8b21155e2b8c44185cd0b6e2c62590c4d7083220aa557c3ad083603ec40d86170c322c842dd8477108220ac226848d155e11a43d88ac315b92c865718efb11052c7e57188830b6e3bea58ec7050e412abe20c8ae31106173436d88510c0a2abc30d46db80f201f436d8a909637125c56e846c8fdf15ec3f742fb8af601dc03d8225051a1a5c77c870505f6169c2934b198afe186a588c3431547160430d47ef80ee01ec55143ad871a01dc03e8ac50fdd0e961d2801d07592c3e02b83ac95bf16fc30d4ad780a20df41d34ac795c6220c03b807b0c2e2b0c3478303051a086c563887115933bec2dc852e958f01ec03b868f06062a8a55cc2e90d5a0bda20dc81b083620ac20c8ae31106173403c807d158e2a4442886051592186c56f8ab9155f01e403b8aaf06862b5a56fc6070d7a2aba56ec6e70d7d2b2640d841b105601f403b8571071e2b7c20e4ac7883620ac36dcae311061b6c1c6839310e215fc58746db95ba)) (q (ReplayFast.packedGroup 6 0x204133876f0682213414246f1958e13ca1d7cadd0fdd0a163e2844f1d821f6a133c1650f2e2d443e48ebf1ee1062e03a87df0112062c3f6876f02ca1ea43cb418b8112021404087cb0203134407ec4cd0b76029625785fe80eb02245b8808501021dac142877f0f022d443b787cf0f561f1403a87cb09a213343e4844b0b7617142ec848f0f421d2c34c86f11d5a1cec242861f0be60ebc29c85850a8a1f4a03ac7c516a21d9c03f8075010602040b286070e9619cc37c8a91011a0ff46598ca7031a062c133810101fa004c05247ab90de1f2c0b287a980fe02040468cb68f4b07d41b847818ed61e9417787808f4b1dac2be8b671f591e061a38b2a8eff1fb43d587ce851309a42008e4a850b1dac03f80810f4a0a14144834110990a263b587a5050a21bc3c082890e961be43c6877f0ef7100474f42898aee1e32142c7a90f5602243d485db00fe020c3bd84990bee1cec78a8699200a0a241428cee8f570bbc03f808103d6069407d8b7305f11ea6277807f01022d443b783410f522d1c3e286bf0dce07ac0d581a509aa03ec59d47a9868221aa3d2c76b0f4a1ea45a887c50e9621bc37c87cb02ca3dc43e447a981121dac2ed807f010602042be86bf0d321c0439d85f7092621141348da519de061427a47a58ed6022424c87a10dce11840c0807f004a005c081811708d2168c2fb8c95165a1cea3d0c7430d7e3a945a846ab9a5a34740c28c9481130ccc35580890fce0d8c3b5c7970f561dac17785db0f4a1e8443787a902ca2bd430386bd1ff91e963b58b33091e1e92599c10305f21ab43a285f68f571e5c2ed83410fda21ac3d587a1093217dc39d86e303d601fc04081ab034a135407d8b610f512bd62ba87b6956b01fc04182a90546160c5b14a938db21aa23f3c0890f360d8e19f807f01060b8c5b5422f85d20be2044c3330d562e1c5b880b3004e02243df8243045e1fb43fa83630fce1cea435c07f0102213626d811103591fb61a08b408fcf08e434c422f847208bc27dc7f50d4a0d8e75284930fd908e62bb8806845f1dcc2ed823916ae1f9c1b1884d045e1fcc268861b0fda15c4569422f909a09f400b8027045e186c046822b043e01fc0408caf191a060c66f84fb1985213600b802714ee087c0818aba86c709f400b802706aa0d8c1158b3f043e040c68983051a7108e613e807f002e009c2e8886f09ae1fcc117861b06aa0d84115821f04722bd40468ca9060a334a117c27d010a01fc00b80270afe201c3fc822f044220be046840119b51e166938185191902265b88b7f0112009c13e80170456087c05980270486020c6e787851bbe09546f647858102020c6cb80b3004e090c1ad8367172d08e604180811b2e2a4c1ae8b74811302245b883330d562dfc0598027048609a411c835b06ce1f6c3c68785105e03ec2be808d075b0eb4303482f80fe02045b78b3e8473022430c80b3016208e41a9836c8f0b1f6c5ae85db09a61344417857d154108e613e807f002e009c1ae8239066e21341158af4847309f400b802716d102265b883330d5609f45c38017004e02241b3814b047221ac5a68b8114ee1e12435c0b3004e090c04180811b3a368c1298c1284732dfc0fa8238909b0a0c13f8cf88f0b0d8c30d8017004e15fc117423986ba0d9c059802704862ccc3c28b8b04711e165a8821f0ecb1a9c802423980fe020c0468ce119560c14678408996e20ccc3558b7f04fa2e1c00b80270f0a08ac5cd8ab5109a2e2c05980270486021403f8075010621ac2bf8b7d043e377c5498de719aa373c6de8d6905661dbc3b283fb07fe022404581b501da08e47b04b9b909a2e2c05980270486020c1ad821f172f2dd4549876e96fb2df41108874971709a410f8b7d8fb62d742ed886f105e17dc57ec73b1e2a4012426cab515fa09a44264b69969a08ac5c0484d84fa01fc00b8027010221ac2bf878d045e213443a4afd956a09f403f808301022bf46598b771b2e0a1c2ce8da2956b01fc041808106c22df455a8b8b169b01fc040828304fe32d255ac35506c22ccc0b28b4d16d22ad25bec35506c22ccc13e8017004e08ac5c0816515262d345b4c337167d2cce13e8017004e08ac059824300fe020c3b7821f17022dd419b8af599b20a046f8478596e22dfc0598027048609f405380170f0a0d541b0822b15ea1dbc5be844300e52bd63c2836116e22dfc5998af5169b09f400b802704560d841aa80b304862d5c0a2886f16fa1f2a599c27d002e009c1158b9e8f0b2dc419986ab16fe2e1c43587850ae22bd45a6876e95eb2ad413480b301620d4c5b38b3e956b020c5b48ab5030a061c6954ab596d201fc0418c910306331a549c07f010633540c28dbc90d7021400b8083004e020430d85b310d629dc2668af515262ad442b4af5802e009c53b80830f1a2ad610f826916652a4e03f808102ca2a4c55a818915e92e1e05980b1010a0d4c019478596ae21bc0a2802704fa1c3c059824300fe02043c2876f0f9605940468b87195d1e165ab886f028a009c13e870f0f0a2e5c5cd4b9f80fe020c0408165011a2e0465a827f19652e5e3c2802704fa1c3c5ab886f06b6020c5cb826904422dd25cbc07f01021e345ae884d811a08846574785804e09f4387814516ae21bc07d808501061e141ad857f109a2e5c43a478586da0d1403f80810f0a) (ReplayFast.packedGroup 6 0x2cfa0a0c3cb00d63a3473483db028239fa007cb8b0fce2e8c5d3806700ca14040ad87e717162e8c5d3850109f22ed41e580b700d601a40328023003e0054582800f07a60f6453c8c43184a31bc55183a717d62ec42cd854d18fe14ec0888787030a05dc60d4bb180ca01ac0348c4304aa2ec2007cb05079613e45da806b00ca003c5de8bb915462fac1e68be8977b01941d58aa317d9003e034806518962c140358065177a31f45da83cb07562db427380770a02019c032805b181a30a424081b501922f042cd8c850582109c29f800e978301940338c0d0902318c5e08bc518aa0a043d14bc58172008413a4bc180ca14046148067181a120405b83430f2e307c0c2877c977b01ac0328b9598fa0f3463a400f953e2e5400783c0960b01946418065176a13e45de861714fe2c14034806504aa311a5dec06514fe01ac63c83cb0c36320c5b683cf18e12a8e05480150c4a2a8c7904bb980d6019453f8a79079a29d25d8c06b00ca2ec25dac0bb016e3e3a582c06b00ca2c1427383611763318c62d83d318bd2c160328b050c552ebe7de822e97570a041438c2c97530a0c62643ab804600542e885cf07552e9e1e5806b00ca32046348c7b079a31cc0a0c141174b008c00a8475074d05060a0850897471f9c5c58065174613f40a48c6886170c2c30e4b05817601a40328023202e027e04f864890532c141c8882897471f9c5c58ba307a201ac27e8ba497471f9c5c584fd17452e960a48e6897470f2c2528ba3029239925d1c023002a0e9a5d0c5a505f12e7e78a822e97172e2c032806b17f6352c05d80b71a9a0f7c6a48b9b89fa13aa5c5c3cb017602a45c583d707aa35446a984fd089108060118015094a0e9a0ffc20103fe16aa5c5c06517fe019c5f78bf917162e6c5f9814f17fa12042808838973701945ff806703aa2e5e0aa84fd0fcd2e563688f991dba3e6c003811e971713bc3f34b878a2a14ba563cac718952e0682b867e96ff3c5417e454d8a9a16e42a447e787961f9a5bec06b00d2388412b8e6a932702a44c94b7196e236440c38cce96e306240c18cbc890b16a42d284849633173c58c4b6f8baa187a5b6c023002a15fc1d44b6b8176008c2054b699d921cea5b3c22320092d963228bf317be06145f846458c8a2f8c0c38c0e8c8b06240c18be0820f19140834b61843e15dc0804b5d8afe14b25adc44d1e1d2d5e19f82e306e12cce599881096a308c45a6c5830c352d1e6b68257180929c61ba8a70967f01ac034806518862cee6eb82591c251d1e3a382f6965b09341278c5e96572a4c17b4add80d6019c0328c811816120463d46eb86661bac56e806700d601a47398e691afa389c2408efb0bd217ac41f823b0f8d2b7605d80b709d51fee11e8f4f02451f463e88e910a763a4a3e8c53d0a7e3a62375c333095612c4244856d0ece1fec37587d08ff702dc05d84eb165612c424485fd0ba617a456e8e61165a2cec1da83470ff52cee05b80bb09d6398425883470fc12cce0818774965b02dc05d84eb00d220e441f84f10e0e3ab430f853f0a7238fa56ec345165a2ccc1da8add10712cce56e8862965b2b7440b4b2b80d639a256ec5d30ec3188c391c7230ec12b1e1268c62938f0954617486f98420954611486b84ae097c6df485789aa186a426cd4317ee095c69d47cd84a6093c6f747c38b0614d2375c7c10f9a1f1c37587c2906b14542a546eb889a3c3c27886eb0e0d1f9e05d80a908911f7e3098b6c8fb70dd41e683b88fa700740118029005e3a8c23d47cf9b92094c6e347c985a640f23e2c0af015a1652261c4c31e5d1efe10882428f6f06e407681228f57131477147a9857208f23d0c0f502511e6e06980728f2f065419e478d886a0e2420546ff8dea1bfa367c6cf0d451c4e033806503ea0552291c73b0e26148a3c0c57d082d168e2d185a51729070e0e18ac28eff271c0d447738a2a14b23b7c6df0e311ade2be808d09f71a3c36e841e87330e641d080308513014404d42859882387c1e88e2084cf382c71185671c5508e611d8e2883170d8c03a41018c5e3be417b40fd895617fa03ac07501fa20343df879b047213ec03a87bf0166009c12180890f362dc4058807f0fda1dcc0468cad19ca0c141a98d0081fb01d404480fd0bfa02d405985e904ce138c3ff88070b2a161c73c40fd895e022430140758112062c142807501fa12bc2ff87b7016a02cc05885e90f6616541a98587068e398a07ec0890fda02cc058808301fa1e341348353068e392207ec089016a02c404080fd096a05942768db281fb022407e828904d20214040810110ad03f65b284d1010a020407e4289816602c404183531c9101d614287ed00ea02243dd8793011a0a241348888851301fc0418cee850b01d4044808501060a143dd86b710de217414488888d6f01d414287bb03162224134857d106a0bbc044876f0efe1adc16c8eb88d6f167c30b857f06d221ec1a283950a1e0ce429387050d6d1dfe1348089016602c42cd8eb7051a02343c9834106a60da23b7c075043e1eea3b5c28719dd1d9e2f485fc850b062c04480b5016602c414284e506a60d1c7304285811217f4133c0b50162021404085bb09d6133a0c5c0890f2e062c3e782670f9621bc3e287c916a21afc373807f0102122c22686f103aa11a407d81a50ede060c5ad426780fe))) (q (q (ReplayFast.packedGroup 6 0x15262a4859900ee01f42c0857f0d2608b466d46938afe160434d45998b32152403b807b0b0215fc116869b19a916662c086810d261a5c06082d108160e0c2cc46978d0209d4017840b086a10c42ccc57100fa01ec2a6879f05f515262a486970d3a035c2c0807d00f63944056868104ea08242cc469d8b0215fc03e807b1ca23eec027804500361a0413a82c50d3601f46fa8c3704a6376234bc5490dee02bc205802f003a160434b857f04661a7237bc5811f76006c00e804f0816030413a869d80f615fc6f5869b8446087c3d646938c2a15c403e807700f61ed42bf8873044a0a34349869b0df21b7c20e838d072a0e44416881d095211dc22a88428d2f02b40578275005e102a2a4c6150ae201e403e807700f615243da857f10e6089414686970d261a6c77c86f90dbe12f420e8855071a0e544168455176115262b8807d00ee01ec2c087a70a9233cc3f3821b009e026c303869d0ded1f9e03e807b00ee33cc6f387e7053a394c022825d18a11f9e03d807d1bce01dc67985811c8a2a9406987e6954b01dc03d807d19e63eec02287e784b231422a4c7a70b0201f403b86810a9202b413a82090b32035c68587e704a2336a2ccc07d00ee2f040698aa48a93160434087a70afe2ecc2a4822d1789152603c807700fa32fc0e586810fce16641628d0b1a1a09d429d8021042e0bec82a84370a912f1603b807d1783336c3f3824d19f52ee621d82d101852ece3408fbb003601140278275058a2a9603e8aa5176630dc1298df4976709341278c5c954b376470a825918891e9e2c0807900ee01ec219840b1f8600bc00e84c504f23c84659479f8a222c02392c53f0a9e0bea37bc6150ae201e403e80770b0215fc3d68aa50e4a1b7c37b841d097a0e341ca87a70f3e1154088847c8f6b16043da484380fa210c74f8854976311f407d82fc94df081c12147fd8aaa08842bd87fc80170b1c1244003a086000c0058a6e974b081c12343bd86ea0ef25cbc0d901312df60e884e88f5307f43d44b6d80a6045a59cc39516351d363a68b391b252dae26b84788987040c3d840f781ee130a452c06501a6229239fc0d30e7d2d6622a84c8967f072c19e49158baa245430f4681841e1a0259dcb3b04a62f12588c433098a13a244bc21f0446225a562c4d916210c7e2a68545063e04a2553c2c704892a8e00e8ede8a47175c28685230be92996414882709262082414c499091e20e2389c5791d75191622784668403187c75785f6801f1c4c100800e817313f45324039898a05e2007cb6b001d008e281861a801f00e43898023001e02a400a80b90c4a053c1e580bb0152019422484fd094a31cc30b8619016e007c00a8021105219145d284c702ee17141a18779845614ca322c0fb00ca19140d2838f0ef102e601c871300460f2c05d80a9089202e428184fd094a2a8c30d8065176231ca551c0650b9e20a453a43e18ba2173425940b9817202dc7f5803280470f841eb83d10e260f2c05d80a90892008c00a84fd094a0e9c74347e780ee01f467447958dc6119a3a6c18903063302389c00f01f61c4c3f3473d8e7a40a201cc74d079602ec05480390f29264e73c8e6f0ace39323cac065001e03ec033815887c31e541f083cb017602a401c479587c22ee41e580bb015201ac3ca83df158a3a423cac0bb015201ac5628e8c8f0f2f04204477d87ba2eca1f0cbb907c201a40358dc304ae37323a6c00f01f61cb6033806502a50f861f081b500ce01ac6bf800f00ca03ec5cb43e1879602ec05484491772003c553867907c2264c066803700d60194320806900ce1d346b88b5901d21cb43be8e308e9b01ac032864101f6019c127874d02aa1df62818aa28e9b01ac00a802114ee2cf21f0c00f01f6019c032874d14e61e540aa8489094a12bc3bc877d0f1e17642b085f30e821b5c1c783e08e9b2ee400780cd006e19dc321806b00ca190430b86130c322db453d827d16fa27343a68787167e2f161278df28e9b00543a64b6d80d601a467382571a112a9e2778bb9001e033405b806b003e07640c0899302ee2dc23cac0b70302007c035800f1772264c5b8817909a206241e5879516da341c1ee8d088f2b01ac5538794932706044c9462980f607f43144bc1961a0e9a5dccbb900ca01ac53c8641001e03ec1e580bb004600545e08503094a0e9c5518c6f17d6102c2098c7697832f04032806702a92f06032806b0a0231ea5dec5c508f92ee60358065017602dc2758c7a976b1bac4364bb18afe20a61e58828974f15fc3b94201879608043f34ba5816e007c7974ba38d5a0bf25c5c5d90bed2c162fa8f1705f11e5603286410c350eae1e983d918dd0a5e14b8e7d07be3a0214bc3db07ba3a3a0a0c011177e0f6c5d9401187a20f5c1ea8e84801f2e2c3f38ba3001e05043ca83cb07a20f5458283ab07ae00447428b6d0c3601a401082971c0e093c71e4b05974a13e474147959746003c0a083d507ae01a471e82531cbd1db6549852887570eac5db41419746003c0358069028238c412b8e8e852f0a5c38741418fce2e2c5d1800f02821404033806502b6003c1ef83db0fce2e2c5d1814109f200441e580a900d6008c00a8e8117860cb45b6861b074e18940888d090eda0d5473d476d80ce01ac6c080691c6a0c14129876d049e396c0468e03052e1e523c3c2d904a6) (ReplayFast.packedGroup 6 0xcc4a682729c3317b46f685ca98af0b1c2a347cd98ae30c43e68dd29c2b12744cc4e0d843e4012703c4b302b937b61798dec9c0701447904dd5824a055262bcdd518ad37fe2148cee9bdb0bd40184deb885a1122636ce5918da094c7164c6198c2386412f8c4898c3095412b8c609bc70b541224ddf889210bc2cf4d538baa354a100c5d50401319e7128dff049e319a6ecc3a70a2e14ba6eac259049a31026e7cc6b1cae094c7144c579c221f3462b400380c6000a6cac5d51b2907a60f48072979707a45e546878d0e384412b8c569b9b3cbc0d24dc989aa131a6e3c2eb05d2253a6e1c55710c536fe57e90288d0f095412f8c4084c31a1c1304dbd89b2186a39ec73d16dd36ce0e68da5896605525e2cbc513b612545054da3844a333a6cec94110a135266a4874a953b177c54e861e9b2b177c2f089789b271d743104ca9889e32a26c8c0eb2059332e23c80fb1da92cae665852484db15cc28785d504d92a768088486897716a425d45278af6149a3acc5d50eb11e7e2b988508ebf401c54e875e8e0b2cac3cf4527844a18bc3828ef905fa0bdc07d85a70a4e11f26c4c57b0ae62522558cd490d45105e55884168e8f0ba43a34aeb8bbe114457586228e1b0ba42f3870c9b03057c0d44d7586662d2a6b8c5e91e21149e1c685269adb177c39546ff8dfe15a2153c06b054d25062ba89408f933b5c3e447bf85aa1efa6abc52d00ae08aa6a9ceb10bed354605f84489a9b122c394441b883612e26a5c4331f85352637c84ba9a87125c7838ee89a7312c46604cd98b5233620d6c051035934be297852d1a5b015c79a83a69a57081c2a54d1f8866102a68ec38f1dd1346e16a824295a717645694d138afe2e1a688c2e9020134361c68d0b8afe14d2684c57d0aea23fa683ceef0bed34062be8575124d33e600d802f074d220e2e78515110524f62ba857d1279277e2ab89de93eb15d450c49df8ac227624eac5db0bae25b2080c21f0201274e17485db060d22964ea88a513a633e24eac9d513be27d24eaca05143612544ea4cfb9dbe15324fac9f5091a28d267cca0d0922277227dc1af010e13ea678c74b0df23ad2677c37d081533a620d8e9e99cf15d42be894899c3136c08884a908fd337e2bf875099b3087c17b44398a96151c21c8ede99ab086c7df4cd3843e317a668c5150a61333e8148ebb0e76169c7644ccb8b4a2caa663c4ab19830ccc3014cbf892612744f24cbd858e167a28ec5ed0a3a172a2a7c5c50b7608fc2a74cad8c5e3be42ea822f195a2a8223bc4d308aa11dc586837d00aa0ea2625c0fb045d24ae2bf8c4a922f245c24a892a997312545174c7398e61e7a65ac4a908f132b607d848908f132ae2498a0a8ef315fc3bc4ca988a22832653c57b0d3132162268a2c8d971b2c3694c818d5a3a8263fc5870bba187a63dc5790d3131de2d685b10a892e3e5c7846c98eb17a478f4ba1891a11345d04bd197a22852639ca9305f91ba637487ee93bf123c24d89de98df08945f5cbeb1d49026e027809a98c72cac3e44c5f85d20bda5d1cba30c0d31461a28fac989b123c24c8a2e98972ffc3bcc02f003a1de220ec08d08392ae655c8606928315e42be8940988b07d42844a7b84ea0b1453d477987120df43bc4c2d82062ec2464c493119130860818c20984b15e4235c39502061afc35382f90dce16a42354c239e2e17ca610c499176317545d8488d911a17da607c37d1db6102a5ffc4290815148e2bc8522979b2f345274bfd872a3b9a5fdc57915412fe62ba884288630e0c218840a97ef15d434c48d1891e23425f9c50f0ae62fbe76b852497d70ba45b44be982ca23025f1cb1b0bed2f862798eed0be52c7658e879e953b175454e4a33893a12545194bdd801e207a416c5d910592f6e015802d04f603048064bc7817a02fc5e34bd981be01ca5e8c493140d2a562b98a94979b122c51d4bcb83c6030a5e4c38906fa14b210bc217041214ba5e3c27b005e403239ec73d0ebd2f16247849b13c92f0624c849b13e52ece2478a3282f3071c0798178976317dc435c73b1e2a1b8c4354ba1971a11a25bfc6990c5e1cec77c8ba10be92ce628a85e90a89274e249849d13a52c6e5bf873a84db15741364aad955a3bf480247598eb217da2b7c5110b0e15ba374c6e90d5a08ba589c2290a652c460df80c2961718bc77c822e96131a6439d9028922b14f448a4b01865a0c8257fc497093227ea57dc4990916211a57ac5d51d752aa60818aa8956f003c3ba4aa988da2e3417e4aa5801e204253dc2d10b3d297e1f4854c91db03c408b48a5892e126424589e690e72adc31048558ae62152435c4690b520be242ac50f16010eb608183ac90a3175455048438d4a17e2416c493154120762f088508fcf032447645238aa2148a3efc60f0fbd1f3e43587ce8473155c11c47c98ae62ce2314c07f11490a5e03086288023004414b47b581b22aa2070c2c901c11eb601e8a7a880f108c2034715857a1c52388c0350e211e9e0e58b108073072c01c479f8ae62c6a3cdc1cd0f91189606c86248eaf035452f472581ae3d9a37bc0790c0a01f45858ee3161201ec57f901b15f6058458985bf0b6e1c9234ec60502fa00b47a980bf201a0724019469b816e019430280bb09da09ca07bc1cb01ed1a5e2be8af48d2701143cd46678396199a2ccc04d0ead)) (q (ReplayFast.packedGroup 6 0x3ec081815303d61e3a431c103020a207e06681d70e473f3c0374623903e1bac423873d10da1c8c2f7c5d300d601a403386230c3e0d142c2854d160217ba40fc6eb001e01ac0348067108e207c44088631ade3884240886789523892431c881001e207c034806700ca12a40ac80fb10ce2d1c3ee8321068a218a5a3c305045e1a8c446cead1e15219e0078867103d2206007881f111a211c44084a900d601a4032801500420fd41ce88770462088c6eb84811bb52206007881f017602dc035806900ca005401084a9065a0fd43ee839d047621dc118888104461534275859b18c23822446c4a910cf01ac034806700ca005401083f5073a21dc1188223168e359a431c5d30b723ebc2bc887710bf0e745ae483989322232414c0691c4d209e03480670b8e16e4193473d8e7a2ed240bc58105c6167a39ec73d1b86218c2eb85f50e723ab463f88668e7b003c39e88170aba398442f88270a2a2d744148839071a398e574873b0dc63b9a39ec06b00d215342c2873c977b2ef42994e618aba217c72fc57f1c8f0e743b9486d94ca20c4245886c8c53074431447ad81921eb267ac58319e910662698418814b17ac19880a48c63017c3184e418092083270ac055074d37d60718ff296d712945b54c45894a31125e0cbc113b6127450c4c79810202142664c71802231c463c8c829bd304941934de78b7616f407c4dd981a63eea6d9c517073614b26abcdd90a6935461af80329a5b171c2dc832499fb3da431d4a73868207c45394cf58a32089c2974217842e09ea66ec59304f506fe0df8f2e99b702fc5edcfc300652f1e28c864c96e71a7c13d4b299dde2ba2155c2ab055a0b7413d4ad7822207b42528509034a03dc23c428b84d20a2a542c55713c526ae25285088d9f09a470686cf0ad51de62be86988ed72dcc80246f78afa18ba330ccdb1bea0a046f3464d8afe14ba2c4ce410ed63782274c4e91c8e33f41418df689d313a413f828719e913a666e82811bd10a7e3158033053e1622208c61b165206aa188c779081508162bf8ba71a5a2e1a0f4c0ab1aa1068e3e2859e82c3015c296410f8aae27c2048c0910afe173c1a0810f09b207c46de81ab035e068c7e98abc821f0d04048857f0b9e043c26d861b0c0a0c4413e82e301463d8c1548229044e00cc1b6901b04f605845ed81e907ee3b8c5e384291f2e0abc3268f2f0c56104433084e9084e1bdc7eb82050d410c462bf84db03d6068a185cf451fee0a0430e41a38b9e0d0430d85bf06220c2c299410f868202442bf85cf0346043c30d89ab05c63d8c0f5836c935707ac1854725841209e2185c341035606bc72c870e8417171c1058d56821f07ac0d18091021e0d042bf82e30552089c185469f815a26aa0e3c1c91e5d043e0d1857f038e043c115802f0a320e9c29641c789aa068c04881a5096e3cbc0558191038e369225bc02b15090d262ea8ae90e723ab480e862083470d04048857f0b9e068c30d85bf0a6607ac188c69b035606bc0408e5901e23f4c02a803306fa00c20d1c1eb034507760ee899f093626a20eec4991c29068e04881dd0afe2e1c3e284d50a5e14d46ef85171dca0b7c1d381a30b29077604884d50afe14bc29a859f0a2e3b940728449074e068e05f80551b99067e11d8a1682c703a408f40a385c60ab2048c3410d2615fc2e7819f09b6186c2df8605034614cc028840d006602440f880a303e2162426d834106b618ac14f83491cb23c0a048c5cf0afe0d040cf84db0c3618140d1840d00661a4c048835d02f502462e7857f0682136c30d85bf0a66014404880a396ae1c947dd40918b9e15fc1a084db0c361a4c324807d006616fc299839b0b122e1c1ad862b1f820a7c13e8091054a0d244d58263166a396418885fb1f72058c1e382b301461a820d1c5cf0afe0d040cf84db0c3607740f881a30d3e1c9425b469f8b9e15fc1a084db0c3616fc2db85c106b63dec088857f08fa0e6c21c865b8b3e110472244b7809e2d5c7dd41dd8b9e15fc1a0819f09b6186c349817b03460d6c1ae8f03009e15fc72c822b0122377a0d1c5cf0afe0d0426d861b0c0a1034019419f868215fc0d181dd033e342c02883a7005e380c1a4c2e3054a0c2e1b68297859e09ea0eec57f170e0d04349807f0302173c30d85bf0d3605ec2c4853315ae00cc1ad835d0c56158c7e08297035212b40d9834909de077433e863504e60a7c13e8091054a0b6c4a68b350cb50a7e7a2830a852f2b5c0198ee51ea1068e1a086930afe173c0d184d91b7a0a5c2df852c84df159c13741a3809e15fc0d183a7005e08ac04882e31bbd0a5e14f8e0283470d04349857f0b9e0a5c0d1861b02f60d260a488a50c950a5e1a08693052e067c728809105c60db44d58b57065a36cc1a94297a04a013c1a0857f0b9e186c302863302f6187425b8043069208ac13e82e3081a18ac019864905623dec1ae83770bf606a47e08f5105b6039c14b869e86930d041a48e59805e00ac3028f2f1ea202fc729d017006539460278f209c9f15f44284e4d843e3782725c323027a0caa724c2d30489391616b85949c7b042407c4c79879e31e20bac4d508ba05d471e8d1f099938f626a8dc90992102c0ba8eda990b32a46428a1282e705cc2644e3192b2257424c89649c5b155c48d429f95ae01fc2bf85cf01220a6414f859f0d36) (ReplayFast.packedGroup 6 0xf2c79981850dd6025c11983710d5e199c1d88c1a8ccf0ec46d3876904a63dec6d0423386ae167204bc2351e66075426b80970d9611cc2848181167e11cc1e581850d5e0ec46d7409789ae07544d58235079606240c281811e66135c27e809708f21abc3338d2317e20f54692409783022cfc0c081d50ba2135c11a83cb1e660614375842d06c20db402a833f0c2e13f400784ef04660e6c1d8878f096e14bc04b851507891e3e19f8617011214642978eff1dbe306c6d382531b411d7e0db8d5a812f039c0778096811300c419680888467015400783cb075200bc014802d06f608cc3b483b187620f541e98c1e876330741eb8dba812f032403b875f00be06d40ef86790cf63e1c08f876909020ec46db8da9056a025a3b4cc1b1b3609646d3475f9806357c1ea8d5c86c30d842ce46eb8d3a12b211ac2350c2e075436581851e661bac3af8371025e1da46018d5904be358223bc47709991da60ea82350c2e1d7c365836d09ae11cc28481d103020cf23afc2350c2e182426b85d10b391bae26b81d50d9611cc28481811e6613bc2308b3f0dd51c8e240849e85630a0415882da8dd706d408c818501921bac0ef86791f1a1bcc376849f0902306c383c3e30d5d08d626b80c91e6606140ea86cb08e614240c085d1167e12b430d84ef046a1bb431f867b03be06c40db81b50e0e36b426b84730a12060459f842d08de17440ad8935062e0c7427684870b9516860c085a08e0f0d540978d5a846b135c0648f33030a075436584730a1206042e88b3f095a3b8430d805509de1c1c0db81df0cfa18d411a8723182a0a041438c1320463042391c4ad0ba21c8a3acc37908460eea11ac4ad046a1c8e4e68c16846b08d460a470798320d5460b46ed806a01ba375c0c9183a357c01a81b50e46077a365c1d51e66195e26b84a502ba14240aa8479065a073c3d0461f82ee006430f423380ae00c41cd82328c470c6c189836e8c3f00b41d445ef809208c411585830a59083e10782cd0485174e1be8d1e8b1f1b2c2c741a78b02069a2d5c2d5049116860c481851a8a2cfc6d84565999e1684595423380ae08ca27ac057087213ce11f822a8987124c3af44878b8a132426683891a3d120e0f3835106dd11c619f8abc84d7123c73142018af229620ffc03701d6060c066816b19fa01ba08ec42306f20ee208dc3e310a503ce0798038820b00dc32b40ff86b2186a05dc3f301be02a627e8dea80d7134c5ac405ba01e2e343f740138026016c39e84891651016e2e98013017602dc27580a90e7a01a4033805b01f60524375806b0fba0c8419383450b92401c3d888090eba20c463f86b5022211c42648ffb0f1e059442c406b829203ec24481ff023a1ec424183051051016e00980bb016e13ac39e82010dd6053c244806b00d2019c032805b0ed22f74254883101fe120c007806900ca0cb43ee811b020a0c1462488631a7d041626187b1020a09aa241c44d0bbe01ac034806700ca121c54e8c0b1ae635fc37684270a7e03343718a711dcd09ae08d881f1892177c182876081ff309c69b8dc51b96359401b80ff0b55080600984890e7a019c032815303aa1bac08e81ff8bde20c208ec4f30e121b8c44087ee8027159405d80b709d601ac0348067002617541358ae90e723ab410090071d1a38ec6c18d15196a0afc241891501d206f408e81ff0fa90806009826b0aca02ec05b84eb001e01ac03480671d1a38ec6c18d4f04021d6448a8427077e03a40de86d11dba047a135c0130e7a003c2b2806b00ce01942498a65102605540ea83f5073a187c41e40138e7a15940338065002609ac24586eb10622f740aa8b0d03aa216427a87090df63dc43118ce10f1e05944044623873a21dc30fc5791e0909ae054826a8027159405d80b709d602a4009826b9df6211a009c73d00d601a4033806500b6177c3758add1d1a38ec6c18d150ed200dc24180e902aa07542d58831161a216427987090e0e1bec75681ff1d3e3dc48038379002609aa2d5c4830bbe13cc38487070dc63ab40ff8ee7200e0dd40098a6a8acb02ec05b84eb00d2007c00a80210aca045c0c085ab15ba1bac4368e3b001e094c1278e5d1c0a08ac13e82990e22343a2d5c56501f6208439e86eb15f62ec44234565817602dc27580a90dd6159442385ab0f8e187c07d8f19173e1d7230fc5ab0f8e0d1c3f445ab865a01ac03480671cd2389c1908827068a40ac2a5853d107d159631186eb017602dc27587a310b202ec05b84eb1ace11442ef86eb01f60cb43ee82e9045e1a8c75686f90b56187c74f85651109359e03580671afa39cc2408e688f472b742ef873d01f601a42498e3b049e2f8a311c0bb016e13ac22a84d3099202dc00f8adb02ed17be2548bdc8ba71bac42340a98152188c2f885d30bee17bc39c4523801e204a054c6230e7a124c2448a65093a204c05d80b709d617c4291883f0bda1f1c17480a901f60be435185ef9d5a17ba054c5bb002a02a456d8f6d0ba601a40338065004211e423d815902aa185430c839d06ce20f411882ad0af231846d187a295b7136c56d4cb580d2019c71d83051b0531fe05b806700ca007c196817703d604440a94bb5820608ba5a3c4db022232d2291c00f102601ac032848914ca0fd40078813071a0e74291883c96030bbc18349158a7e2452440c06700ca))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fbe444818b06c620343dd8269065a1eec00b8083004e08ac72647e99e2a317a065cb7101951f5626884cc8f8f09a46f0478f938e30aa3c5c3471f5d1d460c281d88e4302c427540b5816a02c4276470d963640a22b4c5810ea1107e2ba845108021c34390856886cf160c1d18b1283c7184c307808300fe0aa403a413583c62e7420f8367083e052c3c5813503c62a1c5778b89006e033c03786391eee1e3c1ae8bac8f171e2c2e685d1079622923cbc22314411e2e20f81ed0f161e5c24d8103088622f23cbc41f03da1e2c0f185cf0ba21f1a3b7c5db1f7a317a09ac41f03c604d45ce44fb8446087c49d441f8faa078c20f878b09f615961118564883f1f5423281e30b9e173420f84991476088c2bc8ed8883f03ec3ea846503c6173c2e6841f1ede088c3b7441f8c2618440d780870fd2173c2e6841f0edf28ec24d8796883f15e420f876f0a511fa62e785cd145e28d42b2c5790ac91f762d382f68fab078c2e785cd0ba228343e3ca070f8e15942b98a0a8f8f173c2e88223140d1ec62e780490462082411686130c1e1a4c32782a88f47173c2e882231429189e313811c8f4307c4284478f837a058a27dc5cf09f51e2e2e685d1141a040c46c477593de2bfc4eb473180961cc227dc10311a5078e2e685d103c611943ba41e38f1e03ec2e785cd0f4228ec08185550abe236451f89e70b9a211c30788490b6216b421f84fb03c61e2c5e58c570b3d13ee2e785cd147615e4308861309f51e862e7849b093215745178797888627823c7c5cd0ba21dd63ba8a0c8f17164c6fa47818b26167a3bac5cf0ba2157450347698bda0caa3a3c2231b7d16ae2d5800b0b3d1b8607880388dbb17441a18a608d97160c29746af84762c0233ec67d158e30ea33ec67d04a6093c6fc467d9bba096470d466780ba017c0318c088cc317542bd8da28c83174430284d30c3518b62ec8ef08c3b129423f45a1808a376228fc2231215144e729837d00650f26773844d0dc1022e1a382ef067102261e480890115114e26d847c87ff020c1688df487fb184c30881a88793062404543c18312060c65843b185a209ea185c42b079109361858e011cae0934714430b8616096c1288e10861737bc12a8dd286030c0471b8e890a7e3a5a180c3011c5e14e471c43018a7a14ec74542b18562061c0c18ccc856332ec0c48d8e8197032c64d4097812e323a0fcc7d903c30074039412f993e34940c28d34819734cc0c28d22812f34640c28d28811733240c18cb68113061c6c5403f8446087c47d403584a633b2000c12f03aa1b2c79980871bfe1b74357878101960004019862b1ec60c2a000c1f90f02135c2e88ee10c3607540648f33012e1b2c09784ef03c219e433b86431bfe1b74357877508e6142433a8f8d167e00fc065867d0c6a0224157808b0562023c01a800103663042158c08709d20ac461783d51be50ac61408bab07aa3792045c4730192075477f815b06aa0c02044c1f909ae1e042e8861b1dc207540648f33012e1b2c09784ef03c219e433b86431bfe110c36e86af0eea11cc28486751f1a2cfc01f80cb08de133433e86350c3a16840448eff0601022606483c103aa0dbc0078f8708e60154085832d06660ac41d480890a3e07dc04542b1819200bc121876905620ec21e0c08f112a226401a8401186d022e04384e90cc23e6403b808b07fa238445888e304d20ffc1fd8495078237921fec40107fa1e2c47888a90a2618b42ed84530e8d18761aa815a8b4314dc32180c903aa0dbc2d0830186020ac430e825318a6313c1e98c548c3b1e3c61e43018602384c70d83d7187d16861248245062a08421d8cd971ad22dd434641f98f02135c2e88ee10c3607540648f33012e1b2c09784ef03c219e433b86430dba1abc3ba84730a123e3459f80cb00aa056c1aa8666800301dc00080350d8e30d42118c368197135c23985d103f2192c32083d3080900fe01f808f04fa0a0c06582df04ee18740fcc9cd02b5032e01f808f04fa032c03b87970b420ec460a8c5d18b61a04076837903f230fa2d0c28304fa086c04385a10d0213a41ea8e428f031dd46ff81d50f021b2a3cbcd79180e0f546bb478189ae11cc28486170ba210b4304859d06da07442378b3f099a13b23bbc035011d1dd6365847308de2b6a357c4430d5d1bce076811e8dbb110c35780c909de025c0f086791f1a1bb4379812f0d9611cc79984610dba1dd42ae87968eeb025c221812f03aa1b2c2398f330ee91b7604b84431bfe075436e86ca8eeb056c0888333118d1b7626b84730a1211bc02a80fb071a042c08887750eee23041cd8031167e22b4266900f117e1aa436e8cf5111e231420087808f2f3034641872318f90c06064879704ae31b46bd83011b551e5e62c8c150602301a3c7c03504be023c1408e0e8ccf032434090230cce1da43c78c2b1bb6375c1ea86ec8f1f094c6198c05060230423b4cd6b1be236641808dd08ccf032406585a118b230546038301187d1686376824f16760f5470b412f83aa1b2c0978dff09ae11cc28481cf00ce11bc2d08c79099a1e5c40d45a189ae11cc28481cf20290ec601f80cb1752023a11ac341035508ce0da881e812f1b2c26b82351e6606040c2809703aa11cc2848b3f04660d5408d8c17030a16841ea8dae8467135c0ea84730a12060459f85d1046a) (ReplayFast.packedGroup 6 0x7c01280050842030c06f8312827706c405c8ca501f2323c13a8c870372191c64d80e7005a030416b82d1192e3244182833702761a342a040b981f2323c1f6824b0182191c64d80f9191e14fc13a8c870372039c00282c50592324464b81fd066e0c1424087151942327c33f8f69017205ba125c24b01f2323c1f68275190e03e464782c1192a0c141ad8c968583191c3348c9a8497007c0128005058103e601584ed01f206c45538c9281f3057c27680f900560d342a040f98c8e326c13a801f004a00ac0028421084e329465082d50496030c17a80f908ba080a334c4270a8309d464380790372039c08f863089db09d4323815f0cd20b542a0802d0032007c012802b000a2a3c5468ca1087613b422e8e19048519a66f388290a8a171407c464791c2323c0128275190e19b41828c970cd22f7c46980051216191c649490b8cd20c4a469c2c911a523863348bdf0cda0bfc015868b11c119a601686688ff709d4643801f004a00144aa80e5192e3e441828c8e8cdb1fec0168edf07d62f7c33688e193de324a336c275190e039c33682cb058e0b241628ca5191e325c6488ca30a761ea4342866314d519b601280050c8d0d3617f8246827719b409d830506990fb64408c9284eb09d44708c93058e0fb464748e18d560ae64f78bde84eb009415c82751216323a1f6c8e107d9242e2a78ca28d1b05bc21184b5201a32722a7c00504aa095c64989ab17bd0c4e1298bde8583031406182b9885a328213ac3130056090a08fc275055e00ac121827505723294161811e8573147413a82af003e00940158005018609ec64882bb192e281c4e34275855e007c012802b000a323c15982b91926324416082e504e90b0664782c10a87329428ec43b1941117e179854f0a390efe1658ff2861f0334037426f857a09ba11ec23d1926328c06f819104b6323211ec42d01be0014651818b1f2208f464741e1909e037c0f0423d84a20954646864f1925048634287a8800b001464780ab061e2f7c4428c8b1946094464a8c8d02a2064409c8c9f07d60efc6438c9b0da23b740028c8f0242117c11e43ed8d562f7a1dfcca3061e2f7c0028c8f07960fcc1f583f1193e326c64c853d077a120465081cf190d0c3e65180050523095c647423d860a325a0d8c0d1019e322c4428bde823f0c3c64b40b7817e02ac1f68aa300e5001605b8c870d56001205bc23d017a090c00d80ab000a01cc1f580bd0486081c64680b71946096c48540b7993602f4121801b0156001403983cb049214dc0d88ca5084e32540a88c9f09020efc3688edd023e28bc5574005994632840e781c5190e001464540b187d2194a002cbdf019a06c405e80b701622a3c5468291194a28d412e8c8d192a081c5378b2f0a860c5418682ff0a6e150464d85cb07ae32840e58c89155e1a3459886651dba326436a863f116201bc22e80050776108c55f4a3597be097c649429197be03341488c89145f072c6504543817a150c593490b8b36324a148c29117be28d464d8427121628ba51acbdf146a242e103890a946b03b41488bdf145e109464e890b070606c405f80bd17be29bc17f8b3119320f8c76f4a2f81da01e40d880bd0e390a465ef82bd056e324464982911217097464647fb886e32823dbc43f1f21117e0e88ca08703074448542cd81ca324a0e6c1cd025108f61968c9481eb01a418c85cb070203d4751845e83bf0fac0f08ec480130b34648807b00be0abc3638675018202f465084eb09de14040ef8c8a800f06f402f8305000e3e6c7e88fdb001a08f2003c00700121fea0fec2af058e0b246478c9703fa0c1411e8f4f0f6d282e0da81b7190e0c6c64b4a07940e037c5ef4a0784ba328a4f7c25f1945271e64a8f7b191926ae03280dd018524d60db82b50d8d245603d82bb1f35242e2178b9a91c3095c65148d384a6324a45fc3830cd122c61c08a96912b323412d8c92886b0b4421a840b005e09ea189c31319290c3e1878c94910b052c64a488184aa328a3c6c4270f1a3292355c1391929022604486aa82e713540b9487f88a212e243acb4315b22cf443a8aba90ef0dd44384121836a12040904875890204d2437c4350815218e026811690b3015408b47a38b9e173442c87a3091e088c52748598b9e17342e8848b09261e5a426c48f13c121260a88b9c908f173c2e883a4907f20f47008e29049e31aa41ec83d04ae0944618483d9ba6097462048318a0a0ca201ac03510622f9c12a8be49063095c12f8ce2806b33fc01a8bec8d0f1a1c6e744c1839613047a947cf8f9e21bc614480782a219f23f7c0d91bd51e3e426878f1802094c6a0478f906209545fa467d8cfa201c3f7878e903f14844eb48078cfa096c12e8251187d0a362be828c8dcb1b9432247ff81ba1f1e02580728f5f207c68946ff8aea33c20c5c3630f5e01d4196818b002e020c013822b1a261bfc43f87ff043e1f1a0c5c55703151fe61f1852c8f5f062c2ae80170106009c118887506c61ebc10f87f900ea09a41968de08f67040c76a474d84d2021403f8083010202346798cb308020594403412f8e9a04ba37fc18b0aba155c3d78d130f6512e620085750dfe12e2418c25704be34ea414c5bd0b8e15123c2c7851a2d209e6618d85030e349a3f7c25704be09746e8418b83163c4c3f7481f84361d92404c1871989)) (q (ReplayFast.packedGroup 6 0x105e38a8416854701fc15147a18f4214b23d4c02d003a045a3d0cae7045214d23c6c1651562403a3c4c7890cf10c160b283048f133e1c342477b9dca216215fc6190c2e121c29942bb857e0aec7054777858a13323b0c347200d1d1e1a38f0a8d1b042c08980308a3b06cc34640f989a61472071c0e301f107fe0d981fe851715dc14546578aba1d1a0bac1f50cad00ae01581748ea3094c59246af87d21aba1cfc4a9073d0ade2d882b684970cc4125473389f21fba376c0c70dd9069e17181a689070cb424140a38b02028a38ec4d315c11c5606c8a808de70194720420984122dca155c33f05551b762c082aa8db315e43e446d5894a206a0bac01902e91b4e26c8ad681470cfc05146af8856101a355c0d515010a861f182a0841b014c106468d81921d42342c1b90de519fe14087768cdb07245614669879e21da15bc5b90b8e16fc15b466385a60922323c38d1d3518f62c086dc8c63179435745ff848a2cbc28c852e8b1b1c1c2a645518bbe1d8218fc58105c60c7c051454f8bd22ce441a8b8705aa29ba160c34105810e7e089839f08f50296052812883fb0d0442081fc8a87129456d454182ca352229fc0fb1b01149626c87a08a3b10646ff8ae089db173c5a640f9885e03e2272c4d7188913862e88788897710641c686b6887b156411d8e3483c30cfc0f0428f811a3adc147441787620a8a203c50706510fb625b8b6c818b0c9419382d301890cde70583371c390efe2ed87d68777088c1dd42ef85de1cca1ddc68f0c0e1b6435687dd0a490e2608f8546870f124c5c5434d839e13aa19dcef700490c7e11682310b0240c218ac1b503b10bce2e382f505e60e645ae43138aa2175c7df43059e320b363ae86b50df612ec19d42c582ee05f40e584c6810f021c140858885830cb45a542b981d60412091c33f02450ade1c383c6854f15f449c417389c205ca148c499156509d61c4840e849712c42f585fe847b02142198b1e8423185c1b441fd86822bca0f0c2e306d1077e2ba8401082e1dea0edc39d08f617145ae41b184d2022a0b7c48f17f9048e2c0864082430744275411f8b8e16e419140f985ae2c8205cc0d1024100961a0836c800b3c8400e8bfe8007000c00282cc803f0f2c32940038006001601282b88007324c651818b0006001464780b90856326c29c8542800b000c0c580050a7614f46528c9b05960a9a001c02517be000c03482908007062c0128bdf000600145478a8d04ae09746478c8d192a3e445bd8207062a1084186801f116232642158a71193503161088244804b037c65180f9018a32940c58065000a009464982cb0a3a030a07cc0c5194a328c0c58065000a0b5406f80c30a86031665180c50a6e14e464d80df03bd03160628c9b084e328c7998c99079e0dd41dd86d30d0a03e408f8c8f0246037c0c58065000a220464986ab190e0c1464b82c9087e030a091c0df1946019400287a904aa3244649843f20a9047e08f82fb01f2031464d842719463ccc64c83cf06ea0eec36a80df00c6062c4428c8b000a2cd464882bd0246282c31e81b10f6e324a091cca300162e9444a411f818a326c2138ca31e6632641e7837507763e640318585031622146458065000600142a6811f0092081c018851b0a8a0c7c2f68c8716f6083c79481b51926324464b81b11229047e2c280c5023e1532090c2b71f35047e65180f901be062c00287b7112903e611e8ca0818b32841f581e0817300140728f90803f062c0d88c93000a01b400f8ca10b1a10b4034854f191d007e5ef81b119260b1c148400987ae21c2003c0e5077d000e0168647193602e464480030842108c0048ca08007328400380b91912007c00182191925000e00180259102323a003c0250006323c3238c9b04ea321c08f80f9018a329429f800702de325a07cc0c1004a000c6478ca10c8e326c13a8c8701ce02740d88c930ff60b2c1628123194a3244331853f024103160128003191e09d4643811f01ce0b5c1688c97192206f41828aaa804b000c6478ca10c8e326c13a8c87000a120464f80250362031464980c109fa1fec16582c509ca3294648853f0f522e040fe40258c8e326c13a8c870902327c650801f004a03e40da8c8b14fa03040ed416f85920fb207cc275190e000c6478c9501f2325c3238c9b0902327c0b7835b192505be129824a81f309d46438003191e0c1413a8c87023e039c0b78630801303e464e400380060b1c64981b104ea321c1698c97037a00220fec0b91912191c64d84b5098a101c64e416f994202e4644802d00fa327409dc43301f3131480640039942031405c8c890c8e326c13a8c87023e039c00f80250056001453e842d1916030c0da80df17be000c2408c9f09fa13942628c9d00fa1c72001cca1017232243238c9b04ea321c08f80e7153e000c03e83d1193a32642628408818b007c0128005018a10f205cc0b903fa03e413a815f1bce191c64d813b084632743c6854a827705bc64b80b9192604ec00282c105fe0d4a160c07901f2323c13a8c87037202e464981b10c8e326c08f80e71fa232542408253193e092e0a88bde82df02e464980f9191e09d4643830502dd02e605c8ca5003e009400282cb04960394061424b8172150a0fec0b9194a147400280b9194a324c09d8025003e1f14061416f827606c407c8c8f0a82) (ReplayFast.packedGroup 6 0x3e640b80f9087e1dd46ce40f9865a062c07c83450baa09dc2c280e30c422d5c23e875c84ef205c07c834512823eb207cc32d031609dc07c859b0b260dbc24187fc81f30cb407c81d388920ca4072836e81f30cb41c48241047e0b040c584a912160e7c0f3812703a603e441c815684ef0cb40f082c1045a17442f6818b018202bc05f84291e4e1644216843f085609dc38e89410132151422f8f530a3634b4346855b091204dc39488e48c3f2304428455b8c3e3d4c413855b132626ae65f89f2904f08b44138d0f1a9e061c6dc461f9162187c035477f8efe08d24ccc45509a625563bb80f109991e060c586e90f02030a18fc33f063d25361a8834f1215252e23e8d92873f12a4221890b09c6072c22a84d3099a1064586839f0216303a472c4fb0632157447249178aea270a48ac01d0815204e2e8869b10250e262f68388920734b42a283eb1205242e21f84450185240e1f4815a91a70e3477348c1918215745e846378c6e2dba460c55d189922f627581cb099922ee2bc89be8ebf0a943af82a88cc315842ae8660915b250435247758be215842ae877488fb250434c420d841a11f22adc49d0ab632e2446c1d1018520e6078817c903715f4147479f869e09041b785ed05920b2c1c442f585ea37a232bc3510185130e50e8c2111d111de1748cd4860b334c48c42cd868e3c2c0b282cc8043150c009c8bd09861e7c32b80130042206c1a38489060a22344f440218042267a009c013117a130c41c881b08ed22362608b0d0d46312a40dc347117511de1a38477103627a457589e08caf004c460865711591e7e5748739098226843cf89a2898722f426188390cc20d1c63d875d1e1521362bc8606898722f457487391d5a213426185db17f5213600988bd109a2ba439d8f15176a2662426cae90e76230445683471aa6161440b8ca7111d207625284d70a11198642689d683db18542cf4013868219840f6881d09120444009481d95d21ce440e84c11073268413689a2903b2ca44ae41ed8cc207b40ee86570ee907b640e81ed0cae2ba439c8ead09871d844f041ed8cc220742ed89a1133e20e40f68345098507b623881ec9073267c4cc81d510712076330895f1c622ba439d888d068a329c479847103aa17544ae883912b1198607b88bd0cc20d1c45d89d7109a2072330c1f1134222ec1a284711206157433048bd92be195c4a544c38986266a45dc55d205522364ae84c312b513061a3888c88ef134c22a84e5094a130423b486d83e200920fec1f10fda07f4292481b97d227a2369c81b1175150e4fd8579134a181c3568b6688d315e423444798afa246222cc55713ed115e1758b04875309a454a41ad87620aa2009c4db161a11e423f845908ae0ea40d68051002506b60d683a883db252c6378902834b245c249891281ef136c3698543022212940f688950a12014407b81a49037231c24788bc81eb17643eb40d781ae0262007c00f01e91fee00787fa8b97003c2e5445b801e116a1cbc00f072d0836007820c8d1b003c34647a1801e1e82071c00f01c519b6007866c83fb003c0fe42f3801e0bca11ec00f04790cee007833a9033003c7b94007801e001a409c00f1c3120460078ae687ff003c1ff42e5801e0b923fec00f1be91f860078dec8733003c1cc41c3801e070a3e0c00f20a91efe0078ac281c3003c07046d5801e1b523cec00f15351cf6007894c8e5b003c4aa4219801e0862374c00f1ded030e00780c28063003c018469b801e3a8a291c00f1d5111a62ba89f8870f15ec112881a837f0ccc1b8416f8206016a034ca930ff9019e2bd8573123901964ee839513f50086249899a802706fc0d7400f801e0ccc00788d30025005617480fb1609003e3df8bdd004200543df881103ea003c552881317161cec78a80650e5a03ec80787e080cb2e2c39d86e31e2a003c34d832d0f8230b46698ab70f3a0d0426c84ed02de2062010c0150f7e019c032873d00d221b4259800f070e2a9439d844d0dc611a407d802102a901a63df8522804307ac59940158026135c2e8869b00d20194485801500410d8608186e880430d8433e4015802a0084115833f0d3600540108a7716a1234e25788d29217129446948e1958a3eea469c06700ca07d40ad48b189a62c0a312c7cf031200d20d2c1a90c4a0692414c5750fad20867a586849023204424d849510412046409848f1021096612c8c468f7f110c00941ad80aa06b22e4c21b1639170e2e18a570abe27fa2e1c5590aaa27ea2dec5c70b7a170c2e4854b0f7e20a244ac4db08fd129e2dc85bb094e2bb23c2c4a903b5081e28c82070a5d0c6618c8784904f225c70245cb81022c4218cc8270312060c657427f84fe335a07ac3190b9603d2442c16515d517be10385ef1bc601241188aa70456160c2cf488180f601dc03e8cf2872f1a3423d404388ca010c1cb45cb8c0a172c22dc45d08b600c22f7cf33040e012411885150bdd21de024823090832db442c853281fb0cc42f580fc8ebf013c11841bd8ebe06e40da81bd1b191d7e3af81b30376358a3afc75f1aa9206e0818ba28d031a047a283228ff7020c5dc47d195fa17ca26fc7d11c7d132e26884df09951e862c187a119ea0e62260c0f7167e130423c47ef9b12250c2bb8a588f93308c80740db81b606423e2c5d70aae17d23dbc5571185))) (q (q (ReplayFast.packedGroup 6 0x85e4c3849912d9019e01f88510aae019a07cc03f01f108267998d0a83df1574120403f802607bc01f800f031602ac1a084db19c204440f58a69035d08162bf85cf1de907be0098443002608145d3857f0742344c11582070b1a16140f7864b0c6d07be1028d13174e086c1c68216815702b405580af03de0d4c19d42059282187a087cd2b0a4500fe009803f1cbe2e9c689838d0512086c1f6800f021e08141048d0115710826104826b112508261748bb5051e123c35385751261081647a88f7091e085a087c20919a62fac3568ef9021e123c1a4820511ad082600786b7114222a419a88a2840b15dc317410f9a02181a01fc941007e043c00982050aba18bc77c8c5f08863c0427d4205807e2be4087c00f0aba23ea01fcd110c5e3be4007855d007e40144a840678afa15d44a240138ac208240338013040a0d9c2ba810f09ae0aa21b3c0670aae27f2087c10f105a2a12154c62f195a3be42e28c5f04361932104c20900ce277c2ab856100ce003c4b089fd11860ba42ba87b282b30564152428f82062e3a104c5f10122004a102c00f0aae2582033c18b040a019c009858319ea14546d983670d360a3c03380130a2a160c10486ca81ab03541544209867e0b8c104846d88da377a009c00f0ac217c4009430593322c32033c5f100ce02442b0846f1a26086c5d3838d001e2ae4182446f8afa15d448e430591e61adc44f40678ac2019c23786a70aba0c12237c00f0ac215744af406780ce11e2236c0d905511136103822a8117022c4e44349811a040c0014217842e16a42e5421796d22ba2102c20506922e9c2f880910afe0cfc17188170b261c5410b82a8882f13443bb4205840a0d263308d9d067e0c8a19ac57715a50c8e2c0818b102e0c94171859301b60db40f387fc84bb013c02981ae847f145441a837b087108363fc8834816f02b4540400f801e110c00780b70afe062c11f84d71b66083412e8cf50d360a3e3468b6a841b00641d1820d0a35097600785f1016e02442bf823f09ae0974147838d1a1612dc106428f8ac21edc35b8e2c841b36cc2e7818b0a5a17142df85b9041909762bf8db30bda2e9c689851509e9094667a84170a6908fe11f832d064908fe05b857f08de02dc2bf800f040a0d2428c82f30b72171c11f818b04a2167c22383c3065a0c8a128c2d9016e17c40488205069215fc28c82f3066a0e341d38e15009611342b0828f0da6155c12e825113b2040c5fa444d8baa2a842e5846d1a02113408188930aee235a19ac2d9016e003c2f88091040a0d2411f83c71a16086c327828f0cb604f419a465b816e003c1028349047e15fc28c82f30316047c1648397888e1104524428f8be22f142b086d30aae246c2bb828e866b31c442883351a02040c1cb423f8afe146417985b90b8e08fc195835b0cb511be017801d0456355a236c46d0e762ba2236c6e30d3211b468042f3848a378c65e420b873a12a410540f988de03e424982f288df1264247855714610cd62ea8be285e7155c50b40f98aae2822007c00f087e02dc007846f065a03e41d0857f05e6193419a812703161ba41f88686824f0cb41a8812706410bce0c58327024a204207cc18b05e615fc29685b90a32253407c446f816e11bc00746f3828a09ca325c93d09323402310c8d11195172e57488510e761e54680446f8afe1dcc1d0843f1a26062c179832d088a0c943c0822b06a2049c1038768872f15f444743498afe2d7447e852e82b31d2415440db868a0d6c1a4400f801e17c405b80910afe0cb42e580db024a056428d820b00ae0cd42378b0d1e660e5a237c5f1016e024400785cb01b615fc09281590a360cb4105805714da0cd429581270b9e11bc096812b0c4205ec45b46218be202440c5836f0dd209dc1cbc4e31c4e095c634420b9b66062c29685c50a320e5a0acc1250afe0dfc19683250c423cdc1f6820b02b223f45ae4159865a15fc2e7818b0b7e16e428c86f302b11886196857f0a6a14bc6ab8bc70ef6171c2dc804b02b303e40ae81f306be377a06dc32d064a15fc2e78159064e2d74297805701b6082c19a8475047e0c842db80ff03a50c9e2e3832682b315fc19683250c4214d46ab877b00960562310c3ed01b5172e007832d09120c942b0855713e2246c2adc77915e1146e0c585350a5e0e8c40840f9864609146f182df01f10cd62bf82071bc6205c11543278b7208fa06dc15901b6055a192cb570316038e40b80e303c108fe193823f06490c3628c868c847f081c724400f8be202dc048857f174e344c02b85150bda062c0078db308721f8411f881300621a6c346869d0669003e02b85150bda173c0c58cf9074e0dfc25988a506f620d42f7864b11061c5c007830d02b111f622d84ce88b3134430d40b788b202dc160c55d0482155c52a8575105a0b0222fc42f0b3611142e5836c88b302dc2218210873f1574160882d04810e2605f85948583155c51b427780d610cc4cc42418aae29320f2c1e506d508462ae856108b103e6108859e816f062c2f6832d01f2110c223844103ea1e7c0618351024e120c1608d2d03a6166c2a284a5016e1f643d4815281f30cb40c580f90b0a166c2c984830ffa2d5c1b785d5068a252a07cc8171282314407c41d382ae056c0238bd881f30cb407c81d3065a0e2412085ed0316242c0f381271205) (ReplayFast.packedGroup 6 0xcfc15686ab06e1053e19680158be2005408c810b03b6344c0a780131a12085a0edc1db0217344c08581a683b700540ed85f10231076e689857f03b6053c2ed80130bea085c5d7873b1a02084c32586e30b860e3423182ee83b7005426a86050409053e00a80958682025208cc20d0121042e40b842f04c902562bf85cf15ca36f200ac0150026344c08c89d5012a20a44b740958aba004c6898015023227542fa87391e12053c05181db012a15d43168bc10216274a0a7c015023234042ae4095845e028c39f80131a26005408c89d50be61ce47848bc7048e2fe4171862d04b21f344e9814f012908be68980150232275400985f30e763c546698bf7124d076e2228a811a1506962ba896282330694247849b002a04644ad844303b5069608c8d13002606940d3826303be22a445385110aea175c2f9873b0e3e10fa0efc10303bd069608c8d13002634340d241df8b4621ac2f941a5834a1cec2f985a50bae0a3c45341a59e2a1b8c58b846719b2222a08ccd13178e091c19180130bb617d439d8f1505d22c140818cd302260b8c051873f0cf9044e2ba8898821707d404ac34508e1005610681130b060cfc085801301460b8c34981a5091202541b683451d3a12242ed82e90bea1ce47848309023200540aa40958d56025423d41a58226069c10780a30d260b8c3e6833f0216004c2fc82590e76053c1b681a503be2fdc1cf897683bf2fdc4c441a5802617e439c8f09068a274c11d8d130baa1cec0d28aa10aea0e7c51e41a597ee0eaa089c10b0226004c68981a5093a11bc0ef41a59a26044c0858013127a077a089c0131c9e044c2fc873b17ee23fa089c0131086393c089810b127a11bc689800b0026176c2f9873b1e2a08bc06b861f0aea251444c823b031233b2089c10b0026344c08981a503bf1f5c2eb83be834b2144089c10b022615f40d2810b093a24f2089c46f0afa15d447f80130bf21d0c38087410dae15f408984f703aa15d439c8f091a26176c5d780fb128a08ec4e9834506da24c43238522822724f4085c20d09ae042c19f858309da16fc297410b83be042c26b80dd0f8e01cc2528456821701d40ba81130216146a0efc4d7094a111c0ef87c700e6115e089847e83bf01d40ba811302162044298838d09ca10b418880fb094a0c145cb80130baa1ba422b81df136a241445789af043e20ba0efc4951346077c4ce46e98f921ba4486890503be241a3bbc5091fc20dba1dfc3bf130e12744b0477581120aae536815284f7072c06140b7855602dc13d46459566170e2be8d010c8a15d449b447988de126c680440b8baa170a109c57508f102ce10988110166091205fc0bf08151da644888931a3a223a16ec9c5135a122c4db4217842e210a100c5750401085e10b87d6859f160405682dd059e05623a6c9291266122c49f422184422fba2f3cbcd1441178e2f389790bc626522f3c5e50bce28fa38ec08d12651c5e5d98a188e1f2904529848b14491ba612c820f09d1019e40880668da7053c0a881848d6f239c466848b11b1019627f80648d3f22243c9880d0f761d3442e42178bae176c10b465b891a2332312c60510ad13fe1c8838f144112b65ff84ce88b3181422c43ab94a208ec4c443198c0a2f6a158c1b3036a12b47a084fe812f025c5b2401198e200441d5865a830b18943c740cb81962d941e882b100060c640c28d20863334c41e88d32849f15fc28c8532812f0c64127809681c7038c5ab469b97aa2cbc1b4468d89ae3b8229dc68d0a7614f4736468d9c4214e4715425984b22cb461c82531bed096670b82591bb5038e1b180e28cff03247ac46619ba633941418e0a8cb700445ca410f8b8a16ec08740018f9e000401a463781823f1a316c96f0476288a310c60509aa13b230fc49d09ee3bb475345ff8af215722e5c5750abb004c58442ef8aba0bba2e1c8ad0be916f634982ac88f714cc2e2847a8b5315e4191c5db0645157628585328a83110c04845238c32185c5de451b9022193227ac5751611138678a81158446317a086c115021a2042124c69f0491130e2bb829089330f4463544798afa243221fc5870ad50fb61da8e6a842308442e143c1818e19fa1cfc4930c5900ae016802a858f0b1c2ff408785b2021a1ccc0d112690936403824c86cf188424c88c886931b8c469433b8b02138213bc999081602fc19e82768647004c3eb42c19e6605d2144c4510a81076e0ed828912d5076e24c849312cd036e07d88b0807f07d40ae4013807e004c06d85810416004c22181db058108361ce8d0a83b7004c01f80db03b60d0c26d820d0b822d1a106c5811e35076e009844501b600fc2c08e47067e0b8c40b832300363db418f40db83b600fc2c08013001e062c222843f01b61e8467a881703d604242388e4505ae0d4c1e181c90a2a090c6f3820c81b7004c22181db007e160419281eb08e2230406d433589c639ca191c3b10ebd0aa624c8caa8513123c4b941db802611140ed4241867e16040ac41db807e004c0ed818b0f42006467a8581067e0b8c40b8f6d0359076e00982410886076a120c013007e0cfc22188c1064507be2da85bc83b7155c0f7855d0985025e04b83c11012361a07ccc4d17a1019e1cc8b5c807f004c22180f9007e004c03384890482217c1ce81db0a321c3c685424192820e7a07cc0f900cd)) (q (ReplayFast.packedGroup 6 0x251c70689ce863f273c175832d04a20784131834506721af43b19007147d09760f884d90682028c12e831e873f11bc35243979156040c4b84395885a22321c4c07b13710dce25a84e28633097411540af8446027e10f894280530074014802f015e0c643488033013e3cac7db873d04e50c66304868b1ffe090a057c073015e3cac18c42d58c0e32043eb40c18a2a17a421c8a6f01820b5476f8b3886cb15dc367435b8436022a0d8c35b122606c44f1821f1336401435186ad1e121d141b2895b1e261f144f34365868e18c21adc99b06ca279c1ad89e10362278c2ab8dbf06cf086c00a43658666038a0d8c1b113c20d6e4f285730c5e3be45b3899a836314540d889130d96086c4cd87650aea27920d8c1b104fa0b1a0d8c95b06b6164c5d38d13043606c467a8243047e17a44f3835f80261dba0d8c95b06b617844f285851226266c0d8834710e50d6e1ad835f13c22794287857304460d946b889e686cb004c57a435f86b617b428a8ba70e0e15121adc35b174e15fc6898057102e11342c6435b92b627944f083598ae6088c55c434b843e0cd6145834b1c190c9e0f98470806308a4113803086470d9c35b41858afe0c82083c7cf030a1e3c01a803d020e1eb212bc25704a631f412a8c4284a7097c1298e3484af396c62d82571c250c865e48bfe863b025c455889b11b2231c477821f076a08ec6eb431b88e20cfc06a431793fe161c500430d843e2492184c21f17450bf67de82fc807f0e7401f852c81ab03540ac4305896e2042062c57f0b9e0d9430280c485eb15fc42f87851b660c32177c5870aee1caa163c5ed174e344c11f805709e50afe248855a85530adc79c852c85471d8c803429f91e2040c51242979252040c44d428f84462fca13bc5df0de220ac7d741e586820d440f24265892e17741da83c8829f0e540a742598536022a128cb5703e6049a127c0bd0711091604182a284433c5435a822084830aa438b4221a01e14fc7fd4217845a022a0edc57b0441071e0fa847082ef176c23b808a829f0e444ec4137894e3c72097c58304a1049e1718240823f06bc07881c68117004c08f808b05c616040f58471068a4074759408b961215e408f80a30e7e069c13182e320521cec35a80151612406c045832d0f99022e2ba808b131d04960078564823f004c00a840a82333ccc0a2847e804b07ac012411381be377a086c3410c49042e1a18620816f28cc4d5409588de1f5a00acd13002901661a0832d06e500fe2e2810d08a5005602c81eb002a0cb401f83410b9e15fc326810b088a342c5e381130c4a0bcc05b85b914d20d4417a8dcd025a20fa02cc059007e0254668839d170e15c428a86cb10a2004c08f4095807e083400a8119007e04941ad835700b20d442bf864d1a162f1c17980b7012a17142dc851707420bd453684dd1db613ac2564125807e15fc6858bc705e60fc433e411f8c962c2208ccd13002a0cb4089c57f0c9a2f1c179811e81ff161c28886ce80b3110c01fc5f1012200fc171805881af0c14586841906fa09da062c40d1aa1016602c80d7018a00fc00a8d1301fd031602c84790ab900fe2f88091002a04bc02c8015007e031406bc55d127a127423740c5865a031201fc059002a17c401f88a5068208ba01fc5f100b2229400a805909120cb411781f50c2e186428481d3085a29b40928777090e210415f8f33007d016602c85f1012102ce0f884d906821dfa02ccd1300b20b8c00a8059016603fc009857f0a6a0cb417380d7022607542ea817682271f1c73a847310861dd42be811281ff139421683110afe03fc1638126816701641718d0b029e02cc67c877b00b200542f882e705be1f1c1228e0706be0c8409b8c668167053c67c8059002a0b7c12280b306ae047c32640b38afe0e3400985cf08b2085a02ccd130be2016408c8015016604be1968583067e0a940f081db049e0a5a062c48309ae07d425284e5085a03fc3bb85d3083102ce02c8015029e02cc097826504b20d640628f33051d031630685cf0a62148c2e285c702620312147c47302a60c6c33e42658b72193212cc92b002a120c07f80130baa0dbc0ea817795422f8449e412f802a01640a7892b090603fc182833481ff12942728305202902ce2bf822f01660dc204ac5cf15be14ba02cc5f10122005402c8583067e0a941968bc7052e078202cc5f1002a053c5e382790afe02542598013090617545cb85f309d21cec371876900b23b943bd8177025e02ce0f98dde80b3173c29885c50b7e171c2dc80c514da099430c80590f3603fc12c812d025d01662dc85cf0b7e17142e380c5024a0dbc08f813302560164059426586d20dc43cd813304b102de193852e812b02542bf80b70b9e14cc2df851904ca0cfc1528ee1052e14141b642658b9e005405b85330b8e16e42df85c5029e031409280b70a6616fc2dc85cf0b8a00542e3814f018a146428b801303ea0a3c311834f172e111c132829f02620962132c26500e50a7e02c80310d2e210a117c32d0f4902de04a857f19f208bc19f80b705490a3e0fa832d06dd08be3bd8015088e1f1c117840d053e0cb42e781f506de054c1a78317063a2974132c017072d08be3e3877b002a173c19686051dca07d4241836f02a605dc1a78317063a297400b8a490852132a10bc5d50bf21cec371864483b7) (ReplayFast.packedGroup 6 0x408c705411d810a1bb4771813b096a03846cf411786fa347c71340e1808234f40c380eb0c7218ec0bf864301c205aa084c0411a7a367c0c38c41018e03ac70f82b91c4a02c414286ed0c7218ec0bf864301c205ac25a840c81c3010469e818701ca06ec7138e1d0866070c070815a80df01bc08b8c4080df04747108429008234f4072806f0c7218fc366867b021206040c48ce5025724547b641098256387c71486691c56166c229810882570df409d8e2680df03340208d3d006e3884231806e823b010469e8d9f01d6060c0d98117188200dc066811d0cf219dc7c68f6900de05ac02f8284823b045c62080cd008234f401b8d9f0366060c244842907ee03940ec84ef08920f2c03781ff0c723e346748f7701721a146b781cf1c4d045e05d8e2681df010469e818301d63894077874f188203ce0798e1e8173039440c8429008234f43358169017238443e082c9066d02e60208d3d01d606cc335816b096a039440c81111c5602e47718e20817306cc03c8063084e02e2088c2cb0213013470840f386fa012c1f8878681df010469e80cd0572389c70f811b0812388425a83d503fd017e25a840880ab0754020848902ad013606881d680830154710842b01de3b7c02a8e21009a050c020805f070a1b6c3d440ef8886017a01dc03b061d01560268e1f008203944bf8ce5089a0394020897f19ca050c712805f09de01546b784811c4e14046e080ef0dc2367a077c7890a3901560a18e25009a387c020812d1882389c0798110809b050c712804100be13bc3838e210e2a33940268e2300aa047462086ed092e18fc240867b1c4e35bc28081cf1b82147419e8d9e80ab1c1c71081431c4a0f54040404d8e0e38840a18e251e6631041ea81431e663104020871519ca1c1c71080551c4a1bb431c863f1eee19ec361804d08c2045c07780f11ade367c2408684809b050c712804100be13bc3918d6f01de04ac71380391b3e14746e0404196aa2d4c02f804119ca039402688e081033ccc6204041828e367c0ca813f1b8204c462080411c3e017c26c8b550102389423983ef0211020604080c7030213bc07287071c420f54376863b0c7e190c33d81d9036e389c70e842d0cda1cb40adce0b078238420a3c13f1b8204c4620805f09de147433c8f8d0dda050c22b8e248287017c27e8e26827f017c2808e268263010470f811d81ca051c1f8812d027e1062084cb190749010602080c70192119c620404180be010471281091ade051c0c084ef1882141c6e083150cf23e348278e28821304c4020c0411ade042415081119b3e017c27783db0dda18fc33d851d02563702084c4131c4603b67138067898a1032020c0410902388402f84131c46110c329404180be060403386d10082388420984311c45019e0c0805f09de3b7433d8685062a367c0c78dc080830dd41e6804109de0ee408e8e270142109c71185011c5637043f3859b1c220a0421a8e0a80bf044402f8dc10336066409f8b5516a61674343405f9c52017c0a18ce5022206041a68e1f095a0f2c07d815b1c420dd40338e25028e310437687110c7209f436688711c56166c23b8e1080cf0d3470f80fb095a017c088814302b612241fa812d1ade06d47108481008e0d3470f837500c6050c672804100ee044402f8085095a0424033875b01da367c3d38e2680cf07dc10e80670462374a0adcce503020f2c1f58ee3188212d437686391c4e05fc3d58d9f082a06cc0b6816b05e23b520a1c1970223044402f87a917fd04c60988e2480bf050c672811100be056c0a18ce5032f01343da859916a62d540d0415b81de218a0a1c34d089a387a02fcd6f1c460d3470f805f1c4a056c026849a80bf12b40a38c4100be0d3470f83cb1c4e050c0c084cb032700ec1194143895a0fa47108423028e38a403e83cb090618e436687590a760e0470e81431b820e6423d415b9ade12b424481930902389c710842d07d607040ad41939ade388c1a68e1f095a0f2c0cb83eb1c4204743688edd0d0a367c24381930935121e1a68e1f08261cfc67241979ade388c25683cb022231040cb84830c723ddc34284a6890731043768687107e128c6724197869a387c01d84ad0796104c6728197032637046cf8821061d0d3625683cb07de0fc41f18e25188238841a68d6f090237fc7118483023a339436887151dba064c243434d9c4e10b41a644cb82863702256c0e51bd6389a253c8ed1b3d10663e3815a854304b462041118542387c20c8e2301ca04444bf849b8826339220cc0e50852112443382a10912106420642a181ca0a8425383f108e6126c2cd8686894f03941508473089210bc24dce290c06153429d801301a9125e1ea8482890f1a146cf44838c4e1bb223dc59b1c2111e63838e2088ef0a041438e0b0e4a374a233c13f1b81118e1eb8e2888af0f7c71440e581be310407287511c21114e0db8e1d0702389a226c4131c4510fe1038d1a88732b44567861a8817003c81543ff891a2d6a158c2b10ac50f2626b861c877f10ec72243ab97b6186a18fc33f02b1035606a831f0743205c2178e4481ab0c7c23881eb03ce0c7c2c082e3067e205c1ff80d4807f00fc048434b8bc21e2a18fc947063e26542be8d1086731b94785431f939e0c7c0f5832d06820dc416c82e3128e0d2c52d431f863e251c2be86a7063e)))) (q (q (q (ReplayFast.packedGroup 6 0x12c40e8a5c810b110c024844700e5020647888d911c6107c455406f843e37f2031cbc513b6077c4624001a02a00040e881c68003000422180b51a9607d42bf85cf09f2167c80a872d039e13f401980628003200c0e58203049e344c5d380570166026405e81f50886166c7998f37058e29bc00083a680c727340e9405f934a280448f851106c9017628b8532809b36fc45a4045815e2cda01ec23b000d00de46c83b5118d007e120870e801b00dc789800d124600dc4b5833f008a067c0268a1504460b8c2c0803d054a083c00f404d92d601140cf800d124600dc199800719ea091a022cc75006d010e3b98b870a9e015c3a9403d806e06fc01b800d124600f419789a906d20d140f590050d461acc400804184c6094201ec96b033e2e9400f8036807710047444037806e28542ff8a1a806f286c0098a1b002a086c01b876f12d500de50d800f13ea1f5c2ec8a04803f0ccc003400d8afa0034688896a801b28642bb8f130aba286a004c01301e9001e0038dc11c4e07142808a62800f007c7118e270012108c71080070236387a003ce2700be007c7118009084638842128e2b001a010469e803b188200dc187863f0cf618e434480a10842039420983fb07f233940ff807f1b3e072c3fd80c3000e382c0888e11030221f43a48dd28077389c02f801f1c4600242118e21001a38940208d3d07d6214c70f84650076073c44e87d90c0200b43e98e2913ba003c094403b808207540ab400d9c4a0f2c429800d1c3d002602f8e250012115c620803b1e66387a01dc05f1c4a0024006c3d91c5100260068e2b001238740db805f1c4a389c00f8e2300fa010469e80e50076310401b80cd061e017431f82b5057619ec70887fb007a072c6728d9f0526060c15c8e031c3d00ee0068e2b0012387402f8e2703aa01040728043008a00ec15d87fb039e055a022c05f1c4e018c7108e25008234f408d83eb0fb2387c3e98465101d010e068847a8077389c0068e2b0876002470e81b7003e388c03e80411a7a039432886c70c6a19d401e8ce500fe011401d81810306024c6cf827d0396030c16582db1c2100ee0db801f1c4601f43638675007500f60db80411a7a062401dc04d08f500360048e1d036e007c711807d008234f4161800d1c3e00ec672803d0192010c040805d80ba01ba021c00d1c3e017c7128e27023638841e98e288077003470f8e2701ca2d4c5aa8043079610b4701803b0e29010e0048e1d058606dc00f8e2300fa010469e80431882017401b80cd00df3cfc1874043801a387c71380e516a62d542168e030e2a0fc401dc3430b02139c224400d8012387416181b700be389400f8e2300fa010469e838d08ca00ec620800d00c638842098ce500861cfc44a83eb101d003600f8e2300fa017c71280091c3a06dc161803b1882003424d804387961a4a006c01f1c4601f402f8e25001238740db82c3007631040208d3d08ca0e34713800d019203446728e11008a0a7471480430d921b343348e2107d6193c3998dd30a6a11fc40f4043803e388c1bb80411a7a010c29089531ba5003600f8e2300fa06dc161803b1882010469e8f9b203e2a2432c8fa70cea104c67280450e7e16840c0827d009a1d3c708800d164609bc705403b80ba0f6c0668f3f0075002602f81d5008205740048e1f1c4e007c711806f1c5618a424d406f8012387c71381d101ca10b43df805f003e388c037872d00fe126a037ce0b057a007c71185670b0a010469e8e251c3e119471483d900de38841f581ed08fe276a037c6690a72163a004c08100be389400483d508f1002606680411a7a00dc71381d101ca10b43df830f0c76190c0378ce50312023c33080091c5101be31c86891f1a033402e81d101ca10b43df8e0b068a007c03f8e030e7a0e54396827d1c56099c1578e11071209c443e81b31fcd017e713805f01ca02a202fc3ef0796007c711805f1c42108c031807d008234f40728e1f085a0fcc6208e29019a29c4827818b0a7618e422986c7055e030c0e581cf1b3e35bc0c1819280bf039402f4067917a138a02fc43709fa2b3202ac73f158a168200fc0551b82007c058806e80ab045c70f801f01ca2d4c5aa805519ca10a435784071c420fcc0318c411c52017c15780851c56297c29d8669084e0bec538809d00cd02162148597033a04aa033cc411f323e6c0678e1112a620f202fc0e5047a389a02ac01f022e03cc0a680850211007e713801f003a347a00fc5d31c3e10cc0208d3d01da367c075801f19ca38940728f6d03021d3c32a817f00aa37047e184b502d602740dc81051ade04cc6204055808234f471280ed1b3e03ac3a7865900be073c02a401f9c4e007c0338d9e803f007c6e08e27008234f40c48e2500aa073c02f865901dd017e33c80b8803f389404280411a7a03a462080c7003e38841ea86ed01e6367c0c382b901c2017c70f40f39c4e1314763401f81d2389c6208383003e0472074c8bf008203cc7108e25026635bc1e68e291c420dd40208d3d08ca018c0ea803d00ee039407484811c4e071409687db077a028429d81630eb61fec32e866505da382c36086c503f6010c18984a0825b119436886c3093e1054782400981021bb438886390d9a04b4708859b1c5637fc71180091c420f8c1bd842b19f60f12004c379001104b613e80570502) (ReplayFast.packedGroup 6 0x9641b640c98b82144c36d40b7800208b2042c0f709ca035c80a4009819202142bc8008810b032424780b7010a287a064c0b70026172c2b28a38816f0004055c0b70482032407c8575002602aa064c0b704da090205bc013019603ec05b85cb019e0d6c06440cf81f6004c5bf88450af20bd451c40c98bb20bf205bc0cb01f6004c05b8b7f0ae6032400a821b0e19032e00980cf093a124c0d8808b04361e1406582d4819f004c034804c819b087c49640cb8aea15e451c40c98042127406440ab81560052064ccb90041031e35687dc818314340ed40bd826e02c205cc0130be902d602880b1800200b2055c21b05a902a61c78d42814f15f420e40a58ba21a32050c5d50bc502762d7869d0c1218343058e5906320a6420881c90c0a336a04cc1510231025e05380aa81270ccc25781fc811315d416a40518afe0142040c021010225940d2855c810300044ae8333198e17f40d889590b72122c578834916b900864d0802101023c4c4af4081868e022435190050436024c35886b51002098c0d3808081270224351900504360d1c2f082eb060e08dc10f891905c6028c349867c81133ab43b081b0804327ec010800f00d1020610f891880d30d6c6df4051974e344c2a7837b0181009602882e3088a0092031c01905c60cfc2388757035900b640b842f06520e842384025874200941718817025e08a42178cf506c60cfc2c187351bbe049c3d082d1005a030c0b3886f03ce13b423884dd072a19b423e405185c60d8c2c182f51bbe0e84193404f865a038a01fc57f007d0136027804d00c6271402889bf00d2397c0064069809a018c4e28051010226fa028c0510b52253a026c9c100a20134031cd39009d0146027805104962712028c00f00a226fc02f873b1e2a1754031821b05ee169c389405180d201440068081974e0e3413589b080d327042eb800f122e1f5a031c00f1612005445d405f801e40a2028c04f0fea014417a89be80a3013c0288125138901462f58f1c809f017c040804f13823c4c031404f933e156429b80810afe0144027800d133e3c4c4d8830b091a0ed47478e6b02a231f42d582530662253c1308c5e80a301a410d8093010215fc0278343178e14d46ab80510db901a6027800d133e01a424689b080d3025c10d808900d1025e2bf8080811302044cf8b870ab22702034c04f001a22cc081821b011227140408097170e01a204bc0810b06024e10f890880d3013c006899f071e013c0068069171e0cc46e34089809e00340ee8c2c809f013c02fc9c5133e158427a89c2809f02042bf8db31e26017c0274081810227144cf89bf072215e4044855f044614a438c86e701fa26c4774800c8113267c4df894f072215e42af82230eda0452040c5ff137d01364e285570099013e4e08081009e26fa040c9c1129e15fc09b899f055226c41da85ab087901a64e0899f1cce26c479c83ec80c7197c2bf8ba70a9e0f941bd805f81822e1a02bc33f05c611b2027c94f0bca08ec6e382230626271427086b1060e253c1a2804f06660782027c90900d20452026c9c50bfe26fc814873b1e2a253c025c36718bd00ee38e88d8806f2f0c1e88bba8057083c79482a48003110c0fa8001030a13442bf8037098e00ec27e8447009a1f54432802b0afe00dc025404d83220822025c95502a900ee00084d10afe00dc01581f5088e0c84263841712aa13f400c80731ba900ae2e7857f00021164015810b03ea110c220844701220c4401b8dc902e61f5427e80a5032a2b240c88154806f11541bf4023804e005c55a822a802328f42008a2a8003110c00880010b6e12942bf85b90a5a33e40478022806b15fc2dc8d2e8003110c2bf8011094a07d4000852f0a5a023c67c83a7006a2d5c79b403580460cb401440018a32110c00885bf0002008e252857f1aae173c115833f0045000600884af0b8e146400c803b0afe14d411480530a2a0bcc00b804f0a8205f402b8e4b0a0615fc28c851505e614d410d844300220adc13a85bf095e012c00081f50b9e13bc2208035139a166c01b8089118e227c11c88c2806f032c026803701a9013600984df009900d613a857f0a3229ec440851505e614d410d82b70a16167c1b785850b2a04f41578667037a017c065808100261f3c01a8257009a0ecc33f405f8a2a0adc09e866703621b4c3e7803504ae230c1db867e80af012c0fa857f00ae0d541ab8153088e0f0c2cf40578afe00442df85cf004500ee00884af0886024400884af0a2a015c00a80d500a2145c22184a51c2a006415b8519009607d42bf803b02fa017a01dc0150a2a0adc13a85190afe054c0bc82f3012e00de47888e3118e00dc2ac803a802315fc031808f0b723bec2bf8063011e0004221801d0a2a0f1c0fa85090036135c26c804b0022005468587151c2a05540ae817900bf028c19682f3063900462bf8063011e110c00e8515078e012c1148057002211bc2ae80d5062e017a047c1610a5d018e221857f000207d428484d709b2111c0258d5700c614b467c822b0ef6023c0aa406383ea110c02580010a12136426b857f1aae16e428b85191df614541e3852b002206c4285832105e6018c06a89ed14021004180858510fd023e1b18817078611c2031c01300c602162ec80131051012e221800103ea15fc2e780850a5e342c2df85c70b72)) (q (ReplayFast.packedGroup 6 0x1ffc0398bbb003a0f1c5e183cd10922f4a013c017001e173c2e68c77004e2a1c00982e3045a02bc533402781ba07e200bc027002e003c2e785b10b5a1f64185842b005e0b8c2cd85470d16085c0584027801e00842e785d1074a01b4013803680eb0f7c1ed8bba808b2edc1ee8bd2804f009c3be8a78804f0f3c1eb8a74801f003c00bc07f002e020c01387df00ea0cb400b8083004e01fc3ef85cf16c6022c022407781f2179a02fc5cf0b9a17443d1822301f228ea007c00f05b2173c2e682e30886017c3f780af00ee0204079400f816a003c04a40b5888617442ea85cf0bfe03e42fb873b1e2a02d44c28cd305c624ea05ac5d10baa173c2ff80f91a0d02c6309832d008a0b8417280e103ce0daa04ac32d173902062e782e30b9a02bc2e88081147628341c38932810317442e685cf05c61fbc16c868f0e520c0c00f874d09160a2c4d640778ba21734191872911cd017e2e785cd05c602bc11682e705be07ac02f83fd00ee2d1202fc0fb0b9a173c3f78ba2808b173c2e6822d0089008602f8021066200842b6805e8043017c63a8095004202c44b080b5016227640408c2511850206058805f0b9a020408689eb0682276466084891aea0d140a78338816b331c02f40b180be00b4010855508d20eea050c53701910256016805e8103028430b86150c12017c05880810ad2246c04a896119a63be437b891a8103185c30a860900be155404040b198ea017a050c05f005a008430a8609016e088c11683331c010256789805e8103337c010405f814202d40588081073e017a040c0a1002602042ed8094816b02c40128020816317fc050c0a1123e00942a140a1843e1dac4d2403982a200e2025c7ef0ec9011e7608a5880871624023827f19ed00d614c808a80630d0408f8234805b331c0128d39066600d42fe401b82b20ec400d8f6d01ad00960278025016a160c2e7833f0096205c16882e3004a0244097829502ce186c217843f0002010c1b1827d005a13744188449174e11846d9847501be00c4073810680c71a4c051404b809600961b185830f42111467a8817085e00940d3812700c60f0c16b83531c8a05c428a87f903de043c71e4063885e010c19f85830b9e018c1d54025902e33d40008cdd0049010e171833f06c6160c08580a1059e010c3d08445121633d440b845d02b20d4405c40438b06000402b80e3065a02841ae88170b06042c0918001008602f468980a301621a4c2e2845d0a66073407540bd902e0d8c114822708b602e666e80b181422a2c1df84cf08523912050c33f021603442388363000202843d08185102e1174168845f01b6133a021c1230b06010c05840a18b060b8c00083271bbd012e000858300ad0046008804b06660c940504011947a02e40508011051e28da008c04b017a0042050ca3d01422d8449740119412012c5188a3d01423304244833f01ea13b42ba87b311aa13545158011089e106a07ac60515c628aa05cc0a90095028617589b28097035407e8a3701ea25d4050804b0d5a1d1405c40f581fa28dc06a840b068a0cb40f080f5125d03f62ff80d481eb005410d857d06be25d400782d481e7294c49f8335009901761cd805c81df15fc29780010c9e044a076c7d10426210a075c8591b49014602886a081d3399c24c8e6a81cb262c4bc849112c9036e21d81c0814f029c40040bb976a040c5d0408792fa00f4521407d802617d439d8f15200a2fdc4dd40478b12021c1418dee8073037c73b8073003a00e44278e6a8073064434987c700e60064023803900fa351c7338e010176122423283cd112a087c11189110f86008201ccd471cce34140c08187007101f6039801d085a036c76f8e6a807336d401c807c81b71f1c733819101b602ee05d8e7481b712241e686030116231a03ec4131ce101ee06b887680f300f44bc4077885a09ea028c05101b61cec03b86b500f217fc028407995ee1fda03bc5cf0e761bec337807900fa01dc074857f00f60cfc25e87f1021a1904072407b80a200543cc869500ee01ec10d828c81d31cec35a8af681cb1f9456a877081b7004c81440a78d7a0a8a028c051014e02a62578cc0814f221c0538879160e1c9c35e8af71015029e000805180a2029c054885b00f201f425e86f901d21d2a054c0db198212ac41284b1102a02a441b40db8666330425884ab01b61c0c35e8af701b61bf437787e50fd61f8c1ff876705f5036e03c807d15223a7c41140a780a201e403e884b1076114425f87030d7a2bdc0264051814e039403c807d00ee01ec06d804d10d21e0c57b86b90d761bd4338856f160e2b5417d8861001a1a0c789805081b701f403d80db100a21543fb8f130f7a17841998d3900a2038c17d82ef0f31036e660848915ee1ad457840a78c0a029c3c884d5110e202c57b86b90dea2c1c1028878814f01e403b80eb0f7203b430386bf075a19cc36f8833031a029c06d40ed8afa1ee2075c0eb024620ca075c07900ee0eb4074c575110d029e1c6807d014d03962e683410a921892070c34f0cad001e2f7800681af40c415640d18b020b8c18d40cf847638ca066c21f044613ec28f805b1249032e11180cc8193002c01e40b7867e15a2055c3411ae9002e331800b06d1021639e836c801312240558009010a122405580090116139421681f503a2032405b833f014a) (ReplayFast.packedGroup 6 0xdc00f40498246007e0048949003e0104112804b13a1007e000800914a60124444803f003e339c394404980020024024829f144a294c520800900b62742024c0091112000417a8a53004200244a482bf1481011e22a8006807300840a48039078e03a201ac6930c9e01ea00ac30d0206225a009c39d16ba014c1824009806a009401a85d5002a002410d801301d900d6045821b002640a439d8f150d3217fc8028575139100c64588006804f009c31e402f80d6001a013c00b06821824302860b004e0b8c15281eb00b20db41b8863715162df437981a8804f182c1a081eb004e07ac302800b068201641b6863716fa09cc0f5860b0c0a0d041b68031052a0dc4304814503523964012875e804f0a6404e81aa801707c426c8341012603dc2218025005e0194005808b065a08bc0f280350536009a017c025088603dc1d2802f04ba1a4c3194041808e010426c81f1139601544c88347068208843ae8746808323ac02f8a2102060104024405f808223ac4e5805f000e0a2451d405f91d6017c4a18047094a12ea02fc04709ae272c175887b067e1b541968099132205d407d82f909821a8a020c8eb008e272c43d857100be1fbc19f80690082019a034c4d7067e029436a80990dd5017e47589cb1442040c02f8007089e1e3202fc0470ae2010419f87ee808f011c51d8a4f1396017c4758069024605bc51040699476293c4e582eb12861fbc15f8d4d0042288426984550952332a023c00714761144023405f806e017c4e5406782ca001a02ac06700aa272a033c1f1065a2d5a02fc7ef013e1d9202aca5906820154173822f012d01564a182690166057c0578aac80932d3c4e54037867e160401b404587220082001c00300a901060018458806f000c312402f80062b12013c0030821008e00189cc803b000c2ce400f96f6081c1078243045602b418f400d85ce068a005c5ff0026022c10d876f0112263a003c02f001e330424480070682002c6638d75001a280c1a285508017008c010838f08c2003c0038341004e07ac1998371003a0e941718767045a002c04382231bf500be0078093000d009e789800e804734e4007401d805a003e00e85ff003a004c034801d0026003c01285d5000e00043f989bb009a241c01f85770522269a007c00f003b00745238223003a291c01183910af21cdc063884c8047292c00e8a470a1e00842bc800717461b6439b80fb14260e342548894802f0e4400b401d804a0a9c4de801d0f5e035200ec939137a0a9c07f8a4a802f110c010400f8b962912003c007001e17541ad807c800f3c4c003400f801e001c4de832d03c20d145168041014d003e4de8939043e0a9c3b24007801e001c2ff897d002605da003c00f000e260c52383591495003e00780071306009449c82a71a21003e045821b004a005c1af80010f9625ec00788f8802f0004012808b04361754009876f12d225ec47c84c31301003e727849d05ea0082003ccc1095e00b4003800f002e28a44be836111b9005e663802d141d003e66383331a72008400789690ece28442a980c112420cfc050400f800e0ccc69c8021198212241c9800f04462aa2007c8cf04ca1d9c46f4007998e34e401088db12f6003405d8a26800700dc001800f17ad000e01380070046173c00185ad001e052c0a886110a1217bc00e85b10b9a17441f5854b002e03542aa8076801f009c003860f0c26008c2e7822d009229dc00780d70272034c5b1814b0bde000c2d685b50e7a0cac02f40238006009c1f980230006007401385cf0b9a17440178067008a0f9c5a48bbb08ca1e5a022c02300ce011409a406797a600be007802f1706096c5a1402f804604d4017804581f6000c0038027027221d422187a2805f000c1f58026802f2d7c5e985b10b5a17345df854b002d008e0038027001e1844309860f028a2aec560825b0871000e013800f0c26183c01185bd0005008e3d880268007009c3498027000e05140a880230042007430886130b9a17440d7802f0006011458a8a991686062432d8134808b00742e785cd015d000e0078abb15820a1c001402f804217342e88929052e2b2c24689328047001c0a58026803b001c013814b005e10ec0078613008a008c00e8720808b00bc022805f000e009c03881390b5a16d439e832b0bde022a02fc02700e2003c30981e30109011600980450042017c003802702a22f4a02fc4950269011600380270c22184c3078145002610e2017c007004e054401785cf0ba217fc07c8bce805f001c013861102a21422003c027005e01141f98b9d001e2de40138b9900be09540038b36808b2e7401785cd004217440228b9307a6019a022c02f0b9a00842e8804517220f64033c4b31731011601385cf0ba21cc2017c5cf0b9a17442218021173a0e945c8801309fd009e0138443005e10b40078613038204841b64027804e01b40334027808a009c033c0450042173c2e685d1108e29d400484fe808b011453f802f09fa0f82022c02f00da011421b86110b66194c27e806680db00842e785d1074a050401785cd09fa12ca022c5cf0ba20e940108075008900de007860f0b3d00be541800f170a097c5eb4027885600843aa8074803b184c00782450c2216cc63c85cd1682022c34f40178a7a0352007c59b002e003c01085cf0b9a009c1088a8701ba))) (q (q (ReplayFast.packedGroup 5 0xfc0258205003e00240428c6280c700741968027003600dc3178ef905ee086c042864d0a1601c2026c01d01060cb400d8037009a01ec1d7806300e90136032801b00da0134035408380360074045832d0112013601b8d10803b019400e821f003601b401b80950e5100760268037003a2e8a026c065006e0d043b2804d00ee020c13b401d806e1d9400e40658002025c0018009003e31cc2218064800b00143b2407d9c1a087c1c5405380a6001a027c2c5009d012610f881b1a22012203dcb0b00f5001e0278d1f000d01c66ca807d1d79018e68880708017002c024405381e20b1405f833c80671a0410a8278803b0164081805e8033112c37f80468017023402d40038886014c00180a90002006c0048085011608b42bd8063074a01942948dfb0e360cb43568c5f0111001610f8070800703ec0f884d9068206a400587ed14e600140e5801d10da00640018e510f3a0b4c33e401983963cc400c8f20803b0b7c0f884d9068208640d4400589b203ec0f883410352002c5398f21000a006404c801d1ea200ca04cc1f109b203ec539800b1ca211042238525068206a43f6886d0392030c169824c80a703ec029409784460022040c02100c62632010c5590041018e2af802080c30ed4010405789220082028c4b5081d001e2648006809f1334003404b89aa001a020c4d3000d00fe3028006807b00b401f40378aea007a01ac0090a1a02145f7402785d60ba40334025843e00f402d401b8b020cfc012800b05c6205c223801a804b00a4012802700ca00241718581003e012c287881700ae377c2c2826301b215ac2e480a280570cfc0128581006a018a014c04f02460cfc01b833b003e009c0e38029000e0cfc171858104fa3d8c31b802b0d2640340bd862b0bf619241ae82b300c2100c7e082b100a100de01b80270c6e3cac224403788e2009c0f982e30b02377a013c01f004a002428788170b0a01040138037000e020425c40418b02111440b82e3067e006a004c00900810256004874c80f3002403c40938012039201dc0090075022e0048296811300241cb408780120352042c009015d020e00482dc80cb002403240818012321203fc0090fdd01f60048ca880f700244bc4077801226da03ac00912e101c6004892880db002449f406b8012262a034c009121d019e004895680bf00244d6405b8012240202cc00911710156004893280930024455401f8012274400f802505c601244788201069601644cb404980120124003801f13a20b344cb832d03c229041a2888480970024025405385820f22025c025040101260048049009623c4512801f004a0104100846a8097) (ReplayFast.packedGroup 4 0xa46898e5f058e02445d3851501de36cc0478037001a003c25b823f0b1a16ec2c88cef00160dcc0258c6105b20122006c0050052001c02a806d001a397c68982c700ae086c57887e900b500360028029001221343568085200a01a2005c041009d001e00d8035000a00fc003801d1e6e2ddc009800b08e600e2005c0350002001400e8b77000e004c01e809b1e6e0f1c04381e914c60cf4017800b065a003200ec035000a08342bf805d078e001c07d8001010e0074012802300a90096030802500ae0cb4037806c804b008c03684f10e121c2c78a86ef090a0be2011c57d061100760028035041a00042bf824900ba0f1c043801d004a01e40308dfc803b001401a820d000215fc00380910e5e01741e38149003a002e1b9800a803b00142bf820d0122017400e400b810e09240058d0f19d608ec049400b8076002c03080ce801b39a468180610075001e01a80050afe00fc018839d074600340398035000a15fc01f8031073a0244000800d1bbe1014002857f1b6600040258041008e001c0628023055500c6002857f1b660004018804b803e01441b984011d2900fe04380050afe082c0104035800a00a4043800900fe00fc0028029006900fe2aa8086803b01040238052800b00dc00d801d000a017a00ec04d003a006c196802700c6)) (q (ReplayFast.packedGroup 3 0x34e40058003074a37ea005c0011a720112004c0e3045a3802003c0010152001c78980ab068207ac1b882c903d20d4a003cd39000100163b380008007331c000c01b000a000c000801f010a0004004801718e500160028037001a009c0804005801600140148085001e00dc006800705b2007c40d8eb904d20162003c00700160014014822d001e00342f6832d172e00cc021400f800a007c014800b001200dc00680850026003c688806680270014014800b010a002426d801f030200dc00682ff000a003c03b85df1ada149c7d78ba30032162c6c8400f9c1a0bac13486a90e0a01f437a84130751002e003857f000a) (ReplayFast.packedGroup 2 0x20ccc000802d000202a469c8005000e000c0058f1301c600340048021010200444748a1d06c22932006c0010152000c06580cd00060052005c0011a720014001800b001a08b4587833f00560b8c632869b0ea23952006c0010446))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28690 : (runProg 6 (evenMask 217) (s28690,get4 s28690 0) p28690).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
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
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h26 h28 h30 h38 h46 h47 h63 h64 h76 h84 h90 h93 h96 h102 h104 h107 h116 h117 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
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
  have u12 := (R u76 Z546 76)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s28690 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4405 u93 93) u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u1 Z827 1),(R Z5703 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u38 Z1879 38),(R Z6746 u116 116),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z3121 u116 116),(R (R Z7529 u28 28) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4702,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1079,Z6016,Z1079,Z1079⟩,⟨Z2198,(R Z6878 u47 47),Z2198,Z2198⟩,⟨Z3501,(R Z7801 u116 116),Z3501,Z3501⟩⟩,⟨⟨Z458,Z5220,Z458,Z458⟩,⟨Z1352,Z6252,Z1352,Z1352⟩,⟨(R u104 Z2489 104),(R Z6992 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3739⟩,⟨⟨Z652,(R Z5484 u117 117),Z652,Z652⟩,⟨(R u65 Z1695 65),Z6512,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7276 u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z4092⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4554 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u20 Z877 20),Z5777,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1977,Z6780,Z1977,Z1977⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z7590 u28 28),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4956,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1121,Z6060,Z1121,Z1121⟩,⟨(R Z2266 u12 12),(R Z6898 u47 47),(R Z2266 u12 12),(R Z2266 u12 12)⟩,Z3550⟩,⟨⟨(R Z518 u12 12),Z5269,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1388,Z6316,Z1388,Z1388⟩,⟨Z2576,Z7060,Z2576,Z2576⟩,Z3805⟩,⟨⟨Z695,(R Z5526 u93 93),Z695,Z695⟩,⟨Z1754,(R Z6568 u28 28),Z1754,Z1754⟩,⟨(R u57 Z2939 57),Z7325,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4216⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4603 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z961,(R (R Z5812 u107 107) u117 117),Z961,Z961⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6808 u28 28),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3372,(R Z7633 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z332 71),Z4996,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),Z6126,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2325,Z6928,Z2325,Z2325⟩,Z3610⟩,⟨⟨(R u76 Z584 76),(R Z5299 u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z6380,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨Z2652,(R Z7105 u116 116),Z2652,Z2652⟩,Z3862⟩,⟨⟨(R u71 Z736 71),(R Z5567 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1791,(R Z6644 u47 47),Z1791,Z1791⟩,⟨(R u121 Z2959 121),(R Z7413 u28 28),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4322⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4651,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R u20 Z992 20) u28 28),Z5964,(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨Z2136,(R Z6836 u47 47),Z2136,Z2136⟩,⟨Z3427,(R (R Z7738 u28 28) u47 47),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z368 71),(R Z5032 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u96 Z1222 96),(R Z6196 u28 28),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2431,Z6959,Z2431,Z2431⟩,Z3707⟩,⟨⟨Z605,Z5449,Z605,Z605⟩,⟨(R u96 Z1643 96),Z6436,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u20 Z2686 20),(R Z7186 u116 116),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3885⟩,⟨⟨(R (R Z784 u12 12) u32 32),(R Z5674 u107 107),(R (R Z784 u12 12) u32 32),(R (R Z784 u12 12) u32 32)⟩,⟨(R Z1839 u40 40),Z6715,(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7502 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4374 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4414 u93 93),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z843 65),(R Z5756 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1919 u102 102),Z6757,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u126 Z3197 126),(R (R Z7564 u47 47) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4716 u117 117),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1095,(R Z6024 u116 116),Z1095,Z1095⟩,⟨Z2242,Z6885,Z2242,Z2242⟩,⟨Z3517,(R Z7821 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z467 76),(R Z5228 u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1364 u28 28),Z6268,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2503 u128 128),(R Z7020 u116 116),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3759⟩,⟨⟨Z663,(R Z5490 u117 117),Z663,Z663⟩,⟨(R u65 Z1704 65),(R Z6526 u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u63 Z2839 63),Z7295,(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4103⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4566,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z909,(R Z5790 u107 107),Z909,Z909⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6791 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3319,(R (R Z7595 u28 28) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z319 71),(R Z4962 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1126,Z6076,Z1126,Z1126⟩,⟨(R u76 Z2283 76),Z6903,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3568⟩,⟨⟨(R Z545 u107 107),Z5275,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1392,Z6336,Z1392,Z1392⟩,⟨(R Z2586 u58 58),Z7069,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3820⟩,⟨⟨Z701,(R Z5544 u93 93),Z701,Z701⟩,⟨(R Z1761 u102 102),Z6588,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2947 57),Z7349,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4224⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4616 u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z968 u84 84),(R Z5828 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z6815 u47 47),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3382,(R Z7643 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z336 7),(R Z5012 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),Z6148,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2344,(R Z6936 u28 28),Z2344,Z2344⟩,Z3632⟩,⟨⟨(R u76 Z588 76),(R Z5308 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u63 Z1568 63),(R Z6394 u116 116),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2662 u116 116),Z7154,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3868⟩,⟨⟨(R u71 Z745 71),(R (R Z5573 u93 93) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1816 u107 107),(R Z6664 u47 47),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2963 121),(R Z7442 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4336 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4659 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1032,Z5976,Z1032,Z1032⟩,⟨(R (R Z2159 u46 46) u58 58),(R (R Z6845 u28 28) u47 47),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3443,(R (R Z7751 u28 28) u47 47),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z389 1),Z5042,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6212,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2451 u127 127),Z6965,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3715⟩,⟨⟨Z620,Z5465,Z620,Z620⟩,⟨(R (R u96 Z1654 96) u128 128),Z6452,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨(R Z2740 u61 61),Z7203,(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3967⟩,⟨⟨(R u76 Z795 76),Z5681,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u104 Z1849 104),Z6723,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z3046 121),Z7508,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4386 u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4474,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z851 65),Z5763,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1923 u117 117),Z6765,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3205 126),(R Z7578 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z287,Z4927,Z287,Z287⟩,⟨Z1103,Z6036,Z1103,Z1103⟩,⟨Z2247,Z6889,Z2247,Z2247⟩,⟨Z3524,(R (R Z7830 u47 47) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z479 76),Z5248,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1373,(R Z6288 u116 116),Z1373,Z1373⟩,⟨(R u57 Z2518 57),Z7037,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3765⟩,⟨⟨Z680,Z5497,Z680,Z680⟩,⟨(R u38 Z1724 38),(R Z6538 u28 28),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u120 Z2857 120),Z7300,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4582,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5797 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R Z6796 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3324,Z7614,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z324 71),(R Z4971 u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),Z6100,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u76 Z2288 76),Z6919,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3574⟩,⟨⟨(R u76 Z576 76),(R (R Z5281 u107 107) u117 117),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u76 Z1430 76),Z6352,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2610 u116 116),Z7074,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3833⟩,⟨⟨Z705,(R (R Z5552 u93 93) u107 107),Z705,Z705⟩,⟨Z1770,Z6600,Z1770,Z1770⟩,⟨(R u121 Z2951 121),(R Z7358 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4235⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4631,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u20 Z974 20),(R Z5843 u117 117),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u57 Z2095 57),Z6823,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,(R Z7675 u47 47),Z3388,Z3388⟩⟩,⟨⟨(R u7 Z342 7),(R Z5022 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z6164 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u126 Z2377 126),Z6942,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3647⟩,⟨⟨(R u76 Z592 76),(R Z5425 u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u96 Z1585 96),Z6408,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2668,(R Z7168 u116 116),Z2668,Z2668⟩,Z3876⟩,⟨⟨(R u71 Z751 71),(R (R Z5582 u93 93) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1822,(R Z6692 u47 47),Z1822,Z1822⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7490,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4350⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4675,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1047,(R Z5992 u28 28),Z1047,Z1047⟩,⟨Z2175,Z6859,Z2175,Z2175⟩,⟨Z3456,(R (R Z7757 u28 28) u116 116),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z418 65),(R Z5052 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u57 Z1254 57),(R Z6228 u116 116),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),Z6973,(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2475 u40 40) u46 46) u47 47) u64 64)⟩,Z3722⟩,⟨⟨Z626,Z5471,Z626,Z626⟩,⟨(R (R u96 Z1658 96) u128 128),Z6472,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2772,Z7220,Z2772,Z2772⟩,(R Z4067 u93 93)⟩,⟨⟨(R u96 Z800 96),Z5688,(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u104 Z1857 104),Z6732,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z3071,Z7513,Z3071,Z3071⟩,(R Z4391 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4490,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,(R Z5770 u117 117),Z859,Z859⟩,⟨(R (R (R u38 Z1946 38) u40 40) u46 46),Z6770,(R (R (R u38 Z1946 38) u40 40) u46 46),(R (R (R u38 Z1946 38) u40 40) u46 46)⟩,⟨(R u126 Z3209 126),(R Z7585 u47 47),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4933 u117 117),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1114,Z6046,Z1114,Z1114⟩,⟨Z2254,Z6893,Z2254,Z2254⟩,⟨Z3531,(R (R Z7852 u47 47) u116 116),Z3531,Z3531⟩⟩,⟨⟨Z493,Z5252,Z493,Z493⟩,⟨Z1381,Z6300,Z1381,Z1381⟩,⟨(R u121 Z2542 121),Z7055,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3782⟩,⟨⟨Z690,(R Z5522 u93 93),Z690,Z690⟩,⟨Z1741,(R Z6554 u28 28),Z1741,Z1741⟩,⟨(R u120 Z2908 120),Z7309,(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4594 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u20 Z919 20),(R (R Z5803 u107 107) u117 117),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u71 Z2022 71),Z6802,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3351,Z7622,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z328 71),(R Z4977 u93 93),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),Z6112,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6923,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,Z3594⟩,⟨⟨(R u76 Z580 76),Z5290,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6364 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2619,Z7082,Z2619,Z2619⟩,Z3858⟩,⟨⟨(R u7 Z716 7),(R Z5561 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1787,(R Z6620 u47 47),Z1787,Z1787⟩,⟨(R u121 Z2955 121),(R Z7392 u47 47),(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4247⟩⟩,⟨⟨⟨Z87,Z4642,Z87,Z87⟩,⟨(R u20 Z982 20),(R Z5858 u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u121 Z2119 121),Z6830,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3415,(R Z7703 u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5027 u107 107),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1182,Z6178,Z1182,Z1182⟩,⟨(R u126 Z2390 126),Z6950,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3663⟩,⟨⟨(R u76 Z596 76),Z5444,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u96 Z1635 96),Z6422,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨(R u20 Z2676 20),Z7177,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3880⟩,⟨⟨(R Z780 u12 12),Z5667,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1832,(R (R Z6704 u47 47) u116 116),Z1832,Z1832⟩,⟨(R u57 Z3021 57),Z7495,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4355 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4687,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z6002,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2185,Z6865,Z2185,Z2185⟩,⟨Z3471,(R (R Z7767 u28 28) u47 47),Z3471,Z3471⟩⟩,⟨⟨Z436,Z5214,Z436,Z436⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6240,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u104 Z2482 104),Z6983,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3733⟩,⟨⟨Z647,(R Z5479 u107 107),Z647,Z647⟩,⟨(R u1 Z1672 1),(R Z6494 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7244,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z4082⟩,⟨⟨(R u1 Z814 1),(R Z5694 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u38 Z1873 38),(R Z6738 u28 28),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7520 u116 116),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R Z4400 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4406 u93 93) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z828 1),(R Z5753 u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1885,Z6748,Z1885,Z1885⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7550 u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4703,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1082,(R Z6018 u47 47),Z1082,Z1082⟩,⟨Z2204,(R Z6879 u116 116),Z2204,Z2204⟩,⟨Z3503,(R Z7812 u47 47),Z3503,Z3503⟩⟩,⟨⟨(R u26 Z459 26),(R Z5223 u93 93),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1353,(R Z6256 u28 28),Z1353,Z1353⟩,⟨(R u104 Z2491 104),(R (R Z6998 u28 28) u47 47),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3741⟩,⟨⟨Z653,Z5486,Z653,Z653⟩,⟨(R u65 Z1698 65),Z6518,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2816 126),(R Z7287 u47 47),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4555 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u26 (R u20 Z879 20) 26),(R Z5779 u117 117),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,⟨(R u7 Z1990 7),Z6782,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z7591 u28 28),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4957 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1123,(R Z6064 u28 28),Z1123,Z1123⟩,⟨Z2280,(R Z6899 u116 116),Z2280,Z2280⟩,Z3563⟩,⟨⟨Z519,Z5270,Z519,Z519⟩,⟨Z1389,Z6320,Z1389,Z1389⟩,⟨(R Z2581 u58 58),Z7061,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3806⟩,⟨⟨Z696,(R (R Z5528 u93 93) u117 117),Z696,Z696⟩,⟨Z1758,Z6572,Z1758,Z1758⟩,⟨(R u57 Z2940 57),Z7332,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4607 u107 107) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z964 u84 84),Z5823,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6811,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3373,Z7636,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z333 71),Z4997,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),Z6128,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2334,Z6932,Z2334,Z2334⟩,Z3611⟩,⟨⟨(R u76 Z585 76),Z5301,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u126 Z1546 126),Z6386,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2658,(R Z7126 u116 116),Z2658,Z2658⟩,Z3863⟩,⟨⟨(R u71 Z739 71),(R (R Z5568 u93 93) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1813 u107 107),(R Z6646 u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2960 121),Z7416,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4330⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4654,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,Z5968,Z1023,Z1023⟩,⟨Z2145,(R Z6837 u116 116),Z2145,Z2145⟩,⟨Z3428,(R Z7740 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5034,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u120 (R u96 Z1223 96) 120),Z6200,(R u120 (R u96 Z1223 96) 120),(R u120 (R u96 Z1223 96) 120)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6960,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3708⟩,⟨⟨Z606,(R Z5450 u117 117),Z606,Z606⟩,⟨(R u96 Z1644 96),(R Z6440 u47 47),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2722,Z7193,Z2722,Z2722⟩,Z3886⟩,⟨⟨(R u76 Z785 76),(R Z5675 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u104 Z1845 104),Z6716,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z3032 57),Z7503,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4375 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4415 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z845 65),(R (R Z5757 u107 107) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6761 u47 47),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u126 Z3198 126),(R Z7568 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u38 Z266 38),Z4922,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨(R Z1098 u30 30),Z6028,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2243,Z6886,Z2243,Z2243⟩,⟨Z3519,Z7822,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z470 76),(R Z5229 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R Z1365 u28 28),Z6272,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2507,(R Z7025 u116 116),Z2507,Z2507⟩,Z3760⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5492,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1706,(R Z6528 u116 116),Z1706,Z1706⟩,⟨(R u63 Z2840 63),(R Z7297 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩,(R Z4105 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4571,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5791 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6793,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3320,(R Z7596 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z320 71),Z4964,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1127,Z6080,Z1127,Z1127⟩,⟨(R u76 Z2284 76),Z6905,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3569⟩,⟨⟨(R u76 Z573 76),(R Z5278 u107 107),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1393,(R Z6340 u47 47),Z1393,Z1393⟩,⟨Z2596,Z7070,Z2596,Z2596⟩,Z3823⟩,⟨⟨Z702,(R (R Z5547 u93 93) u117 117),Z702,Z702⟩,⟨Z1762,(R Z6592 u47 47),Z1762,Z1762⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7351 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4623,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R Z5833 u117 117),Z969,Z969⟩,⟨Z2083,(R Z6816 u116 116),Z2083,Z2083⟩,⟨Z3384,(R Z7646 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z337 7),Z5014,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z6154,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2345,Z6937,Z2345,Z2345⟩,Z3633⟩,⟨⟨(R u76 Z589 76),(R Z5419 u93 93),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u63 Z1569 63),(R Z6396 u116 116),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2663 u116 116),(R Z7155 u47 47),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3873⟩,⟨⟨(R u71 Z746 71),(R Z5575 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1818,(R Z6668 u116 116),Z1818,Z1818⟩,⟨(R u121 Z2964 121),(R Z7471 u47 47),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4340⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4660 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1038,Z5980,Z1038,Z1038⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z6846 u28 28) u116 116),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3445,(R (R Z7752 u28 28) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z392 1),Z5045,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z6220,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6968 u47 47),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3716⟩,⟨⟨Z621,Z5466,Z621,Z621⟩,⟨(R (R u96 Z1655 96) u128 128),(R Z6456 u28 28),(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨(R Z2741 u61 61),Z7204,(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z4056⟩,⟨⟨(R u96 (R u76 Z796 76) 96),Z5682,(R u96 (R u76 Z796 76) 96),(R u96 (R u76 Z796 76) 96)⟩,⟨(R u104 Z1851 104),Z6724,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z3048 121),(R Z7509 u47 47),(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4387 u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4478 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z853 65),Z5766,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1931 38),Z6767,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 Z3206 126),Z7581,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z294,(R Z4928 u107 107),Z294,Z294⟩,⟨Z1105,Z6038,Z1105,Z1105⟩,⟨Z2248,Z6890,Z2248,Z2248⟩,⟨Z3527,(R Z7831 u47 47),Z3527,Z3527⟩⟩,⟨⟨(R u76 Z481 76),(R Z5249 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1375,Z6292,Z1375,Z1375⟩,⟨Z2530,Z7039,Z2530,Z2530⟩,Z3776⟩,⟨⟨Z683,(R Z5499 u117 117),Z683,Z683⟩,⟨Z1726,(R Z6542 u28 28),Z1726,Z1726⟩,⟨(R u120 Z2858 120),Z7303,(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4116⟩⟩,⟨⟨⟨Z35,Z4583,Z35,Z35⟩,⟨(R Z915 u90 90),(R (R Z5798 u107 107) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2018 71),Z6797,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3325,(R Z7615 u47 47),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z325 71),(R Z4972 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),Z6104,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2289 u107 107),Z6920,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3589⟩,⟨⟨(R u76 Z577 76),(R Z5283 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u96 (R u76 Z1439 76) 96),Z6354,(R u96 (R u76 Z1439 76) 96),(R u96 (R u76 Z1439 76) 96)⟩,⟨Z2611,Z7075,Z2611,Z2611⟩,Z3835⟩,⟨⟨(R u7 Z707 7),(R (R Z5554 u93 93) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1771,Z6602,Z1771,Z1771⟩,⟨(R u121 Z2952 121),(R (R Z7359 u28 28) u47 47),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4236⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4632,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z976 20),(R Z5848 u117 117),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u57 Z2102 57),Z6825,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3390,(R Z7676 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z361 71),(R Z5023 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),Z6168,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u126 Z2380 126),Z6946,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3649⟩,⟨⟨(R u76 Z593 76),(R Z5426 u93 93),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z6410 u28 28),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2669,(R (R Z7170 u47 47) u116 116),Z2669,Z2669⟩,Z3877⟩,⟨⟨Z754,(R Z5663 u107 107),Z754,Z754⟩,⟨Z1826,(R Z6694 u116 116),Z1826,Z1826⟩,⟨Z3018,(R Z7491 u28 28),Z3018,Z3018⟩,Z4352⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4679 u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1049,Z5996,Z1049,Z1049⟩,⟨Z2177,(R Z6860 u47 47),Z2177,Z2177⟩,⟨Z3458,(R (R Z7763 u28 28) u47 47),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z424 65),Z5210,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),Z6232,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6976,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3727⟩,⟨⟨Z629,(R Z5474 u107 107),Z629,Z629⟩,⟨Z1659,(R Z6484 u47 47),Z1659,Z1659⟩,⟨(R u62 Z2777 62),(R Z7224 u47 47),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4068 u93 93)⟩,⟨⟨(R u96 (R u76 Z801 76) 96),(R Z5689 u117 117),(R u96 (R u76 Z801 76) 96),(R u96 (R u76 Z801 76) 96)⟩,⟨(R u104 Z1862 104),Z6733,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7515,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R Z4392 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4495,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,Z5772,Z864,Z864⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),Z6772,(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7586 u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R Z298 u102 102),Z4935,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1115,Z6048,Z1115,Z1115⟩,⟨Z2256,Z6894,Z2256,Z2256⟩,Z3533⟩,⟨⟨Z512,Z5253,Z512,Z512⟩,⟨Z1384,Z6304,Z1384,Z1384⟩,⟨(R u121 Z2547 121),Z7056,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3783⟩,⟨⟨Z691,(R (R Z5523 u93 93) u107 107),Z691,Z691⟩,⟨Z1746,(R (R Z6560 u28 28) u47 47),Z1746,Z1746⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7313,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4595 u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u20 Z926 20),(R Z5805 u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u71 Z2023 71),(R Z6804 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3352,(R Z7627 u47 47),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z329 71),Z4992,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),Z6114,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6924,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,Z3595⟩,⟨⟨(R u76 Z581 76),Z5292,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1470 u30 30) u61 61),Z6368,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2620,Z7096,Z2620,Z2620⟩,Z3859⟩,⟨⟨(R u7 Z719 7),(R (R Z5562 u93 93) u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,(R Z6622 u116 116),Z1788,Z1788⟩,⟨(R u121 Z2956 121),(R Z7393 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4248⟩⟩,⟨⟨⟨Z88,Z4643,Z88,Z88⟩,⟨(R u20 Z983 20),(R Z5864 u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u121 Z2126 121),Z6832,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3422,(R Z7716 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z365 71),Z5029,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1206 u32 32) u56 56),Z6180,(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨(R u126 Z2393 126),Z6953,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3674⟩,⟨⟨(R u76 Z597 76),(R Z5445 u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u96 Z1637 96),Z6424,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2680,Z7179,Z2680,Z2680⟩,Z3881⟩,⟨⟨(R (R Z781 u12 12) u32 32),(R Z5668 u117 117),(R (R Z781 u12 12) u32 32),(R (R Z781 u12 12) u32 32)⟩,⟨Z1833,(R Z6708 u47 47),Z1833,Z1833⟩,⟨(R u57 Z3022 57),Z7497,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4356 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4688,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),Z6004,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2186,(R Z6866 u47 47),Z2186,Z2186⟩,⟨Z3472,(R Z7780 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z440,Z5216,Z440,Z440⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6244,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2484,Z6986,Z2484,Z2484⟩,Z3735⟩,⟨⟨(R Z649 u93 93),Z5481,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1689 65),(R Z6496 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2790 62),(R Z7246 u116 116),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4084⟩,⟨⟨(R u1 Z817 1),Z5696,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z1874 38),Z6741,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7523 u28 28),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩,(R Z4402 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4407 u93 93) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z830 1),(R Z5754 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1888,Z6750,Z1888,Z1888⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7561 u47 47),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4714 u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1083,(R Z6020 u47 47),Z1083,Z1083⟩,⟨(R Z2210 u47 47),(R Z6883 u116 116),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3505,(R Z7813 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u26 Z460 26),(R (R Z5226 u93 93) u107 107),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1358,Z6260,Z1358,Z1358⟩,⟨(R u104 Z2495 104),(R (R Z6999 u28 28) u116 116),(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3756⟩,⟨⟨Z654,Z5488,Z654,Z654⟩,⟨(R u65 Z1700 65),(R Z6522 u47 47),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2825,Z7293,Z2825,Z2825⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4559,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u26 Z882 26),(R Z5784 u117 117),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u7 Z1993 7),Z6786,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3317,(R Z7593 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z317 7),Z4958,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1124,Z6068,Z1124,Z1124⟩,⟨(R u76 Z2281 76),Z6900,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3564⟩,⟨⟨(R u76 Z522 76),Z5271,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1390,Z6324,Z1390,Z1390⟩,⟨(R Z2582 u58 58),Z7064,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3808⟩,⟨⟨Z699,(R Z5530 u93 93),Z699,Z699⟩,⟨(R Z1759 u102 102),Z6576,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2941 57),(R Z7333 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4220 u107 107)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4608 u107 107) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z966 u84 84),(R Z5824 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6812,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3375,Z7637,Z3375,Z3375⟩⟩,⟨⟨Z334,(R Z4998 u117 117),Z334,Z334⟩,⟨(R u71 Z1158 71),Z6136,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2336,Z6933,Z2336,Z2336⟩,Z3613⟩,⟨⟨(R u76 Z586 76),(R Z5303 u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1553,(R Z6390 u47 47),Z1553,Z1553⟩,⟨(R Z2660 u116 116),(R Z7133 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3864⟩,⟨⟨(R u71 Z740 71),(R Z5570 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1814,(R Z6648 u116 116),Z1814,Z1814⟩,⟨(R u121 Z2961 121),(R Z7420 u47 47),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4332⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4655,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1027,Z5972,Z1027,Z1027⟩,⟨Z2151,(R Z6840 u28 28),Z2151,Z2151⟩,⟨Z3430,(R (R Z7745 u28 28) u47 47),Z3430,Z3430⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5036,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u120 Z1224 120),Z6204,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2449 u107 107),(R Z6961 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3710⟩,⟨⟨Z609,Z5452,Z609,Z609⟩,⟨(R u96 Z1646 96),(R Z6444 u116 116),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2731,(R Z7199 u47 47),Z2731,Z2731⟩,Z3898⟩,⟨⟨(R u96 Z787 96),(R (R Z5676 u107 107) u117 117),(R u96 Z787 96),(R u96 Z787 96)⟩,⟨Z1846,Z6718,Z1846,Z1846⟩,⟨(R u57 Z3033 57),Z7505,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4383 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4416 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z847 65),(R Z5759 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z6762 u116 116),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R u126 Z3199 126),Z7572,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4923 u93 93),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R Z1101 u30 30),Z6030,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2244,Z6887,Z2244,Z2244⟩,⟨Z3521,(R Z7827 u47 47),Z3521,Z3521⟩⟩,⟨⟨Z473,(R (R Z5231 u93 93) u117 117),Z473,Z473⟩,⟨Z1369,Z6280,Z1369,Z1369⟩,⟨(R u57 Z2509 57),Z7026,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3762⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5494,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1712,Z6532,Z1712,Z1712⟩,⟨(R u63 Z2842 63),Z7298,(R u63 Z2842 63),(R u63 Z2842 63)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4575 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5794 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6794,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3321,(R Z7603 u116 116),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z321 71),(R Z4967 u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1128,(R Z6092 u47 47),Z1128,Z1128⟩,⟨(R u76 Z2286 76),(R Z6907 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3570⟩,⟨⟨(R u76 Z574 76),(R Z5279 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u96 (R u76 Z1426 76) 96),(R Z6344 u116 116),(R u96 (R u76 Z1426 76) 96),(R u96 (R u76 Z1426 76) 96)⟩,⟨(R Z2607 u116 116),(R Z7072 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3824⟩,⟨⟨Z703,(R Z5549 u93 93),Z703,Z703⟩,⟨(R Z1764 u102 102),(R Z6594 u116 116),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z2949 121),(R Z7353 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4231⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4628,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u20 Z971 20),Z5838,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u57 Z2086 57),Z6818,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3385,(R (R Z7649 u28 28) u47 47),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z339 7),Z5019,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R Z6160 u47 47),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2346,Z6938,Z2346,Z2346⟩,Z3642⟩,⟨⟨(R u76 Z590 76),(R Z5423 u93 93),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R Z1574 u32 32),Z6400,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2664 u116 116),(R Z7156 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3874⟩,⟨⟨(R u71 Z748 71),(R (R Z5577 u93 93) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1820,Z6672,Z1820,Z1820⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7472 u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4342⟩⟩,⟨⟨⟨Z141,Z4666,Z141,Z141⟩,⟨Z1044,Z5984,Z1044,Z1044⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6854 u116 116),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3447,(R Z7753 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z398 1),(R Z5047 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z6224 u47 47),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6969 u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3718⟩,⟨⟨Z623,Z5468,Z623,Z623⟩,⟨(R (R u96 Z1656 96) u128 128),Z6460,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R Z2744 u61 61),(R Z7213 u116 116),(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z4062⟩,⟨⟨(R u76 Z797 76),Z5685,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1853,(R Z6729 u116 116),Z1853,Z1853⟩,⟨(R u121 Z3059 121),(R Z7510 u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4388 u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4483,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),Z5768,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1943 38),Z6768,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u126 Z3207 126),Z7582,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z295 u102 102),Z4929,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1108,Z6040,Z1108,Z1108⟩,⟨Z2250,(R Z6891 u28 28),Z2250,Z2250⟩,⟨Z3528,(R (R Z7840 u47 47) u116 116),Z3528,Z3528⟩⟩,⟨⟨Z484,Z5250,Z484,Z484⟩,⟨Z1376,Z6294,Z1376,Z1376⟩,⟨(R u121 Z2535 121),(R Z7050 u47 47),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3778⟩,⟨⟨Z684,Z5501,Z684,Z684⟩,⟨(R u38 Z1729 38),(R Z6544 u28 28),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7307,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4194⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4584,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5800 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2019 71),Z6799,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3326,(R Z7616 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z326 71),(R Z4974 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),Z6106,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2295,Z6921,Z2295,Z2295⟩,Z3591⟩,⟨⟨(R u76 Z578 76),Z5287,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1459,Z6356,Z1459,Z1459⟩,⟨(R Z2612 u116 116),Z7078,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3837⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,Z6608,Z1773,Z1773⟩,⟨(R u121 Z2953 121),(R (R Z7360 u28 28) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4635 u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u20 Z977 20),(R Z5853 u117 117),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u121 Z2115 121),(R Z6827 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3412,(R Z7689 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z362 71),(R Z5024 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1174 71),Z6172,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u126 Z2384 126),Z6947,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3651⟩,⟨⟨(R u76 Z594 76),(R (R Z5427 u93 93) u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u96 Z1633 96),(R Z6412 u28 28),(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨(R u20 Z2670 20),Z7173,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3878⟩,⟨⟨Z758,Z5665,Z758,Z758⟩,⟨Z1827,Z6700,Z1827,Z1827⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7492,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R Z4353 u117 117)⟩⟩,⟨⟨⟨Z194,(R Z4680 u117 117),Z194,Z194⟩,⟨(R Z1072 u117 117),Z5998,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2180,(R Z6861 u116 116),Z2180,Z2180⟩,⟨Z3469,(R (R Z7764 u28 28) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z428 65),Z5212,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1277 121),Z6234,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),Z6978,(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64),(R (R (R (R Z2478 u40 40) u46 46) u47 47) u64 64)⟩,Z3729⟩,⟨⟨Z632,(R Z5476 u107 107),Z632,Z632⟩,⟨(R u1 Z1663 1),(R Z6488 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z7232,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,Z4074⟩,⟨⟨(R u96 (R u76 Z803 76) 96),Z5691,(R u96 (R u76 Z803 76) 96),(R u96 (R u76 Z803 76) 96)⟩,⟨(R Z1868 u116 116),Z6735,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7516,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4499 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u26 (R u20 Z866 20) 26),Z5774,(R u26 (R u20 Z866 20) 26),(R u26 (R u20 Z866 20) 26)⟩,⟨(R (R u38 Z1949 38) u46 46),Z6775,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u63 Z3229 63),(R Z7588 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4952 u93 93),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1118,Z6052,Z1118,Z1118⟩,⟨Z2259,Z6895,Z2259,Z2259⟩,Z3534⟩,⟨⟨(R Z514 u12 12),(R Z5254 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1386,Z6308,Z1386,Z1386⟩,⟨(R u121 Z2548 121),(R Z7058 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3801⟩,⟨⟨Z692,(R Z5524 u93 93),Z692,Z692⟩,⟨Z1752,(R (R Z6562 u28 28) u116 116),Z1752,Z1752⟩,⟨(R u120 (R u104 Z2920 104) 120),Z7320,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4598 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z943,(R (R Z5807 u107 107) u117 117),Z943,Z943⟩,⟨(R u104 Z2061 104),Z6806,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3353,(R Z7628 u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u71 Z330 71),(R Z4993 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),Z6120,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6925,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,Z3596⟩,⟨⟨(R u76 Z582 76),(R Z5294 u117 117),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1472 u30 30) u61 61),Z6374,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2623,(R Z7097 u28 28),Z2623,Z2623⟩,Z3860⟩,⟨⟨(R u7 Z722 7),(R Z5564 u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1789,Z6632,Z1789,Z1789⟩,⟨(R u121 Z2957 121),Z7399,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4644,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u20 Z986 20),Z5956,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u121 Z2128 121),Z6833,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3424,(R Z7727 u47 47),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z366 71),Z5030,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 Z1212 120),Z6184,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2396 u102 102),Z6955,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3675⟩,⟨⟨(R u76 Z598 76),Z5447,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u96 Z1638 96),Z6428,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨(R u20 Z2681 20),Z7181,(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3882⟩,⟨⟨(R Z782 u32 32),Z5670,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1834,(R Z6712 u116 116),Z1834,Z1834⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7499 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,Z4362⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4695 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,Z6008,Z1076,Z1076⟩,⟨Z2187,(R Z6867 u116 116),Z2187,Z2187⟩,⟨Z3473,Z7799,Z3473,Z3473⟩⟩,⟨⟨Z447,Z5217,Z447,Z447⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6246,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u104 Z2485 104),Z6988,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3737⟩,⟨⟨(R Z650 u93 93),Z5482,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1692 65),Z6500,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u38 Z2792 38) 62),(R (R Z7254 u28 28) u47 47),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,(R Z4086 u107 107)⟩,⟨⟨(R u1 Z823 1),(R Z5698 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u38 Z1876 38),Z6744,(R u38 Z1876 38),(R u38 Z1876 38)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7524 u28 28),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩,(R Z4403 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4408 u93 93) u117 117),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z840 65),(R Z5755 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1897,Z6753,Z1897,Z1897⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),(R Z7562 u116 116),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u58 58) u61 61) 62) u64 64)⟩⟩,⟨⟨Z247,(R Z4715 u117 117),Z247,Z247⟩,⟨Z1088,(R Z6022 u116 116),Z1088,Z1088⟩,⟨(R Z2212 u47 47),Z6884,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3512,(R (R Z7815 u47 47) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R Z462 u12 12),(R Z5227 u93 93),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1363 u28 28),Z6264,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u104 Z2498 104),Z7009,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3758⟩,⟨⟨Z657,Z5489,Z657,Z657⟩,⟨(R u65 Z1701 65),(R Z6524 u47 47),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u63 Z2836 63),Z7294,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4562,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,(R Z5789 u107 107),Z897,Z897⟩,⟨(R u7 Z1996 7),(R Z6790 u47 47),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3318,(R (R Z7594 u28 28) u47 47),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z318 71),Z4961,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1125,Z6074,Z1125,Z1125⟩,⟨Z2282,Z6901,Z2282,Z2282⟩,Z3566⟩,⟨⟨(R u76 Z525 76),(R Z5273 u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1391,Z6328,Z1391,Z1391⟩,⟨(R Z2585 u58 58),Z7068,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3809⟩,⟨⟨Z700,(R Z5543 u93 93),Z700,Z700⟩,⟨(R Z1760 u102 102),Z6580,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2946 57),Z7346,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4223⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4614 u107 107),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z967 u84 84),Z5826,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6814,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3376,Z7639,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z335 7),Z5000,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),Z6144,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2342,Z6934,Z2342,Z2342⟩,Z3620⟩,⟨⟨(R u76 Z587 76),Z5305,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u63 Z1566 63),(R Z6392 u47 47),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2661 u116 116),(R (R Z7135 u28 28) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3866⟩,⟨⟨(R u71 Z742 71),(R Z5572 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1815 u107 107),Z6652,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2962 121),(R Z7421 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4658 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1028,Z5974,Z1028,Z1028⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6844 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3441,(R (R Z7746 u28 28) u116 116),Z3441,Z3441⟩⟩,⟨⟨Z387,Z5040,Z387,Z387⟩,⟨(R u120 (R u96 Z1228 96) 120),Z6208,(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6964,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3713⟩,⟨⟨Z615,(R Z5464 u107 107),Z615,Z615⟩,⟨(R u96 Z1649 96),Z6448,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2735,Z7202,Z2735,Z2735⟩,Z3914⟩,⟨⟨(R u96 (R u76 Z790 76) 96),(R Z5678 u107 107),(R u96 (R u76 Z790 76) 96),(R u96 (R u76 Z790 76) 96)⟩,⟨Z1848,Z6720,Z1848,Z1848⟩,⟨(R u57 Z3034 57),Z7506,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4384 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4473,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z5762,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1922 u102 102) u117 117),Z6764,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u126 Z3204 126),(R Z7576 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z268,Z4925,Z268,Z268⟩,⟨(R Z1102 u30 30),Z6032,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2245,Z6888,Z2245,Z2245⟩,⟨Z3522,(R Z7828 u116 116),Z3522,Z3522⟩⟩,⟨⟨(R u76 Z477 76),(R Z5233 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1372,(R Z6284 u47 47),Z1372,Z1372⟩,⟨(R u57 Z2512 57),(R Z7031 u47 47),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3763⟩,⟨⟨Z679,(R Z5495 u117 117),Z679,Z679⟩,⟨(R u38 Z1723 38),(R Z6536 u28 28),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2848 u56 56),Z7299,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4576 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z913 u84 84),(R Z5796 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6795,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3323,Z7612,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4970 u93 93) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R Z6096 u116 116),Z1129,Z1129⟩,⟨(R u76 Z2287 76),Z6918,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3572⟩,⟨⟨(R u76 Z575 76),(R Z5280 u107 107),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u96 Z1427 96),Z6348,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2608 u116 116),Z7073,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3830⟩,⟨⟨Z704,(R (R Z5551 u93 93) u107 107),Z704,Z704⟩,⟨Z1765,(R Z6596 u116 116),Z1765,Z1765⟩,⟨(R u121 Z2950 121),(R Z7355 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4232⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4630,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u20 Z973 20),Z5841,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u57 Z2089 57),Z6822,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3386,Z7654,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z340 7),(R Z5021 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),(R Z6162 u116 116),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2347,Z6939,Z2347,Z2347⟩,Z3645⟩,⟨⟨(R u76 Z591 76),(R Z5424 u93 93),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u96 Z1584 96),Z6404,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2665,(R Z7167 u47 47),Z2665,Z2665⟩,Z3875⟩,⟨⟨(R u71 Z749 71),(R Z5579 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1821,(R Z6690 u47 47),Z1821,Z1821⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7489,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4344⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4668,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1046,Z5988,Z1046,Z1046⟩,⟨Z2171,Z6856,Z2171,Z2171⟩,⟨Z3452,(R (R Z7756 u28 28) u47 47),Z3452,Z3452⟩⟩,⟨⟨(R u65 Z415 65),Z5049,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),(R Z6226 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2454,(R Z6972 u28 28),Z2454,Z2454⟩,Z3719⟩,⟨⟨Z625,(R Z5469 u117 117),Z625,Z625⟩,⟨(R (R u96 Z1657 96) u128 128),Z6468,(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2745 u61 61),(R Z7217 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4064⟩,⟨⟨(R u96 Z798 96),Z5687,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u104 Z1855 104),Z6731,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7512 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩,(R Z4390 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4486,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),Z5769,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R Z6769 u28 28),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨(R u126 Z3208 126),Z7584,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z296 u102 102),Z4931,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1113,Z6044,Z1113,Z1113⟩,⟨Z2253,Z6892,Z2253,Z2253⟩,⟨Z3530,(R Z7842 u116 116),Z3530,Z3530⟩⟩,⟨⟨(R Z491 u90 90),Z5251,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1379,Z6296,Z1379,Z1379⟩,⟨(R u121 Z2541 121),Z7054,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3780⟩,⟨⟨Z689,(R Z5504 u117 117),Z689,Z689⟩,⟨Z1736,(R Z6548 u28 28),Z1736,Z1736⟩,⟨(R u120 (R u104 Z2907 104) 120),Z7308,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩,Z4196⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4591 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z917,(R Z5802 u107 107),Z917,Z917⟩,⟨(R u71 Z2021 71),Z6800,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3341,(R Z7621 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4975 u93 93) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),Z6108,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2313,(R Z6922 u28 28),Z2313,Z2313⟩,Z3593⟩,⟨⟨(R u76 Z579 76),(R Z5288 u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1461,(R Z6362 u28 28),Z1461,Z1461⟩,⟨Z2613,(R Z7079 u47 47),Z2613,Z2613⟩,Z3854⟩,⟨⟨(R u7 Z713 7),(R (R Z5557 u93 93) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1782,Z6614,Z1782,Z1782⟩,⟨(R u121 Z2954 121),Z7366,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4636 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z980 20),Z5855,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u121 Z2117 121),(R Z6829 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3413,(R (R Z7695 u28 28) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5025 u107 107) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1175 71),Z6176,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2386 126),(R Z6949 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3656⟩,⟨⟨(R u76 Z595 76),(R Z5429 u93 93),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u96 Z1634 96),Z6416,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u20 Z2675 20),Z7174,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3879⟩,⟨⟨(R (R Z779 u12 12) u32 32),Z5666,(R (R Z779 u12 12) u32 32),(R (R Z779 u12 12) u32 32)⟩,⟨Z1828,(R (R Z6702 u47 47) u116 116),Z1828,Z1828⟩,⟨(R u57 Z3020 57),Z7494,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4354 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4686,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z6000,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2183,Z6863,Z2183,Z2183⟩,⟨Z3470,(R (R (R Z7766 u28 28) u47 47) u116 116),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z431 65),(R Z5213 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z6236,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z6982 u28 28),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3732⟩,⟨⟨(R Z646 u93 93),(R (R Z5477 u107 107) u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1666 1),Z6492,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2781 62),Z7241,(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z4076⟩,⟨⟨Z811,Z5693,Z811,Z811⟩,⟨Z1871,Z6737,Z1871,Z1871⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7518,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4506,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u26 (R u20 Z875 20) 26),(R Z5775 u117 117),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),(R Z6777 u116 116),(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R Z7589 u28 28),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),Z4954,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1119,Z6056,Z1119,Z1119⟩,⟨(R Z2264 u12 12),Z6897,(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3546⟩,⟨⟨(R Z515 u12 12),Z5256,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1387,(R Z6312 u28 28),Z1387,Z1387⟩,⟨Z2560,Z7059,Z2560,Z2560⟩,Z3803⟩,⟨⟨Z693,(R Z5525 u93 93),Z693,Z693⟩,⟨Z1753,(R (R Z6564 u28 28) u116 116),Z1753,Z1753⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7322 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,Z4215⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4602 u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z958,(R Z5809 u107 107),Z958,Z958⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6807,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3355,(R (R Z7630 u47 47) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z331 71),Z4994,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),Z6124,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6926,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3609⟩,⟨⟨(R u76 Z583 76),Z5296,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z6376,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨Z2632,(R Z7104 u47 47),Z2632,Z2632⟩,Z3861⟩,⟨⟨(R u71 Z733 71),(R Z5566 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1790,Z6638,Z1790,Z1790⟩,⟨(R u121 Z2958 121),Z7412,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4650,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u20 Z989 20),Z5960,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z2131 u107 107),Z6835,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3425,(R Z7728 u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5031,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u120 (R u96 Z1217 96) 120),Z6188,(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨Z2429,(R Z6956 u47 47),Z2429,Z2429⟩,Z3677⟩,⟨⟨Z599,Z5448,Z599,Z599⟩,⟨(R u96 Z1640 96),Z6434,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R u20 Z2682 20),Z7184,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3883⟩,⟨⟨(R (R Z783 u12 12) u32 32),(R Z5673 u107 107),(R (R Z783 u12 12) u32 32),(R (R Z783 u12 12) u32 32)⟩,⟨Z1838,Z6713,Z1838,Z1838⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7501,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,Z4364⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4696 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1077,Z6014,Z1077,Z1077⟩,⟨Z2188,Z6868,Z2188,Z2188⟩,⟨Z3500,(R Z7800 u47 47),Z3500,Z3500⟩⟩,⟨⟨(R u26 Z450 26),(R Z5218 u117 117),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1341,Z6248,Z1341,Z1341⟩,⟨Z2487,(R Z6990 u116 116),Z2487,Z2487⟩,Z3738⟩,⟨⟨(R Z651 u93 93),Z5483,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1694 65),Z6508,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7275 u47 47),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z4088 u107 107)⟩,⟨⟨(R u1 Z825 1),Z5700,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u38 Z1877 38),(R Z6745 u47 47),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R Z3120 u128 128),(R Z7527 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4404 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28690 ok28690)
