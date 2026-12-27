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
private def s31786 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819740897712603164) (lf 57349) (lf 57349)) (node (lf 12013887651) (lf 9150566947541339553850) (lf 12013887651) (lf 12013887651)) (node (lf 98531217821735768226848774) (lf 134705073930278) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974899) (lf 999892586770808868) (lf 974899) (lf 974899))) (node (node (lf 352267) (lf 819749693805658152) (lf 352267) (lf 352267)) (node (lf 216197523944275980) (lf 1026930673317609544) (lf 216197523944275980) (lf 216197523944275980)) (node (lf 7449731147) (lf 16846143568) (lf 7449731147) (lf 7449731147)) (node (lf 3162371) (lf 101166881767472) (lf 3162371) (lf 3162371))) (node (node (lf 5704491029) (lf 1117015860944044072) (lf 5704491029) (lf 5704491029)) (node (lf 409636) (lf 1130491476527284232) (lf 409636) (lf 409636)) (node (lf 14564368585) (lf 999907978054778888) (lf 14564368585) (lf 14564368585)) (lf 3260743)) (node (node (lf 2147721236) (lf 9150422830154240180278) (lf 2147721236) (lf 2147721236)) (node (lf 7084410014100092207262) (lf 138003608666132) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 130307497435301) (lf 828753600833699860) (lf 130307497435301) (lf 130307497435301)) (lf 864791188308672523))) (node (node (node (lf 1204359) (lf 9150359765465805717532) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 954868679890862144) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874311) (lf 1130507971886301232) (lf 57729796874311) (lf 57729796874311)) (node (lf 2056371) (lf 882795693897973796) (lf 2056371) (lf 2056371))) (node (node (lf 253963) (lf 981884780365135912) (lf 253963) (lf 253963)) (node (lf 8707709974640019669132) (lf 8486511196778003169364) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 5704933395) (lf 999880490263674888) (lf 5704933395) (lf 5704933395)) (node (lf 3244301) (lf 972886383511928902) (lf 3244301) (lf 3244301))) (node (node (lf 10256777044238822162438) (lf 8043618180232095678508) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 135802505339063) (lf 1130514566271811592) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967070923) (lf 7010429357724455305228) (lf 14967070923) (lf 14967070923)) (lf 3309935)) (node (node (lf 1302559) (lf 9150485880549023481910) (lf 1302559) (lf 1302559)) (node (lf 106115557105825) (lf 1103490770423824406) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805726941351) (lf 7305631311597431685142) (lf 135805726941351) (lf 135805726941351)) (lf 105560230330375))) (node (node (node (lf 4630814725) (lf 8265006121918684200988) (lf 4630814725) (lf 4630814725)) (node (lf 819750800901554310) (lf 981890278997311552) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 3246987285079943315464) (lf 16845832296) (lf 3246987285079943315464) (lf 3246987285079943315464)) (node (lf 7986798679) (lf 891813892429758502) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187857) (lf 981890277923356712) (lf 1187857) (lf 1187857)) (node (lf 16040468655) (lf 1117015860944044118) (lf 16040468655) (lf 16040468655)) (node (lf 48384216432660) (lf 999889286356828168) (lf 48384216432660) (lf 48384216432660)) (node (lf 3227927) (lf 972881979022901310) (lf 3227927) (lf 3227927))) (node (node (lf 10805747849) (lf 954857684774584364) (lf 10805747849) (lf 10805747849)) (node (lf 12953526455) (lf 1103472078054785036) (lf 12953526455) (lf 12953526455)) (node (lf 123160269275294) (lf 738667311682322444) (lf 123160269275294) (lf 123160269275294)) (lf 981870486713761803)) (node (node (lf 53330676293661) (lf 981884781439172662) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 134702523744288) (lf 15235342531) (lf 15235342531)) (node (lf 66527500738601) (lf 6125057710773940551712) (lf 66527500738601) (lf 66527500738601)) (lf 981901273039798283))) (node (node (node (lf 581639) (lf 1008892084881113116) (lf 581639) (lf 581639)) (node (lf 58827831877675) (lf 9150539933640156676168) (lf 58827831877675) (lf 58827831877675)) (node (lf 14631420107) (lf 138001997496390) (lf 14631420107) (lf 14631420107)) (node (lf 2056411) (lf 828759099868315690) (lf 2056411) (lf 2056411))) (node (node (lf 11879587985) (lf 1035944469373550632) (lf 11879587985) (lf 11879587985)) (node (lf 12953460909) (lf 8486529217773582450784) (lf 12953460909) (lf 12953460909)) (node (lf 531472590289027094) (lf 891813890416492552) (lf 531472590289027094) (lf 531472590289027094)) (node (lf 3326247) (lf 999917877820325958) (lf 3326247) (lf 3326247))) (node (node (lf 10671595667) (lf 8412724198492798189612) (lf 10671595667) (lf 10671595667)) (node (lf 12953559213) (lf 1103469879568367636) (lf 12953559213) (lf 12953559213)) (node (lf 1859683) (lf 122058139861004) (lf 1859683) (lf 1859683)) (lf 125351036780551)) (node (node (lf 123708011454621) (lf 8486367067296275890234) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182341) (lf 1103489671851704356) (lf 125908377182341) (lf 125908377182341)) (node (lf 1957999) (lf 999903581618815008) (lf 1957999) (lf 1957999)) (lf 1035947767908483083)))) (node (node (node (node (lf 548869) (lf 85767678656540) (lf 548869) (lf 548869)) (node (lf 3020202019) (lf 9150593969139103825978) (lf 3020202019) (lf 3020202019)) (node (lf 127007486173379) (lf 1130500274902138922) (lf 127007486173379) (lf 127007486173379)) (node (lf 64877763379250) (lf 792723701350400036) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 3020136461) (lf 94563771711528) (lf 3020136461) (lf 3020136461)) (node (lf 97318390292645) (lf 981901273039814740) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 138003609223256) (lf 16040714443) (lf 16040714443)) (node (lf 3285391) (lf 882809992917844030) (lf 3285391) (lf 3285391))) (node (node (lf 14295408787) (lf 1117019159478976552) (lf 14295408787) (lf 14295408787)) (node (lf 1499191) (lf 1130494775062216712) (lf 1499191) (lf 1499191)) (node (lf 16711950553) (lf 122054918144008) (lf 16711950553) (lf 16711950553)) (lf 3342667)) (node (node (lf 10805813397) (lf 8043645207327418089526) (lf 10805813397) (lf 10805813397)) (node (lf 864796144030826654) (lf 1103472078725873686) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9003074083391570215076) (lf 101165002522644) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 100062672109575))) (node (node (node (lf 1597587) (lf 7822239228152575868956) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 8486457142587358347328) (lf 1368103) (lf 1368103)) (node (lf 57729259986953) (lf 134702926594110) (lf 57729259986953) (lf 57729259986953)) (node (lf 9224480056518695862450) (lf 999910178957115428) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 81605370723245044590002182) (lf 100062672109608) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3288719399) (lf 1026937270387376212) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 999881589775319048) (lf 14698586323) (lf 14698586323)) (node (lf 3162383) (lf 111063023288394) (lf 3162383) (lf 3162383))) (node (node (lf 12282159251) (lf 7822284272944942678060) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 1130522262853320712) (lf 105015642841255) (lf 105015642841255)) (node (lf 14832853205) (lf 666609716033650700) (lf 14832853205) (lf 14832853205)) (lf 3219847)) (node (node (lf 1319071) (lf 8412670160794827784246) (lf 1319071) (lf 1319071)) (node (lf 869299194305052832) (lf 137998776270870) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1108016365720846502) (lf 882806692101259286) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1116998268757737483))) (node (node (node (lf 13221568645) (lf 7822320292945868685340) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 1008911876761583680) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502109321) (lf 1130522266477199422) (lf 119310502109321) (lf 119310502109321)) (node (lf 16712130743) (lf 122058140074022) (lf 16712130743) (lf 16712130743))) (node (node (lf 5435957261) (lf 105560230330408) (lf 5435957261) (lf 5435957261)) (node (lf 12819226791) (lf 126450951569494) (lf 12819226791) (lf 12819226791)) (node (lf 121510330671253) (lf 7305658325498614562824) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178785) (lf 122058542219326) (lf 3178785) (lf 3178785))) (node (node (lf 14563844233) (lf 8486457131592242069548) (lf 14563844233) (lf 14563844233)) (node (lf 136352328261814) (lf 1103489670241091596) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510280784) (lf 999890386136907788) (lf 6510280784) (lf 6510280784)) (lf 1116978477548142603)) (node (node (lf 10625756967207516225564) (lf 1008906379203444790) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1613893) (lf 1103490771094913056) (lf 1613893) (lf 1613893)) (node (lf 13282128667113555558440) (lf 7305658338692754096160) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 1117009264881107028))) (node (node (node (lf 1630343) (lf 8265123215508996046876) (lf 1630343) (lf 1630343)) (node (lf 102816082665643) (lf 1035937872303800392) (lf 102816082665643) (lf 102816082665643)) (node (lf 5436432397) (lf 134703462809670) (lf 5436432397) (lf 5436432397)) (node (lf 2056381) (lf 101166478917674) (lf 2056381) (lf 2056381))) (node (node (lf 1220755) (lf 123151745466408) (lf 1220755) (lf 1220755)) (node (lf 1466419) (lf 9150621011627589025888) (lf 1466419) (lf 1466419)) (node (lf 66526426882133) (lf 101164197412872) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309867) (lf 999917878088761418) (lf 3309867) (lf 3309867))) (node (node (lf 14698127507) (lf 1026915280154820652) (lf 14698127507) (lf 14698127507)) (node (lf 4362592315) (lf 1103475377126588436) (lf 4362592315) (lf 4362592315)) (node (lf 15504023779) (lf 999907978323214348) (lf 15504023779) (lf 15504023779)) (lf 837764092583575563)) (node (node (lf 8265006124671624773776) (lf 900822185827434554) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8412670170696942895236) (lf 1103500666968145956) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13503516619794991923246) (lf 891800694129475616) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 1035951066443415563)))) (node (node (node (node (lf 286739) (lf 1035913683047612444) (lf 286739) (lf 286739)) (node (lf 6778331173) (lf 1116994970223198266) (lf 6778331173) (lf 6778331173)) (node (lf 1035941177416278150) (lf 1103490771766001706) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 2007251) (lf 101166076264484) (lf 2007251) (lf 2007251))) (node (node (lf 95118293049477) (lf 1035922479140667432) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318390243469) (lf 116555346788436) (lf 97318390243469) (lf 97318390243469)) (node (lf 1071978770998051014) (lf 5460866824533992112136) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 3178761) (lf 122058542874686) (lf 3178761) (lf 3178761))) (node (node (lf 14295408773) (lf 819749695953223724) (lf 14295408773) (lf 14295408773)) (node (lf 65424633159703) (lf 134702523547656) (lf 65424633159703) (lf 65424633159703)) (node (lf 6107578442) (lf 122054918340616) (lf 6107578442) (lf 6107578442)) (lf 3293521)) (node (node (lf 14832345237) (lf 864791191127326774) (lf 14832345237) (lf 14832345237)) (node (lf 4362584112) (lf 1103475377260806166) (lf 4362584112) (lf 4362584112)) (node (lf 61029942616103) (lf 882786896194338836) (lf 61029942616103) (lf 61029942616103)) (lf 1035930175722176523))) (node (node (node (lf 872488965) (lf 8486322014807327686684) (lf 872488965) (lf 872488965)) (node (lf 30239724199971) (lf 1008911876090413120) (lf 30239724199971) (lf 30239724199971)) (node (lf 57730333745221) (lf 134703731900490) (lf 57730333745221) (lf 57730333745221)) (node (lf 2023543) (lf 122056797388836) (lf 2023543) (lf 2023543))) (node (node (lf 1695889) (lf 1008908577555300392) (lf 1695889) (lf 1695889)) (node (lf 4228243499) (lf 1008926169741606998) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 720650712538939400) (lf 14698569875) (lf 14698569875)) (node (lf 3293455) (lf 122060287705176) (lf 3293455) (lf 3293455))) (node (node (lf 10134659209) (lf 9150449846254446313516) (lf 10134659209) (lf 10134659209)) (node (lf 135802505322663) (lf 137997836943368) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832803997) (lf 8781316788803793485836) (lf 14832803997) (lf 14832803997)) (lf 774704900767711243)) (node (node (lf 1302679) (lf 1008906378532274230) (lf 1302679) (lf 1302679)) (node (lf 5033730115) (lf 134700241584150) (lf 5033730115) (lf 5033730115)) (node (lf 9076870067985174806694) (lf 999903580947726358) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1008916276754251848))) (node (node (node (lf 11074183301) (lf 9150485866255372320796) (lf 11074183301) (lf 11074183301)) (node (lf 26940786663433) (lf 9150611986836148224064) (lf 26940786663433) (lf 26940786663433)) (node (lf 972888033719779464) (lf 1103490773510832196) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 8121139304) (lf 999903582021468198) (lf 8121139304) (lf 8121139304))) (node (node (lf 3288604689) (lf 1008916274136809512) (lf 3288604689) (lf 3288604689)) (node (lf 35737416622121) (lf 1008926170412744794) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002017000365523092) (lf 747672311913824264) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326241) (lf 972885277557784644) (lf 3326241) (lf 3326241))) (node (node (lf 14564139169) (lf 1008900880974135340) (lf 14564139169) (lf 14564139169)) (node (lf 4161232938) (lf 134699570298892) (lf 4161232938) (lf 4161232938)) (node (lf 123710025212065) (lf 999892585160196108) (lf 123710025212065) (lf 123710025212065)) (lf 102258474024971)) (node (node (lf 123705863954589) (lf 9150611981338590085174) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042054213) (lf 137999447359520) (lf 55531042054213) (lf 55531042054213)) (node (lf 58830516477995) (lf 7305676353091263610912) (lf 58830516477995) (lf 58830516477995)) (lf 123151745466379))) (node (node (node (lf 79791760605864921497911300) (lf 1008892085552283676) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 102266259734699) (lf 8412697192288196706376) (lf 102266259734699) (lf 102266259734699)) (node (lf 5369315340) (lf 138002265931850) (lf 5369315340) (lf 5369315340)) (node (lf 1941725) (lf 8781505956480817807402) (lf 1941725) (lf 1941725))) (node (node (lf 12013723795) (lf 136347495612456) (lf 12013723795) (lf 12013723795)) (node (lf 417811) (lf 1117019159479009382) (lf 417811) (lf 417811)) (node (lf 53332287332425) (lf 999903580008202248) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260721) (lf 118754235842640) (lf 3260721) (lf 3260721))) (node (node (lf 14698373267) (lf 1116987273641803820) (lf 14698373267) (lf 14698373267)) (node (lf 4228341815) (lf 1103489670777962516) (lf 4228341815) (lf 4228341815)) (node (lf 15504007331) (lf 8781559983183671934988) (lf 15504007331) (lf 15504007331)) (lf 1026915279751708683)) (node (node (lf 2886000675) (lf 9150485882748046737466) (lf 2886000675) (lf 2886000675)) (node (lf 47833655337027) (lf 1130496976098770982) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040960177) (lf 828753601907441700) (lf 16040960177) (lf 16040960177)) (lf 1035953265466703883)))) (node (node (node (node (lf 1106053) (lf 774704903586414620) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 8265042170506912530496) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964805) (lf 1103500667370799146) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023635) (lf 1071957877390688292) (lf 2023635) (lf 2023635))) (node (node (lf 94568470151309) (lf 864791188308672552) (lf 94568470151309) (lf 94568470151309)) (node (lf 6936768500368374268044) (lf 8486484175180238897236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 999876092217098248) (lf 1728595) (lf 1728595)) (node (lf 3293449) (lf 972885284000301124) (lf 3293449) (lf 3293449))) (node (node (lf 47832446984211) (lf 8486322023603420708908) (lf 47832446984211) (lf 47832446984211)) (node (lf 101717107957927) (lf 1103489669972656136) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967087323) (lf 6124985642184786214924) (lf 14967087323) (lf 14967087323)) (lf 3228009)) (node (node (lf 103914654638221) (lf 8265042165009354391606) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115691389105) (lf 138001058545686) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407143526599) (lf 909808493958610964) (lf 131407143526599) (lf 131407143526599)) (lf 900825487650652224))) (node (node (node (lf 1409392645) (lf 8264979100320919928860) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952419553286) (lf 1116998268757917760) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852041) (lf 134704671424600) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121147447) (lf 999895885439959078) (lf 8121147447) (lf 8121147447))) (node (node (lf 1433759) (lf 1116994970222805032) (lf 1433759) (lf 1433759)) (node (lf 7449600047) (lf 1117012562409111638) (lf 7449600047) (lf 7449600047)) (node (lf 48384216547396) (lf 6493992579054663139336) (lf 48384216547396) (lf 48384216547396)) (node (lf 3227925) (lf 891817185193279550) (lf 3227925) (lf 3227925))) (node (node (lf 14563942551) (lf 8412616112101741101100) (lf 14563942551) (lf 14563942551)) (node (lf 9076653869361651925142) (lf 1103464381473275916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269373646) (lf 828752500785184780) (lf 123160269373646) (lf 123160269373646)) (lf 900805692213133323)) (node (node (lf 14966579351) (lf 1116992771199778870) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 1103473178908606496) (lf 14161584323) (lf 14161584323)) (node (lf 66527500755017) (lf 82470352060438) (lf 66527500755017) (lf 66527500755017)) (lf 109960223342664))) (node (node (node (lf 1105927) (lf 8486457122796149047324) (lf 1105927) (lf 1105927)) (node (lf 57727649128485) (lf 8265096218100487585864) (lf 57727649128485) (lf 57727649128485)) (node (lf 7181262915) (lf 138003609059396) (lf 7181262915) (lf 7181262915)) (node (lf 136905708437688) (lf 91266445082662) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10805715085) (lf 116554004594728) (lf 10805715085) (lf 10805715085)) (node (lf 11215908654132681342992) (lf 9150612001129799385178) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48934106488855) (lf 999895883426693128) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211559) (lf 909835983359918150) (lf 3211559) (lf 3211559))) (node (node (lf 972878685320429716) (lf 1116987273641639980) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9224227824150620029098) (lf 138003608600588) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1013431976714764448) (lf 882806691430170636) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 116553870016523)) (node (node (lf 12953329821) (lf 864793388808405050) (lf 12953329821) (lf 12953329821)) (node (lf 125908377182403) (lf 138003608764448) (lf 125908377182403) (lf 125908377182403)) (node (lf 58830449360938) (lf 909828290536620064) (lf 58830449360938) (lf 58830449360938)) (lf 7114244107))) (node (node (node (lf 13490004101) (lf 9150611967044938924060) (lf 13490004101) (lf 13490004101)) (node (lf 26941055131685) (lf 8412724213885960978504) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465227) (lf 134703731245130) (lf 5436465227) (lf 5436465227)) (node (lf 966766) (lf 882806693846089776) (lf 966766) (lf 966766))) (node (node (lf 1220629) (lf 1117012562409111592) (lf 1220629) (lf 1220629)) (node (lf 12282388627) (lf 1130484879457419272) (lf 12282388627) (lf 12282388627)) (node (lf 123709622493385) (lf 7969876220142187741192) (lf 123709622493385) (lf 123709622493385)) (lf 3309887)) (node (node (lf 119859250954386) (lf 8264979114614571089974) (lf 119859250954386) (lf 119859250954386)) (node (lf 106115691405471) (lf 1130514567077117972) (lf 106115691405471) (lf 106115691405471)) (node (lf 57181383442468) (lf 972854492306014220) (lf 57181383442468) (lf 57181383442468)) (lf 1116987273641295883)) (node (node (lf 15235063971) (lf 1035930175722405946) (lf 15235063971) (lf 15235063971)) (node (lf 56630687948871) (lf 1103490771497566246) (lf 56630687948871) (lf 56630687948871)) (node (lf 1949872) (lf 747687705076613156) (lf 1949872) (lf 1949872)) (lf 1117019160485757030))))) (node (node (node (node (node (lf 90117) (lf 864776894657396764) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 8412724206189379584058) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 138003608813606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811091) (lf 828759099465662500) (lf 811091) (lf 811091))) (node (node (lf 614411) (lf 864785690750451752) (lf 614411) (lf 614411)) (node (lf 26391299309604) (lf 9150611991234194735176) (lf 26391299309604) (lf 26391299309604)) (node (lf 7449731143) (lf 16442523728) (lf 7449731143) (lf 7449731143)) (node (lf 3187075) (lf 7305766433879904206896) (lf 3187075) (lf 3187075))) (node (node (lf 5704425477) (lf 1035953265466703912) (lf 5704425477) (lf 5704425477)) (node (lf 409620) (lf 1103472077786349576) (lf 409620) (lf 409620)) (node (lf 16711885013) (lf 891787499989942280) (lf 16711885013) (lf 16711885013)) (lf 3293511)) (node (node (lf 2147721228) (lf 7379562420672666271798) (lf 2147721228) (lf 2147721228)) (node (lf 864796144299327662) (lf 134700107366420) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1099008066820260036) (lf 7305658332095684329492) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 900819990092513334))) (node (node (node (lf 1335431) (lf 6863008536317934354460) (lf 1335431) (lf 1335431)) (node (lf 125355399856260) (lf 8043735284817523802176) (lf 125355399856260) (lf 125355399856260)) (node (lf 44535120453641) (lf 1130514568956166192) (lf 44535120453641) (lf 44535120453641)) (node (lf 1859795) (lf 8781532974780047196196) (lf 1859795) (lf 1859795))) (node (node (lf 385055) (lf 1008906378532012072) (lf 385055) (lf 385055)) (node (lf 8707709976289488437388) (lf 1008922871877861460) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 666607518621007880) (lf 6107619411) (lf 6107619411)) (node (lf 3260685) (lf 122059079745606) (lf 3260685) (lf 3260685))) (node (node (lf 10256777044239291965446) (lf 8264979109117012951084) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 101717107859607) (lf 134699301863432) (lf 101717107859607) (lf 101717107859607)) (node (lf 14698569931) (lf 7231790286609372577804) (lf 14698569931) (lf 14698569931)) (lf 3342703)) (node (node (lf 2214846487) (lf 954863182332723254) (lf 2214846487) (lf 2214846487)) (node (lf 106115288670369) (lf 1130512368188047382) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 999887088273063958) (lf 131407143297191) (lf 131407143297191)) (lf 105560230330379))) (node (node (node (lf 9463472261) (lf 8412580074508629049372) (lf 9463472261) (lf 9463472261)) (node (lf 1035923583015338118) (lf 9150566950839874437184) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502125765) (lf 1130514569895690302) (lf 119310502125765) (lf 119310502125765)) (node (lf 7986798647) (lf 909828290939273254) (lf 7986798647) (lf 7986798647))) (node (node (lf 1140957193) (lf 1008911876090232872) (lf 1140957193) (lf 1140957193)) (node (lf 11745452199) (lf 1035953265466703958) (lf 11745452199) (lf 11745452199)) (node (lf 119311307530437) (lf 738665112659066888) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277079) (lf 122058542022718) (lf 3277079) (lf 3277079))) (node (node (lf 12416458901) (lf 8043735273822407524396) (lf 12416458901) (lf 12416458901)) (node (lf 136902151184567) (lf 1103473177566429196) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610177917086) (lf 828753600296828940) (lf 122610177917086) (lf 122610177917086)) (lf 1008892084880637963)) (node (node (lf 53330676293649) (lf 9150566945342316298294) (lf 53330676293649) (lf 53330676293649)) (node (lf 14161633475) (lf 1103486373048336416) (lf 14161633475) (lf 14161633475)) (node (lf 57731139051561) (lf 7305649331493499338784) (lf 57731139051561) (lf 57731139051561)) (lf 1008922873824018516))) (node (node (node (lf 1122439) (lf 1026906483659030556) (lf 1122439) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 981894675970048072) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14631395522) (lf 1103500669249847366) (lf 14631395522) (lf 14631395522)) (node (lf 2056379) (lf 7305703380186586021930) (lf 2056379) (lf 2056379))) (node (node (lf 792721505079361672) (lf 116555346772008) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 11879686289) (lf 1026943867457142880) (lf 11879686289) (lf 11879686289)) (node (lf 1777753) (lf 101164197216264) (lf 1777753) (lf 1777753)) (node (lf 3162411) (lf 972886378143219782) (lf 3162411) (lf 3162411))) (node (node (lf 12550660253) (lf 1008900881645305900) (lf 12550660253) (lf 12550660253)) (node (lf 12953559197) (lf 1130491477332590612) (lf 12953559197) (lf 12953559197)) (node (lf 6913040483) (lf 101164465848332) (lf 6913040483) (lf 6913040483)) (lf 125351036780555)) (node (node (lf 12953329809) (lf 864793390150582330) (lf 12953329809) (lf 12953329809)) (node (lf 1026937276696404162) (lf 1103490771363348516) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7449960551) (lf 7305793446681575456800) (lf 7449960551) (lf 7449960551)) (lf 119853881704459)))) (node (node (node (node (lf 155659) (lf 981870486713860124) (lf 155659) (lf 155659)) (node (lf 6778298403) (lf 8486529196882861523002) (lf 6778298403) (lf 6778298403)) (node (lf 927851487757353094) (lf 134702523826218) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2023669) (lf 882806693040783396) (lf 2023669) (lf 2023669))) (node (node (lf 80999653353768227677749252) (lf 981879282806915112) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 1008922871206690900) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 134704670769240) (lf 14966972615) (lf 14966972615)) (node (lf 3293443) (lf 891817192172601406) (lf 3293443) (lf 3293443))) (node (node (lf 117108525670547) (lf 136347495776296) (lf 117108525670547) (lf 117108525670547)) (node (lf 34638307680279) (lf 1103475376321282056) (lf 34638307680279) (lf 34638307680279)) (node (lf 16711885001) (lf 74773770665992) (lf 16711885001) (lf 16711885001)) (lf 3178833)) (node (node (lf 10805813389) (lf 8265006136212335362102) (lf 10805813389) (lf 10805813389)) (node (lf 860289795624386718) (lf 1130493676490096662) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1099008066820014244) (lf 122058139926548) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 1116992772206690358))) (node (node (node (lf 1597603) (lf 819740899860201500) (lf 1597603) (lf 1597603)) (node (lf 30239321546787) (lf 954868681233039424) (lf 30239321546787) (lf 30239321546787)) (node (lf 48933703852101) (lf 138001461477438) (lf 48933703852101) (lf 48933703852101)) (node (lf 2040053) (lf 122056797192228) (lf 2040053) (lf 2040053))) (node (node (lf 1187975) (lf 1116992771199516712) (lf 1187975) (lf 1187975)) (node (lf 4228259887) (lf 9150611997831264501844) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 675614717875765256) (lf 14295916739) (lf 14295916739)) (node (lf 3211535) (lf 118759604551760) (lf 3211535) (lf 3211535))) (node (node (lf 12282224791) (lf 8043645201829859950636) (lf 12282224791) (lf 12282224791)) (node (lf 105015642841239) (lf 134705073684488) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832853149) (lf 7969660049559096819724) (lf 14832853149) (lf 14832853149)) (lf 136348502523915)) (node (node (lf 10805829783) (lf 8486457137089800208438) (lf 10805829783) (lf 10805829783)) (node (lf 869298094524989600) (lf 1103500666028621846) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 1071983720075411622) (lf 101165136740374) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 954873081225707592))) (node (node (node (lf 10000375941) (lf 900805693153017884) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663461) (lf 9150593972437638709312) (lf 26940786663461) (lf 26940786663461)) (node (lf 118760746303684) (lf 138003609010238) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577781943) (lf 101166210678822) (lf 16577781943) (lf 16577781943))) (node (node (lf 2214731785) (lf 1116998268757737512) (lf 2214731785) (lf 2214731785)) (node (lf 16040452263) (lf 1117019159478976598) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406084) (lf 7453232278088559411208) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211553) (lf 891820483728162884) (lf 3211553) (lf 3211553))) (node (node (lf 14564139157) (lf 954857686116761644) (lf 14564139157) (lf 14564139157)) (node (lf 1531963) (lf 1103490769752735756) (lf 1531963) (lf 1531963)) (node (lf 6510280736) (lf 747674510937079820) (lf 6510280736) (lf 6510280736)) (lf 94560953106443)) (node (node (lf 87046201075363972919820304) (lf 9150593966940080570422) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 4899512387) (lf 1103492970118201376) (lf 4899512387) (lf 4899512387)) (node (lf 13282196222757367775272) (lf 7453232291282698944544) (lf 13282196222757367775272) (lf 13282196222757367775272)) (lf 1117009263874179083))) (node (node (node (lf 1122313) (lf 8412697168098940895260) (lf 1122313) (lf 1122313)) (node (lf 102815948431523) (lf 109958277021768) (lf 102815948431523) (lf 102815948431523)) (node (lf 5033730061) (lf 1103512763877933126) (lf 5033730061) (lf 5033730061)) (node (lf 2007277) (lf 122058140106794) (lf 2007277) (lf 2007277))) (node (node (lf 12013707411) (lf 125351037157416) (lf 12013707411) (lf 12013707411)) (node (lf 450611) (lf 1117015860944126048) (lf 450611) (lf 450611)) (node (lf 53332287348809) (lf 7305766411889671651336) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178801) (lf 972888577166475338) (lf 3178801) (lf 3178801))) (node (node (lf 14698373277) (lf 9150611975841031946284) (lf 14698373277) (lf 14698373277)) (node (lf 4362592311) (lf 134702523645972) (lf 4362592311) (lf 4362592311)) (node (lf 15369789635) (lf 891789699013197836) (lf 15369789635) (lf 15369789635)) (lf 864785690750451723)) (node (node (lf 1335331) (lf 8265042167208377647162) (lf 1335331) (lf 1335331)) (node (lf 1026937276495052932) (lf 134705073913892) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911055) (lf 87967910199328) (lf 16040911055) (lf 16040911055)) (lf 123154362876000)))) (node (node (node (node (lf 548883) (lf 85769020833820) (lf 548883) (lf 548883)) (node (lf 6778363941) (lf 7822320312737077985344) (lf 6778363941) (lf 6778363941)) (node (lf 1035941177349128326) (lf 1130512369530224682) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2007219) (lf 972878685588357156) (lf 2007219) (lf 2007219))) (node (node (lf 774704907479523460) (lf 94565113888808) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 103915728511117) (lf 1117009263874195540) (lf 103915728511117) (lf 103915728511117)) (node (lf 6510223433) (lf 6051162634893771505672) (lf 6510223433) (lf 6510223433)) (node (lf 3211529) (lf 104465953521726) (lf 3211529) (lf 3211529))) (node (node (lf 117108525670533) (lf 8043600165833586163756) (lf 117108525670533) (lf 117108525670533)) (node (lf 531458844581576742) (lf 138001058430984) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 745554) (lf 5534689831825006821388) (lf 745554) (lf 745554)) (lf 3342673)) (node (node (lf 12684861581) (lf 9150449851752004452406) (lf 12684861581) (lf 12684861581)) (node (lf 4362584096) (lf 1130496975025029142) (lf 4362584096) (lf 4362584096)) (node (lf 57731273252903) (lf 891794095449096212) (lf 57731273252903) (lf 57731273252903)) (lf 102261695397899))) (node (node (node (lf 1409359877) (lf 819740901202378780) (lf 1409359877) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 1026926274868330560) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166948361) (lf 138002266783818) (lf 48933166948361) (lf 48933166948361)) (node (lf 991351) (lf 828755801064947750) (lf 991351) (lf 991351))) (node (node (lf 1302663) (lf 1026922976333217832) (lf 1302663) (lf 1302663)) (node (lf 7449468971) (lf 1026940568519524438) (lf 7449468971) (lf 7449468971)) (node (lf 981901281160872082) (lf 999887087333539848) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326223) (lf 118759604682840) (lf 3326223) (lf 3326223))) (node (node (lf 12416376981) (lf 7822320301741961707564) (lf 12416376981) (lf 12416376981)) (node (lf 135802505322647) (lf 1130534357481406472) (lf 135802505322647) (lf 135802505322647)) (node (lf 1008927827197329564) (lf 7305631306099873546252) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 837755296490422283)) (node (node (lf 1564831) (lf 1026920777310191670) (lf 1564831) (lf 1564831)) (node (lf 5033746499) (lf 137998776467478) (lf 5033746499) (lf 5033746499)) (node (lf 66527500755045) (lf 891795194960723990) (lf 66527500755045) (lf 66527500755045)) (lf 1026930675263766600))) (node (node (node (lf 13221666949) (lf 954848888681562140) (lf 13221666949) (lf 13221666949)) (node (lf 57727649128487) (lf 9150620994035402981440) (lf 57727649128487) (lf 57727649128487)) (node (lf 118760746303624) (lf 1103492972534120516) (lf 118760746303624) (lf 118760746303624)) (node (lf 8121139288) (lf 891803991053746214) (lf 8121139288) (lf 8121139288))) (node (node (lf 5436088337) (lf 1026930672914726952) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605737) (lf 9150593986731289870426) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834291348) (lf 7453250292487068925960) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3195173) (lf 107759119499332) (lf 3195173) (lf 3195173))) (node (node (lf 14564139145) (lf 1026915279752052780) (lf 14564139145) (lf 14564139145)) (node (lf 3959832618) (lf 137998105182220) (lf 3959832618) (lf 3959832618)) (node (lf 123710025179297) (lf 828759097855049740) (lf 123710025179297) (lf 123710025179297)) (lf 105557411561483)) (node (node (lf 12953329823) (lf 9150620988537844842550) (lf 12953329823) (lf 12953329823)) (node (lf 6778691653) (lf 1103500666699710496) (lf 6778691653) (lf 6778691653)) (node (lf 60480320979018) (lf 7305703374689027883040) (lf 60480320979018) (lf 60480320979018)) (lf 125353386082390))) (node (node (node (lf 9740205152082650513412) (lf 9150593952646429409308) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 102266125508770) (lf 8486484168583169130568) (lf 102266125508770) (lf 102266125508770)) (node (lf 4966613004) (lf 1103500669518282826) (lf 4966613004) (lf 4966613004)) (node (lf 1941693) (lf 891806190077001770) (lf 1941693) (lf 1941693))) (node (node (lf 14161207443) (lf 1008926169741606952) (lf 14161207443) (lf 14161207443)) (node (lf 3959873587) (lf 1103458883646619656) (lf 3959873587) (lf 3959873587)) (node (lf 66526963769429) (lf 855758702970912776) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309873) (lf 14899019856) (lf 3309873) (lf 3309873))) (node (node (lf 102265185861778) (lf 7379535399074901999670) (lf 102265185861778) (lf 102265185861778)) (node (lf 4228341791) (lf 1103490770289606676) (lf 4228341791) (lf 4228341791)) (node (lf 1876069) (lf 122055186579468) (lf 1876069) (lf 1876069)) (lf 1035922479140667399)) (node (node (lf 11208532131) (lf 954865382698156090) (lf 11208532131) (lf 11208532131)) (node (lf 56629748359235) (lf 134702523793446) (lf 56629748359235) (lf 56629748359235)) (node (lf 1949932) (lf 7453232293481722200100) (lf 1949932) (lf 1949932)) (lf 125351439925259)))) (node (node (node (node (lf 1204357) (lf 8412490002516081475612) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 8412616123096857378880) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259987013) (lf 138003608846378) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023603) (lf 7305793448880598712356) (lf 2023603) (lf 2023603))) (node (node (lf 94568470126724) (lf 900819985864507432) (lf 94568470126724) (lf 94568470126724)) (node (lf 8707709976289488486564) (lf 981901274113589332) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5839167571) (lf 630578721601978376) (lf 5839167571) (lf 5839167571)) (node (lf 3326217) (lf 107764488405060) (lf 3326217) (lf 3326217))) (node (node (lf 47832447049751) (lf 819749697295401004) (lf 47832447049751) (lf 47832447049751)) (node (lf 101717107957911) (lf 1103490769484300296) (lf 101717107957911) (lf 101717107957911)) (node (lf 14832853195) (lf 6272559594774731063308) (lf 14832853195) (lf 14832853195)) (lf 3309929)) (node (node (lf 121506840682637) (lf 8412616117599299239990) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691389089) (lf 1103486372377247766) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407143526567) (lf 81370840432660) (lf 131407143526567) (lf 131407143526567)) (lf 954868679756480523))) (node (node (node (lf 2483134469) (lf 837755299711893532) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 8265123235300205346880) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 16443490488) (lf 57729796874249) (lf 57729796874249)) (node (lf 974951) (lf 792724800862027814) (lf 974951) (lf 974951))) (node (node (lf 1695903) (lf 900825483422728232) (lf 1695903) (lf 1695903)) (node (lf 11879702699) (lf 1026943867054456918) (lf 11879702699) (lf 11879702699)) (node (lf 48384216547348) (lf 828752500516749320) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293461) (lf 7969885257028256448574) (lf 3293461) (lf 3293461))) (node (node (lf 12416376969) (lf 8486403088396713525292) (lf 12416376969) (lf 12416376969)) (node (lf 9076626847213796245654) (lf 1130485979237498892) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1008928926708908190) (lf 7453223273088327909388) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 954848888546885643)) (node (node (lf 14966841503) (lf 8265123229802647207990) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 1103475377931894816) (lf 15235326147) (lf 15235326147)) (node (lf 66527500754985) (lf 999917874599100438) (lf 66527500754985) (lf 66527500754985)) (lf 1117002667811340360))) (node (node (node (lf 73735) (lf 954848890023739420) (lf 73735) (lf 73735)) (node (lf 57727112224777) (lf 8412670170690432434248) (lf 57727112224777) (lf 57727112224777)) (node (lf 7181393995) (lf 134703328591940) (lf 7181393995) (lf 7181393995)) (node (lf 1121531563521802424) (lf 999917875672842278) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11879456909) (lf 981901273039798312) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681310224) (lf 1035947768177016922) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 47834326425623) (lf 792708308187611144) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227943) (lf 972886377069412422) (lf 3227943) (lf 3227943))) (node (node (lf 972878684649324680) (lf 8265123224305089069100) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953559227) (lf 134699570495500) (lf 12953559227) (lf 12953559227)) (node (lf 123709958095008) (lf 909828289194442764) (lf 123709958095008) (lf 123709958095008)) (lf 9060401192)) (node (node (lf 15100813469) (lf 8043645209526441345082) (lf 15100813469) (lf 15100813469)) (node (lf 125908377215173) (lf 134700912672800) (lf 125908377215173) (lf 125908377215173)) (node (lf 1941733) (lf 101165807829024) (lf 1941733) (lf 1941733)) (lf 136348502523990))) (node (node (node (lf 13490069641) (lf 1035913683316555804) (lf 13490069641) (lf 13490069641)) (node (lf 26941055131661) (lf 8486511190180933402696) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 1130534361910591562) (lf 5436465223) (lf 5436465223)) (node (lf 7919747134) (lf 909828291610361904) (lf 7919747134) (lf 7919747134))) (node (node (lf 1946329107) (lf 1026943867054456872) (lf 1946329107) (lf 1946329107)) (node (lf 12550824099) (lf 1103464381204840456) (lf 12550824099) (lf 12550824099)) (node (lf 136904298930389) (lf 882780300735184904) (lf 136904298930389) (lf 136904298930389)) (lf 3350935)) (node (node (lf 119859250970770) (lf 8412553067204515938358) (lf 119859250970770) (lf 119859250970770)) (node (lf 106115691372719) (lf 134700107169812) (lf 106115691372719) (lf 106115691372719)) (node (lf 55531914428452) (lf 122055186776076) (lf 55531914428452) (lf 55531914428452)) (lf 837769595309211702)) (node (node (lf 11476983971) (lf 102261695627322) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 1130512369261789222) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1933488) (lf 828755800930730020) (lf 1933488) (lf 1933488)) (lf 1117019159478976523))))) (node (node (node (node (node (lf 155653) (lf 900805692213231644) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 8486511182484352008250) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007083520195) (lf 1103512761730449446) (lf 127007083520195) (lf 127007083520195)) (node (lf 811059) (lf 7453277329477995986980) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 900814488306286632) (lf 1155085) (lf 1155085)) (node (lf 24741830492172) (lf 9150620998433449492552) (lf 24741830492172) (lf 24741830492172)) (node (lf 13893198023) (lf 138004682096720) (lf 13893198023) (lf 13893198023)) (node (lf 3195139) (lf 891809488611885104) (lf 3195139) (lf 3195139))) (node (node (lf 10182981046450943836164) (lf 125351439925288) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3355738132) (lf 1130493675550572552) (lf 3355738132) (lf 3355738132)) (node (lf 136904298930377) (lf 909801896888844296) (lf 136904298930377) (lf 136904298930377)) (lf 3342663)) (node (node (lf 1946320908) (lf 7822284278442500816950) (lf 1946320908) (lf 1946320908)) (node (lf 864796144299327646) (lf 1103469879702585366) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1099008066820260004) (lf 7453232284685629177876) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 100064618528822))) (node (node (node (lf 1597575) (lf 7084369465202851627036) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 8265096213702441074752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745223) (lf 138003608895536) (lf 57730333745223) (lf 57730333745223)) (node (lf 1859763) (lf 891802891542118436) (lf 1859763) (lf 1859763))) (node (node (lf 647199) (lf 1026920777309929512) (lf 647199) (lf 647199)) (node (lf 1433647) (lf 9150593983432754987092) (lf 1433647) (lf 1433647)) (node (lf 5839151171) (lf 7305586267904576503816) (lf 5839151171) (lf 5839151171)) (node (lf 3293453) (lf 108864000032838) (lf 3293453) (lf 3293453))) (node (node (lf 84023517546408279781031942) (lf 9150422824656682041388) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 135802102669479) (lf 137997836746760) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675210) (lf 7305577262904345001996) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3252619)) (node (node (lf 4228128799) (lf 8043735279319965663286) (lf 4228128799) (lf 4228128799)) (node (lf 869299194305118384) (lf 1130514567211335702) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 135805189808295) (lf 828753600967917590) (lf 135805189808295) (lf 135805189808295)) (lf 1116998268757737479))) (node (node (node (lf 10000343173) (lf 8486367050803601473564) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 8412724209487914467392) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 110514274869385) (lf 138001460625470) (lf 110514274869385) (lf 110514274869385)) (node (lf 7986667575) (lf 101166210482214) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731789) (lf 1026926274868150312) (lf 2214731789) (lf 2214731789)) (node (lf 12819226795) (lf 125351439925334) (lf 12819226795) (lf 12819226795)) (node (lf 121510599237829) (lf 6494001586253917896712) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293463) (lf 104460584615998) (lf 3293463) (lf 3293463))) (node (node (lf 14563942549) (lf 8265096202707324796972) (lf 14563942549) (lf 14563942549)) (node (lf 16711622839) (lf 134702523580428) (lf 16711622839) (lf 16711622839)) (node (lf 1843297) (lf 7305658327697637818380) (lf 1843297) (lf 1843297)) (lf 1035913683047514123)) (node (node (lf 10625612834976808796176) (lf 8412724203990356328502) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 15235375299) (lf 1130507970812559392) (lf 15235375299) (lf 15235375299)) (node (lf 66527500509225) (lf 738678306798600224) (lf 66527500509225) (lf 66527500509225)) (lf 1026937269984591883))) (node (node (node (lf 1237127) (lf 85769021210652) (lf 1237127) (lf 1237127)) (node (lf 90068884478223274941366282) (lf 1008916274136924232) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119860593516738) (lf 134705074192454) (lf 119860593516738) (lf 119860593516738)) (node (lf 2056429) (lf 7453277332776530870314) (lf 2056429) (lf 2056429))) (node (node (lf 1204243) (lf 1117009263874179112) (lf 1204243) (lf 1204243)) (node (lf 12953460881) (lf 9150612004428334268512) (lf 12953460881) (lf 12953460881)) (node (lf 53332287348821) (lf 972878683709308936) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195179) (lf 122059079090246) (lf 3195179) (lf 3195179))) (node (node (lf 14698143901) (lf 9150593961442522431532) (lf 14698143901) (lf 14698143901)) (node (lf 12684992669) (lf 1103472078591655956) (lf 12684992669) (lf 12684992669)) (node (lf 7181475939) (lf 7453340366678639755276) (lf 7181475939) (lf 7181475939)) (lf 126452897726504)) (node (node (lf 15100813457) (lf 9150449853951027707962) (lf 15100813457) (lf 15100813457)) (node (lf 954873085387358340) (lf 1103492970386636836) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7449960527) (lf 891800692518862880) (lf 7449960527) (lf 7449960527)) (lf 1117012562409111563)))) (node (node (node (node (lf 286731) (lf 1008892084880736284) (lf 286731) (lf 286731)) (node (lf 3020234789) (lf 9150611983537613340730) (lf 3020234789) (lf 3020234789)) (node (lf 8486430125394151096454) (lf 1130507971483648042) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056437) (lf 891813892295540772) (lf 2056437) (lf 2056437))) (node (node (lf 86321394720901) (lf 1008900880973791272) (lf 86321394720901) (lf 86321394720901)) (node (lf 130303739125901) (lf 1026937269984608340) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040714439) (lf 16846143592) (lf 16040714439) (lf 16040714439)) (node (lf 3318163) (lf 909831590682116158) (lf 3318163) (lf 3318163))) (node (node (lf 10537312389) (lf 7379517379178834346028) (lf 10537312389) (lf 10537312389)) (node (lf 30239992635415) (lf 1130496974085505032) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454554312) (lf 999917873659576328) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3211601)) (node (node (lf 14832378013) (lf 8412580088802280210486) (lf 14832378013) (lf 14832378013)) (node (lf 1581121) (lf 1103473178237517846) (lf 1581121) (lf 1581121)) (node (lf 1892455) (lf 101165002719252) (lf 1892455) (lf 1892455)) (lf 864793387331960843))) (node (node (node (lf 873787397950718084) (lf 8043600157037493141532) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239724216359) (lf 9150539929242110165056) (lf 30239724216359) (lf 30239724216359)) (node (lf 57729796874309) (lf 134703329247300) (lf 57729796874309) (lf 57729796874309)) (node (lf 2007269) (lf 90166933454884) (lf 2007269) (lf 2007269))) (node (node (lf 1302673) (lf 864793387331960872) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 9150621005030519259220) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 6051252706886319079432) (lf 14295916691) (lf 14295916691)) (node (lf 3244303) (lf 14899675216) (lf 3244303) (lf 3244303))) (node (node (lf 819742003734659206) (lf 8412580083304722071596) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 100617327796375) (lf 138003608567816) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305045) (lf 999880490532110348) (lf 15101305045) (lf 15101305045)) (lf 85770966990876)) (node (node (lf 12819112095) (lf 954863183674900534) (lf 12819112095) (lf 12819112095)) (node (lf 1597507) (lf 134705073799190) (lf 1597507) (lf 1597507)) (node (lf 1108012517094375590) (lf 122058139942934) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 109960223178824))) (node (node (node (lf 11074117765) (lf 8412616103305648078876) (lf 11074117765) (lf 11074117765)) (node (lf 22542605918217) (lf 8486529200181396406336) (lf 22542605918217) (lf 22542605918217)) (node (lf 972888033719779464) (lf 134702925938750) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 136356019617974) (lf 1071957877524906022) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 3288473609) (lf 954873077803057192) (lf 3288473609) (lf 3288473609)) (node (lf 16040583343) (lf 136347495776342) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406036) (lf 747672310303211528) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244321) (lf 7969885260326791331908) (lf 3244321) (lf 3244321))) (node (node (lf 12416458889) (lf 9150539918246993887276) (lf 12416458889) (lf 12416458889)) (node (lf 34088820293674) (lf 1103492968776024076) (lf 34088820293674) (lf 34088820293674)) (node (lf 6510215200) (lf 828755799320117260) (lf 6510215200) (lf 6510215200)) (lf 100064618266664)) (node (node (lf 10625756967207516225552) (lf 8486529194683838267446) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5704851525) (lf 1130514567882424352) (lf 5704851525) (lf 5704851525)) (node (lf 13282196222757233557544) (lf 999890387479085088) (lf 13282196222757233557544) (lf 13282196222757233557544)) (lf 119852807929867))) (node (node (node (lf 9740061023700435124228) (lf 9150566931048665137180) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 837765199746654370) (lf 1117002666804428872) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 5436383245) (lf 1130534361642156102) (lf 5436383245) (lf 5436383245)) (node (lf 2007261) (lf 101166479114282) (lf 2007261) (lf 2007261))) (node (node (lf 14161191059) (lf 126450683002920) (lf 14161191059) (lf 14161191059)) (node (lf 483379) (lf 9150621013826612281444) (lf 483379) (lf 483379)) (node (lf 66526963769431) (lf 855758701360300040) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211569) (lf 122059347525706) (lf 3211569) (lf 3211569))) (node (node (lf 14698143891) (lf 1035922479409578028) (lf 14698143891) (lf 14698143891)) (node (lf 4362592303) (lf 1103486372243030036) (lf 4362592303) (lf 4362592303)) (node (lf 15369789603) (lf 999910177346502668) (lf 15369789603) (lf 15369789603)) (lf 900814492534374444)) (node (node (lf 2617548835) (lf 8412616119798322495546) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276696404100) (lf 138003608797220) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040911023) (lf 122056528953376) (lf 16040911023) (lf 16040911023)) (lf 1117015861950873696)))) (node (node (node (node (lf 548899) (lf 1116978477548240924) (lf 548899) (lf 548899)) (node (lf 6778298373) (lf 900825484362317888) (lf 6778298373) (lf 6778298373)) (node (lf 1646665) (lf 1130514568553513002) (lf 1646665) (lf 1646665)) (node (lf 2056439) (lf 122058140057636) (lf 2056439) (lf 2056439))) (node (node (lf 85771571798148) (lf 1116987273641295912) (lf 85771571798148) (lf 85771571798148)) (node (lf 130304007577741) (lf 8265123246295321624660) (lf 130304007577741) (lf 130304007577741)) (node (lf 6510223377) (lf 6124949611188743929864) (lf 6510223377) (lf 6510223377)) (node (lf 3227913) (lf 891820490707484740) (lf 3227913) (lf 3227913))) (node (node (lf 954848892909928580) (lf 8264961094718503436332) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 531458844581576726) (lf 1103486371437723656) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 745546) (lf 5903624713299868942348) (lf 745546) (lf 745546)) (lf 3318163)) (node (node (lf 14832345229) (lf 7822320307239519846454) (lf 14832345229) (lf 14832345229)) (node (lf 35738289045536) (lf 1130500273559961622) (lf 35738289045536) (lf 35738289045536)) (node (lf 61029808136231) (lf 999907978860085268) (lf 61029808136231) (lf 61029808136231)) (lf 1116994971229945914))) (node (node (node (lf 2483101701) (lf 9150404801462079504412) (lf 2483101701) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 1035933474257289280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259970569) (lf 16443179088) (lf 57729259970569) (lf 57729259970569)) (node (lf 8121147495) (lf 828759099599880230) (lf 8121147495) (lf 8121147495))) (node (node (lf 1433735) (lf 1035930175722176552) (lf 1433735) (lf 1433735)) (node (lf 4228243495) (lf 1035947767908483158) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 720650714149552136) (lf 1744981) (lf 1744981)) (node (lf 3178773) (lf 14899675240) (lf 3178773) (lf 3178773))) (node (node (lf 10805764233) (lf 900814489246040108) (lf 10805764233) (lf 10805764233)) (node (lf 7010591510958326464662) (lf 1103463281961631756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195727) (lf 6125057699778824273932) (lf 123710025195727) (lf 123710025195727)) (lf 864776894657298443)) (node (node (lf 1826975) (lf 1035927976699150390) (lf 1826975) (lf 1826975)) (node (lf 13356277955) (lf 1130534358420930582) (lf 13356277955) (lf 13356277955)) (node (lf 57731273498697) (lf 999907978994302998) (lf 57731273498697) (lf 57731273498697)) (lf 1026930672914726923))) (node (node (node (lf 13221798021) (lf 8265096193911231774748) (lf 13221798021) (lf 13221798021)) (node (lf 57727112241161) (lf 1116998268758081600) (lf 57727112241161) (lf 57727112241161)) (node (lf 118760746287240) (lf 134703328395332) (lf 118760746287240) (lf 118760746287240)) (node (lf 136905775325369) (lf 999907980068044838) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5436219409) (lf 1035937872303685672) (lf 5436219409) (lf 5436219409)) (node (lf 91880723694654925561987088) (lf 8486529214475047567450) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 48934106587207) (lf 828759097586614280) (lf 48934106587207) (lf 48934106587207)) (node (lf 3309861) (lf 1071964470836330564) (lf 3309861) (lf 3309861))) (node (node (lf 828750302433935496) (lf 1035922479141011500) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12819341499) (lf 1103500665357533196) (lf 12819341499) (lf 12819341499)) (node (lf 123709890961569) (lf 7453277316283856453644) (lf 123709890961569) (lf 123709890961569)) (lf 109960223064104)) (node (node (lf 15100813471) (lf 1116992771199942710) (lf 15100813471) (lf 15100813471)) (node (lf 117111478853827) (lf 1130522264463933472) (lf 117111478853827) (lf 117111478853827)) (node (lf 60480320978986) (lf 882806692772347936) (lf 60480320978986) (lf 60480320978986)) (lf 126452897726550))) (node (node (node (lf 9740205152083120300038) (lf 8486529180390187106332) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 102266259726498) (lf 981894677043822664) (lf 102266259726498) (lf 102266259726498)) (node (lf 5369266188) (lf 1130522267282505802) (lf 5369266188) (lf 5369266188)) (node (lf 1810621) (lf 999910179359768618) (lf 1810621) (lf 1810621))) (node (node (lf 1466515) (lf 1026940568519524392) (lf 1466515) (lf 1466515)) (node (lf 12550856883) (lf 1130480481410842632) (lf 12550856883) (lf 12550856883)) (node (lf 66526426865737) (lf 7305793433487435923464) (lf 66526426865737) (lf 66526426865737)) (node (lf 3326257) (lf 122060287049816) (lf 3326257) (lf 3326257))) (node (node (lf 119857371906194) (lf 837769592020877366) (lf 119857371906194) (lf 119857371906194)) (node (lf 96111964126363120197550110) (lf 1130512368053829652) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731139018789) (lf 76972793921548) (lf 57731139018789) (lf 57731139018789)) (lf 94565113888779)) (node (node (lf 11476967587) (lf 9150539925943575281722) (lf 11476967587) (lf 11476967587)) (node (lf 47834058006599) (lf 138001058676774) (lf 47834058006599) (lf 47834058006599)) (node (lf 15973843120) (lf 747687703466000420) (lf 15973843120) (lf 15973843120)) (lf 1117018059967332363)))) (node (node (node (node (lf 1335429) (lf 8486276978811053899804) (lf 1335429) (lf 1335429)) (node (lf 94569074278532) (lf 8486403099391829803072) (lf 94569074278532) (lf 94569074278532)) (node (lf 40136939708425) (lf 134701583761450) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056419) (lf 882795692287361060) (lf 2056419) (lf 2056419))) (node (node (lf 253969) (lf 954863182198259752) (lf 253969) (lf 253969)) (node (lf 8707655931444491223180) (lf 9150566961834990714964) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107603027) (lf 7305577260705321746440) (lf 6107603027) (lf 6107603027)) (node (lf 3178765) (lf 909835988728627270) (lf 3178765) (lf 3178765))) (node (node (lf 10256632915856606773254) (lf 9150404810258172526636) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015777091751) (lf 1130512367248523272) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066955) (lf 6493920523659648335884) (lf 122610245066955) (lf 122610245066955)) (lf 3342697)) (node (node (lf 121506572181645) (lf 8486403093894271664182) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691323553) (lf 1130507970141470742) (lf 106115691323553) (lf 106115691323553)) (node (lf 127008828350631) (lf 122055723646996) (lf 127008828350631) (lf 127008828350631)) (lf 105562176667712))) (node (node (node (lf 2483200005) (lf 9150422815860589019164) (lf 2483200005) (lf 2483200005)) (node (lf 127005875298467) (lf 8412697187890150195264) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745161) (lf 16846143672) (lf 57730333745161) (lf 57730333745161)) (node (lf 974935) (lf 855785095410728998) (lf 974935) (lf 974935))) (node (node (lf 1695919) (lf 954868679756480552) (lf 1695919) (lf 1695919)) (node (lf 11879702695) (lf 1035951066443415638) (lf 11879702695) (lf 11879702695)) (node (lf 396363501956268052) (lf 7453223270889304653832) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3162391) (lf 999907981678657598) (lf 3162391) (lf 3162391))) (node (node (lf 14563860617) (lf 900814490588217388) (lf 14563860617) (lf 14563860617)) (node (lf 9076653869361651826838) (lf 1103469879031496716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123160269373598) (lf 7969732107153134878732) (lf 123160269373598) (lf 123160269373598)) (lf 85770967367708)) (node (node (lf 1318945) (lf 8412697182392592056374) (lf 1318945) (lf 1318945)) (node (lf 13624729795) (lf 1130496975696117792) (lf 13624729795) (lf 13624729795)) (node (lf 57731273269289) (lf 972859989864153110) (lf 57731273269289) (lf 57731273269289)) (lf 116557292945492))) (node (node (node (lf 188423) (lf 9150539909450900865052) (lf 188423) (lf 188423)) (node (lf 57727649128457) (lf 8486457146985404858440) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291233317385788735498) (lf 1130514570432561222) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1121531563521802424) (lf 122056931606566) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10805715081) (lf 1008922871206674472) (lf 10805715081) (lf 10805715081)) (node (lf 11879702701) (lf 9150621008329054142554) (lf 11879702701) (lf 11879702701)) (node (lf 531473140380483654) (lf 855785093397463048) (lf 531473140380483654) (lf 531473140380483654)) (node (lf 3260711) (lf 122059078893638) (lf 3260711) (lf 3260711))) (node (node (lf 972878685320429704) (lf 8486484153190006341676) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12685107373) (lf 1103464382010146836) (lf 12685107373) (lf 12685107373)) (node (lf 123709958062240) (lf 101164465651724) (lf 123709958062240) (lf 123709958062240)) (lf 123154362794024)) (node (node (lf 106113677893777) (lf 8265006138411358617658) (lf 106113677893777) (lf 106113677893777)) (node (lf 117111478853765) (lf 1103473179177041956) (lf 117111478853765) (lf 117111478853765)) (node (lf 1941677) (lf 101165808025632) (lf 1941677) (lf 1941677)) (lf 1008926169741606923))) (node (node (node (lf 900799099506311300) (lf 9150620974244193681436) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 24741897609229) (lf 9150593976835685220424) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 134704670638160) (lf 7449747535) (lf 7449747535)) (node (lf 966718) (lf 101166881570864) (lf 966718) (lf 966718))) (node (node (lf 5704425491) (lf 1035951066443415592) (lf 5704425491) (lf 5704425491)) (node (lf 12550824083) (lf 1130485978969063432) (lf 12550824083) (lf 12550824083)) (node (lf 15101272277) (lf 891787498379329544) (lf 15101272277) (lf 15101272277)) (lf 3162439)) (node (node (lf 1286173) (lf 8486340043499488362550) (lf 1286173) (lf 1286173)) (node (lf 106115691372703) (lf 1103500665894404116) (lf 106115691372703) (lf 106115691372703)) (node (lf 57181383196708) (lf 1071978766501003276) (lf 57181383196708) (lf 57181383196708)) (lf 837769590141796363)) (node (node (lf 12013854883) (lf 1116994970223034426) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 1130514568285077542) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974947) (lf 7231889378995314442276) (lf 974947) (lf 974947)) (lf 136347495776267))))) (node (node (node (node (node (lf 286725) (lf 954848888546983964) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 1008908578226700346) (lf 1351717) (lf 1351717)) (node (lf 127007486189767) (lf 1130534359494672422) (lf 127007486189767) (lf 127007486189767)) (node (lf 679987) (lf 792723699739787300) (lf 679987) (lf 679987))) (node (node (lf 1946263557) (lf 954857684640038952) (lf 1946263557) (lf 1946263557)) (node (lf 26391299260428) (lf 1117002666804592712) (lf 26391299260428) (lf 26391299260428)) (node (lf 14966972619) (lf 134705074339928) (lf 14966972619) (lf 14966972619)) (node (lf 3260675) (lf 96764003221552) (lf 3260675) (lf 3260675))) (node (node (lf 10537312403) (lf 1117018059967332392) (lf 10537312403) (lf 10537312403)) (node (lf 294932) (lf 1103473177297993736) (lf 294932) (lf 294932)) (node (lf 15101272265) (lf 972852292208951304) (lf 15101272265) (lf 15101272265)) (lf 3195211)) (node (node (lf 17594132365324) (lf 864791189785149494) (lf 17594132365324) (lf 17594132365324)) (node (lf 864796144299262110) (lf 1130491477466808342) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1099004218327990436) (lf 999890386673778708) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 1008906381149601846))) (node (node (node (lf 1335443) (lf 7379517370382741323804) (lf 1335443) (lf 1335443)) (node (lf 125355869642884) (lf 8412670166292385923136) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166964745) (lf 134701986414640) (lf 48933166964745) (lf 48933166964745)) (node (lf 1728691) (lf 909817290051633188) (lf 1728691) (lf 1728691))) (node (node (lf 647215) (lf 1035927976698888232) (lf 647215) (lf 647215)) (node (lf 3288719403) (lf 8486529211176512684116) (lf 3288719403) (lf 3288719403)) (node (lf 5839151123) (lf 675614716265152520) (lf 5839151123) (lf 5839151123)) (node (lf 3326221) (lf 1071965575314260038) (lf 3326221) (lf 3326221))) (node (node (lf 10671546515) (lf 7379562415175108132908) (lf 10671546515) (lf 10671546515)) (node (lf 135802102669463) (lf 1103500665089097736) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101305051) (lf 7453151215494289850380) (lf 15101305051) (lf 15101305051)) (lf 3187075)) (node (node (lf 4228112407) (lf 8265096208204882935862) (lf 4228112407) (lf 4228112407)) (node (lf 869299194305118368) (lf 134700241387542) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1108016365720846534) (lf 999890386807996438) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1116998269764829248))) (node (node (node (lf 11074084997) (lf 9150449837458353291292) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981531652230) (lf 8486511185782886891584) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125705) (lf 1103500668712976446) (lf 119310502125705) (lf 119310502125705)) (node (lf 16712130791) (lf 972878685722574886) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 1035933474257109032) (lf 3288473613) (lf 3288473613)) (node (lf 16040452267) (lf 1117018059967332438) (lf 16040452267) (lf 16040452267)) (node (lf 119311307415701) (lf 828753600028393480) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326231) (lf 999917877283455038) (lf 3326231) (lf 3326231))) (node (node (lf 12416360585) (lf 8412670155297269645356) (lf 12416360585) (lf 12416360585)) (node (lf 16711688377) (lf 1103486371706159116) (lf 16711688377) (lf 16711688377)) (node (lf 53332287299617) (lf 7453232280287582666764) (lf 53332287299617) (lf 53332287299617)) (lf 1116978478555529244)) (node (node (lf 10625756950164884652048) (lf 8486511180285328752694) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8338874188302428700867) (lf 1103489671583268896) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 13282196222757368004680) (lf 828753601639006240) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 1035944469373550603))) (node (node (node (lf 1368199) (lf 1116978477548617756) (lf 1368199) (lf 1368199)) (node (lf 90068884532267569981440010) (lf 1026930672914841672) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436432453) (lf 138003609075782) (lf 5436432453) (lf 5436432453)) (node (lf 2056413) (lf 909828291207708714) (lf 2056413) (lf 2056413))) (node (node (lf 1543675923) (lf 119852807929896) (lf 1543675923) (lf 1543675923)) (node (lf 864788446912544912) (lf 1035951066711900256) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106603593) (lf 122058139828232) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244331) (lf 1071978770393317446) (lf 3244331) (lf 3244331))) (node (node (lf 12550643859) (lf 8486529189186280128556) (lf 12550643859) (lf 12550643859)) (node (lf 1564735) (lf 1103473178103300116) (lf 1564735) (lf 1564735)) (node (lf 7181492323) (lf 891789697402585100) (lf 7181492323) (lf 7181492323)) (lf 819749693805658123)) (node (node (lf 15101075617) (lf 7822320309438543102010) (lf 15101075617) (lf 15101075617)) (node (lf 1026930679425286276) (lf 134701180911652) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960495) (lf 999907979665391648) (lf 7449960495) (lf 7449960495)) (lf 1035951068658057312)))) (node (node (node (node (lf 548875) (lf 1026906483658653724) (lf 548875) (lf 548875)) (node (lf 55528357437477) (lf 9150620990736868098106) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035937878814244998) (lf 1103489672254357546) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2007267) (lf 909828290805055524) (lf 2007267) (lf 2007267))) (node (node (lf 95118293082253) (lf 1026915279751708712) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915728511141) (lf 1035944469373567060) (lf 103915728511141) (lf 103915728511141)) (node (lf 16040845519) (lf 138004683014254) (lf 16040845519) (lf 16040845519)) (node (lf 3350935) (lf 104465953325118) (lf 3350935) (lf 3350935))) (node (node (lf 14295474325) (lf 7822239236948668891180) (lf 14295474325) (lf 14295474325)) (node (lf 34638307581975) (lf 1130500272620437512) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 972852293282758664) (lf 1794139) (lf 1794139)) (lf 3244369)) (node (node (lf 10537312397) (lf 8486367065097252634678) (lf 10537312397) (lf 10537312397)) (node (lf 35738356162593) (lf 1130494776001740822) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029942616135) (lf 7453367392674450538516) (lf 61029942616135) (lf 61029942616135)) (lf 1026922976333217803))) (node (node (node (lf 1089541) (lf 8412535038512355262492) (lf 1089541) (lf 1089541)) (node (lf 56628540153895) (lf 981890277923536960) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120437257) (lf 134703463465030) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007253) (lf 999917875538624548) (lf 2007253) (lf 2007253))) (node (node (lf 1433745) (lf 900822184887795752) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 1117009263874359380) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 6125039683181291503624) (lf 14698569923) (lf 14698569923)) (node (lf 3260687) (lf 12348883024) (lf 3260687) (lf 3260687))) (node (node (lf 10805764245) (lf 864785693569187884) (lf 10805764245) (lf 10805764245)) (node (lf 105015642742935) (lf 134699302060040) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101304989) (lf 666609717644263436) (lf 15101304989) (lf 15101304989)) (lf 85764591550475)) (node (node (lf 14966595743) (lf 9150539923744552026166) (lf 14966595743) (lf 14966595743)) (node (lf 4765294659) (lf 138003608682518) (lf 4765294659) (lf 4765294659)) (node (lf 1108016365720617126) (lf 101165136936982) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 981894675969933323))) (node (node (node (lf 13221601413) (lf 8486403079600620503068) (lf 13221601413) (lf 13221601413)) (node (lf 57727112241189) (lf 1026926275271098432) (lf 57727112241189) (lf 57727112241189)) (node (lf 110514207752328) (lf 1130534361105285182) (lf 110514207752328) (lf 110514207752328)) (node (lf 2039929) (lf 7453340380972290916390) (lf 2039929) (lf 2039929))) (node (node (lf 5435957257) (lf 109956934729768) (lf 5435957257) (lf 5435957257)) (node (lf 1450033) (lf 8412724223781565628506) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 999890385868472328) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277089) (lf 891820485338775620) (lf 3277089) (lf 3277089))) (node (node (lf 14563942537) (lf 981879282807259180) (lf 14563942537) (lf 14563942537)) (node (lf 4161232946) (lf 1130514566540247052) (lf 4161232946) (lf 4161232946)) (node (lf 53332220182560) (lf 7453250294686092181516) (lf 53332220182560) (lf 53332220182560)) (lf 100059182333963)) (node (node (lf 10805829789) (lf 1026920777712959542) (lf 10805829789) (lf 10805829789)) (node (lf 6778593349) (lf 134700912476192) (lf 6778593349) (lf 6778593349)) (node (lf 61030076604459) (lf 747685506053357600) (lf 61030076604459) (lf 61030076604459)) (lf 123154362794070))) (node (node (node (lf 9740205138888510980100) (lf 8412724189696705167388) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 95669055742114) (lf 8265123239698251857992) (lf 95669055742114) (lf 95669055742114)) (node (lf 5369315396) (lf 134703731048522) (lf 5369315396) (lf 5369315396)) (node (lf 2007229) (lf 999903582289903658) (lf 2007229) (lf 2007229))) (node (node (lf 1237139) (lf 7114244136) (lf 1237139) (lf 1237139)) (node (lf 417827) (lf 1117018059967381604) (lf 417827) (lf 417827)) (node (lf 66526426882121) (lf 7969849198544423469064) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244337) (lf 122060286918736) (lf 3244337) (lf 3244337))) (node (node (lf 14698373279) (lf 9150620983040286703660) (lf 14698373279) (lf 14698373279)) (node (lf 4362592287) (lf 1130507970007253012) (lf 4362592287) (lf 4362592287)) (node (lf 15504007363) (lf 909804097522712588) (lf 15504007363) (lf 15504007363)) (lf 1008900880973791243)) (node (node (lf 2885984291) (lf 900822187169611834) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 134701181108260) (lf 1630279) (lf 1630279)) (node (lf 131407076245678) (lf 6494001601647080685604) (lf 131407076245678) (lf 131407076245678)) (lf 1117015860944044043)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7822194192156302082076) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 8043681241621995257920) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453701) (lf 138000118448170) (lf 44535120453701) (lf 44535120453701)) (node (lf 2023651) (lf 101166076461092) (lf 2023651) (lf 2023651))) (node (node (lf 94567664820356) (lf 837769590141796392) (lf 94567664820356) (lf 94567664820356)) (node (lf 130303739076749) (lf 8412697198885266473044) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396644407632502259728) (lf 630578719991365640) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 3260681) (lf 107764488208452) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 8412535047308448284716) (lf 1237015) (lf 1237015)) (node (lf 105015777091763) (lf 1130507969201946632) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107578442) (lf 6051198665889813790732) (lf 6107578442) (lf 6107578442)) (lf 3178857)) (node (node (lf 88521223348365) (lf 900819986804178998) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362469408) (lf 134702523662358) (lf 4362469408) (lf 4362469408)) (node (lf 4353900032388126785574) (lf 891794097059708948) (lf 4353900032388126785574) (lf 4353900032388126785574)) (lf 1116994970222805003))) (node (node (node (lf 4630585349) (lf 7084387479601361141788) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120682653817520134) (lf 105560230510656) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57730333810761) (lf 16845832272) (lf 57730333810761) (lf 57730333810761)) (node (lf 8121147479) (lf 7453277330577507614758) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695879) (lf 102261695397928) (lf 1695879) (lf 1695879)) (node (lf 7449468967) (lf 119853881704534) (lf 7449468967) (lf 7449468967)) (node (lf 48933972254741) (lf 6125057697579801018376) (lf 48933972254741) (lf 48933972254741)) (node (lf 3195157) (lf 130854232637544) (lf 3195157) (lf 3195157))) (node (node (lf 12416458903) (lf 8043681230626878980140) (lf 12416458903) (lf 12416458903)) (node (lf 9076653869361651925158) (lf 1130484879725854732) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025195679) (lf 6272631652368769122316) (lf 123710025195679) (lf 123710025195679)) (lf 900805696441352220)) (node (node (lf 12819095703) (lf 100062672371766) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 1103472079396962336) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498665) (lf 891795196571336726) (lf 57731273498665) (lf 57731273498665)) (lf 1035937874518523976))) (node (node (node (lf 7231862348606289805445) (lf 8412670146501176623132) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786647049) (lf 954873077937373256) (lf 26940786647049) (lf 26940786647049)) (node (lf 1663051) (lf 1103500669115629636) (lf 1663051) (lf 1663051)) (node (lf 136905708437720) (lf 891803992664358950) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 9731940489) (lf 1117002666804314152) (lf 9731940489) (lf 9731940489)) (node (lf 11215841098488869093392) (lf 1026940568922259546) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48934106587159) (lf 7453277314084833198088) (lf 48934106587159) (lf 48934106587159)) (node (lf 3162407) (lf 972885278631592004) (lf 3162407) (lf 3162407))) (node (node (lf 972865490509791368) (lf 94565114232876) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12819325099) (lf 134705073717260) (lf 12819325099) (lf 12819325099)) (node (lf 123709958095064) (lf 855785093665898508) (lf 123709958095064) (lf 123709958095064)) (lf 116557292929064)) (node (node (lf 10805813393) (lf 7379562422871689527354) (lf 10805813393) (lf 10805813393)) (node (lf 125907571876035) (lf 134705073881120) (lf 125907571876035) (lf 125907571876035)) (node (lf 60480320782378) (lf 891813892027105312) (lf 60480320782378) (lf 60480320782378)) (lf 126450683002891))) (node (node (node (lf 9731907717) (lf 1026906484061798428) (lf 9731907717) (lf 9731907717)) (node (lf 1417261) (lf 9150566955237920948296) (lf 1417261) (lf 1417261)) (node (lf 1695823) (lf 138003609108554) (lf 1695823) (lf 1695823)) (node (lf 1126034063100707004) (lf 909820590197129258) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 1728659) (lf 1035947767908483112) (lf 1728659) (lf 1728659)) (node (lf 12282388643) (lf 1103463281693196296) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769417) (lf 882780299124572168) (lf 66526963769417) (lf 66526963769417)) (node (lf 3277119) (lf 130856782774376) (lf 3277119) (lf 3277119))) (node (node (lf 119859250970780) (lf 8043618185729653817398) (lf 119859250970780) (lf 119859250970780)) (node (lf 106115691405495) (lf 1103492969312894996) (lf 106115691405495) (lf 106115691405495)) (node (lf 57181383442500) (lf 999917873928011788) (lf 57181383442500) (lf 57181383442500)) (lf 1116987273641295879)) (node (node (lf 12013838499) (lf 1008908577555529786) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 1130507971215212582) (lf 56630687899719) (lf 56630687899719)) (node (lf 15973843120) (lf 999890387747520548) (lf 15973843120) (lf 15973843120)) (lf 126450951569419)))) (node (node (node (node (lf 1597573) (lf 774704904928591900) (lf 1597573) (lf 1597573)) (node (lf 125355869642914) (lf 9150485886046581620800) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933703852103) (lf 1103512761998884906) (lf 48933703852103) (lf 48933703852103)) (node (lf 2056403) (lf 999906880422182948) (lf 2056403) (lf 2056403))) (node (node (lf 647185) (lf 100061329932328) (lf 647185) (lf 647185)) (node (lf 8707709976289488486540) (lf 8412724220483030745172) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5704933443) (lf 666607517010395144) (lf 5704933443) (lf 5704933443)) (node (lf 3195149) (lf 108863999836230) (lf 3195149) (lf 3195149))) (node (node (lf 10256777031044682629126) (lf 7379535393577343860780) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 105015777091735) (lf 1103492968507588616) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967070931) (lf 828743704692031500) (lf 14967070931) (lf 14967070931)) (lf 3285391)) (node (node (lf 8117414157133615890572) (lf 900819988146356278) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115557171377) (lf 1103489670912180246) (lf 106115557171377) (lf 106115557171377)) (node (lf 135805726941383) (lf 6125039690877872898070) (lf 135805726941383) (lf 135805726941383)) (lf 981890277923356683))) (node (node (node (lf 4630683653) (lf 8043645193033766928412) (lf 4630683653) (lf 4630683653)) (node (lf 127005875364007) (lf 8486484164185122619456) (lf 127005875364007) (lf 127005875364007)) (node (lf 3837319128084159971396) (lf 16443179112) (lf 3837319128084159971396) (lf 3837319128084159971396)) (node (lf 974903) (lf 882806693175001126) (lf 974903) (lf 974903))) (node (node (lf 927837191354318982) (lf 105558888153128) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12819243183) (lf 123152416637014) (lf 12819243183) (lf 12819243183)) (node (lf 46734747664404) (lf 738665111048454152) (lf 46734747664404) (lf 46734747664404)) (node (lf 3211543) (lf 891817186803892286) (lf 3211543) (lf 3211543))) (node (node (lf 14564139159) (lf 9150485875051465343020) (lf 14564139159) (lf 14564139159)) (node (lf 9076653868811560468630) (lf 1130491476795719692) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008928926708908190) (lf 999889286625263628) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 85767678558219)) (node (node (lf 53328528793629) (lf 8486484158687564480566) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161600707) (lf 1130500274231050272) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738633) (lf 122055857864726) (lf 66527500738633) (lf 66527500738633)) (lf 116554004594699))) (node (node (node (lf 319495) (lf 981870486714236956) (lf 319495) (lf 319495)) (node (lf 1400875) (lf 954873079279550536) (lf 1400875) (lf 1400875)) (node (lf 13826089154) (lf 134703462613062) (lf 13826089154) (lf 13826089154)) (node (lf 136905573990584) (lf 1071978768245833766) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 11879456905) (lf 1026937269984591912) (lf 11879456905) (lf 11879456905)) (node (lf 12953460911) (lf 1117012562409242714) (lf 12953460911) (lf 12953460911)) (node (lf 531473140380483606) (lf 882806691161735176) (lf 531473140380483606) (lf 531473140380483606)) (node (lf 3309863) (lf 108858631127110) (lf 3309863) (lf 3309863))) (node (node (lf 972878685320413320) (lf 9150566939844758159404) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12685107357) (lf 1130485979774369812) (lf 12685107357) (lf 12685107357)) (node (lf 123709823844512) (lf 972878683977744396) (lf 123709823844512) (lf 123709823844512)) (lf 123151745089547)) (node (node (lf 123705863938193) (lf 8412580091001303466042) (lf 123705863938193) (lf 123705863938193)) (node (lf 125907571875973) (lf 134702523777060) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906676909) (lf 7305766425083811184672) (lf 15906676909) (lf 15906676909)) (lf 1026940568519524363))) (node (node (node (lf 106507) (lf 1116978477548781596) (lf 106507) (lf 106507)) (node (lf 26941055082509) (lf 8486529204579442917448) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 16443490384) (lf 5302214727) (lf 5302214727)) (node (lf 901182) (lf 122058140155952) (lf 901182) (lf 901182))) (node (node (lf 1946329093) (lf 123152416636968) (lf 1946329093) (lf 1946329093)) (node (lf 837769598262853778) (lf 1103469878763061256) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136903762026697) (lf 7969885227341442498568) (lf 136903762026697) (lf 136903762026697)) (lf 3227975)) (node (node (lf 18143888187405) (lf 837769593363054646) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015911309471) (lf 134705073782804) (lf 105015911309471) (lf 105015911309471)) (node (lf 125909316706469) (lf 999889287162134548) (lf 125909316706469) (lf 125909316706469)) (lf 864791193073483830)) (node (node (lf 15235080355) (lf 8412697184591615311930) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821732469624815622) (lf 1103500667102363686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 974931) (lf 7453250307880231714852) (lf 974931) (lf 974931)) (lf 774704900767809564))))))
set_option maxRecDepth 524288 in
private def p31786 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f5448d83710f1226440d2811d0d7a1c9c36481c90a8a14e24f1c9ef0616281c5ea83711f0e19a44c889e306ce06f41d386670c1a187c8028b2d068e054c2668b3a92370dc47c381bd123627cc334899113c60d9c0de900d0751246e7c386691322278c1b383a917160834170891aa0431ba400b87150d15402615e824097ab27bc185837117aa27bc4c8900913c52f5650389ef1322278c1b38669074e3e1c8028bd51601401e00d8043033e05e25eac6670c1a187c1a3815313aa13345ea89ad09e6157c4e450058cd227bc4c889e306ce0e9c503806b068e055c4ea8c8989c62d7e3198652967726b44ea89b709d23222503c0f920020c2a4bfc6690282051c1d3483b825e0e9a185c30b0cc627bc4c889e306ce19a43308f8712fe20ec0bb8179015a06a400d80e907522e1c5af817f16760b84049497f9f0e0c2c4bf80e91ed627ce0da8bae92ff0c2c7c3866312fe18fc333860d0c3e27cc2668a0720422842503c66109f627ee29c8bae93e70c2c331897f0c7e27bc4c889e30cce27cc80281d9068e284432984e309e6157c503430b8cc625fc31f89ef1322278c1b3830b200e0d1c508902113e627ec32950218cce183430f84cd203b138c32950078cd219843319007074d0c2e4f7866312fe0c2c80c49fb8cc613a44fd501981f20c0a80bc2bd1eed27be45b901120321984331901d201e05dc333860d0c3e27bc62484cd13e6405c503901f83b6157a80bc66309ca27ea4f7c661185627bc29c8c4a93df198c2848507069228444f785c5202d4076074901ba01e3daa80cc66303660e2c1668f74a02f198c1a38385142140561769013841a0c02808c2ed069d403e0da8c4aa01b1984331817b02ee19a43338027003603a410e8291033d402e31c86510626094c1c85003859e17842fa48b78cc6400c45b900b11920da40de8392a017400c804c6610cc6401e0d481d902ed1ac635880a8973b3e1c5ce50038cc622dc334900306ce0da41b888c911520d041d350059f0e2e62801cfff11dd4006176830293230e3433189912001278e33189e313230dc41b48990a0030dac4bf4fff8c7a19f27fdc6631ff53ff60d9838a9ff709cc138802701723daa7c3c1b11f0d3fe6330866301d2063c0bc4ff785e60dc41a74ff5859e3fce33285fa9fe303a47ca4fef8cc60e2c1a083869fdb2f340d18ba49fd70bb41804fe983422ef40d18f8717251b8e39386e29fcf1c9436d4fe5819a031c57a4fe38d9a1a5639286949fb3017c1288fd89fc301740548fbf02493f7e06a80a89fbb02ec1c54fdb8cc21182376c0d1019a2c02372c6e50dda0b5a7ecc03300d93f5e394869e9fab3dfc16b4fcb809a024a7e4c08100be07c47e582650db23ef639486e49f773ef436d46d780be3f2a347c48b1f911a3638280a90d1e1aca341c6d70dbe1a0c34686910e063eea7e9c6ad01513eee7dd80709fa302a41fe86ad1f9f1c9437f4fcd83d609d27e5c1f104693f2633085429f8f009c13a4fc580da001408e46ed8e521bb27e1cfbf01511a2634480a89f831c943604fbf8d823ef639286ac8d131a2435746f38d1a1bca7ddc00907f93ee639386bc9f6f017401a80cb1f6b01b47bec0a91efa1a427d9c2c900ce0c741204fb184222aea7d7c6dd0d131a24361811c9f1b3e3436b4fad83163e6a7d5c7270dad3ea633486650cc60a7c15182c503ea09d27d3c7270df93e9639486aa9f4706b433182bf073a0e1a7d0c6831f3f1b240e34f9d838a02a47be86c89f37198c33081769f330e2c15f83aa9f2f02b41734f9583663daa7c9c6c30e3e1b727c8c11d00da3e3e35e8f8d8e4e1a4235bc7290d6d3e2e34686de9f131b7c054868d0d613e1e33186611f05089e1628270843f087c00e82269f0b07c41194f8381de05ea7c0c2d51eff02a43758f7d8e4e1aa2636cc6d1e4a31ea7bdc0ad015e0e2a7bcc06705923dde0f982409eeb19942f94f7380d20ed42074f71803e3dbe015821c9edb18ec33d4f6b8cc619840bd4f698916150a1c2c6330ca10e0e1c280b907053d9e05d838683fb07f40ff86289ecb18ac1a386589ec7140c31583470cb53d8631584ff0cad3d7e319867c9ebb0b3c1c84f5b8c923d6631583450cb13d5e32083f709b93d56324862b068a196a7a9c6490c560d0c32d4f5183ee00b27a7c1c1030218bc2a580f909c613327a6c63f0cf93d2e05e85409e93142c79d4f478ce217ca7a2c1c107253d0e27689529e83124c2a44f3f873217e279ec0e105cd3cee31586569e7307842af4f3785ca0b7c05f4f3586c619da799c2c504d93cc6161826e9e5f18b42c1867109953cb631f836b06253cae2738f29893612e2793c01b00520f92792c485077a1192791cf231a0e108467f4f239e3a342c2128cfc9e430b5c36b87270dd53c7e1b086769e3b10dc20f8d02881701a4205400180120014000847b083e13641fd811f0e023c6e38f86c283f302dc01641f783ee07e43144f1980d212142054f1780d2195c32384129e2b17cc2fd82c11e27123c05f4f11835e14ea32ec6470cb93c3e05580b303d1197e282865e9e1b18ac32f4f0b817207a229ec06301be01f229cc53d017614e2784c3650ced3c1e16382709e0b07ec136451788b6145a781c5a31df53c0607b81749dff18e43294efd895612b40164efb83f60b0c1244ef98946144221fc3f7087d) (ReplayFast.packedGroup 6 0x17c07280111ed608ec05d86fc961307247c381190cc62c245908b0115fa0ad40d2830f20e22ccc2e78b0d057609d40138f6b20e706d459650718106017c08c866305822c94625847901521ab439286db20e208ec0f581f104ea2c32838c2c1023216342f7848d1662164c58e506f835602fa836c02b07d5416e0f98222844307cc1104bd1815a02c42a14b538cc2141c29c4b3f96a62f440648b3e96a7034c0628b5298c311fc6304fd182322c346258b25163a2cc4158847900c20ecc2108fd09f5f12347d75031858e17ba7fec063008e01f27fac48b0b613f7e23c8fde9f8f2c5c0a68c2a9807141c2af48378946145a411c82306d620da4bbc6610cc625dc601830f175d3e8e08c8b2c9f2331c40698bcc990b31140698bc49897046458080d31649281e50382b1055e2fda503cfc718191a3622d89da82333fd4642868d140e3dd408c82c900ce3e6c33183870cd20e2c18e83ab03ba02fc2478c24940f1a3464281190cc60b241c58309070e0e347d18c4b20b61984331811902f603947cd817d1f0e2ebc5038bd8991b40c47fe8399067532167f9868d0232188430a8663057e0e1c1c583991f0e0cea633c05b0152016c35687250d823e4408e4c09890211e46424bfb84ee0b5a5dacbfb17691a363468ff287ff0ffc6338c08989719a433386610cc641ca609c0811fc11a363468f7497f7173c5c9468d823219a433386610cc60b0462582c1023219a433386610cc641cc5fd868d20d92fee2478b81091a11dc05b90710582046402d86610cc6304c04082b11f0e05ec0548ba301ca1ab439286c1023a41bc1878bfa8d1b123c2448c77191a2cec2478b8108ee02dc83882c102321984331817b004e090c2c690670d193236247848918ee123c5c0847705820464330866302f6009c13a8c8d05623f1e15a8bf0991b41c4646868c98973e6c0bd802101d23f1c2478c4aa0e73e6c0bd802101d23f1e7e380bea0e3046406580c3019e2f447d68b52a0df046402d86610cc63e1c0bd8ba3004e039408e830920113f1e06d80e1033d31b67d3869098270464330866318263f1c0bd4b81834e3e1c5d7468d80b6020c346904c93b72e044ed4c5d88ee11ec23e847918da3ebc62e506d891e32024f7c9ef039941ae1d9845ca0d30b8404b50678562306a7ddcfbb01513e161578f84a0cb1c2c24b47078e521c1a831c2bb017d418617180be991b32342c98c029f7f02a47df811ea0bf036c82c505d8cc2119282dc48f1ee9416603382bd017d411e30e8615208d3ebe1658faea0af01d47f181cc9fb7016c7ed50478582411a82ac30f0dbd318623c8c60a0a7123c2a1504185764102824d04908c9414634a86e6a09b11e402d83b32099413e02d904d88460ff2822d0450151412601280bea08f16b42f750458d5a1a540384fdb801201ba359c6b301513f365da8481174931b63308c6c9f8b016c08f445d8b9e11727c8c309048131767ed8c5c9f131aa40544c6787fe0aac6064c4f989e0adc15c8bf6989f301c15a8c4e98b33e2411a4bed86d2225a5dfc545092d25d61b5897497030dac82649db8cc2198c4c4837113b52d8e02d824d006a01b25acc2e1075127ce34a86ee8dfb16342f74119836a2d8c08c8c0287ff0ac41538c2082332cec08c89f3035206d40d981a1015a02e402d86610cc6312c5ec8c1b0196020415883ff01521aa435687270e4a1a7436486c1208e04741c6838f01ca00140738c2502f22e04173817d1ff209dc0458b5887ff06d43308c8f18ee3c94633847b190104664f98b63035206d40d981a1017602e4059805b0cc20c246018c4b17b22cec0658c1b01020ac45df8bed006a07bc7c88fb700da1a4439386fd0d02323c63b8f2508ca319c01583ad076e092400b8c590b1a046420e83fe991f02ec05c847f0902319c6478faf8b4617ba7c8c1b506122d8c6018bbf17da096c6464f77871e0b6a5dfc0b901663dda5b1c1b51f0e2ebc0d4806b16c63e4406586ed177d3e465b181b51f2209446124f91a092068482282b50dbf016c7d787150dbe08cc00880071f212d8e82481b5034202e402d8663209e411415a8b631f5e1c5436f8f8504663f3460d4faf80b61a643628fc496c7413c82282b5209206a40d080b900b6032c0618b3f1ff241045b18bbd01ce3ebc7c24fbb9f7608e2827c255036a3232826c6610cc60da44bb46f78e3e1bda823c1a100b61984331811d038a03948235049a09227ca825c27705cd27ce7c389f2a0930c3c822504782fa05e2822c1b3201d3ff633182bf1ff93e9600b80a91f4a1a12374c7150dd1410e16085ee8e0b1bec38250418cc60a2c138503f83ea087281ec2c10be540ee3308663023a03940bc50399fc6071281bc1f31f6540d602d80c3011601bc34a86a0a067128c289502b81c240aa818c663205940be0339016a05b06cc15f8386a05706a47b58021004e3e1c31086151f4640ac19f42638102098a815c2bd017e090c814c5eb1ee9409e7b580e9033d40961698396a04705ec0d4819ea00b0da41c84fcb85460a845eac2bb04e92cee331830a940f016c06581a3038a04744f7cfc10d99278e27185589323199c330855f0a71246e37487150d4922de06d829105cd0d3e1768369069d1e2606d82911f950c2e0fd82c304e907264f181b51ed60394330866302ee05f445b89ef0616)) (q (ReplayFast.packedGroup 6 0x2c72357c119162d1ab608c8b308d5740e403646a984ee087234fc5470872415a347c0cd1fb11a361b0829a8caf092c16b461f871e0b62209c069082518362a981af0a810ffe38a86f8862302a431086151f0e32320e4c6fb0e1102a60548c33062202a431086151f0e0ce40e48669074a1a3461540a986220464054814d16422c5c04181a91f3606240be8fad1f0e04645878afd1fca2bd457c82ab00ba069c01c83ff01161a7c39486ab1fbe2c921ffc11904ee09ec7fd8b0c8153046430f80a9162e054c624900f173a2f141888c211886068c02e8b3b07fe195c7cd40a9823202a45908153132231da054c3110c3e2cec1ff868f028e054c30686a9017206d46478bd9034e3094068838f00ba020c3308663015205e40be8f9c815301740418067004e03941208309023a1b0c38f86af0152034461246a9862219a459d83ff0d1e199c7cd819f01ae1ab4354899117b11ab60338477017e0b2c60446a99f3605f41888b3b07fe18340d3805d01061aa4068838f1f391aa6188899118491836041831116760ffc33483a91f0e2e1c5ca838f0d52183423f8fcd1f5e2e8a354cb3b00c21e845d18faf17691a3e7c38119161e1bb457e8b01034e0e3c83981191f0e2bf402e80830cc23e6c0be81c50d9e1c7c35780a908ee150c596461f86223e1c08c861f173a2c5c6218c2102a61a3c8078f9a8d1f31245e28bf70552068c5c9865782fa311406880831fbe151c7d086a88c3f3e1c5c983110232187c5908bfd18463fb45e68ba5028e0c3c068838f16f20f1c0a986bd18ea1c9c36481cd0a8e31c230fc3111f0e188430a833f0cd20ea44ed845b039118367c38b87172a0694068838f01521aa439386c9038a05f45d781b51f350f1e073811c86230c4403386610cc60f1c0d4817b004e40ac80443c786220f1c6218c2b173a046458b86fd00ce037c0a38b6f01ce054c624807d082a2f140d18c45190a11e42a3860d2012009c80d460d80ba0c2408e86bd0e4e41921e3c31100ce3e1c3108615078e0ce480480271ed606d461e43c78622019c32b9009004e3dac0e483c7003a02b40a981470056405c7ba86670c3e1834266806700fa18743328faf089616141f543c786222cec08c8b21161a0f1c2e78b328caf0c4459d8f870612195c0a3868f1fda30545d28b7905620174073811d0d861c7c3578f87174a017459d8c1501023fb47c88c7118ba02a2347c6650be6195c37e831100ce037c0a986670abe0d040a3807d082a0c243308faf089614e45c0868f0cc20c4429c8b3b20cd1a3e33086670abe3e1c30f8faf0a72318404182bd0c1a133430e86650db622dc2c28977017617bc2c6868f00ba0fac1d686c10e4a1ab40548bd90cc214e40698c808d83017437f86c107fa04740738b7492ef1984331817b124300a41f546db9f0e19a4333819f167e1a3c02e8fc320751a3e33086670abe27ea32bc31102322c841e38b3302322cec586848105623e1c57e805d160206940418c4b01521aac394868502323e1c57e805d010619843318b2d036a1a3c0bd900d163a03940748b0507662be40f7803d002d0f1e08c8b01034a020c15e8b3b00ce19843318faf1fa216342f782430176009c0bd43118cc2198c18881a902f6009c1e3866317a90f1e1888f870c42185419f8119140e3f1c3308663035205ec0728f9b01c23eb40e48f87078e076432b86db17261a3460a8c7b174a31c45a78081034e047423e80c91f851b6e330866302f600840e482c1017e123c3468c768caf24845cc45d182322c4a1e3c3a3029a276c08c845b16410c461e38c4302322c5c33486670cc2198c1889041057609d40138179033e051c615431181062f145ce81a317ee3e1c5c986210c2a0cfc0e48a07181a17446228c8508f202a435687250d8230ac0d18119162e051c0a98b6f1892039c08e811f061a0c4426b8608878f3e1c3108615067e2c240e486690cce198433183c720820aec32b43c79f0e188430a833f078e313c33486db074e25da37ec0450df925de60b81c88dfb19a433386610cc6401a36dcb0902a6051c30a86db177a037c5c546db8cd2199c0cf8f9b036a06840e48f870cd2199c3308663167e067c0bc80e518ee2e4c0418bb5181202a435687250d8204741878bf10b9e301a1e3c2c11f0e188430a833f1612072433486670cc2198c1e390410caf09d40138179033e25fc0a38c16878f0b047c386210c2a0cfc58480df00c62e4c0e486690c3a199430f8a070db6020437e82050cae0e9c17389db05423fe4021815900fa11245a98447078e2e0482381f908ee03944bb8921023a1b0c38f86af0152116c7c84921861e2fd232bcb090c1a18540a989210cae0d22490cb0902a6051c7c38b93071a24845fe8fed179a3e445d28c7116f231d418780e70a8e27bc08e49219612037c4908b8b808641a24bbc08117262e3c5d48b8717162ecc5d181f101a6093c2c98c589243199c584814705821b6c7c381c90cd21994150819f1f3606d4490826108b625da490c6610cc6116c490837112251bf67c386210c2a0cfc0e486690dfa0e9c60bc68d18651bf6584861502a61bf45decf3b06912e4e02e805f171d1bf6023853d0c1a1874332900d0176411c22282e10b06087a36dcf87182a2fc45de8fe91726305c041805f061e11e406980a90d5a1c9436086db023a) (ReplayFast.packedGroup 6 0x42560d9835702e5424e0709091835a02fa847c0e1035e02fa846c48d0821422e15d826ea1130aec14481f504d9421e6b180391b1942162b2857aa10711a42338d22988b31141fd508181b234a2372c5cf0dc90e0615f8380a0ff0afc173507d893a145a83dc2c5017d41e61648240a0ef1a143494fbf80ba3efa828d05104c541d613d907383e2098a838c055005941be0f7827d04c541ae2b790698c9618a2833c4830b1e0ff2832c0bd0162090c00e807ca0c306c4077812ca01b1214806505783660d5c16283809e670d5c799504f8baa411e1b3825f06b1410614a80db012d40ee1bb82f506b140e62338548a06b142478647f786ce1fda815c1e70a5a157a80dc1bd0a95405e2b185788ff7126c27284ba8fc314b433b47d78a5a132a3e3c6490cb11e4607481728e8b1f5c03f87910e8a061407c8083202e14543e38fd10fc11f5e03f87910e8a06143eb87fb0a0604043e350178f221fa43a2479181061e4428a87e0a01f0d9c1d347f18952132a3c8c7910a5619843f8479181020d7c1a987908fe31f5c3fd862b0fe219da806c3bd081940262ed85faa00f176c33b4ff98c560fb61b285dd0ced0f8e1f1801f07d93fb602a83ec9fd30edc1f24fe59e76185c2c24fdf85d60c027ecc2eb06d60e44796824b06013f4629484a909993c7625484d086a30da41a847e980fe3e123ebcf1d0fd218cc3eb86529eef13cc3294f1d9e3a32247bb901f0e893f361ed84d29eef3c747bb4fc981c2155c0d78f149eef3ddc2af4fc78be6178433c4f7780fe3dda7e2c6230b0a160c02a83b907c93f0e27484ba9f770f242654f2f87b63cba7dbc56d0ad600b23ebc4ed0fad3eb625485249f430b7483049e3837a278a7cfc35d0ced3e7631b86529f37077c0e880be9f2313f42ab4f89837a156a7c3c10f09993e1608081849eef06f40c14f2189d2194a78ec0830a4e14b43f085110f8d3c6617085f686a70bb41a94f1783ea09ba789c0830102323a781c07f1df707040c147f7837a0e9a3f8c0830102176c3f887f7191f15942ec4c8d80be1c0c7e78f8b190b3f4c00682349903020c240871c98f7006c10e4c77876a110c20546cb838a1b2c0454c75809e0252638c051044531b61d9842918cf0ff46368070987b122c0d48c3d0a3e077c29d4c61807201740628c5d078e3ee434e4c5d82fe022a62cc62d0445313e01b80cd04ba10d40384c4b8a5e067a624c037083a0ff4622cc6d00dd310e0d880ef02e530f628f8f009867163c2f44c2b8a0e1572612c08b0d96071a355c38f034a1aaa610c1a7061e04720c4c0e9035206240b9419b855e07c40cd4c17809e025a606c5f10ced16662cc859f0c51302633985f2980f0a4c33b4bfd8a6219da5fbc3c1077e18a25f8cf8d04692f661dd83e487430e8433b4511893a14425eac1ed16c63e341194bc580ca06dc05f439f873e19da5dec43900de1a6c389849696270abc0f8808100be3f4c3588fe70dd22c4a5dac2c105cd2ece032906e975f0acc7e94ba9803202525d2c04b01292e8e06d804d0522025a5cec1bb170d2e662c6840c8d973f5c3654b95846a00541fe4b9386660cac3144b8f8916104a5c5c2a90b2217a25c3c2cd1e252e06245841096f31adc0824b759fc6071a5b7c3b516a7122c2054b4f85da0d3259fc547038d2cee1da840a96670ed41f24b3180560f9a596c62b0ced2ca633985fa964b0aa42c88f2104692c8638e8f9e963b0ed4209491b9236022a58bc02304392c4e119826706120d2c1c04b0f809a0252586c48d076a1032584c3af07f92c16021809496030b3414ec48d017d0a6614e867305312bf6166838895f30d2c1c6838095eb022c350869500d909961da83e88337022c48d8264833306640cd867687770eec1dc8628852f013414b80968dcb0a9c13c81ef0dca099219ec135066b0cd430d833c940f019c633469f80b61a7a4fdc05f18b127be02f8fba8d07018434149db83463eda4c8c2ab1eed1176041845c92ff020c835497780fe40d2394c62b1e2d0f1e0d183c68e4f068c7e2472588f6413a391c2af1f911c86028821c8e3f10e478e465f8c56197a038c05b00e101b602d806c80e7016c039406f80b601ba03ac05b00e908ce02f823284cb020413243fd80c20ff2045c07f01150fee03083fa88070184201440180c2100211bc05f046d08ee02f823a846b017c11a423980be08e2092c05d0249047e02e811e82430174090412380ba048a08ec05d0239099e04082668e331c9438c46b98e4a1ae238ec7271f111a0639386808df71bec391471b8df61c72389c6fb0e251c5638a87208dab1c5438d46d38e2a1b52367c71f0d9d1a1639486848d171ca436940178d16005a343c687002d1a1634280168d031a0400b46ab8196016c35547a180be3e12384c06720111bfe3238f608cbb18ac32e45858c5a161237ec0671e05090603382408493019c124424580ce0912121c0670485091e0338246899b18bc26645258cc21492206c069081904b6032812c8b0718b42c1458b8c5a162a2c3c62d0b0d1626316858889a718bc26944cf8c5e133a265c62f0995134631784d080fb018c03e46598c56196232dc62b0cb50d663318358881f01a4207441180d21042188c45706211be63238f3a8ddb0ef478c453d808e14f236dc0671df51b0e08c8b288d83046459046bd8232))) (q (q (ReplayFast.packedGroup 6 0x448e0348063029633826cbc06900c6448c6cb8cfea247364c0348d971d9a10bc76d4d939b2a0c343f68d931939366e30083029b2f36541868d970fd9364e6c98d9789de1f3a6c9c415004a00641f284c700d2018c67f8c9f993e10e421d8ee2993f3b6c21e8ede993b01a40318c9f193a364c21d8d96993f327c2118d9a994713f41f24c9f80c6328c64f4d9580c615142498d952246327a89fc7011f9e3c6c7e9800b023d448e2a29122a27b106c67b4cdb8ad21612668ccdb19a1448e6ca9122a2771d1c0e087a6a247124c18680632276448c683513b80c6124c89cc14b19c544ce15a90549def109c77b8ef49b2b3654899849300d244e489d843d02963b6a89dc30d224601a40a58ee2a273109c2148d952266124c0a58ef09b2b124c6ca8d9b8852366a6cac0b7016601a42a08d948b5f16bc30b85aaa26f068c689513389263624899814509263aac1869122a2670194031815d082a0c3428684c7226544d674a8435083a3a9274ace9508523a6a899c069092644c674f912f883a3a5a896c4c70a1944ae08284b50a192ea60558ba8a2533ee408e51278c5a401a892c6330cf1448e27b84eb0fb54456186850ca22702dc012845ea22308447f54ee7842615f26cfcf9319c132ae034806319c210846744ca380d2018c65184211939319e00a800718cd3296034806500c632ac2108ca48e9b0b9c2fd430d861a1d343e3cef71b3d1d36773874d016e02d405991110f8e0e2488a911322461e6288ac50b0e9944463a6850b0a060d143c187ad0eaa0bac8888301040e084410687b3221a1db2888c7ab0936138c1e484b89dcf0d1c3a6830d0cb2191c77b8d9f22223b9c89251138a161e0a773c0671dce3922888c50b0f6d443e2ed8582a2170d8417083aa9f27108c2178e949eab1a447d383fa9dcf164c75a4db58c920d0c32c4d9f80d2018c6248ee508763402624c423084234423c3c5df0ced1d3677b874d061a01a403380631a1a396c77084231dce01a403187868e9b01a4031874d0eba1d6c275878788a61d523a6cf5500d2018c229874d061a01a4031802500321e1c885841f087210ac1f38cf48f0f01a4031871f0f0608bc3db864722111d363c3806900c6114c3a647b1875e31223c3c06900c6114c1868787016e02cc03480670f621eac2a38d9f1c8239546da8dc89b3f02dc059806700ca1eb426c8da51b4e367c6dac53b02863f423c3c06900ce018c20f843919911d363a687b109ce1f3a3a6c4e509e21eb2186cef71f260d1c3c38db500ce396c0328dbb061a1e747c980b501660d14773874d061e0e247634ee784aa3bd26dac787061a3b9c6da510b8f061be488a4db580ca01a46da80671b4e1e746df859304aa1be43b24ee79f260d1c0338069061a136472a87870f3a3e4c05a80b3068a3b9c3a6830f07123af2773c06700d2395412a8ee48f3b01a403280631a1a32a426c8d00861b3e4c05a80b322160c341a3834507123b9c3c2430d8f0e3e4c885830d06861d6c3c2822f0df21f52186c0651f2602d4059879d061a0d141c4878506d636c2186cf9322160d143ad8785049a0c34180510b816a02cc0338347068a1e741c48785220f0dac7284f938f0e3bdc032806900ce3ac47518dad1c92136479d86470c921f543c2822f0eb53bde05b80b30a81049611d8f9302493b9e032806319520c3c6784e5f9dce397472a858f1cbd3b9e77b8ee50b223b9a77bc5930b2a3bda3c3c4e300d2019c28591110caa0d14883910f0f0e442c2d785e10c7e19e2887c58d221e08bc3c3c5490f0d444605980b70a82449427186590c8e444c88883f72215444628584e3222144960348ea2a2470dac2a08e90a2430dac7a64cdb8496336a88fc6770a620f9288ec06900ce10a412a8e529973094c65c4cb39b9a32cc12a8deca2370a2417351198a5619da6fac30f18c132fe03380632232446c6fa8255197d446e0338063049e096c666511980ce018c6858e59049a38b288bc251049a380a88ac22f0f6d443e885910f222715243e7510fa21e44462a487b0a21f01a403385bd07ee395a886c5df0b15442e2a487e6a21301a40339104a20f15243ae51058ad216b285ac66f21693f6e34b870108463f6c1fd5103855227ea341c6830469440643184ed10dd43fe0f682b7046943f600f802500563bf426750fb891a103287cc0b1015e17ba28fc51f02f543de0fe8240a1eb148479250f3855e08ea878c0d700f943be24483c508bd40ee1ad903aa1db198c1ad8676a1d715942bb50e98bfe12ea873c52f0ab543962b48582a1c716d4870c5630aed3fa62c2858300aa3fa286fc08908e943761eb83df0059248600d8920841f083c1698286a1b70dac1c950d989fa3f4286bc04f013543567198e430b9e3932869c5030cb52fc65f88070a1a339b46b1827b1d01433e72290cd88ce38fa865c6430ace18226a6c27f1a9943262b18608a18f191c32c50c58a12196a861c1e702b143061098feaa17f0bac18150bd8aca15e285dc45b0ba542e60808302a16f116c2ec50b598b20a82636c47f18d942ce1b88f5ea16307641d350af858607ec12150ad9f1e0472855c2bd213d42a646f83cf1199429e2f18f6ca14b09841a650a38402080c31450a181020a9c358509f83e6090a84ec05f03da1a0284dc0e107460b9a84cc5950801425e06d828b012d) (ReplayFast.packedGroup 6 0xfd615e824287e318d432843cb87961f0c27687bc879713cc27487ce873f0bac304405980ca018c02c83cb073e329c02c8ca4873f019421184291b7108c60bf86b6820b1a44036408b893a12e202cc6e7073e1054012801919461b041e586bd0dce022c1cf91130f8e1054012801907ce0544073841500ce018c02c802500320fd403f80391a0a3334658847f0766068c0bf80c507ca12d427e8503020a0fc435a8fb90d0208c41e343f587ea018c64b84151b2e3a540558019012e448c3c346a98a4205d2347c21d0b110fd605a80b31fde02a21f9c30920ad0fc6073871d0d6a44aa1cfc08b22790a5e0bf822d818a1b2a115c3990711046603f80831a8d022e1e5842908461b0437386bd02a2019c3ce875716f2022c72c81190852108c20e803301ce10547698cbf0d7638b208cc0590456105420e8423162e10a408c80ab052e3a1c148839e8457068c06580e70d1e094415486910d2a3ee47d5872707ee0fd4642408b884610a41f98d750852108c0338e5902fe01fc0658033082a016400c8023175201b411586bf1fae1aa4045422b8346032c01980e7078e1c9c116822b07e20fd47d243f3819610a4211803301ce019c02c8bfb1cb20fcc7164bfb884602dc05985411ae52ea60bf8ba887e701fc1f94b79884610a46f543f383da0fcc5b183f120ed1aee0f686ba87e707b4126807f01862d8c3488fb91f56427408f83f3014608d23abc6e7082a365c1e5841d084610a4769472d8eae04043964b179d2a31523cec4fd0852108c20e84151b263b4a3c4c4b30c511b9e3ce83ca8da7186479d46c38d8619da366c5d10ced1af636680631956338a35dc0ab004a00641f380970d7a15cc13b86bb0da6085a366c3cb0852108c75746b980ca056a1e5ccff00d20f2c752843b1d3d0f2e1e586b919fd1af60558025003202541f2817d0d991ae60348c9e8d6f09fc04543cb82a20f2a1ffc3ff085e10d476f43ff9d9610ec76743cb99fe1b0403480670d72375c6e487891ba60f2c1ff82950522370c12680ab003202540348bc900c61af4603852f0eba124c6f243ff8156006404b43cb80d201946d080e700ce3724019841500b2009400c8d3300fe030c1ff86e70d42022c13b8b171b862d8c0f686930d0a1adc1e581051bc612d41f246e780d234cc06180671b9200cc5bc43ff80d234cc06180651b42039c0338dc9006602d405980ab004205f40b9834b17f6377c0d382b5061e308482a86c5049a0ffc6e18375071a0b9c13b82890dce37425fdc021016605cc1a580b5015601a41cc90951ba2412c373c06700d237240f882af0186098c3738b798d2a01b412a8de88f131b0403480650d72368407380671b9233fc05980210d1e0aa434886e31f7230846ef878902fa2de4699909502e637441a5907496f31b0467f86b900d21e240be80671b921a3c34c86f30552094406680ab00322fec049478980d201946d080e700ce372434786930d6e00cc20a8105096a364c1e68de28d9b12d408246b996f2124c67f843b085e1e2436080cb0066105403480250032359c07381a3038e1b3435c8105096a0f947674d6780d201946db4b798f1233fc360806500d236cc07380cb0066105401280191dbe10d488e8ecb00da0f9434984b516f12ea60d180e7019600cc34986970d6e1b3c08281c7096a151488a478999fe1b0406580b3015601a40338065004200640be817f1752394c6d98d670346024c0b98277069635ac3c4828b1c4a39cc5b181ed055e41426b5c021016605cc1a5806500d236cc0338e531d0a398c347825120aa1a4475c86e3212a41cc7394ba98d8205f467f843b02fe01a45d48d6a9cc701a401082a9056a0abc74190951cc54516032806302a9448e05980ab004200640c9912301252c5e00c8b16873f02d4055839f05cd33fe031806919fa451438f8cfea28b451427e8415004a00641f2913ca28b01a403180b7016615046805143861a1fb289ec06900c644f467a8cfd085a340a89ed13519f6105c6855135884244f2898c5db21c9301e05a80ab073e301c173512d831602526cbc025003213141f24c9d819a0944154871d1f7e1a44002806c8f3b01a403191391e461e7420f8d0a8f3b01a40318f231a1d1b0620a8c9d0d8244b489a8423083a109c3ce8d971da11e768969135084e108c64e879d0d8244c4755514183e227ea89cc4270852108c7785135993a1e74360912d082a01a489c843308723b2c89a8e9ea27301a420a8ea11db610bc89a8ecc8daf0abc36b4bd5849a2f52896c6c10f3a327420a806900c644b489c8cff19fa10ac89a8cf4a27344b403184152272341c20b913519f144e68968063082a107c20c8cf7226b365c898c1430abd44b6034806319c2339420f8ce2a2470d740b94ef79fce08d274ac025003218bc31683e89b2f009400c84c907c91b0664e879d1b2e3a5477b814b09fa105c0318cdf082a364a188c3110d813bde64e8d9700c644e274acd97224632726cbcc9d1b2e10bc1e48069029644c26cbc79d193a1054034814b09fa3a546c9c02500320f925bacb7516c51e7664e8d930f3a365c18680631dee052c674841b19bd3bde20a912c9b2f0c3420a8069029644b489a4d95849a38423cecd930f3a10a477b479d9b2a02dc05987cf0a821e726c9d141193a365c6c98069029644d28a0cc9d1b2e)) (q (ReplayFast.packedGroup 6 0x45cc551516f8c7a194c5578b2d0a4e458c55145d795522a346ba863d154e17642eb85610bc23c8c555865309c613b48b98a9e8bfb0d7433185fd22bf146c59645fd84be05ac22b85fd191e45bc8af887f159a04041e9849b097d457e271915f22e7149c2ab516f991e45bc08083d3098145be43f8f9d10c917f60b584570bfa149c8b7917189c6155a8b7d16f020221e47ce8862a2df45ac5638e53893612ea2fece5304be17f48af90f1a1e22b92729caef158a394c43b45fd84be17f48b68ae51cb22b1a2fec5fd10dd45b6080916ba1d2194a8b4c49b22cf0f4c25c51658cc60bd483551638382152a8b0c3bd090a117a8afc4f309d22afc6478abaa2bb112c0248452a2b70bac2518608a2b30dac4d2515789d221828aac2f506fe0d628a9c62d1f3d454616685f6a29f15942e9514d8b8a16e4481514b95a213b455b51498c5e3e7e3318f9ea28f02ec1c4513d876e140c265513980b21eea3ccc0590f311ee602c87b89b4318dc6d05135804e00a413a80bd08c941de05c80bb20ed44ae162912383660e1a88ec367062544562768a8ca1e713a455d50f189ca2b1a873c6070601438e31f90b586d619ea84cc1cf017d424e1e283b70b05080e10181f50b0941de13a802b08c941d62748abea0e70ce4828c1b101de05d2825c4e910c941062888ade8bfb323c2ec88790bfa3dda7f7c5691e453f6e0e081869f8709042d74f3183821532791c6470b4d3c16285844a9d2b13b427b8a569d0f040485f4b058972137420b85488e3f2c1438f4e858b82200a741c5c10ca139de5158c8f144d394e24d8e529ceb007c1114e738c1619da731c4890bed396608087fa9ca704047e14e4f8436162271bc4e3098212e4080849b10c938b630283029c4b06a405f4e0189ca2b326ffc341066937ce0ac844902a937ae08084c08e6f016439b4de980b21eaa6f2c1c10301378e03e81549bbf0b1c2fa4dd789e213cc2728a6c9ba706a40f44dd1990e151c5eb4dcb8976370e30383029b730d2461c4db38936432a6d0c4ed0ca5153e0e0854e984b0314612469f819e1a7a3e7c0cf0f9d365e2d983f0846303441184d718cd642d26b7c0cf1fb535ae1e790e29acf035416d4c33890630ca592c2531649355621491349a9f120c84c4d3b857e424a62ec03918b92646068899092ff11fc4bf4977806225da35ec1b50d791aa60da86a895fb06ec57e43c780ba0f1a69bc6610cc605e40148177017611940d980a8999702cc0318661016e150c7d1451f836a147a3f9c04321e11dd61618f048b57025402787f2851b0a342d5409b8bba026c0588099012e05ac00f846281371774230845f02d6007c04d45ab8eea32f404b4119823216ac03f80830bba176c665821f1a75332e2ed85dd1995335e230845f09520edc26845ab8b56046403f80810bba176c10f8ccb1a6d32f600e801f04de02f422f45ab8bba1b2c2d58cd7017a0b1c22f83bd1979335e365826f0056117c2448485197b020c04085af1aea1d122f8c5950d05046608c8cd7197a036c05785dd010602046a7808d1cea02bc365826f04e207d42f84d4f8106020404d801d04de39d265ec5dd0bb6020c0408e75012e012c0268043003a02643658cbc99af04646a780b108be00ac00f85dd0eea176c1128cd69a9f177404b801d003e013422f80bd04de335e04085db1c02332e6658211041a1dc22d5c07f010216aa669c08106a51fce00f804b1e3a118a3bac0af016209bc015845e823301fc04081190b571dd42ed8d670fe5046603f80811b2604642d58207050a35aa2d5c083010201fc6a785db0bba37fc2d590411cee010c669825b19951aae24580be8b5702040418dff00fe353c2ed85dd1cca1aac06b85aa8d5701fc04080831a9e025c02185ab99a6095c66541199b26176c2ee808300fe1b2c2d580af04de09c400e81f50be2036c6b781191a76093c66545f18bb6020c03f85f10232355469d45f18bb6035c04d818f06ae1aaa2d5c5dd0d96364c2ed8cd70b56087c6cb45ab80fe020c0da86cb023217c415d8d6f1ae209bc2c8802304061d14831848b0b55365e03f80831a7604642ed8d559aaa092c6654d85891e0b1c05f4cd78d96176c04c8097003a010c026804b197b09bc16282bb0d5705f4041807f0102062c3558cbd0e960a14665c76304261d2a65ecccb197a09447024ccb8496093466b46ab9be6393c6c28e371b96332c12b86aa9b27121c29084609aeb159c2ec4d73891631da6b5c5dd0bb63c4c3b847e3821e13423bac5dd0ee91f6604187d91df21f8a6b3c2130509351e07c83069a6713e42ab4d0583c2439a67fc1f30481333617a8336997f18f433c4cb1857a091a655c0270036088a653c1f30489319e6338236994b18942d64ca38c4e0cea64fcf8f00dd1aae01986aa8d07319c3414c9783e243ca642c0510229301e1e9908497f714b42664ba981c215725c3c42307fd2de632585690b4d2c165828f228e3f2c14685871f1a1d2c5e52d810110992c1689c8c9e8d8300c4360451f81ee147a57ac06301ae2e1a3e7c4390a8e125a3e3c0d716091f0e4b083d312891e760da87908eaf18a41dd86e78ae200b2365c1fb1e611b060618af48d7b121c29fc5210a7d1aee35d820d0422206a35dc7ff0426203a35bc5dd05cd0fb629783ec8d6b1ad451284e914951ad627284ed1459) (q (ReplayFast.packedGroup 6 0x45842ed85dd0ce6115c4a68c8f229e45d412f85e11e4616bc8d086250452243c1ac82eb0c7e44722e9c947155645cc55386470cb2174c1a38a268ba7174c24fc20d11bd08560c3851b0bb6177422b8215233a17742ed919f042b458422b89470c6646620c3c51b0bb6177422b816b042a061c43b887b103d061e2ed85dd0ce2061c2eb81012309061e4b480890202061c56281bd0ff645fa10ac457042a463424f44a18a163c3224fc51b0bb617740b5849f042a115c8b98875094221e43238659068a20bc17586bb0601128622b916e893f460410ac49f09420d2c22b83d3229e323c2f38c0708e611bc10a906f0192246a250d195093f146c2ee816b093e19c42ed881b02021284874896a89433ddc3199170893f04642ee84572352127c8b9881c893f0f4c2ee834b08ae0404239808707a6453c64785e70bc61dcc60384bf041641bc24f84a1204146ae17a903b06ee19241a186cb066d46a62ed85dd22e6259a8d3c01d0e1132f632586632076148c65e90a322ca00b27b2c6471ec9468e1b5867ca34345842ee85af23421b2c81d51a18c9645842ee85a70b5e0f1411f845f231302c48c1c2e70bf145fe2ad8ae29ebb0bac32186088ba70c0430282e90bb2174c12f85e106b217e41b38f5ca2eb251c8bf8948a22b445454f503da07a17ea821d0430bf52c1631e849b160945ae325833aa1e713a427a8a649fb31b2c6664f7782023ddc879916a9f1318ac87648538d1e460a2ebc0892311146e0b585d70a36214c42d916108ae45cc42c8f8910ae1a3c22f84890f853e2622b8fd910b5214e2eb91750bae146c429894b01122aa41098f89050d457e319865309c6112a429c5d722ea146c2eb845722c246848d1885322be084c8a785e10bea0b3c8d2c089050d457e1ad866322be2aaa429c45722e6468c8ce916115562a9c513862b10a6117c1e183c522ca3c8c8cd89a8a347115c7ec8946a34318cc8d09199811211cc8cc83c90ca6194427184310896296a8d0c947233f18cc32885c1110d467604491998426453c143918f8bc2412e16785f88a3705ac2eb851b231e207c43d917510ed21ee10983d3209621fc2bd86030ac612e443d84e30df1412e2bd8603209612e28c7c5d722ea175c0b5851b08ae463c3318457233246741ad918d22be21e28ced16108ae4634421887922e618ac429887508be191c1e183c522ca169c417919b8bc2438a8ccc4571fb2206a8c7c16b22de463a8cbc2131fbd45be8c6916f16bd463e0b586330ca613a440c518d87a6323c239827d180d146e2eb91750bae146c080916108ae4614044918908e60f241e68a8108962b148c5c4e31ca546261e98472a30b25a41e984bf0936255a28dc5d722ea146a3e1ccdb0b5e17e45bc902e8a37175c28d91810f85460e429845e8f87040422b8fd912d645cc87489668a37146c3e1918181123e128bec4e909e62aea8bbc213060d1f0e31987c322e345c432947c382023ddc18187c3231945d68be868f8056007c3474853817a02c442951738ace178c2e94fd9a30a453a7c4c2cf0bf538de1098c06949309bc15d8dde90a70b9c731428581120a12420c08908e51a3e1e283b70d1d175e1ae866322be175a35ac4ed10a5175e42085d7155e18cc32991751521175e0b588410bae2174319865309c6214c276917310a9175e42085d70bfa458422b86b5145a38dc55291770c16183c3168aab229e17842f185a715591ad68b0845714921ad48bb860b0c1e18b4513914f0bc2178c2d38a288d6b18cc32986b5144129261ae8a490a4e45dc309835906ce3e241c94e3786ba07041ca839705d20b3c8c0830094930d7452482e905ea0c04103829b059e0e441cb81c106d6269a524c35d06b2278e1b38f5e9083175c0b58fd9108229244f1887f20962d7a524c16b0bfa292429391770c5a293c1e98e370aad278e1ae89e322ee184c1ac83671d0b3d742fd49e395d6040483a916a90833f640b585d70bfa115c8c189e3108e21048bb862d108615941e98e850aed278e1ae91890a4e45dc309862d06b20d9c8c58b5f13c60e4a8c4d18f10e5460e8c491831fb217f4525810122d61ad45185183a306462629381011f1206028c1cfd90bae17f422b91830202462418183070c0a081c2e98cdb0bc62ba28c4c1010c66194c2749189217e26c28c4c35d05ea0d641b38f8523120e427ecc5d702d617f48cb8fd922f2211a7ecd179102a46647ec8834a3330d7417a835906ce3ffc4335197a30e45e408087fb14710e560e0835d06b20d9c77d839523130214167829ea307175c0b584572312460c5718871232b0f4c8c9c10123230c0c8c6c607097d460e1ae918d23062b928c6d18d231f455c5af518d86ba04041838207054202147c2518982d646248bc8aef10fe04041e98e01098146262eb816b06ba115c8bc91892317460c43c518986ba461c8c18a50a30f04046f2518387a611cc8c19084a30b17842f95183840e02141505181840e0a6a8bfc5e3229d43a637c84e31b95175e87485d6a2fb117c8bdc4890be543a62fd82890b0a43bc2f94f77820213cc8748f76a2f318cc7bb51778a4e3e7a80bc211202d45be27488628baf17f42eb4e77810a0a8a2fec2e10bf5175e12f916102d60d7433184570bfa39dc2eb8c8f10b62a448b784e322ea2abc79d91210c9226b28bac4e309da) (ReplayFast.packedGroup 6 0x124c54341f986ba14a4254817102d61fac5af84e309da3f442658053076e117c05881f90b5609ac14f82cf10ca246451b47eb8a5212a4317866315c61fac3198cbd21d2194c4e484e31b2e0bd47e88ae700a61d5a711c09b08e205ac29484a908ae21c4711887f14aa41bc4b84e2388ae026c23884a90a5205ac4388b5f09c613b47e880f910ca37940c28089125d21c64388ed512c511c6711846108e219c48bd44719c46026c2388463078644f2711c09b095214a42389161227a117c2448e1b22fe140c711517f89fe3f44786814708a545d61a28ccca2e30dac7ff516f80fa0572446c213042222328afc2bd0be92066014817488e311c404d881908c60f0c1db9112903311c440c514f8c9615c431451498426084444a511d89462b2a889c5310fc5440636583589e9f026c40c8463076e0f0c2988cbc9d9716fc45d4e638426222a6cdc60708e532f626584d109c603e46cd48f38c663a0c479491983820e5a40cc46308c200a405d8174884b10dc21884251d9511c648c809b095214a440c862f21da176c2ee816b08ae11c4410887904261594647847304be0bac81d883488e3246404d84a90a52206431790ed0bba115c2388565197a323c12f903b123a0bac44a821108e532f604d8819123211c422b919c92970bac239c3051cc615ea238c4a90a5218bc87685db0bba115c4b5808908e2140426583c908e511c622b8e23150613f4572849308e1246640c809b0c5e14a487685db222617740b8816b123218cc4a58cbd1d061ffa65ec62f0a5243b42ee911302e212a40b585db1296159431982130af60f2480e84ca929718cc29484a90c5e115c8b98875197a252c41749199032026c317852921da176c88985dd095205c422b863321d2246465e8f4f233a3a0c4404f4f9daa245a48cc62f21da43a48b985db0bba3d3c647825f2076467448c50e98c66252e85f894b0ca53d3e76a89669c4714a425484cb1fa20edc02983e69033026c2948e231031214e7cf85db10a5366e6cd86529c3f176c42985db1c3d388e2ed88530bb6452240cd0e9013605ac71184a90a5220647a78821042642141e483cf099614044284f4f813612a429490e91c46206422b8f4f1262022423983c9079e132c2808a1e9e9f026c25485291f2243a4711881908ae3d3c4b2808908e60f241e784cb0a0229f27a7c4a90a523d3a874c09b02d6388c294881912d6294443c8f9115ca41be0448efaa04313bc55d4f77841a23ea40cc09b02d6388c2948f911eee14a4254906f16be138c2659021079213b48428213103141be8808b5e9eef388c22b809b095214a47c88f7720de322426583c90ee64212837ced512593dde04d84571eee453c2f08fc31912408629484a909960f2487590850b82084c4464fc38382412c1cb4f77895214a422b8f771daa25827bbc4a90a52379407c8c8909993c6605e91889dab022423981851cc70f2407c84d095af138c56b4e238bba026c70fc5292291387628084cc95af03e47e847578c961d5a4a5c0f909c613324a4c1c121b51a3e02a805109a1061e2768a908137026c2318ad7030e08a62ed868e830f061c1148ad71296026c23183c507862aa41098949155e37f47ef89ac929308a40c3809b08c60edc792894895af026c0c3822908c60edc1e283c308c2122479285dd15ae160c5544ad78bba3c645158949155e37f42fb89ad059e297e1b5839092930e148af85bf14bd146e1698390845308a40c3809b15ae3c942308463076e12241e28f231e0a2b6c70d84570a3645cc55388e10b86297228dd173154e146c4a44e1b8bb617ca6fec62b0cc60bd432486288453026c56b82290bb6118423184891e321a3a2d8c341199908a656b818701363c9422b846108c602f4244802b003e0f141db8adb04de40ec1148aab229e178c7e18aac8453122481d80b115b6025c1128e1b0c720bac244903b017a0d6c22b8dfd0b62186c1ac8367062608a42d74dfd95b637f41808213093d386e4d4890f042638ac70f8d3f88da34fa6fed17312912b6e2ee8f1895af026c23080bd01621224537c5f3144f1adc2fc496d8bda3e6a4b4cef9152524f62518a92926f126c55c47738426084444145d38bba17ca0c3c09b030e118423186710ba6156c05d802903b605d22e9c1870bba026c23080bd08c600ac137801f0bb608941db83c5075a122479284570ba63c8c3b9893707a625744b68d6b1e0a24f24aec2131c46386c70e8dfd0afa1084159906718661c5438149378a222b5a3b9c09b030e118c1e2846109123c942e98f230bba176c1db84570ee63c148c6851112ba35ac49b47739e0a1dcc24e917315c229fc1e684f1097121ee0ec819e8ba7026c22b85d30a2221ea2e9c45701363c940c385dd0bb6118c1db85d28b6309042d845d38a22174a48dcad715b635ac53a487b95be45e45684773959e29c43b98ad4903b178c40bc63b0cf11dce2f183cd09263b522e9c77312be46342e9477396be457c27a84f314dd175e73184608ba7144456c451b842642f20c3c09b030d0856305860f0b4d061e8bd84608137061c28d85db013617740b5821510b6252c0448aa90426087c69f42158a3605ac0c382150bb6215c22b914f0ba6178c42c45d38bb6215c2ee88170426115c8a785e11fbe46844144215842a146c2ee81870bb619cc22b85d3233a))))) (q (q (q (ReplayFast.packedGroup 6 0x257453b49c9879225724b4c96908e60644555816b1d2a2b624e0d033158d16c636585b092d311cc0b58e2308e625a40b589c11d2a2b7a4e0ce3712d311cc4b1c16b12d22a724a8c5c11139249e06a82ad1fa923be2d985c111f9219684284b7060d11ce0c8892708e6258447791ab138a3ddc7ef4473924e11cc4b182131fbe27244328abe922b0d9c7ff464585ea4404666447382d6159449389152356191441b89511362084c31f82eb08b618248c68499151614c423946458aca256c55889bb042618f417586450a622704304464585d6182432289c189362a5248ac927122a192422b83671ffe25441098c07210a2a2c1e78f6114c92456493816b0aca29044e0895122e224524e0c92702d6084c4e08fdf106e26c2520ca3b1462262c31e915a9383465c4dd49b786d626ea493c19111de46ac493908b06be2902322c2eb0c8a1264239492791de05ac4db8926929708447314927924e46ac1af89c11295249e8d58d3f124e253e4a78e371511249e4938f4e9eb3139479449b78a6226da322c2eb0c8a1822520c67d13830d9c48949b79ec61864834494b9ffe3d344db492789ca45a2489c347216123be0b5819111de244c4938d3f158a448489e8ffe924f2acc31e867d06ce0dac22b89bc9227293c69f8a3c91df244c1af89271a7e448481989b705ea45d412f88ef12ae084c16982829257191c7ac49279a7e40cc51b491382d6249c495894f0c7a19f41b3836b08ae244a495d12112562adc43289c0925738dc49584c38a62153c261906892572a2443289a4924f29044958a2f0426159431e867d06ce20746038457147e288c4a586ff124d45d61ac83670cfa17fc289486590ca3ffa89ec36708ae273a879c3c90af5422e31e863f136541a6087850309993f1e1088fde942f15942ea429d80d20a724a5c3cf210a084c0b5892a924f285c5098927130614ac254821312953eee7ef8b05841a234a571c3d301152b265fb8412956b0b2c87b4a75890e11820c8c16b032129ce1e684f1011506465718ac9156a3eec539819114ea2a4454d4a759d2a29d42788b05156d29ce5648ab514e606461af86631b6a418448d8191031a422a65ec63d1f8d29ce5718ac9156a36d47dd8cbd14e634fc7a7d069128529ce83e881d1e9e29ca845c50b068e056281cc50b0fd532f62ed8647226232f466d4ab595920d7c3318ab50a56246a6d9d0dd0b052ad65648ae30bb62ad432386f92262336c2858cbd80aa3f1465e821c956b2b2481c8ae31eb634fc84590f305d62ad451f8db3145d2ad61b590e31ffe178c55a50f3903a26fa865c5850b063dbe02a8f6f07c9422e54c8a2322b2429a81ccac915c63d6c81c8e95148227048b88ab6a07328ac89089aca01f18ec53444b3804e00ac2594fbb95922b8c1af866302d6422c8d58fbb207241f44dd863f068e246c865818d201e19ea865c5e11c35422e0b58ac915c63eec81c8f5b20fa28ec820d121137540e654a851709462a2a7ddcaa31d2a2b42700c0b10a812b26700852b15913db6243845e9e430f248874e019e4238045698ae3153a3db42728ab89edb2b7c1af8f6d138624dc7dd4fd9859609027ddc2eb0972432c1e4913115b93db633182f515ce2b7476184991eda12e2700cfbb1fb241f47008aea9fb33eec83e808b15d640e48204fbb95c625a6557845b12d13c867908fbb22f23f62837c1f521153f665718fd91f7541a64d282eb0602083446d4fd996be13b45444fbb95c62a5431b8ab09e433eec7ec84f3011613cc81c85108c6f18dc7904fd9a0fa3f62803c5db19b53f6683a8b5e9f772b8c69f8a91a0662a427c8c5db0b153db61e491309e9f124c27885489e47007401583e49d8718b42b490688c030c0430086529d2b12742894e2b9c5616e42dd88cc9c5729742e288e0944b289427b8a129baf3b0c6eb8e951c553b5670f83589d873b548798ec29dab2a2c55284ef14b13b0e53e84e7158138ae54984eb14c1388e4af903312b1378676185471bc1387e17d82fd005935ae15a8bd49a8f0edc22f4d3f88b6145265ec62d0cc60bec2b686288a9f14c42a74a6396be13dc5314ae78ace178c8278f6c95c714c4564c35f0c5a198c803495d8a62043c28084d2925f116c8b9491b8bb62cb2261c61909863cea2d8c3770b6121de2d685a910e31234205486586ce115e32482f506be115a2a7c5030a9d214e1068fde906715a42c3445786b21b2c8ba4229a0760ddc7ec422584fe0c1a0fcc1f908c212242e981f908c60edc1e283ad003e00ac2308489016202f4792847108ae08a404b822504de20cc4298f231e0a246c77c8ac5159235ac535485392e22bbc109895d1a7e38aa419c1f91e9d153e08784d283f3026c2948f91013607e42a7881f8a061fae1a38f0c8a9f026c317852903f216ac0b5847108ae153c29484a910e21fac43b881f04263f7c419821f068a38523f5c8530a5212a452787eb125e084c18286050af6140c7dd48539bca1fae07c85031fa107e604d847103f214a4254862f21da17740b5845710e21fac43f8ed512e11fae294862f21da176c2ee816b0fd621dc40f86330426194c2718d471fa11fae29484a908ae2d7c2718fd1099603e41e481810a8e11ba2d5c5dd1f3d153e2ed885283f311c404d816b1c3e388c2ee81f910fe29545758de501f23f4427185010a9e) (ReplayFast.packedGroup 6 0x47de4f289311cc339847f551f5841a22c28f9c25f169d47c68f891731fd6283a8f8c90b23de28428e6c925126225bc4b88369214d429645c890b06d24292730c20d119519fe5af810d23ce06442ed8e610b16081c33f8feb22e939862ed810d16be479c0c89135009a0f247b785850ad60f94029867f0bc206447308c09239a406c0cf51ef86d2146a730d11f21ce12e26fdc5db0b0935367308d4d1bf547b687c85f89f2b3e5405451eb857609c2813d0270ced0b9e05e82e6a3d30aec13651e78bb6479a8efd1df0709479e8988f6f19b5075e02481d6a26b44d480451e580aa160a8efce2b09e613d48ecca7b0b7623428e8c38522713e5e05c8f96a26b043429885db226a17cc7d48f6f226141fe8d4907ea26b176c66d810d1fe3386c7d4d0f917690b9e05882e6821b01342ed862d06c6043429781e1199a067c8e88ff116b104361b1804d0bb618b4086853121da19dc33091d905c23ea414f80a920ef44d483b817aa3b3176c29881d923a318b41b186770c3a43b466591d10b1104361b1804d0bb618b48ec810d21da19dc8ef82e11f5207641d451df83b247461b1819f23921c82086c1d923b201348ef810d06c6176c170829f043247428f1c26105052b460d9817a821b47642ed8ad1021a0874015856d07ca160a8f0c26106a52b4629591df23b231ec0bd80ad1ffa06c45684c7b804e31ea8efc1910bb617f28eecab908b62b328ecc363009a176c31691d921da19dc30e858903b2332e665819f239203a47f880530152476e1db802ca3a709848e951d9a3b2386c2ed8cdb0a56162c2fd8f2705be17bc05d817aa3b3176c026836323aa06428ebc0e7023d475617082a2a3a7116c6ba51d18752473e1628274a39b25941068900a39717f410e51c98056009c330817b1f2a02ec8e3d05d01511f8e77e87e2a38b3fac50051bfa37e0d228e1c2d311f1426671b836b21312a6e31e8a9aa29712e47f5914aa3830cdc8dfc13f067d46ee1648242a3730b342f748ad867e0d22026d1b9009a46ec45691310bb6025c8cfc0db233d46f61b48392a37722b42ed91b50b1546e64568f90926f11cc49b8a9ca36f235c2498900a23f3fac4fa48ad8bb6447c45651b5852217ea8d9ca61011629da88bc64b21e746243144993a1e6264a5f6c36912e522b660b80db0bf522664568bed1131092e1258cbb222e37c23bfc4a90efd46c613b8270a35f28b41b489f4a35b0cec8d5c0f30c5146a605780ad070d46868c48336a33f43e42fb519d9dca31247794ce1884210ec670519989fa157a8c4c2f72311383e03380b51c1d46361a48cd58252055a125c24b19a9462617c802ca23f447c14890089c7317bc2fc4cd999b238e412e8cce99b3094c12a8cd8915b0dac1b888aca30b01643aa51818596090a0b2c53902ca150424785f88cff19e433f863b1c27283c1b48a52993b017c64e499393ca0dc44c94ce59c8e384c1268ce4a2ff16ec3db517b87ca15ac2c251798a7205942a0511f809e447a8baca110bc6283a125c2570496331a88fc3650bb618b42c2861d0ad6447a8b4cce91d020944725515b8a623bf4016810b099938de71b8a4aa29727d41e689f0a27b189c19b497586d225d2512ca25143e28b42788a4a944b289427a84f3143144061b4834c99ab38d488b8cd4a1e70dac1b4898094e727d45008a0914e627c284cc9c3135e268453989ca81db14bc59640eb81d603b4314493d8c6624f2845c531099a05440cf41d783ae01f2824c1d7213140660d683869b37366c71a825519a93d8e46b88e509ce23c27a7cea91ac611a4757477f8a5614923aec75d0b761f9a3bdc0651d26392c6d7830f0ef60da43bf4e63845e3cb271bca43145a29cc50f4e2387ee3a8a70cc901045e2ba2707c06501660e1c19a4d9b84a609746634ccd8a5e19da568c50d02ad058e1b28163032a02fc160829e958b138c297901e957f122c2294ab7942613bc51044578322115c0ed81910a5e157a558c619099511360a0844c953718ec5654a95815e02b41c44a918c323e1a22bc19109fa115a531cdfb1c32173c70749c989124122473c49b11cd115e5af845692c70afc1c4494f893a126c51749418a121be2289c43b1605115e22b896302d62b8c28944578322115c0f0852f0a12157a22bc16b08ae25045718a9092832adc8b48a9a88af05ac22b903315c6250410990e70a2d115e4a791691286288c4e4845711b60d9c28d49c9a242269249ec63d0c7e26e2289d169157111ce24e893c8323144c0c8847302d62b3c8198aba88e7144c239819113922bbc53184ed1589298e0c8851313922b140c884730a2627247ce8aee939305ac4e485130322368469f8ab29393144c239819102d627064e08ad892d33cdc1d54957a0321332479c4a31111144e28988f302d62b448198abe91e7255c3198e8302d6144c479883711d11b9e2b786e692af144c239816b15a620dc560486584262192289c9691392298c2768a950a26255a54acd3f1391144e10983010c0e144a531cb5f12d127264b4863302d62a541098ab102d625a45af84ed2296298c4e49084956325a4319816b0ca613b42798a88952b3a0c4454a6584262906183830101f2181487984d092d3290428789690a6211cc7118513042612643018d9a948311cc4b4816b12be084c2398adf11f242f484285c30792)) (q (ReplayFast.packedGroup 6 0x44d61868f871bfe436489a91210f1544d6318864b0ff2165433c51239f0e0c3489c85011b7702dc0598541061a36ea879cf8721cf0c343ed4ea19d663a842c98e46a1b30c343d34fe381ce129c26f4f878c62194a770c5311f0d3876298810f1c39365e02c87ad00d2018c27183cb08a201643d683db1b2e1f4a179c2f30625040e0808103019607147f1806e9bff0c346ff4dbb80d2019c0328e5b1b763b84318867d0cf20c3c2ca878b0c961fe26ffc63100d2019c032867d0cf20d9c2f085af1bfe1932862c41d1da542962808452a1330f6c887508b80ce39223f3c06700ca189430b833a8ebb0bb430443f1a286422c3ae83f10fcd422e03480670b5e41a62f09124a087192c0b18625067d40a62ed902787b643923f6c3cb0f9213943f64f9f8b464602118c0390461359e1568d669f2b14c48344af583762bd262ec0c518b929ce2ef8a728fe314a43f84f6f8cc6472278cc649068a4312344c05d0d112dd60658b749adf017489f4c45885e00dc03747279ade108c78d8727002600146224f099f360642112c225072d38e62b7840a92d33cdc4b486730bed38de02983e4999b13f45fd4ad1857e454255bc2c1211d2a6e82185f283a3155c2af81d11e292a4677a8ee108523432512c3210c5125b606b80968eff15ac1ec85828ef745ec2c5446f8c4a185c19c43118c662a6a116c1a50459075e2d0862882cb0d8c0f08c4a82c7192c2d6410d8d9a0a7a026c04d021a05941b281630ef644c41f085db19b60864237877f07b215a4298862d021e067c0eb85d10622383c3f1c64b1dfa43ca188c77b2262058c298816506ca0134087819f03ae04341f085db19b60864237906102b6138c188913900b23bfc3c1431182c614c40b28365009a043c0cf877b062217ac2f690488623058c3bd91310a62059408683d9062217e2237c349021e192c237908a8ef725b40b2804d06ca1dfc3bd8a250432058c10d85310fc51dee3bf816302ca0d94086804d0ef62a4401080b31c1e043c0bd84a921152a46086816506ca058c2ed804d07b229cc1f0877f1dfa00b408580ef21162a4405e82dd053e40c42fc4a91a246090c19a477b821a05940b185db14e61dfc1a48383048a2a4489c8059230a45fc3bd4a918bb6059402683650a620f6453983e1005a042c0cf81d70ba214c431685db1e120592539c56d043216124b6d13900b246148bf91d08eff058c2988f188407080c13a46cd8bda09d2188c5db19b614f41b2862d0d9a176c66d821904360d243259109005a46240b080f71f4240a47614163862215a42ed8fe92262059466d821b07ca0ed40128fc51e4e08641b2810d009a18b40b18e39204e0a7c29e86cd1f2a1dfa0b1c3110ad2176c898816519b6086c1f283b5004a3f14793821906ca09dc086804d02fa18b4333852b0a5e058c54882dd0a7a1dfc4b6902f0eae2de419685eb209214340ae496d8b5a16bc32585e1224a2ada3bfc3490c961d5c18c85ac82c700948b285fb05c60a2481785af0bd6058a361c59311a90c462ed85fb02ca0d9402685db0c5a0c443bf896d1c722b4429e816506ca176c361496d8bb618b47cf8a248eff0b3c3bf810d0a5614bc71b896d200a29ca4b6c5db02ca25b410c821b06221dfc89c85830ad6355a4b6cf9106231dfc89c816506ca176c3168f2712da086c10c853d2156476c18886770efe05941b285db0c5a25b4855853d22720864793821b23b60c4466683e5076a0f24295850d1bae3dba55bc34907062ada4b6c16506ca01342ed862d214a3e7c4b64ab7a1322ada852c52f0a56199c2ed83c90efe18b42c286250c2e15ac5ec80490a1a375c2078f6f8e3e46ca361c62d0a1a375c361477f82ca0d9402685db0c5a1dfc7b78ad12149409e8448275058e17e2568c1db199a312c8138661020e2b4405d846101514296026816506ca1dfc7b7896d0432176c316850d1bae429414f853d0d8542968448a909edf1dfc78cc1651c73176c8a9496d8bb60a84151896d0b092ade55b8e929bbf15b46fd4d5782ce00b2562c42912ed2ade6ab8e3d19ba09543604a91853e377c13a4a258bb60a84151858912db0b742b682748eff14bc6eb8b5e88df442477e416588de44c43bf83d90bb6336c02a856902ca44d410e81f309c62a4443b477fa3ce11be2378ac502c919fe55b84e909ea2852237c46f0cfe0594271810f1fa119fe6eb816488df06440868165226a11bc271867f0c463e1a33fc5db0b0a31ec0bd80b901763e5c71c446f944a477c8f891cc82cb176c2378cdb226205947b78f19021a11bc2b491310bb6336c02a821d03e618b4011804d226a059433f8c090bd61dfa33fcf9b199a18548148ccb12da16a2237c10d02ca11bc31685db1f362d7c8e68f1923e2295452989e523a6290a237c165021a176c3168f9b16be473423790a50cfd3e6e331835f19993c6608790d88eff176c2fd903d1f2e1dfa730c0f921b11dfe7cd85430ab519fe4fa88b9041a439c8a5446f9cc227920b2c67f021a176c8fd913119b60f241038f1908de1dfc0da816505ce1502237c19116be47dc8e291f912ca24fc4b8849308b611ba8f8d0a5142222e4500820d08b647c28fdc191021a2d7c8e691f7214a47ea78ccd4709123c628fdc9f11e8228228fcd1f9214b0da428d82ed214947e65088a091402116c4f8849308dd) (ReplayFast.packedGroup 6 0x54c6164df18c5a18bc1f14c51969231448b0846918a537be7df8d6f00260fea65dccbb1c2e392c1268ce8997737bc12a824f197537be6f8825b198d37060d983589b3707542ae4cc59b3645a2657c1b50a3205da656ccaf1b8209546564caf84b6093c6574cc386d20dac4bc4cb7998633146f78cb697db0dac5f652178ee62312662ccc304b2096c1278cc4a01f18f48075215a42217ea909c423082e33ea908c0df241f012403e4edb885a3b6a76ec5090a710fa600e802b07d1342668484291db948368bf9006a41714bc0ed8c02a413081c1835207872e0b3c83485f8a40b149c2af520389f2157a900c4f917f547fe1588688a3f70da47ff50f386d219ea738c2611ce11c6e30d86250b4d173601885cd21e61c6c34d51d1840e0a628e4c50708a50ffe21483fe9bdf095412e825b1bdd45fe1038fea994b186c65251659a2e15d46914e718bc639c265cc6b70be532de65c8cb685ff00ac01482fe9c9f17745964c4d8b820e124b0c5df07c2393a3edc2a1012b036c04a42f185e203ec18144b79e8e155a0e8cb2f03a2320a1e5c42317c507462118c68839f04e419c4121839e07440908c3e839f472431586110e7a0f2c3ed4121896e04841d182cf037a18bc0e783971441073e25b812107460b3c0de862b039e13cc1cb8a38839f472425b812101c20534626896109c645940e7917f1159309e2908f1093e727cc16d4121896e05348fd896103a218ac5978bb1184e00cc07380cd024131368e491f8824301bc3488fb923a20484626830907360d22456c60b0c2618ac69d83a320b222b28fdd1c90c5618bc8fd51fda0b216a211bc1ed049a08da8fdc4151bad47e6315862f1bad47c6555821111c9472625b81db239207441c24f77869230fa4b0c4b703a204dc61f488d911a3ddc4b051d78422205225bd1d7096e0744316862b23e213cc4788ac70afb08442be51f183a247c27d8cfb111d147c68f884e323ef19b42af51f18c560e1456051df8c0a0c028ebc1d10c5618bc1c28a92a3a718b43178a9f042223726e8c4e31ba22f3c2a38c7ea30b18b4315918510f147460d391d6a39b18ac3178a61020221428e4c62b0c5e2a4c080886684cb18b43178264a38f123c2d351c5836a02fa8c2c62d0c5e215c279886ea2ff19ac2f9848d08a545ee336866b1f9145e655b85f283a3138c336862b0cd645fc8bc875b11e20404279880903a223a28bcc4e30c5a18ac33587d3158e1f6c08085b710ce2b2c8bd8ac1230a17cc2f591791ba231fa8bdc66d0cd607468bd81d08fa7138c336862d0cd613cc2e08abb0fa63f262fd8fc90abd45fe315862f22fe2a4a406c101101946ce0808804a30b19ac81e85f30bd641228bfc62d0c5e2a342e088d8a2f719b40f2855ea2cb18bc430810115151cf631787bd02021cf2632c4d918c9373606a8dcca2a7192c19f4e3b8f9232c42fa4e09a126117a6fcce4b1b5e0c3c749439f8aca0e7a5fec62f06ca2ff2598c01d166133462ef8584956f123c55b4757a3121d5a179c22f05e5330e6fc8cd1198537e66fc8251049a38226fccdf904ae38ea177c2ef060545460158023003a0d7c76a4c7183e631c216acf0f04ae0b528a5c62f0cc214a433b51438a4e14bc0ba496d808625b289fd1c7076e02a289ec053099544ee29884d0a26b3a2c2c98e3ca2470ad411c51078c3244f24f0c5930ff1263e4f08371131d17c624185f0a1e7030c03850e7858e09d22bbc3cf0aed436627d8f3aa117084410689169e1f00d4787504584ba01d280dc03500dd1bc636786f09f0f091c121832503f909b6851826c9eff143c0ba42d593e60b52787c25700d937fe018806e9bcf14b48cc4dbb82e6006c6dd4de18bc230226e6c2ad1efe359a6ddc02907cd369e0238223043a368e2ef8582967f034c59f4d97995604b2699cde11d8d327e0fd82c304812d6624283bd08251fe664683fd0fdb003c00a89fa8fab0edc7b6468d8bba1a323e4c2cb048d1e9e29a85568f2b08f410e478b8a5a34ca0e1c66103851e161b08b588e5701548ed46a980ca03bc0164687835205ca020c3b100821a1a26ec05b20890fe623f83b307f50c3607786a8838714ac5964103819a01c207ec0cb078e00cc64f40b787f2322487383f9016e02cc2a0806700ca03f40a5830d02061e2c48a83348207052c27181c31ffe1cac187908a81fb0fe405b80b30a8203f41f884dd061a138c89c85010f92152c08187a722421e2c7ff87a700ce0d9c1b491bf05ea1e52081c72b00b2019c031838d06821e2c08d8fff061e333c0818d868e57126c31e84de89bb0fe427183f100ca018c80d81548387070c3e443f987f22d7c1fc83f100b201a403184ed08a61eb21fcc30d22720db6034806308a503f61868dff07f23c3c1f880fd06da13b4271806500c6055c6cb80f9217e1f54325878487f303f41b686190797138c77083ca86db03f46ff861907e20fe41b6913a87f337fc07e83f91e1e1f6c05b80b300d201942a08da309b2379a1fcc0fd0c320db63ed84e31dc21fb207ed0f31f0e0c3431880fd22461f2424d84dc8387140489c40fd9f0e36ec18691390a0243cc1868f871bfe436405b80b30a8244d4883864b0ff20fe4184806700ca369c6dd872b07e21f247ff836706da0dbc19a8151029637346c381c301fa1a22883c0b50166019c3c58389220d))) (q (q (ReplayFast.packedGroup 6 0x2f2c04d8bc6806342540d48dd3006205d20e3c17d0c5e30b4618809b876e026a0a2c0410bba19bc01282070542049c31782e305ba0b8413b83cb028a071c08a801f00a62d44317809b17b9071e01a862b02fa25dc59e80cb00de1a4434b8fb90d9e0fac5a381a5038e2d142a28349029604cc1848b551672374409143eb83660d5c1c34145828a050c0978b4907d605f44bb8b5087d718bc08a801900a60faa5a4c60b0c260ce464f8b97168a30a45f980c3061e35aa1f5c66d035a41ec0f48b510aae121c5ee43cb96f601042ee866f004a081c150812705c60b8413b8b5112ee05f40bf8bcf212a06a40ba8dd3186a00c6336860b0c2618ac1a48151026e0cfc3d39058804b00941f58031085e3142018c3eb004a00c41448d71079618b43179219169a2d221e5c3eb004a00c41448d71024e18bc13b921f08d211b41e58c5287d7009401882891ae218b43179219008200945a8802500620a246b8812704ee0fac5eecc6f08d631521f5c62f0797026c0be89768137117c7b680bb013605ca018cbe7004a2d04018804101860b84037869b0e2609dc4bb817d07960b8c1f58be308f6125c2a28dd2804b009414883eb879617740348c5f0be500965ee8291079601ac093862f17c6108c2e98bef004a113c1f58cab16ca012e0258114995718b431791cd162e17048b443eb83160f2a012c2910c5a18bc02783eb004a317e55b8bea97bb0a445f343cb85ba0b841e580cb01862edc45b8b3c8797317c5ee841518a20a445f08be704ca0f2a628c4151be231542118c5097bb317c316862f05ba0b845ee8be718aa22dc14480551ae20faa5eecc5f024e18bc13b8bdd195648845e38b4912ee05f40bf8c8516e148861448d71243f18b4317921980aa0faa836c477036a3e82655c62f176e2f845a0897702fa05fc5b28c6580a604525eecc5f0c5a18bc1488be1009e2f741db83ea97bb317c1488be1009e2edc093862f05ba2f945ee806f00662d940c7811497bb11e4348869b1f4e1c4c3e78beb17d235cc6328be3209a2fbc2c6859304862f7262fcc5f05222f9c655846717c932ae1488d9317d5317e17082dd1956317c5a88b41051235c45a6cb571eda119c5a64c5f824e09dc836842f083a317c8b0846b18dd41b6836846d17cd41b6317897702fa05fc642846d16f532ae5db8bcf116e11b459e4c8b96ba317459c4c658c5a18bc00e906c824f03a409349218a8a2ef461a4127924201ac3168cab01ca18ac1708c650342049c0d4815506920c246458b6517122edc019811d23a7032c7cfcf1b0d2e01040374c8b98ca049c170862b124201ac0d4815506920c240da80e5006a01046458691203601cc065825b17b5322e0d08fb9023a2eb263fcf9f0be531963168cab00423e84014801b0c5e31945f38beb090e0fac5f2846717c131964908c6500423e8464584770c5618bc01a8c7f23a60104037869b0e262efc28651d3924201ac014801b0c5a18bc2ee91d307d6113a63fc2e30bba486463f51d3891a17ca645c0cf01962f3c0a88c3498cb3194490806b0c5a32ac07282e117d200d46dc83090252056c5d591d3023a3c6c34b804100e6096c64551d38612028c04e81a717aa311c18e8bfe9b7318ac6dc4c6592420b8c16e82e109c618b465580210cda09dc63285450abe155c847848b08ee474c09b921f16ca2dec01a8bbca43f00cc0908bbd18be13645d34bbd819e2ef28e9c4e300d603bc0ad4c6580d618ac3178dd7082a31943168cab23a547c65ef918d16d5474e6e9817d031625dc59a8b41231b37440904c6589c618b4655862b18ca37448c68bde9f6331946e88b8909b22f8a6e8c62d0c5637448e984e915ca08444804dd18c5a18ac31784e509da47c2632c62d02422d945bd8b611633151c7d8492185c6006c58c807d05c218b465580210c1e182c315862f05ba17742f989210bd602fc093921f1ba216b46328445088e0d245ef8c2d18722fcc2ba824f11be241c27488ea9ba3006c03e85f3024e487c01080270c16184c2d18709244245ec9118339028e053490c8c63190e1f4e6e887d309b22eb2911c0270e1200845ce831d18751f4e315862f151623a43e98ac0a443049c305861302a606cc19c521f8342163420a80e519063ddc5d88309023a1b1c3828c650b4631a423d840107fa13641d78c8b0892316a632c6130366454a631cba118c62dcc6328120a43b18ac1a48c2f0b262fca490c5dd0be600a4490921b891a104a490c2e3163217744908153243230ea490c2e300362c6403e862d0c5e24842254c6b959617044764c05980a16442c98c6a980b30142c78bf896332c6459151c589d2299a58fc62b06922c4258cc62d05c6006c01480210c5e0b7459583eb1632119c58f84872389486601091b3836a3c525e5c46902fe2f2a8b4d1b3119931e685790ab054101060209169082a18b431783e318a901061708277243201ac02d8433083a10d46458c691eee0c2490e813f0296054490d8b8317b6039c1e38c611e362d6c1458291183a2fbc8b0808103de010463c521da43210d461f5219a2d248645914f778c563dda6b8c02b003e35c290dcafb086a2ec290cd169082a0b8c03e804918aa45a4641843118fa054c61a5169a2d210b4215842f19162cbc0a98c3e84cb013c1325169882a18b431783e318b610ec21b8b1918ae) (ReplayFast.packedGroup 6 0x2e7461d419b808e01020cbc09b004a04f40cb409b837a19b42af819b013600040d48131187247e403c804123e106a60de819b01360004093862f02b2011408a818f0082182c309866f0bba31e415081fb193e17cc19c83570d99026e0de809b02b9066e00081bd004a19b4316862b05c20d24191819b164e055c6388b030abe2c8c6e88b188337051c00082e10c560d2419181a916fa06f40cd41a9828e18ac170800106920c741918067037a09dc0e38bab0352311c0d180e70516306463e80d3036241b464341c7828e0b8431583490646066e2ee866d0c5618bc2af8dd700f201047d88faf0be50106316905a8003009430586130c560b842ee827700022c1c5f98349028e04ec19f8b67171a31845a18c0115ea17ca000c0250002010404d8197827e2c4204dc06505c2009458f812b1f4211dc0de862b0c5e09dc59391f71bae105459180d30a8e125c588870d02663f5c57b8c5d231a2bcc1488b0280830004098813b16d606f400082e1026204f48fb813b05ba30e40de866d0cde09dc8c68bdf116e0a240cf8b45181603140bf8c5d0072066c8c286a11fce1e8464b85b72179000613b8041038e000404d8153172e31840a4815316d5026e0a98b448003071c04d8041024e0b8413b81db0002065c1028b4b174231845b9420581a60514387870d1f823f5c64581238346136409140018c5e051c022811502fa2d145cb8c2f186a068c2a380011849076e30586131b7206a40a3833a838f026c02080250c16184c1708277163e2bec58d8af30676068c0628c6115ee052c59384d902461b1c3898b23028b11ec2a3841f092d026e02080250c16184c31582e305c21774034809b06920cfc0a285f3173a2caa0a2c6130c160b84315804101360d2419f814702a605120d5c01f0819051613b81a9037a19b4337819f0c5618bc2af81970a8e051459c8b5d02fe048442a84e910e5051603482e30bba09dc2f98b9d028906a65aa8bab18c22df20cbcb5116f631845d3414596fe31845ab409b804a182c30982e305c209dc19d8b1f168a2e5c6308b6b008a01f42228c3500e711b46164041837a0094336860b0c260b84148804100e60cec58f8f7717be1fcc223824f180630e44518547186901ce309860b0c560b842ee8349067e17cc034848d03663e82020c0410c26183c148828b040a06f401281270cda182c31582e104ee16b42e9807306920cfc04d8145049e2c0c5f187f302a62bd460187d317d105160de814515f62c2c5918b1b03460abc069847b13c10516336861100c6010c3f9814702a62bd40168c030896318c1db8fb10b2631cc2928c190e46116c47b409b965e30745d88c8318d2051c04082af0346034c23d8031170501ce305860f0b5a184c19d8f77243a2f7c12788a68063039c34440258136032c0a282e10c560d24039831f063a0c24018828b004a00d409382770082406c34886931f723eac345819717aa08dc15b824d0b1a07b43d08217183a164c2ba8c1f1822303c2468b1c832f18bc5c683c700962d9a04dc14505c218ac1a48073063a065c18480310516009401a8bbb177209343d08fab0d22026a039c19705c218ac0a283490612009401a81a9027e052c0d58bc316c22e140d380e7023a3c6c34b804117b6096c03941ab8356051431582e1035204fc0e38b9b0562069406580250102184c3058349067e019c01a80411762096c26e84771f4206d45d641c7804a06ac04086130c160b843158145069206a409f833f00ce052c0e38b6d05622e0c12d89db08ee3e840da8b7e838f032c01282e10c5605141a48309006a3e7c1e341ab85c218ac0a28349035204fc0a58197061200c41458025006a2e445b48bbb23a60f1a0d4c19705c218ac0a2834900620a2c012806b024e18bc0d481ab02ae012e0c7804a83570c24099832316c22da45b68b6701960ac45ea41a9832e0b84315814506920c24018828b004a01ac33680f902ae0c8c0d4855f231906a65e98c1917fe032c1578bd4832f0b843158145069200c41458025024e0b8c0a18151026e065c0ea81db035606a20d8c08123fd06ae33686130cde18bc343817506b21e9c18e88ad00d21cb439e824d171a2fe426c8bfe835319b4309866f16fa2d74343817506b21e9c18e88ad16ce01a41268b7309b21d6a0cbc2e100620b8c0c58dd2828b00c40a2818b028a009401a82e305ba0b840cb8139176606ac61c8477124207a20cbc62f024e00c40a2819705c60b84035815b035207a40d78c3a8353154c61d4197832e012a0a2c025028a096c61f41459782032c01280310516302c0f7803505c6177413b806d0d261a2c10b8145031e01ac0aa806503623c5461d414598ea30b42ba8c3e813701040394031804a00d410381270cde0b8c17085dd054201040a280cf00de1a447dc809b168a18ac1a481a906122cd40188151027e2cf41e38b38806306a459a866d16aa04846e8855f03b600c20d4c62b06920c24336814b0266050c5aa8b390abe0f2c59e409b828a0104093827712ee11b423481c705c20b8c020827712ee05f40a280cf004a00d4037846d0d223ee42ee866f040e0a84093866d0c5618bc1a483090352026c08a814b0266050c029855f178e315c5cf83cb9ba2068c091409b808209dc4bb817d028a11a423681270c5e2dc404d8b76835305f4317817f0062)) (q (ReplayFast.packedGroup 6 0x2b47dc8fa7006a16340408b37166a2cf469284230e4a22b400986970d9e2d1405182b105663484698859b0b422d1c689811d1a5a0c2457e8541071a2d262a281cc968f0cbc09680f123552d1602d89db0e3a344c0d28d21065e418259ec0e11a2a34a405880351a5e10ec456858d040e1a6434d86d50e2634bc12d843b0b921f3c8b28c771a552ce67c6807095f334a459c80c101be324469480e11a2a2be468c80af168a349459e8242968b037c6488d29018202c40568423203634b434d8b438e262efc2a04b3d805602c42094b3988f211ec6938b591a492be604081a3055e09345ea89db22660c2423e8d1f1a4234b469882d587322bf2131c2a704f20b5457c826296333e9c39186fd0db634942c68b1908012cae16781bd00f6038a593d0451a5d2c9623e8d2896470d5c1854b1f9a3e40dc68b4b1b80c6037c05f430d861a1484625835f1f052c662118d28962b0694155871c95f702041588fd295ef2bdc5858afb162304dc68f4b0b827e347a57bcd290276019423d847908fa34946938d31077a2d643768af70c96168c03c91a095f732440af83231a322bec583c2551a5d2bfe84083eb88f611e423e8d251a4e34b469883eb16b12bee6488309013e11dc6958b37166a057c193831b063e3484694847b0872349403a8ac90d2216347d5912295ef11dc23d847d1a4a34b469883bd081601ec5ce4af39a3e0c8c68c49e1877641c24efc1a31a2605144c6498f838a344a4c6c13d1a5525f62c98d2e92f703748408c910f4e095c01a88ac8b0f11f469841ff83fe07ec68d82070162037c68e829904f225ec2228d2f0b0e459412c888e92f700ac2054921881602c403e48f7973a34b2456c0cf00e11f4e06a84968f4f108c20f8c91029e34aa3adc2790cad1cf61918d1e8e5b469c03e4723863a347a1d8c3b3076234946918445241d1c3604091408e13415c68d46d1829a347a366c2531a5d08162ca848301aa1a846488d1f02a605346958d15028a107c3878fcf040a0ff235fcd2b0d47054c68f46a181aa0adc12884230be109b61368d1b0dae1b8437d85e90b9e1a4e87a8d2684db122c0dd8063166e2cd4162907b06ae037428f8d150346344c7c18c4320c2146419981ad04d91a2e2c882530d0e02040068d1b164a0d5c16291b08d0f0aa402f89fb1faa07ac0f882771e66346a342cd1501c606945ce8d208aeb000c0068bf087d706bc24580690bda02fc0d7848b03ca15021e5c07519210f1e82a8d12842f42bc68d40158842085c1e380151ace096468b825d1922347c0a68d1504a6346481b8d21034a035415682d904ee11ec0308fcf1fa602041e54015802a097412982591922347c68c8d17029a40dc68a8221871e348200ac58f08420ab406a847b00c200541fe87031f9e1b5438a85c90b9630cc78982211fa5005615680d50b1e108423d8061001e005420087031f9e1b547e985cb04430dbc7af4015801e0ab406a847b00c200547e9863d06de19f200ac3af1a46005400482ad01aa0f1c16b82770b1e108434a8fe70e3201c411a85c9192234642b980490442345c13c83cb8d96346a1e3c4210dde3f3c10bd067040b0eb41d981db9a4e3db469641c79a3e04ec09f8c91084e34aa0e2c13b1a3d06b61b2808f033d06a62668ee10f2106860d0898d06e2277a0d0c36b06d225ea0cdc98f06d60da44be419793160dc44ee414197ce2f842368b40824f032c0e2412186ba370204dca2d0202211a039c17f12ed012e8418d90807300946cc846b1a51009623684671a4d0006012800100722bfc039814302a204dc57b8b2715f6048426c8b1b165601a40254073804a2c4401cc0010c560b840398349178200e40a78db880730b843158073069200045e08135172e00e45b58063024213646178c3b009706bc02540738072018c000860b0c2601cc0a6815302762d845e98b85038e048426c833f17922f5c0dd804a80e700045e08073029e30e2039c03916d600045e08063024204d40008bc10c16184c5cb833909b206b46178c3b0097122c7d040398002051c0a08bc080030094093862b0c5e0b8c170800106120d2458f8039008a04c403e811502922e5c20a817d1b72068c61a80d30a8e2cfc3688713028a125c617847922c230c201cc2e10c560004184834916d609dc0258b4518ba1a8c367817f004a2c7c0de866d0c5a30d401c8b97027a36e42af91f1167e06846cb403998ba1a8c367817f007218ac1a4862f0346309459f85451b721434224807280970b84315800106120d245b58025163e018c0de866d05c6177414582910fe6302c5ef8c03010207bc8c6803d1b7204f42238449172e06a461a8c2f185a01740d180e71852034c23d83af05623e92000c1bd004a0b8413b800100ce065c0cd8b1f16462bec06981a30096055457b831d18c2039c58a8af305162c2c0d884771f4206d4595404b8c16184c0cb82e1004a066c58f809b02960ce400081270cde17740258c79047a076c0288c5883b70004170802503362c7c2ee866f18f208f403381da809718bc025419b81360524000819b0136054c0cb866f0bba081464f8709172e2f7c5b582a1181607ac02e80e7078e00f43f980810d7e111c2248685185e0ebc61642058002026c0a9819700ce182c30982e30bba06a419c41db854217cc2f586cd06fe3e820d4c1530be6) (q (ReplayFast.packedGroup 6 0x2c4205406b87d601ac69043eb814a16642c68071061203bc6898027024b0c3c68c8125048101ae0358c9108ee0084580809f017e0b345dd409f80f62dfc696406b80d611dc0388309004e2c0404f80af1a5e097412a8d1d20b2346204fc241160e3462035c06b013e11dc0148bb080d701ac23b8071061203bc68986911f5634a423e83eb1a6234b42c38d191a5e0c3c12a86851a42347c16a80e28d0b16642c6807101de344c0108b01061e1b5c690907b1a351666014883308250886233869282070d5c68d4071906600a420584150b323c6c34b8221192201c468c81031a3a2db4593458788fa1b0c6984103804e1a1415e8bc680e3088464885991e361a5c3628f8b082a1bd408180711a3a027c34242218b321b1c38986d1088a111c68a8d291a4634ac01282211a3a1a145c5858680e3105437a8b070dc201c2081c25102061b8600382328b3310540778d1300522c0459b8b35179e34845e9809d014a068c3428d2d1a2a347436880f501ee32445e48d1904a2104c370859921021bec69846e18dea00a458084130b1a08e45a186e097930b245e44bd381de344c072811c979f03bc68980e5034e04725e5c5a30bf127be12a857513dd1a160778d1301ca1a1416082bd057e0aec6988d191a42346c6978591192e3e2c3628c208d0b03bc68986f501ca008458080bf163603040708d29192234540d1811d0d123c6c00186970d092f260108b01017e03bc6898027166e2cd40d18d2d1a2a30f407a85a504852f1e5928d310b46090a5e1cd2f17221b7a5dcc833166a2cdc07a80f70b4a2ee25e0cfe1061209125dfcc4f1a5d2eee5928d30977300a42094bb180ea10542054bad8d4234a237dc6fb1a5d2eae693858d16b117c63d385f119212e9e68c8ba1972234ba5cfc45f1a4d2e6e18f8d1e972f20cc6924b919602094c12a8d1d163632425c6cb6b1a512d9e2c88d2e8b4b16742d286288d8700a436146f5971a0a940138241171a1bd469882b916cd1bd65958b8d054a00840138b01017e2e4413a8d1b0562348412186f5163d2e461528021171a00a400d8027166e2cd470f8b910486075e2cd81d697232c0425885431a592e361528021004e2c0468c82a9055e347468d8b8d1f4209ba5c6cd19056e2dde6988b2b891e34b238cc5cf1a351a7e325823d0b51045e0d3869500ba2dac57d8d1b0d223e9c08b800b00261c7415a82ab1a32347434f8c91215e16342d187251a491a7e0fd8123193d085e0d3805d16d6002434f86910d2a3e9c7dc811d0016004c28e8d311f5e349423d872515f6163410b469f96d61a16037859f887634ba004c1a700ba2dac0018009000a00d408e8d170d8e3f0485587050b1a1c9469285a31a62147623e82b91fa5040e128810284432dac11081451a49088669683bd082a151c2718b37166a11543e9847d1a6243bc79282210a3a345c90d859f03ee369a110c1bd00d20b3c34f868504411a7e6978259040e105403484451a46459434f8d2116562e7234fc9910dde1c642e4858d16ed08860de82cf1922038c12b8b9d04421a7a5c5c48d16020b0458d4b85819601ba5c1cd6f07f52dfe5a983bd076a00e46914b7d96e2157a5bdcb01054a0ab458d8d1c96d7033c0698b6a96ef2d6401c4b73a106349a5b8c6710bf52db606880cd16d734543688c9096d303347874b678e4634825b0c47b1a512c060da8d2c93b7276c57ccc9f0102346a082c9fb0e3a001c08246fb80d202fc83d82a505920afc68d8d191a3a07c458082350dc21bec5c588f78b9e45846934833891634b2351c6a31921008e0fd8d1b03e6345c01182b31a620eb447b46c38b46486a1d6c2b31a620a9c68e86f515f1076e0db812c83630c24035806108f6033c0d886910d2a3e9c7d581db075a344c3618d19063a42bc69088331a351b0e21482550b26319a1d6c06b03621a447d381db08520fbc191813f1a32114c12a86c28363108c067904500ea406c68e82551a2e34640f9902f064606c468941db99221634392904d075a076a5aecc9f1a352d5e26c811d1a56068c0a88d1496ab121c69641b1819e0af4210806708f60c2418e83250632090c690858d034e1ec469181b11a2e406c3488fa71f721c94009811c8363069c59b8b3513c2015410e80e5051206c468d4833834e2bea091cd130da234544ef80df057a0c2403382430b1a192c419807d082a048c0ac8df3088e348c6948d25075e11ec1fe87011e3604740728d2d005a06d42b791c71635048e06f82bd06120d040a986b71a561b4468a8d29024631fc692412381a6048c0a287130d8d20ce3688d1501be0af46978067008e01248b288331a46347c694842d0682054c03c86b71a56151c53c91b30ab92d4620a8435081a0ed46914b018b2616446928b011a612d362c681259a520b0c68d8081057a34741658d3100ba0a9405e80b901aa11f435986fb0bd2173c6938d2d0a42150a008c1a700ba0c3c0928fd31fc23f9c008823a824b002c0068124967b0b241028d1893bf068c0d28d13065e348237ac0810b4634940308d2f018202c405680af167a324406e8b1b1a52345468e847b054e09e412c8fd505ae1bd438989de967b168c6928d2f018200d4214825b00e21a4434c8b3d0de634745a5c2a7168b09e416b4b3d9a522cf423d847d1a4a168c6984b3d81c2345469480c10162) (ReplayFast.packedGroup 6 0x18469780c101be347469482a704f2096423d8fd48247011c81f409f813e00946988b8b1a3a123469786d11a2a018c58080bf054a0b2c16382cd1a32346c690825303e2048c2c6823503573f9c377899082471b4468a80251a620b3469081a5058e346c0408b8b1a3a34bc1658d1904a6017c1528b6d1a522644375871d08f2349c1de921a804b34bc0318011038a16442c78d191a4a34a40128d17008e07cc091802c804b34bc0e2858f1a4a164468c858d004a02bc0ff8242804b34bc0e2858d0b1e3494694847d16d6164468c90af1a360acc3688d15160206ac20a8445088e348c6958547092e009438884850de6416468e8259168906ae03e9065035507160e28d2884db0ab47e941c58d7e07146928d2f08422dac24186d11a2a05143878fcf07fa10041d984d91a4e0c34689423b96aa349a0e2c8331a5e018c008826d038a347412982591a32345c02381f3005a0ed41e08da6838b2dec3688d1500c62c0406f90631636416468d82bf1a3202040f881c51a42017c68981a5061e34a411d8b6b1fce1472136cb0104da34648c78d1d01be4162136cd2d16f61b4468a834b014a06941368d20869734bc5bd86d11a2a0d2c68e8b6d06ea26446908b250d150dd602f806300221bbc3758fe7190208d487f8d2703d6345c1de804700590d2e5bd80631602037c8318b1b1a360afc690834b061e263a1a5c6d70dba1bdc36c870701be0d2c36b86d91f7a07c41b488f704cd0d2e0088b0106ea0d2c0bd850f0a42349c24083b108b90cbe154847b0842164c3e9870f1f9e3f9c5ca42c588f6068c20f84d9058a003c6f742c5883e0b12186cb011a5a121c186853e85b71b4468a854713190b160d184d9170508ae23d8417161108166928d19040a2dda10bcd1d16da12342428d311a4e090c0f981fb1a2e346c12c86e48393122c092c41302470ed41de8b72823732c469480f59a3e03961848323063a344c10b8d2080e3004458084d91a260cbc096406b84a22db434a807480bb344c0d383c680430af40384011805201ac692801108ee11fc5cf40119a5200440728d14802300845c6806b1a4a1b443d38c9100221c1434d8074802301ac69287a7002234c4696805d091e00a41fc81228043004469880f51a3234b401080e51a2a1b4455b8c9104a23472072c11b002234c42018b8d00ba03bc68986f501ca068c7df40119a5a046c5c6805d00d634940778d130dea039458081251a3a34a40088d1503461c9c6488b1b090e349c0418fbe8023072408d8d2d0042049468e8d2900ba03bc68980f51a322e3437a806b1a4a16540088d210da2423c1ce87a71922121c1738d4f049a349c3818d170e2a0a2438c85e8839334a40358d2501ea34642ca8b8d00ba03bc68986f505b6068c68a86d10be104960358d2501ea34642ca8b8d00ba03bc68986f50d9a0b6c0d18d150da22eb4648411b80ba03d468c806b1a4a03bc68986f5171a046c69885950022348415f8d1d167a34a208dc05d01ea34640778d130dea039416682c71a42346c0d3830f182501765c6806b1a4a03bc68984d91a5603d468c8d2d01ca01740d1811b1a2a1b442a9860d19221a1c6988d270b2a0ecc69487250e023c6c5ab8d1e80bb03d468c806b1a4a1194690805d057e0b141668d1d1a3634c404081f10b2a1b34881405d8d0a03bc68980f51a32072468f830908ca34840358d2509b234ac02e86f516023f4c34a853b0d2604941158d1c824b0944092469381ea34640778d1300ba1bd4013870d13f6346c0f683571e66415c68b908904ee0e347c08d1c8a7708bc1fb80750d4511960778d1301ea346418781c981de344c37a80e50d0a1a22091c4651a4d03d607a812301de344c1648d21034e2d32091cd2d01ea0b0c68d82cb1a62020437a82bd1a3a2db40778d1300ba0b2469081a70d660724349871d0d9202f458081231a2a0e3c0d38b490a751a4e0358d250a1e14844bf8d26824703d41618d1b01021bd415e8d1d16da03bc689805d059234840d386b303920b2c69880bd1a5a01ac692812309b234ac2a986871e22349c287897e824703d415e8d1d16da03bc68982c91a42069c1618d1b01021bd40728027178103d66948b8d01ee03d40778d130dea03940138b37166a1a4c64886d11a2a068c0918d3103ae100c12483090d11048e0358d2501de009c1208d2f0246005468e469381de344c5c686f501ca009c3428a07034e348401380708c1b123c3064687890e309a342cd2d0052020c7b68d2688cb148423245999646346a2c3c58d0485100e01480270102020c68d8d27091209d40b8846485b732343f68402824b054c648409d960208aa038c723048101ae0928c910b321634038830901de344c37a802900422ee468c830f1a42347c035809d034634b468a848b0736415c69d8d1b1a3a07c412882351f561a445d8406b977234640928c91160e03bc6898071061e348437a85990b1a01ac1848d1f05b634741cc8d2916d61c3438442db8dea2db403585990b1a049464882510e1a346c0778d1300e20c3c690830905b60e3482b42db96da1a1c16d800d1dee1bba092c5990b1a01c418480ef1a26009c3688d150346161c0928d208b0f161c0778d130da234540d1806b0b320084580840700f634a469780bf16d60b3415f82c91a6234743458d188b0f00a400d892087d7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47468b81f31a31003600a80c1001e32440118d131a42069c00691331a310036005800f1922003401a8d17020b07cc00a80e5815e0902006c0231a2634840d3800f1922016c00a80c11f6a002c69080231a26005405780810006003468d80e51a2e07d408e81050d223eac0928cff1a3104961878232823b0054057800f192209441208d18820b0054060800f00da3242072c00b0046344c690800f1922095c0728d19061e1d3a072caf9001734840728d19024a06c46918d290022020468d81fb0106349c00a80ab0e56345c00583090046344c0d380c1001e32440828d1d023a3e3c78741b1824a002c00183090046344c0d380150182003c6488d29085e42b403741258046344c0d380150182003c648805b0e3a1a446948105024a34745df8d22824b008c68981a7001e324400a80c10156004459b8b35020a347468f8319064a046c68b803504ae167c26e411b83e62782082c00f01ea3242072c0231a2634840d380150182003c648806b960e44ca02ec43900e9008e0088b01025a2bcc0118d2512fa017468e82a9001e324412880231a4a0044580812d15ee005406081c70d0501760088b01025a01745cd8d2080bb008c6928011160204b457b830900d634644be80150182003c64882b501c234540d28d2908460172035c01116021cf40964023961634a46958011160204b457b8309002a0304058800f19222cdc59a8439004634740708d1502be039418f8327063634646908ac9056a06942c6805d93de34ba011c00f002a0b3c58880e2802b046c6928833023634940078c910046005468c825100ba041468981a71a422c04034907b1a360aa45b6806b0d221a647d586f30dae0b5c3ad858d04ee345c7b88412820b34a408d8d250046005468c82a9001e32441288011160204b4184806b0d223eac11c858d024901ae694811b1a4a003c6488023002a34641288b6d036201d4691841516750176694805d0236349401180151a320aa40078c9104a22db40358d23006e10bc26e857501062eaa035c1f11a36017408d8d2500d2008c00a8d190552003c648825116da016c58083b500d63f4c0418d27090a02fc1638d31020a16342ba84150dd9041600a8d1916ce1d12035c11b1a4a01ac205806b023634942428d270106103c2c6810483e334a402e811b1a4a008c00a8d190552003c648825116da016c580808103e21c348508fd30b1a1ba434a81b11a460ed4035900d21f610346938d31017a173c6e68267071a0da45898d2080d7003c6488023002a346420a806a836300dc21788ac8357068c68a410580ba008c00a8d190552003c648825116da016c082405d9a5234b401180151a320aa45b6800f192209440d5805d1a42046c692806908fa2e7469841ab80222c0457b812c823734a401180151a320aa40078c9104a22db4211847b12fa1a0a00ac0150596412c01140159a52019c01182cf160234bc05f811b042e349400a8b76823734bc01182cf02362f2c692411b8b1a003c648843b00462db400a8d310912349c82687050d364112011cd1d004634ba04ec2bb2235009621188ac8047003c64880230b1a046c0118b010b22164c6988d2505820a72011c00f1922008c0338d1904aa1d94011809d0049027e11b803516710276325806900ce3294032833b1a4a003c64881b11a51009668f8023004a02d404e4025801e32440338d1904aa01945c68d21056a0172011c00f192200445808b37166a008c12a825b1a32345c68f9059205e07cc192847706322e344f08d23004a1ec469240259a46121401c4023804634c40078c91160200940d58d190b5e027c8318d1b171a1b5c7d5869100ea003c6488435087a348c6958d731a5906ae0128023160241644198d250e3634a40078c910852004459b8b3516d606ac68b902f03e6192c4f08d23045600dc382869b115900960078c91004a046e08d8d18838b07f412141ab801e324401a8c6d047500960118d31001e324458082b7013e418c68d8b8d0dae3eac34881ab1a4a120c01241ab801e32445a8800f0795027e15b800f192211dc5c68b97004b10a4341402396020812007cb0100c6009469881c5001e008c68e82c10bd602fa011c00f004a34c40318b0103560b2c0ff400f838a00946988d2f00c6004459b8b35015e037c68e8d29056634642d0800f04b2345c68f804719fe07cc18c802d03ae27841e18b72801f07140128d31056634642d0859b1a5e037c68e8d29013e3494210847b0da234545808b37166a003c68982db0fa61c443798991168e3482007c2b31a3234bc06f8d1d1a52027c692842108f603040e2858d00c21b4468a80630022068c19787d30e1e1c443858fcf0de60ff41158991001e0ecc6918d210e3a349c024802323b50cbe0588b01061b15142a08d2c8567027c6928d2f1a52108423d80df1a3a030405880af038a16343688d1517220aa4186832e838b027c6928d2f0da234540e28d190b260acc05780b10182037c5c88d1d1a520cbc154847b08420c3616d91370ff10ace0e280251a62018c58081ab1a3a081616081ff965602fa0d5cd19013e018c58081ab017e081469441ab9a5e094c04f8d250b26009469886d11a2a0b1c1668d1b1a4206ac36b41c5804a34c43688d1500c62c0416587c9215e427c4ef8d1b1a2e071405f802516ed0716040809f1a4a) (ReplayFast.packedGroup 6 0x86c2c5444794e636ca201c64f0691100603484530f310fe6411836906e220920ffc62503fd0ad631282f91b650ac651485e31455076e15a82b11c6503c607881da87e73ba477784691aed0f2e1b88ffe878f0424088802c878b04a43ab42c581a60b120a2c0d302890f0e210921287830334822433b8cc60cea1dec50104cd045e307811681470d1405143b181be1cb2061c0c31bfd0eb6170868c8663177419843a98a523eb21cdc2f923590dd62ee8fca869711f4493433d89fa40aa19dc66919950cc61b091d4865f0bdc8a743298bb61f0a193c5bf22990c9606c8c7486370364896430d80a23d42179c61919450b6e2ed85eb080e1f0a16acd9f1d3d045e30b86250c3a045a164c2c9048d0b1e47185c115510aee2808fcc856f140c79d42b38bba2ff2157c6090972158479042a78c860bca14ec2e52011038e3238fef220a336c1658cfe811f01ec04780e284f7115458e845284db12a470e41a786c6069a133c11107ba133a131c3d5099509662978f3884a318b43c342498bba3c7a11dc62f0fc108e62de822f1cad08de2f9848f153508d6338855e846702240c1403586c200d20fec1fd0db60d62115c101030108861af81c2842f45e42fd420598f632120ffc33906760b240e241fd859209220fdc21123be15e20f8c00d0b5107be0dc854083db3cdc00341c982d6150a0e3c17302f206d429241b1810a09ec6a641ad97ee102a0d5d0a903560f3446941ab87a642a20d3c3412161049e1a0835b06ee0cf41d341238512048a012c02508f63d52092c3d3097d047681891b906b100461b08010823703a40ba411797ee103a082c975130d040e108830681eb0f1423140a5814a029e0538df704aa3302053c25b049e333a052ce311a22093472e40a38a16192432d40a18bba17f2038c1e5185501b62ee85fa80d70d6c1d3405d8c32189c19c403585c20e92011c067023500861ed84cf0c46443a00ac5c111d100462ee914a801f06ec2a0400d8c4a185c19b400b859a4242004c0d104d9001e1b183a8800b002418480351a32008c6898005002a001c8178d17075a2d72003c00f000e002a004c0351a32001c002801500222c040048d1d054e0aac68d800d1a41002601a8d19000a008c68980150012348402e8d1b075a345c0f9802080bb002469080351a32001c00a8011160200360fd805c8013005469480351a3200340118d13001e324400280a70146030415c80091a6201b43488117225101761ab90951e6605ec29581ac806b003c6488015018200d468b8b630d361c4c0028d29014e02c45808d2f08760c3424b4035800a0aa468e82af1a36005405782891e2d003600a80b1015e2e9c002800f1922003469082ab1a3a34a407a8124800f001400a80e11a3a0aac69082a71a360ab469882a91a32029c0078c91000e349401a8691163201c4695860d1a5900d600a80e11a3a001c6928005055634841548d1912f62c7a003c005055634841538d1b055a34c41548d190e461bf2002c015000a2bfc00780070017038c00a40078016001405280231a26005406080b1015e003c6488b251a5234c40038d2d1a32347c16a8d21174244ca005c005014a008c6898015018202c4057800f19220c240058bc31a31002e694800796c2349423e8d2d1a62168c0e440058016001c68c8005001b1c8c0078c911ef20472002c0231a2600140d58005034e1a6437986911f4e002c0038d1900ba003468e803506520cc40358d250142345c2cc801501822d2a050c015210202bc0558011166e2cd40f9811b1a46161c115406b802a42046968b37166a072461e85a4806b005400281a70d221b8c00580071a3201740068d1d018202bc0078c9100222c040358d1b006a2c7a035d09503ba415a01ac1ef04c5001600580071a3201740118d13002a03040078c9100b63ed400280350d12345c184810480bb02042cc40078016008c6898015018202bc0078c9100222c0403580a11a2e07b400386910d2e1b8c7d586cf04660c2468f805d1a3a098c68d8103071a0e6c68a81a3024e05f484a4103801e324458080a11a2e07b400a80c1015e002c03580070d223eac11983090dc6017468e82630e11028603580150182017468e80a1071a27cc003c06b002a03040078c9100da069c00180068143017468e806b0016008c6898015015e003c6488b010142001c0d18d2d1a2a42040d386911f5606c469286a11a622bf418483870f42040a0d8c0150046344c0d18d15210234b403580b1015600440d882211a4506c602a83b5005a07ac11a858d1639069e00a80231a26068c68a90811a5a03040078c91188a01d469187a7087234946b98d2a800f017468e806b0046344c00a80c10162003c648805b0e3a3f4c7da8c9d0d223f9c0038075046a10541fb858d08223492050c0231a260054060800f192202040508d1b07e61b7a02ec06b0016008c68980150182003c64880e11a2a068c36f8d1f06120e6400680810e1100360118d13002a038468a81a31a520304058800f1922016c38e8fb50d2200dc03a805d001a348a035c015016202bc5d0400d884634ac63b8d248017008c68980150182003c6488d21034e002c0358d188017008c689800f192200540068d1d01c23454005902f1a2e276c092c00f192240bc08ecd1704b634ba006c00b001e3244006825704a2)) (q (ReplayFast.packedGroup 6 0x6415a42178032085a36bc0190dcd07b600c81ec8da3006488b46cf80323eda366c0191da91b1e00c917a8d8b00644b446c38032355a35fc01920911ae600c915a8d6700648c446ab8032387a351c01921b91a8600c907a8d2f006469d469380323e82346c01917391a2e00c8f368d13006478a40bf803202fa016c01900591a1600c8efc8cdb0fb422b46518426173a31ac4e5097117fe25c85ff0ca5131e2b18f5c897b142480f44038b8216cc46a40b794c20f4c541406389da27a202cce83115d006600c8059068e016403180b685e7079c1d3405980b244e4201805905e5100e05b852d0032079c8cc43f19c5e34341268e5a80cb39741878dbe80c7142400c806500c6079c0ae436d8b6e438205ac5291e3902ce86c84fb0c322fea055ccad1b8a32d41268dce80d3177c5fe406786ca0a6a00cc01900b301a403191c9016d00660598019068a016489c875500ce016410887b3041a1db42ef820719b602aa033c0b300320d1489c80590eaa019c055c4830f6d019e02c864b22121ecc3dc85c1217900661f8805906da1eec3aa80b50156019c0318019080632dc35b84bd04221ecc1d4877a897b01641f88fdf0f05100e02c8783040e3f7a200c6351b610fc6059806900c60d24285845286db100c059c0b70166141c1b680b3816619b489c805900ca018c0ae84e30d2502ce059866d22720bce02c87ad0d0a3e72059c66d2272016405987830d2e1a2c32840b387e20f24033806505e602cc27e87d6816702cc055868887e3100434683f100ca019c19a8367037a0e4c20043f180ca018c8a2815d097a37a427e84c7021e0fc46ea81c10e6d12f627180f900b21eb424d84bc8d1b1a3402c878300ca018c0ad869781f242fa349cf9d0f591a36336913900b21e0c345c63920391a2688981e88d0b1a1427a84ef0f791a163d684e90f5519b603380650cda0bcc3f38dfd1c1d19b634280b501660e24200806900ce01643c1836b0cda196432391350f6d1a1632f80b68cdf14b42ab466d80ce01946fc465b8a5a480a200c799016e141c03184008c43078c1d543c38786342c8628ede8b5b189430d86210c4e16b455a871a8ca3018c35c43c3970e0f0c68146118a62134a1d8c6170c3213fc79743a98bb6140c7f242c38a0200820f9c56d03e61612020c5a30816122c02085f3096e19c40a7855a80830b0c20580bd016202ec24585a30bf201f4022801b076224ac3f986ed008218440ba83a91bae143474c8d5f08da3aaa308cc090bf217cc20dc67110f61ada185c66b0be503263368556818f031c6ae80d51aa5031e06380c91cf90b0e490801d08360b0c3138921003a3ecc03b87f30b46002c11f8341061630241ac837523050c2e16185a31e8e0c2a2d2cdbf1bda35ec6308d9c888337b42a38ef286170c2c30885ab0d950b0e37682c3124200747d980a90b4a0c6420dc241017a102a161c921003a3ecc03b801b0fe605340a380630cde184c336819f0586106c1ac817888371fcc365866f0cd6002c00082a2858719b4309866f08360b0c3768525036a1aaa20dc3590dda071a1f5c4451ee50cee13c8d3880830124222807d076a11141f5400b808e07cc005807d015e02c484f804116760cea086c41b1db5039676b8ee3082e3bc2020c063008e07cc020800b01ca01f4057909f0ca2166c29e8ff304460cec220864b0b0208743f98bd905ea0432220c3d90fc50436220810c8ca3011c005807d015e427c0f9868501c90fd61ae8358801707cc0059181008e088c1fa821d0bbe17d231acebd09b23b1a306c3c7099d12c62518a22895f198431484b1095e00b2005c00b03e60cee02382230ad2369a005c1f300160fd48c085f8801707cc023860d0b0208748da86510c1a018c03d86350c96011c222868507ae462419d814d06720b6c005433b808e07cc0318651088a1a14306859b0082196c333833b1a6d1a1e27484f311d11a160f98b79044518d60f9804700c618d4111812921b91a0e23e84968cb70f5c86e80f7222d19460f98635a05e090416585f88c1b011c82d45fd8abe06bc2ab444d889a157a2c4cc8518ca16222f8c3450c92434a2e7c101060d089e3ba8227066d16864cc89c707ee26c22cfc35b06b116660fc83a88b0f161c40a85b31021161e2db85c110f90396072807c8aeb123c2fb453ba312289222ec5df08ba29cc86e451f8a3e1e7465784cc890f06d42438f6b00524172290c61b0c4a16a2220c673200e0aee14785fa855f19cc33a836510ce0aec42e835d107a110443c853b0a4221f4320849b05da0aba29fc6750ce6141c7e4453b8e8e138c2728fc910e514861b2844110f20d741b2883d0ce645fc66d444186ca148215dc36510fe0d941ae883d05761104436883710cd1106730900085770aec1b2844110f214861ae883d05da2054108830088830d9443988670ce6409c428843f89d63d0215dc36510fa0aec1b2835d200220f215dc36510e60d7441e88670cea03e415d836510ce03e47e8850110a20fdc33a84a909a20f242718277092611d421f84410b7a1b0215dc64110e60bb443684a30a42214415d90c910f114862758f568a3b02148e844dd876a132a242c0dd1ff9120e31a85bb0ca1120642785bb100911de568838688bb11742c141158052007c08a446588ca17042e28a1a88cb3b2c462445d9f6e) (ReplayFast.packedGroup 6 0x174095815d0c9e482c28385870d8e2d7c09784e911c214b432d85ab037a08cc448415d801a069c2f081110c6605740d785bb149a43cc50541af801a04440d385e102ba18cc45990f31189057631985b30b8222d487988c6825700340d7812b001a05720d7c00d035d069e00681110be617e42ee91eb059e41fc0d382710b7629348028a0a84e322cc4628903120a223c1b48e70834f16cc2e088b5200a231a0aecda102b9049e52685bb11890446088903b001a0174857837706b60d040d38127074a0e9c883833505be0b9409c90511766114c245848d16b217cc338852483bf006c04b4111863e0444006805d06fa0dec1a081e703be30ac2478270863f0444006805d0682079c29f83a684e30034088805d0be619c40f8c1e71805074e0d7815d1b4204aa0d7c8ef1b4204ba095c12b11f504468348110835302ec2f7415d91d616ec561411193c6069c00685f30bf20b9456d809905be09c43388c0906820e9c0e9805d002a14040ae8539043e18cc329811109da35847358e15025e09f44a9415d895206a2097c64f0b6631aa095c5bb15c1044644688ef1fd6280a02ec32708060c9c37388d2801b00341a0805d06f60df40f8405d801a0d0402e81e7035d0176325800d0682028402e835b0c89017602e8015802a2d7a03cc80d11b901760068341025e02b405d837d03a604ac1d38079066a017423786690cea168c18f8111067201f4644815c867314043ad431f82aa05642688501241d04be0068341025e0dec0f8c1df0bd617e41ce81ae83bf1a2c05f8b290c4104be00683410c960c7c34585eb181207c41d3823d03be04bc1e3833908121c6a0efc64b001a0d0418f868b0bd617cc33881df034e05dc6dd80b483bf140420381df0b4d0c7e59483a4835f3d7c1b391251bc20e9a03ccc090d8a0df41d34057815a3802020c4ef11d500362568041001a015c0dd872b037613740d74057808212b400680570bc218cc03c415f82ae0c7c0af407986ce19ea02bc50100f21cb428080791eea192c1c385f9035e015c2298b1b0b32147a0d7c50100f217e47ba862f0c961c9c2d486971636188c2b8856f08aa0ef41e283c702ad01e6325823f057e16a438181de801b0104256850108a200342f585ed03de06e40d785210cb6410c03c8539047a166c34286610eb50036006823f0bf21b7c26ec23f0a85114683484dc80f3140403c83dd08a114862028faf22a6189c1de86b289bb01042568521047e1cb4290823f1eea140432585f900ae169c22981df163614a407a84dc80af08f411f8405080e16741e3869320be2c6c3ab821f07ba015a290c64b0b521484311833f077a04a436b47658d2601b23adc62f089645741ea86d08eaf18bc34286d083e3192c0f8472b8bd61caa2a1c5f903de02c435b44ada0d2150c11f84ad0eae02c405d85f90d6f1adc34447578082150c256823f03de1cb62fc86df815a32e22a1c4ad00821c9c2a181bb0dbe1cae2f681ee8dbf12b42a181bb00821c9c2fc82bf03dd150e02084ad20d200320f7c5410a8602fc28381e524090036393864b0b52148400681ef067e04dc7a38c028a3f17ac20384dd01ea169a256c0410c6612b432944dd8bd6101c248408f8d7e02fc349808e80e3141c03844ad89c60054038c0710bd612da00ac015076e170488a43b791b213b446e4015a2fa13a4279801480e3141c03884b71b361caa0f7c64b03de0cfa17cc66b0bf50106834804083bf15c40ef41d78916018a020c1d70c960104396823f0eae018e0da85408083322417c864b0e0a1d6c11f81d7047a0edc05d838708ca01041918eb11d221c941b48062808302ec05880410b4e188c2b78ee10c1a0f1c0f4920f02ad010605d80b1081201041e38c0902ae12b40f443b79e8e077c2d3840b095613720efc6230ade077a17cc70503ae2d7c39285990dbe17044678da111a1077e1e384cc83af1c1427e87050eda1e0c3b285ed0bd619bc29681d70c4e0bd417c8319065a1d3c3eb86b3076e077c05681af22dd077e05f855f03be071a0ebc1d70dc2147a0ebc62f0cc6075c25481b50a851e0e32588770f06058a3b2c64b0eb608fc2d387650f0712ac1da87d68edb14b4311856f0e9e0f9c3eb472d8b5e16a42458e388e0b2d7c396876d0b821c123b6c8cf09d223323b2c75708151d6e2d785210b52187430781ad017a1d5e0588a6e8eab00047cb474fa27a13323a3c393072206f41678b7c8e7b2ea439bcb710aad1cb62e285bf09ea237a186c30d09a11cae2f680be8e4f17ac20385ae8e4b13dc2df90208e470bd41bb907280d70ddc0354719847a058a386c4ed11d51c267a28a1a8e0f126c08084ba8e033eec49c406380c627aa02cc701216601622acc4fd0a5a1562382d1c514b51c0e33885f480b327b431980588e031c044cd400783c2001a380cc4d11351b7636e88488dfb2fb44c18bed06e2275a37dd0a304e51bde828833e8deb3eec4cd46ef9fd627c2375c9f12222235a374c2b303211b9e2dd8a7e8dcb02bc78544ad8a623f4426684d3095a12ac1f3804f20451b8e10988848dc314c427e901e8dbf299c8198a708dbb2144274884a8db7036c04c40198032361236cc0191c4912be00c84ae8c1b0064306430d80320c321e3c019078d117600c845c8a77006429d453f803214fa1e2c0190789111e00c8446856b))) (q (q (ReplayFast.packedGroup 6 0x14e4758407189e6061a02ec3610bba0df41d640418d260a240904015802a177419c40218c2616b200bd17d2229005600b805d002a176c01085f30bf62a6c2478d051f51005602e80412416017400b8015032201c47af401580820054056805c80e300340d085b30335005602e80412416005202ec041002e008402e90090bb617cc0388fa880bb049c00b802100820034327834901f62d7c271812b00ba0dac3a341278082005c010807183e2079c338823718550086038801700822d7c271802103a503ee09385b30b82231a02ec2c700b9008684c83db004215b43908f9080e32d7c25680178082005c905804101f6005c81481af032201c47af41af808203ec00b80ad8322003405683630a62257408781d9182e067a07fc5db0c5a3cd207dc0170082482c1bd8014815b02bc05680b103ba0e2c0f64071801a22642e081a0802f010400b90292262401c86b8207040a00340388fdf121e18dc488407180e2214c006859b105218dc4154071801a3f7c40084ef1139005e00b805d00e203ec2e0892d05d60dac80540fb80ba18e43ff888f11260e7c175865321720c0c27180fa80e3005c02e804100e203fc2e0881b05d642e44a38fdf08ca3d0c44640ff80e2138c00b805d0c721ffc447889305d6159418190b90c1203ee07c88871fa223cc4454071802e3bfc02ec00d122e170444040178c9e00340d7834900820174271812b058e214c00681af0c9e0d24020805d09c604ac163821f0b1a1054186880f0ec61d8448285c905d6022436a8303217234e407c80fb01fe237c104801709023f4422c807114ea356a186c00d035e193c1a4804100ba138c0959197058f087c006830d0b82422c163882e861b20044528213058f022469c405d9dfe0104186805c835f0e1c0d7885300820b1c2328481a32e1c3447d446583ce196a163c46510263a1c163446588ca465c46f446590ca3a1c40743879dfe06be020805d061a00342718387035e11942e0908b06020c1c30380f91fa2145c4de446590022294109856523c20a14180857b060e225c12f82e9079203e41ad8359099e1fc42f64387801a0e1c2e0908b0b9e20ba1c3c86511490c3610f800d061a06bc280812b08ca0e1c4004465801a422c3004387914a084c0448d3c861b00348b686bb180e20ba0d7c00d12a226a202ec00d139e1704454404180ba119402084e9061a0e1c29681ae870f47641868eff1b4229a42dd8386835f43a43118fdf040e37ea02ec0410c9e017423284f50bba06bc296854309d106be02081af090113d602084f5086e10c429f44f58082120677f85b90b8a0034453446589ea119202ec04d00b911960208e2b08ca01042408e87061913de1be829a89eb193c02684e980820172232c0411c56010400685c50b7213d477f88a6861b003444d85bb1339010602084e908ca14c427b80598c5e16aa020c041001a13a4232853109ee01642b485df14e60c34668877f040e1ae42718eff0b4d119627b84650ad213a453989610d0a177c3bf853709ee119400680410ad233441038fdf133236844cb45a79fd625ca232c00d09d2010427b85a70bba01641ae86630476119405084f68b4f177402c835d0cc608ec41389990b4e260c0e092068b4f41a456d44f78c9e13dc0268041200e081c0068fdf121a209c2cdd1a5059e4022232c46506d6166c2e088d11e8a20122cdc84d0e1229e227bc04109ee166c2e088531271166e4699197110913de0068041133617042cd404189d217fc2ee84f70a5a01042a1ca730efe0c342a140418b7e17142d380411dfd13de2ff85dd09d213dc8038a730efe188400686330c9e0d241e39061203a09c2148c2910bf10ffe1ff8d5519ea10b467e464599c2338c2148e9e89ef16fc2e288fb09ee2d7a310c0a10bff0dec27485ff0c421b8439246218b7e17fc21b84310b8a223c86f880e8bff3bfc2df85a689df0224080800489d31c140069007040e13a45af86450b8a13ba274c7050c42176c00685ff09ea13a42f9867f2336265a2ffc70522620f242ff462181421882322cfdf132913be27788d88c43479c38245ed83663c022d3c00d114a17144cd459d83c206422cdc00d113616fc452423d8ad21dfc2c18877047a15ba2ccc36504a1161e2b49105076a21da2b7c3d90add111e2ef8446876f02bc63a432d8d0e0eda0adc319065a056a2b7c56907c21d5a193c527064d150e3428537878e33321d0c3a10ab50c9e29b855a861b006c1f083270efe18b42c186230c3a185c186453f8b8a16e444890df102114861738a9a89db1a8c367858289bb090c8c0915e895b148425684ed09b9148627984e9157a16ec474451f828e115226ecaa10b762372256ca8f0b762362228c5db1535041e0838cd48813192c2f6823f0b51100e222800b22090f16075815a877b455c42a4387919e13b446841af89ee06ba1becb0f053d0036006837b8bb60ce683485f2864f162c2c2831f87c21b3a16fc53d201109c60ad848502b108ce2b683c683df0af47c341af8b8a16e447e415d816202ec0f4412f8cc619b2095d0d712da1152088c25f050900360068111025e049c095815d00ba141c36381af037a07bc2dd8b5f158613a4553852d0b5640944b341ef801a04bc481881d120906be6018c2b0ce23d1c0da848f207a07ba0d3c5270ced04be2d9800d0b82) (ReplayFast.packedGroup 6 0x4844586871f126e214453081f7820212fa064c5570ce217ec2ae85570a5e1d8c19281e51b36079c064832b0a4e19d43388bb503ee1a4c1f785eb08a631e40a69035077e3ad4724824f1c2907de2ae85570a5e1d8c1928d9b01920cac29386750ce20a8c349848d0bd6114c63c814d206a0efc7528e41049e3832064c73717520b042ae80c90cbe053436c84528193366c2ae81e70ec61cdc5d485570a5e149c33a86670cde032416085e11e7a027436c84530016053409a87650bd607dc19a81ff06ce05d41cd86310cf507de02a83890c9a07dc11183d70d9a05da36cc48d0db11d8e39b82c10aba112c24681e71b361d9479e475780662ef2033c5dd00cd1d1e0408bae8af3143c29c451986ee0d043194483843e2fbc1cfd14905950d0e28c85388597241c106896a840b140c466406b8c920d0c0358f52813315a4323887719fe02f4165840b1fdd0016467876d126a08343b1876d126a08341cf884b0eae28542bc8a670bb61d1c534866306b6120c5368db5132e38ec11787730f0624d442587470132022400282051a691e0e49a884b0e8e452c11d80990a7202246a447738eae2854080881f14ad120e3a3848314d11db63ab80a114290e7e3ab8a15014215e453385db0c5a1d1c534893514d63c242b385e3073e27a23adc2d30e591d5e3a38a690eae1d1c807867b06d6265c7ad875a8eaf178c53545798e8e29a42b188cf042216dc2bc47478e8e17843ab899721c628541958f6514d91d8e7f589e88adf192c31686630ade0bd45ec4761a08e0a0a3adc32b14d91d1e46787470eaf0cac4958a6c8e8f386c4cb8fc714cd1cb610691e28e57140c37c459b9fd620f2237c21b043200b20f7c6170c4a07bc23741dd83ba166a392ccdd1c7a095474947238bb617cc87784891a8e443a390cfeb11711c6e465836911711c363b99217041a24b224fc49f128d1c2602a804f1f951b8e10886e28e0b43ec2f942c386ba0d9433a870508220b0c05d81768e0b26e44e989a107ee22ac2de836106923a92259c383015107de25981f6887710ec2108cea814f029c76447039ca233c412a8ec884df09bc0ba46e9891e3fd2373cf6311ae239430988f08dc30b4c8d241078bbe192c8728cdb0ad2100c083844683ff185c0ff410b87b6042c2c146dfa15e46ec1ac43bf91e223e441b890a85872e045ac840f077e1492119c5db21320b0c3bf82328db7178c33c46d78ace1752363c64b2262401c2c380550f290436086919c8d8b045c7b98582863f0c7c08546b990760cd235ac0b707c6388234fc45b1c511a5e43f8101155d1a1e556810110f918ce319864b0e451a1608088e48d07253408088208b73084485e44f189ca13c446741cf8c7a152c3fb867c80d70bd41bb81cf00d50e9e109857884d713c479441e384d6454202ed10b03c601720d4c0b9035101c603885b881ab3e641d340cd81aa0334671467f8c2a39ca336c02b1ce913e61e4837d89f20df202cc52d00b1106e044820e87630ec47b0423da04e08f217bc67308350176170805c856b0bdc15a41ef83de0cfa334c34100d516261bb85888b6316c481d4653801a0e121bec7f106f9026636d91ed0131193e1b1837084a30d9412846458bb614848044639817a3d9a085c623021644ea0ffc6230c3a07fa319d03b215e18ca31bc5e30ace0e7a2c4c341006903ae07585888c67414419a45758aea1502310c35b06ee0e92306c5010c190ede1db82748c270f347944607a386257a22fc0bb08bd180656c845b15dd17fe1378f008bfb295422d8a428bdb28244fa84e513f917264a6895909ca25922e0c49d11cd16fe8788aaa8b7702244ac45b9a0ea2a8a2d9cacd15d6139455745ad95ca21e40e08a50865b0cb448088f109ca23922d3c3f70471166e439885d09ca219a2c9c2cf1ced150e55f827a88672a4c55683f714c102de21980b68a7f2b1c55587fb15c914de5658aad09ca2ba227ac3bb0f11065e661819689e726dc51d411b9b82046a137c0b904de3702277ca8708b629da274c3591b820e2225ed08d0be5109642483d31099106605e914686e3198488c4105820a0dc44ba89d8821b342421d8c491a010396072842508323b4c20f8ece81cb03940868ed108423b3220cc42b08323b7a226ccf31d8a108c75f443d8fb60a6a219c3cf079a2aaa0d3c661034d10c624e8124885b2c3438f404b886610b421e8431086e33da01cc0390096363a219c42d089a10cc2158d0a889b33ec21c8ed2886b0f44795442d889a10d4216842f1a1d10d668384351de112062408cc6896312c42c885931d4d12c6720858f1c9912b62368d62890339042118e44889b3b5c768843b19f10ffe7488dad061e39221e1c28920dd0ef61ff83c2871719141de42d585aa0e2c8978ce2877b33a475784231d490e7e13085d487173e4c20b8cde870f02f47ee42518cc214ac128437d8a5a134c3c5844d0bfa3da21bdd06b0dae1b4219cc3c908e90cae00a8384835f11740264113821e044c1e34121929e06ba089c2fb04d6048408d410b8226042c367430d881e0efc26542c78cc61ba2131c0d50d0508de2b8869e841314bc25e40f1865603c2012c423004906c616781b083db034458a409f849a027a0eec3bd09e61ad20e9c5dd047506be2588a20830f03e405a412787b63e4207dc501099a140413183c6815b)) (q (ReplayFast.packedGroup 6 0xcc06581459efa2e1208fc11f1c7e01bc71e82b90012391c72480d91c82018472281a5039a390c041800301a6151c590817d18e901d60698e4480df002472380251b0239142a3806f0eae331a037c0091c8e39140018e49072a350c3468e4d001e151c0378e41039a390c1d98e4b20ce3f3c387814480df000c3468e4d03760734721848b00de02fc15282bf1c6a098c38884670e2a38fc2f483b5088a2e62007ce47082a10ac20f8e3f16de3902004ce4905a201d40048395001e1202037c1cd00062bd40dd86a121a9003e3f98d42801300946c08e490782331c01980cb00de1a4434a82f305a239041ca8d43009e003c6d281a3036a0022007ce4905e60e546a1804f00ea00141688e41039a390c23f83b3004a36041e08cc70066032c03786911f4e0ff4320869500c2138c0418bf317ea06e4004800f034a38f4077906106660eec01681eb1fc61a02004c1cd1c8611fc030808300061c741528009017e38d42478e4d0e8e425c71943c185e601d4001920e80eb0bcc20a81cd1c860b4472083b308fe01840128d81000611247228cc71c96034c019806f00ea1a447d383fd09621a3471e81a515f638cc1d1c1b500310bce71f811f839a047a168c1cd1c8635cc86742ab872a350a0f6c7c707da25b20e6cd931c91063e804853d1bf5047e2168e4481b311145b740d7946a16dc51940378d920b440e640139f4e3ee41fd8013023d00967228e49004a38fc01b80d9090a350a01bce451c92009471f848501ad00967228037004903660018ba481af063c6a14009800600241558e4d0d1a38f203accc70d2a01d2012c003004901d606180751a8633145d18cba806f39140c78430804b2e94218400f834a068c71e80f11b49000e72280251c8211ec1ca8d43006e391c06b8cc701b2371c06d8e351c920e8c05883c1170a000c0f68e3d17a2481400741ed80b607b417943c19c8a0094720847b072a350c01b8e4701ae331c06c8dc70d361c4c3e74025804a38fc06b8cc7072a350c06d8e351c920e8c1da8b8f0b1a392c66283c10d321b5425f4025806e035c1ca8d431c8a0f2401284671c8611543764395892e392206bce4501ae350c1ca849c8a6f1c4c0a2449d88da38fa01bce49006e350c24bce4508d2390c23687d51c7d121623487d51c8500de1d180d701b6331c71a84851c8a392424e8e4101ae03646e380db1c6a11ec1d180c101621a6434d86f30e26125c2a28cc51322003c71e402581ae331c01b8e41075e036c7228cc5004a17e42f08cbe893b39241d18e451ae638fc725849d1a86035c06d8cc7198a38d4627869908ce1b547218b590b1a12fe00a85ca893b39246b98e3f08da3912242c3c11c950e8e72280b1082a0e8c723842b083e38fc59d8e4087470e8c058848518ee38fa242ce45085e331c06b843188da350a216c4671c850e8e72284811c82105c71f839581ae350c72280b108d2351c721432583e63f62179c70b0f9d03260648a53064a21f41798aad06ee461c574434d83820e5c2c98fda85e703241a68a53064a21f41798a0f06ee2ba40e085dd07462bb486d89d305ea0e5457883c39df6097c64784690a990e8e1bb83a304662a121d1cae909260324529832510fa3cc4574437783ee0d3648480c914a60c9443e896f05a608348d24325864a2b7488e851715e10c96179816b141d019e7f5820707222d3c167825f00cd07de2ee80c914a60c941b385d30bc20d34331835d04762ab41b589d305ea2bc41ac825f142e2bb4316907d03ed0d3619280c91c250c960648a530bba3a12179c0c9069e294a0ffc36109ed0496134829e81930284064410b82160132064c96f0192274c42989088193049450780c903b20d041b183ab059e0b844b789090e5a2bc2064c1ff12de049450782ed019107fe0928a0f00bb0bb41a0805d006a097c1b3834c83ef069c56e41258682049209ace2d0ba9049681d837706b642bc35c8669207642bc31083c306b60ddc17983351212076409c81350c6633947e885368193404c484409d86d6226a01cc32b0192157401c8125090a07dc2ab86710aba02742fd83a31e1907de37c8137885a012a04ec6f90aae19d4338855d207a1cf42fd8f3b1e1a04dc30d8649097a001404e8d9b09d20e2419241258cde03240fb8573016e00e410385570a5e04940ff8c070d2d0fbe41a8101135d04960ff81250c0615ea0ffd085155d07de33780c90aae149c29781f703fe0f2489883ef08621a1c49786968863482401c43ef953a0f3453b41ff8072155c293852f0cde07fc54e886d077f040490441ff8cde00e406485570a5e157490481ff093a145c34b41ff8a5e079c04d81bd0bc2217434b845b072624bc8718841235e1a1c4d7894d226229cc10d856e83ef02dc0fb40398192155c293852f0cde07fc01c80b7077e07de43c8ad9155612740fb43bf8cde155c29780c903fe00e41df852707de170c10886b487df239440a88f9020210c21dfca8311ae214453082110b9d00e6064866f07c6155c293852f0cea19c42ae85e10df240f439e85fb1e763c3430d8649074604dc84d814d097a012c0028d9b02860e244e484010dfa13a414583bf162e00e21dfc03922d208441df89830242131c50e43bfa1c626542e78826864b1bf420041ff8aae19c47f2866f0192155c293852f0ce2401c2fd8f910792) (q (ReplayFast.packedGroup 6 0x3d6c0dc417593d6093c2c681d50bb605d44f589f7097a0fdc75283451fbe25e20bac1f7040e08e40ea85db02ea0d946ef858b04df1dec027837483ef05d40a289eb03ee139c4fb424f8b7a22c20fbc175028a20e408081f6847347d449141f782ea05144f583cd02ea13040a2417582ea05e650489eb116217141c2417583aa176c3bf8f5b02f205d20eac9eb14060f3c45885c30af905d60ea8a0302ea22c20eaca0512f2176c1d889eb0d8a27dc1fb88b11c7608e20dcc6f9034f176c89880e308860ed40bcc09919b505d67e3897882730cac504412d8b76219a08bc21111f100a628e8efa804b04e40128527180600942ed812d022e149c0ba862d02f200a400f877f038e1dec2d58f7082f3009429385db025a045c292853502722a6c803913100aa379c1f241178bb6424c08b4177929a1a0c8c841758c5a176c01281a704a20d8c0ba81770d8e19120bbc17702ea009431685db034e0d8c12886610be6402415a8ec31f5105de2ed80250a4e04e4601812c82eb00942ed85270272156c29a83270abe18b47cd81a706c60e0c19585f3207a17ec54d8b1b200e44c419282071ae64414323834913261c94390412d89523f1208bc0250a4e04e47b6855a81e301042fa40d99bda35ec6df8e3102fe068c5ba84dd1cb900960ba8c890c5a009430a85db0c2e16140ba84fd049e160c79182df043a0fb4078826f0a120d2430d8fc51d860f941da83c91fd2138c0fb80d91bd62a744978aae81eb176c30b90ca81e305d427e8509049e176c01286170b0a160c79382c30272013464282f2804b093c2ed817509fa00942c182df1e4609bc0ba824f0bb6009407880f509fa3f1428482c303aa3e8c3168629062e0d2207ac17509fa093c2ed80250b063c9c0788fe9015214240268fc50c5a18a41a482f502f103c62ed80250b0605d427e824f05be0f941da8f271e463fa42c28fc50a120b0c09c862d01e202a4314804d190a055410e80f505ea05d4284824f009a176c2c184fd05be0f941da8585040e3fa416185fb071602547a780150ddd03d631682ff025a00842d581a91e8d03c62ed80250b0605d427e824f0b0a3f14284824f1e4e0b0c09c862d037232142e8815501e218a2012c17509fa093c2ed861d0ada00943bd80f50a5e166410e40f58ad215b42ed84dd049e05d430e8025058603d409c905102aa09bc27e877b0c5a18945ec81170a120d2410e91c106ce06cc0bb85ab1e8e0ef42f080050c7a19ea137c4fd0bb6472c3bd40f5849e15a408b80f5065605d40a580f909fa093c28484e3126e12ec54e8aaf0866116c74e4051879a3caa012c139058605d428486250ada006c01285db0b16086c028856909ba06e4828817902aa09bc1aa835b237d06e6127804c804b05d4284824f009a0154027801b0ada18942ed81b9066229240128178837305d42b5824f09fa38dc161813903720bce82881548373093c0ba84fd003615a42ed8fc50a12075409c862d027e156c2fd83490c3a07bc0d9914281b3205443f886d10a206e42de80d885bf47942c2417583aa05d2161c24f03aa04e42ed862d058616147c8861d0c4a185c024855917b10b0e16f824f83aa04e4615424d849e325210bcd411a96093464d41e585ea1bda0eace1b036a414a09cc1390bb618b40ea85550bf640f410b8f3d051e16ac33b901903c9085e2ed81d50bf615542a9862d073a0e840f2c723015107562ed821702eb176c01c85f28273176c09c85091fc904e62ed85f30666079c0ea81e5037a0bcc01c8507029e054409c84fd200e176c316832b1bbe0ddc1bc85ab230211dc0ba85d100060cd4893822f05850de65da8ddf0656401c8c0824b0dcd0cce2ed821685b31bc416c431b9aee2a442e642f38aaa154401c42d195ce2bba02dc05b11950ae62718f3b1bad0696845888104262292069c39f17bd00c631e849b09ca152c72985490cf219f40d280d308fa0ae401884de8583246c1f142ab817602c434442a5817602c405e86b684c7113421d8eb9085233b20edc22f0005073602a83e709fe48620dcc86707ee21420bac8cb237a22e20accd7f1b0e093465040cb8c4615fc268407180e216ca049c0cb1b6a024a0a2c0931eb6032a08fd0e519b6038c02a8b328197269c46e80cb1f8e2a7a065c0cb040e047a065c093019625142ee89a711ba336c6fd8f91154238ec30b8f4914b23dcc2d38a8a823f3f7c4d340d988b63b62065c8dd0196214c4d340cb9eb6024e1958aa480eb1a4c804406f9202292c57589650eb6282202dc90103223d1440a40438da243da019c4411de900962cf837902e9006689a8e92801f02bc16091fc80130d5c8e740039c8a073472180031b8e11a42338d431c7e013c18d4003839a390c00184791c89000e0048e49001e047c726806f1c7a069472481cd1c86020c0128d810006006466380330196016c1d181da8033047c726806f1c7a002472481bd004a000c03a80930086076c00c81b902b1024e72481cd1c8601847208e4501b24332021ce49023e3934247806f1c7a06940048e47039a390c04180030d621bcc1ca8d43008605140be809304ee06d405f82c10c3e38d20a2c1a5039a390c041871d0d922cfc722411f823e0aaa02dc05b0289047e0048e49023e003e0078e44823f01bc71e82b9034a07347218083004a360408f8cc700b6) (ReplayFast.packedGroup 6 0x214c3b5407f8132020c03f80811e061dba040c07f0106024c01287711e321d9c7e3874a80ff026404080a9037a07043af809900fe379c7c287588153026403f8182813302a4028873501061cc4397808180fe0204169820d0501020e0c9808302320262041c09302321f64012808301023c4c6ba87df0e8a144432390d90f89064e08c80a90106064c28a874083273c0c08c8051010614543cf418b9eb6024a08cc051010204640c5879306a21e8a0c5c11901060204669818b191e1e3a0c5c11919a601443c6818b004a3c0c09c418b81520144040873306a21cd208cc11906ba062c04980a91a6e01fc72785270a521d0c7c28144831702a4781873f0bba32f208cc35d0152014403f87350bba452c7c2879a812702a43a480510f52024c78187ee815302a408c80a919a605ac3cb418782d206ba054c051041202a40c8828d0326061c0c5834501060204733912b06d23a320c5c1930c92061c054808300fe02043b4819506ce0d146ad8e6703161dd46ec8337071e08048f48e7a832b020c0408195205a44ac73282d30ea1065604183451d19064e0c3808300fe0e141c182f304ea1df41b58d65032606540418081224e1e3c647879284eb09d4179c78d1fee1e02146ccd30f19061e35e8081030e334c3c6828d07061df41b58e6e851b0d14735427581020d420c3c0a90c5601fc7fd87751e0e41dc29186fb0c8e2d643a28187015241dc2958ffb051a064c59640a9815201fc041827505e635b213ac27500fe02a404082f31aa109d613a838b20ed0bce1c5853884eb0e2c29c82f3010601fc6b680a9832a02a47fc41879a9235f42ca8d6881533dbc3308663030e002413a80a9017a11820c3c083010230542438c1a80a301440c383958a121faa0c3c0510127024c78987fc812700943fa40518126014408cc7e501061452028c1190fd6140c3e0850b0f5e01443e641198fd6140c04185111df21efa04cc0830fba3be43e8409380fe061c31587eb0132140c04981190c9e3e143a1409981321fac315839502323e24327839d0a161cfc0288738873b14ac294873a872b0d6c3f584e30232452c3f48347039e1efa04cc0830102334c3c98c8f0f1e36d43be863f2072026436d8744830f061c6698796830f061c0b58748830f01fc1ce87791f0a1f2c0c28395030d0e763f480110f950e561e4808310810e2e29586611ff10e1633184b2870326848908a1e86f3206436643779dd635e42348ef086eb19c421e8671076e3f2a12dca550bfa45ca0f1c1e30321093625184c6842f085c1268c9304aa34d2126c25b04990d5624587288687103c7b990fc860b0844182432584220c9219cc71f1ee6012a19ac2c903b50cce1b08e4e86630d8c48942c9859232c41d24327820220ba192c20d12a5067e298854d0a9206f4271819f0c22021419c43179b2a338a17fc4eb0a910bce3318ff903f214ac53a42a78ac60e9a14dc66d081d0a2e1c88feb059e081c8f9829a8497176c65e4039807212da11ec5710e31081631385fe83ef192c11e409d83ee06ec261820511a223342788005013a22bc0fb81bb049647ec45d424b86c60d1c0e7420583ee08240dd409d800a08147ff81f706be06ec1b3809d122622ea102cf5b037507de0dd81f71eb6226a0fbc1f7224222ea0fbc005100a08144668101231607da102c1f7037612d410241f78fd606ee19588d68133176c04c40f181c6176c0788099000a26744cf85e3197d03c619589a081c7038c4cd81bb0e01038e07880e3143503c689080f114b61ed40fb8a79006200120fbd1211336194c78c8a8281e303c450d824b0ca617c454140f1837624e437a80e381c627b403580f0837706ec4cd863f03ee286c33c85e115b5092e890899a83ef06ec4cd836b0c7e177433d9003072106ee07189ed05ea0d740dd8a7f0c762a042f18567209e19ea0ddc92b0ca62a0a071c0e3069e286a071c0f11fd6038c6da820705c20cc41d688d30fe6327c1a3824a81e30cac54140e3960a24e2045cc97050500662ef808b00320266898900701c60ed404c408b82723d2430b828a803300644e380a1148e04e42ef919b0bea0b3c80240198bbe12f4078808b003205140dd86410c8626c20ddc1390bbe12f40dd81f70ac20a2e8bf8dfa83ef07dc11cc2a711d107de24d875c837704e40dd88a30b4216f477240198272028400c834922fe0ea2078c139011603c40ddc99911a20a9c53d40f18bbe028400c80f10116015c1318153241e0392078cafd03760e042fa408b8142177c045910d221e086c2b58367032e093c1ae86cc8117022c1da80d9a436386a045c0a100320d241b3801914e609142ef862d032e16ac0458dfb1fca189409f850b02a6052c0a883f5068607dc078836b114626642de8cb71b3a344414580d883ef271c1b58a468117065c1ae83c906ce177c10d824f07ea1b3430d83d707b2051415c8deb032e022c79484f304422182078c8c3131628642d38a30803329cc12285df00060cac0fb8f0d0cb2186c30b8dfb0b06081c11c80f10032065c161c3f5049f0a242fd40f1870610641ae811d01e1006600c8fdf138d08e622186c483ef38644e541d58bbe17ea0bcc567217505d626283e28217176c085412586ba0b74092413982f225e409c8175207244844ee417982ea194c0518a0882eb05e40ea8175140a))))) (q (q (q (ReplayFast.packedGroup 6 0x37f45c98321009a143408a827080ff0dfc2ef82df0b0a0d7433180a1004a18b4237807f02ce03dc07780e90a76086417190f905220a7a03fc5df049e161203ac2f50bbe013c161858480430d745398021048a0bd436f40218bbe0b7c6d1835d14e601d483c8c9f06b21b341da802080eb177c16f8da314e615ba004c00905b601fc0b7807480ff020c02780252132078a004c083009e368c1eb90990bbe0b7c1ae8a73014202440048419152a104c63a8125071205bc355807f02390026027909908ba05c403f804f0122177c0278585040e426401280a1032a080c29982f506ce368c16f81f906ba198c539862d0012029c1678041012a30340fe8491002a110c1bb40a7a3da13da048cda307ae02062ef82df0b0a0d74366828903a9013e2ef862501020fd4127861701020244331862d0ad2188c31283f504d2013c0e2832b08ba05c40f280e901de0284093807f06920ffc1f78d8a809f18942b480810122028430b856b0cc618b431183f504d20714195804f1eb6196479d81530bbe093c2c581510296140c13b877b041200bc04c80ab042e029c0ac817f0225026612580f301863a1c404404f8142103c53980250bbe15cc04c821b0b1601241f0804f0a1a375c77a8d0d07e20c6a04cc0c9081e1aa419f83490132388c1c040918c4a02041fa826906ba15a42b586170c46198c53980a10bbe18b413b817d0d86059c017821b0122117418f858b038a0a8c02682c100923d6c0c6811b0227044c052836b01e5044e08980ab045a085a08dc2cf01420e440538113849622fa040c0a1047e1064058835d0ad6177c7ad8113010205c41ab846f054231d42c54113809a020e0b3845c810318b42d58025010208cc29940818c2e198c31685690c4608fc05e81c5014210647ad85ab016215ac01285df0e0a044c271850d098a3e440408b5f0105044e05d80a1016200940f4862d0b5610642b585df023617d404f815f022614ca08dc6170cc618b42b48623017a071405d80a1016200940f484191eb615ac312835d0bbe17ec04f815f026e044c08d809d1bae093c1f841fd81920e4412d411d823a0dfc19581fd010508fe2b485df153508f60da86888443138c0618deb0496202210ccffd03d20552104d19f18e902060ea828f0bbe1dfc11988711ffa08642f080a1004a18b423783c71a6e374c6068cd5098a0ef400291250101080e01285cf03b9078e31685330b5506c62f09125040e166c10383bf223d01ae086806b146a3d6c89089b480d723b4050806b20262552035c10d05d60bb44da806b13f1043619580c8819f14f406785db0d8a043415284508233081c7ef88a680ab076c1e485db013e06dc012805511320b1c1af822109d2186c79d84e30186170425c405583b6015445b85db013e06dc71d817d0ae6046437e835f044213a48a8861b043a3cec13b80f11dba08bc6a48977199d04662ed809f0b7a1ab40d885db013e0464012852b0a7204320edc5db013e06dc08c85830c3a18940d8867506b20ef437e41b7823206dc131809c836f176c71d8025036e14ac29c8702836f1abc0d8c5db0b3214820cac2f5032a059c22e8f5b009906560128145032606541b383f504be06c40e08397059e07520d8c85b10b2178c36b41958726070442d90a710b101fe1ae866300fe393a0c9c19314520ac440b4193917a064c1958a2c8327431c0c9892910a60d144c241938bba32f4510409986920262079c24b113d03ae2d38f291425033e4ce884f1d0e2972061c24b11b1027e29e92110b15014631680ea80630144018408b80a23e9202dc0510695010e028909c80470144340400d8ad2443c32590070806174400683d707be1acc7618581047a03dc276400d880e010c325862d0ad20034221865d200e100c2e883d707be1acc76180f30d4608dc0118337059a45ac0db80bf06ce000c1ed84f508de0f2410384150ae616341848025053a171c8d4871702d6016c7d5817704a6022a021c5691bf615a40218163001608f40c9844e808715a40218443221d010e0218c410c9615a431685a30736111c898858d088a33a420a80430b46000c1848eaf019e027c70b83db1d6619742b4802508120cb478b8cc51cda2e8c64b8d631f561a4406140438ad2192c2d48b79046e08fc757840522c2065422184450085065675484671d35010e2b485a9188218b422a83df00861a8c079c0f30789064e2c082b518823b0c07b86a2831719cc2c290070ada1372098c3d304220c14302857a8133026406441198822423425e80bd0162289a076cad31232290a06eca730bb6080c87382dd0be903064de8ad503b623d203bc1e30d8501861af80ec806f35340d8827d1c05004e00987f30dda3d3a009cea503163abc23d80dd1bba037c74080c10fe601dc0308eb30a8e107c04e8119026236bc26c82c50346004c01b41199bba358c6c6819318ba14dc353406180a2062c03b8eaf08f6018406e8ddd01be3a0406087f31ac604f40a48daf1b1a068c75a81930232318462e838d071e0c2434e8e930e3a2bf41568eb683273a046b1827704fe434481f8e1683173abc9078e9b0fe612b208cc7f30292358c84382971b1902a657088fb045e271204cc9b903b623c2049c5b7202d020e72f80c8810329dc41b8a8680ff00942994051865601fc028875300fe01440c587810106) (ReplayFast.packedGroup 6 0x16fa007c415001e0cac03080df01c2114c172806906120004316862b043e0e7c0398b03176e052c09f804e80c30cac030832b001e18ac3aa806500020b9c5da9059042a3014064406580020192007c32b001e0186316862b00020e7c10f82e50cd608f45f5400f801e036c8b0862d0c56000410f839f17ce2f942348b40801f01843aa860f0c1602fc007866b153501ce316862b043e034a034c0010eaa18ac1a4862d043e2f7c38681a512c60dac61440658c5a18ac2414061891a0c2a02bc42f18b5013e5c480fd16c900160278cbd000901562c6833480a3198c0308190809f19cc3388665009e014404e80570dc615cc10f80550ce619c4332804f0c5607ec1838feb0b6e03e47e383010c0a15ec1e483d300d201941738c0d00e60a1c8d2846d08d6389c2308cd713ce05ac212407380ae19cc338804f121a24cc49d891f046e290405980b503220812034c3d30792015c02a809d04ba01a449982d3032501a602b86e30ae6087c338804f148202cc26980b50c3214e432c815319810196703867108ce11b42fc8e05050e122466b893280ab019433986710cca013c04e806900e6393c49d805510a62672039c6730ce2199402785b700a101a67b2804e80cb013c00680e30ce2199419986e3043e0d1c70b40578ce6013c33286711c9d01566da804e80a3246c071404f8656013c277804f14ee3be4002404f80a205ac027893f00aa038c10986ee80ab0134028c0511342013c175893f202606ea028c851009e24fc04e820d00a2287c377804f127e044481d4051809e24fc04e820d0dc22142027c04f00a2013437580e280a3013c42889f105da42e4530834f0022287a027c0a1009e29f40b58851143e07041158de522c62b5c530404f800a198c2ee835d0476298424d802501c6013c05b9167232605ac36e404f8cc617741ae823b14c23a5453b4041801a2a32009c153002500de0c984e5147100866a680370676354a006c021103e003481c834701ea1962010cf5b001a40240dc8ff0801b0024028861d001a008402085df0b1629cc1b2806904dd01060288617004201042ef9009013e0034539856909ba3cec2818f5b014a0262010c0510c2e3d22006c0510ad215ac2bf800d01b23c12006c051001a40242bf80dd0bbe386c2b480a1035211dc7ad81da801b014430e8617001a402414791271e7600942818532801b014430e85df0ad2188c050862d0ae609440109127001217ec02a857f001a386c621804f02da1a4c31c848d03de3c1404f83bd1fee03c202aca730bbe162c38483748043014431186750042149402885690bbe386c81e84890bdd01462ef858505763d6c012805500a2002405085df1b46006453980651e920f5c1c1864709ba386c2f0921b00822a6c0ae80730892015a039cf4908a6195404c800319ce095475a40659e4e047c70d81a902e501562ef80550cfe0ada02acda30762063c2ef914b001229cc0508025098a132437c8f3b0686137429c864907061c7c04e86fd0e05014600480251b463d6c2ef81c30142006429c838300aa1be4786805107ae386c2f0921b08a6053402bcd33197e0412028c6f900a101567ad850b034e01460c780a10706177c2c280dd0bf60b7402a819b036d013e2b58a730bbe11bc01687090b15006600480251eb60062006c0090656002c01281390142386c80485e1059e00341c8839703823d6c1fc400d997e2762005c009009e177c005800d00a23fac1038cd10b16189430b83e10d9e04a4808835306ce097c19f818b087901464fe9175197d003600480a10016032431d800d22ea19e2006d001069e026a005c04f0012177c2b49131200e192c00581630b52161c22185eb204e06c42b484090d7e041a005c0a10bbe29cc0048041009e00343258569081244c43168319063a002c16d90271c1201440c3913f09ea058404740518012013c32980250082401c103913103622de41488c7707e63fac2f6400b801a0c8c18c9007001615a4103864b0ca60094316804d0dde3e8c0fb850d1bae01440ab8a9102ba06b2006c56905be192c8039131004a00342c3804d00161744006864b0ad218b40fb850d1bae01440ad84af0159013e050800906920cac020838313263a42020c1b5004a177c15585408043028401285df0042401c54d80bb054a15d2010c5df057500260048041009e189417e845d0041013e1ae8a73004a018c245848f06521b7a020c0250012010402785af091e018a027c009004a015c2ef8a9b01761a22020c02503ad00261ae80a10bbe013c2c28da30012008403285870c36191c3258041076a102c43880bd0bf20a2427440418692000c19585af0bc217ac0208eb500e6094c73f40739156438c4654065809e00240108da30792177c2c2835d0142009413b86c500ea0cac03f80810efe020c127818f0bf60d6416e88b70c36418432c8f3b0572052c0a8807300ca01541108e5d045e1692032c8b7019e06dc03285a480e722dc0398119019e05f40db8cb3012202546a48ac5199d025612a8c99195237d465040919caa09546804073916e009419580830ae6015411085bd000a03c411780eb012237246c18cc900e63512048c6410b1e42d2041c3490a1a375c75080c880ff028403a84192372386a03ac009009e368c2ef85850cc6009431682f500ea01fc3bf83b90776)) (q (ReplayFast.packedGroup 6 0xcac4a6412586562592090c32b1261047e1958970823b0cac4e5411b8656284208cc32b1249045e1958980822b0cac4fa411386562472088c32b108d0426195883c820f0cac45c41058656256207ec32b11e103de195889481eb0cac46540f3865622aa078c32b10cd03be195883481db0cac47240eb86562172071c32b155e173c43f40e18a4e01a206dc0a1065625c407080170426036c7f58a1081c30cac1258acc81b70cac06d8aeb004a0cac07080dd002e25c406d8aeb01c60014232832b155e1a5c09840e3879e170c77340e18656005c06d8aeb0b3a14bc22b84e30abd0376195890a81b70cac4b88545032221fc06d903b04be242c106828481b70cac4ea890b0656214c4b840d98b6a001206bc32b004a0f4c00b40d382d20052064c4a90029019633182f500c9030e24f81010d75012e0258004818303e405ac0b5002902de2928014813f14143f54017816e030400b809f141a035c7fb89d0818321e40608aab0202027c06140c1816e005c19e8a50816f27045638ae5013e2834176843f079600c40028aab0a5212a42808956813f027c4e04017802e2702051c2251fb5027e0518879016e027c55581010a7d027e05b8ae5013e140456380a5887e001204fc5290952005c52886611fa21d3c07c810906b642fc18189d105d2027c05240b7802e294419e80a310f202dc293801703e2294205bcaab016e464a052c2d10191005e060838d014621e457285ad0a96138c00b8fd101f23792051c0a3014a030452840a5814a028e05180d303222832051c17d014503462498004814b0e3405280d712d627444298906814b0e3406b89d105d609dc0f0852f0a8a05f405285dd0f0a0b8405183670bae180431f8c23179a034418a831303460aa416c81ca81af294406b8a5103c2034c3348a0c81af07841a0910a81a72bbc8f0896a819f05ac00a40c3a0022832060c9070a4e0304034896b05961b840b5887881830d3c50640a3855e177405140bf879a0012059c3cf000902b62828005003e2d4c1de40a7946e02b451980a7117e035c0fd40a78aca02ac32380b3014e15ea059c3d3079e064c7b08004815b0034055c32b1471029e10888be800300040f640a580020922051c00106e1027e000837a813b0004097409980020fb204ac00103310246000832e811f00048764083800243da03fc0010ced0196000862880ab40bc0f98c9f0482087405781fe8053401413c9100802b0154006807f002a28f400a807f005201940c940298106005403f898900aa00a42818f950df212642638a3e80cb01fc00a8a2f00ca10d4002407f80aa00a41b1807f103e244c48a8a8880ff019400283cd096a01540148363010607641a383ab00fe0f8c17090c7043e0b24060894b1c15021616a8004810701546da80151182020c51f8065000a015478c834500fe28f41088a2f0a720fdc751829b1c29020e495805480cb01fc02a90390106019400a898900aa00a42858f490df2186451f8f950242131a041c0a300a9019600a8055207228f200ad12100aa3d6c00a406187a6020200ac01500aa2284108802901020f241e9854f13490056890801500c2015200cc3690515005600a8f1900a90056032801900fe020c02a801509d617c43098a96810701543248f49000901fe0068054803301544ad8019159d019602a800d11ea08340148feb00ca0d7c17a820d05a61d841c840558656015456c811700aa2b6403f83cf0103477c2bd407f95be015456c8565000a00a41838c070af603e454e83c90a02184203ac3c9079e0df4002405580aa0024500805500520284521806786d2019a02ac0010052176c7848a0100aa4834064405592be280431b8ade805300a4012832b00ea2b6478c80610a121be456a86432346015203ac02900aa0cac03a88f91e3244844504075865601d44368211005201fc0028adf0b9e159454e84f90af501fe2e181fa80eb01540148f190a121be40499121137d0156195802900aa290c78c8989004a28f47e388c080e70f440024069800216aa014c06900520034039886b00ea44844de4075801a2b3c2f88a971cb20052039c0291eb601cc4168fc7101501ce014806900e604048208f451292456428188a10df2024c4df407380d242fc6f289ba80d3015441f8a3b00d2064c08087fb145d01a602a8029001a28f42f888c11f8e2622014c05500520cac521402980520cac569402980520cac436806914020154004807312bd00a6195886d00aa2b6456f80ed059e01a4500860710da3d141b381c1078600a2039d1c301d901a619591fb157100a61fa82e900520c0202ec1c122c610dc2a6405580d20174329805480d336d402a4065801a27fa02ec06500aa01a402e8a0080d301942c4805480cb015428c8a0112be405447c4055865601544e180a112be214c47c40558fd61424006806500aa01a45598e5910d501a640f800d152d015640f83472072001403489a5218e2a642da82a712860d8402a88da80d3019481c80050fd6138c1e88deb04d6217a032c81f10d226ec743814480c300344de4015801a2aca000c00105f1003e19389a880030004317800f0c5618b41f1821f002a02140a0805786560e7a00ac00f000a00546418b5b0fe60744597826500ad005600780050c5a18ac00a839f16822f9c3f98512809f0cac05b4017802e) (q (ReplayFast.packedGroup 6 0x5c039920b023501be04b802500dd028e04b83c901463fac069c1cb02d9028e1038f9100ad01b61e4813501a6035c0d7806d038a1fec082406d814601b20e5d1710061035e06b80d2835f057c09286510b9e005c1038f9081a704d409480eb03520514076802501a6005a0d4c1c1204a03b209ac009026a067e1a78114826b002409a8183013e1fec0b64183a00217740c141358012177409a9001030704041b481a9051504d604f8139004a005c18381078422041a069c1290326106c075400b8016034c0d740efa24204da051c1010145038606481530a0207c426583d501d1021e10691a510a603ba034d0bf02dd006600c819f03c6338a00cc1ed19d100260048017012e038403480110032057c8ca81448033025c00c811101d601b68908037806203c200cc0170032029c02c856522420704036854d230e070409b82f507ea097c0c184690bb1006665f85e100323f0c01b4019a2c61c1c0c9401181c201a404b80c902a600640088111010e03e426684e30a0203442a44069826a01a2070c06d03960bd407083f48397016404b81d30396370c28b41d380b20d7433181d3106e006405341cb8386448404d418b927a062c30441c995ce04320dace8903ae3a2a0b2c01721d60162074c0e9038e117c3c84161837207da0adc02705f607d46e08f7e81f7089c1008272815b0344092409f8212040408a409d8a2e016204bc097019d017602e903a812f34fc02c409181d23dfa027c09101f5005624c851701910006000833d002a027c04e81c3009e025a003c0071fd5027600a81e70a0e000407c83410cd2310c8614097814202360f480ec809f0cf40008015013e006c0f3804f0cd2070c05088530389013e080833d0002005404f801b0142071480a81088047008c34e401b8396058200ac025072a028410f8001067a071402b801707c6013c70591970682070a003c129041a03b2000c36301f205940f08d0500020eac0038015011a1a3479f401581f205940508d05012e02c400a81b5039100561b180f902ca02840f08d0500020eac003809706823dea000c1b501420594172800103be3daa000c25909c606d4345801505ca009405081650002305c04b801b02b60274056801683fb054c05b41f9a1be04920fbc0f721be05820f9c211010107c60648153099907be0f780d9033222920f7c8a702f627320f6c1d51d5d07a6429812883cb05ac8b14005882e00120f1c4210009076e20f800483af107400241d5884600120dfc427000906de2178004833f10a400241998b7a00120bdc5c3000905ce21c800482e30fdc002416b89d600120b4c50f08c5056e287817a802b14d400a415982e200520abc52b0029054e2948014826b149c00a410b8cc20052062c00d021501962b4864b00c9022e363818d062219e2043c5dd00da0d74181830705e20bbc30282e9040e0fd41a6825f00b205cc0c08185026a17640df80c5010e17942f384590115052e0ae81c1024105060358889054e23aa08fc00d11d22aec888813881cb112c0728004823704e44468fea80170034005411786720012087c2ed05d6045a079c0d102bd037606e814481c7084407a40e18012005c02ec05d00b103760c98f4501d502ae2f585f880db01b4167836701420e447ff80aa81b703cc08383cb01f901762b2825f216d00f617f80048023006402c8163002200f400a401980e2005c00c816901b612a42948a41042204ba00cc07100b2005c00c838d0aca0374002843f00b9037602c8071002e00642b2850101c2005406e8517003a007c1ee84990c19038602c8fd10fe203e41e490851bca075202ec0ab02d203c402e857681bb01641ae8015007a036c05580f1216e44847a2825f02de0d9c8aa837881b7005404cc83700b100f641b816880330164038801701420d942ee809901b600f42988019027220dc00a84a91482043c13682110372067a01ec56502e6058c0b3863d197e40041768feb0cfa179c2f280f9007a18241058373033e129c25284950115036e2ee8059014202640b58837002902661b280ab003205b40b5801503321452038c10b0015016604c80db02b201640ad807100ce046a038c07100b2056c29880690131016606d8159013201c41a7811b00b2036c0ac81410296070465f918f072d026606d815902a6056c08f80dd0296070404c40dd81b6056401280170836037204cd02501b901c6071811f01b605640eb8015069e046c0708157013206dc0388dca81c70264071820d01b9026604c8153823e075c00a815302d6046a0a9c0db02b247bc06e409981b605640a981d7002a198404c830902ae052c0188140814707040514153a242054a0ebd0330281075619591d6802f0cac00b41d18656172201bc32b006d002e195800a83970cac342412d865604b2037c32b00dd05de1958176838b0cac34141c386560fba0ddc32b0e3506e619591b6836f0cac34b41b1865645220d6c32b0bd906a619582ae834f0cac4c9409b8656026a0ccc32b23b9065619591ae831b0cac8ba418b865611ca0c3c32b0eed05ce19587a482df0cac4dc416d865627f20b4c32b1581059e19589e482c70cac5254161865620520afc32b10e50576195882082b70cac43f4159865629520abc32b155d054e19589d482970cac575414186562b3209bc32b135d04be19589008253) (ReplayFast.packedGroup 6 0x17cc229848d04f501160d085b7113100a6338921501c9009e0538a451316093452340258df2001a008c0070df219c400d82090cea19c4151801b0022484400a4011800e19d433882a3059e17c4008801b0df210f40a9852d0fd60f5401480bb083217cc90d8f7f000e114c09d85e11e76186c12f8579001a009c87380250066011465f8aba808b285c0fd88fe804b001c2f885790fd600942008d33014e44844d84025800e003437c87eb0092011400387eb0df20092024ccbf014e0dac4d940458b6e40cc0354029800e1be4014403d800e1fac0cb8401023d00a63388a9a804b00a40124037a17e2292014c0070fd600a449788c88053297c57388a8804b229c89088c680433c34003401b800e133c7868f3b0c8e147c00bc147022d00461338017099e01140084017809200560038f3b0c8e045a008c0530095002e00680068013200c1088842800f002c0048071000d002e0058011000e029c0048025018a058c04c801b0149004600480250022005c00d8029000e00dc010801502be0f2404480b501f20612010c007007a008409680f1079203047ed40298022005c00d8007005202d41e48037002e004400d816100da0c1c1699025050e05fc0794037820a05740f281248053002407c8307040e401c01b401b800e054c06480092132049c2b6856b01961a3c014801a802f001c062800880230044086892f00b100460088009013244840b7806509320272008c00b0012001c1a7816d0c7a19e433e81a7031a40a40454009802240cc004804d012e005c08290c102d90136008903300ce002400b8105025a083c07e40098016002402b800b0012019c008809900c50046027804d0016002400380e10021013e003806f009b001c06480111c3a001c06481530022005c026920101f2299400880070cb606f40c0815c809b005c0058067000e03240a9810b002201341b5836f00aa04940c381050296044c65f85010a9a0e5c265805b009e0f241b6810c80ab005c00380c902a62992008c01100d2002c00b8055037501be08582b280d3004402bc0571ffe05b202bc34f00cd004600b8011042602cc0404011800e002c0088097002e06c402b40678016029c033800902ce005c31e867d1fd608440dd4067802e002c0908067012e43040b34067802e002c0888121014e32fc2f0821320964692031c36902d901760b5854a80af002c00381050102023c03a8ef9024a119c0a5854c809b013400580571ffe029a02bc51b1ffe03f2026cfff0209002e003833d0015008601e812d08e900560fc815e8017001c0508037009a019c02b821f002a0084331805900ba01bc00585790192018c034861b0c4a020c374406f8d3e00b2034c35b00c617ac39380ab0d960d641cc8a6280bb1af42384021802a0174087901301b5005602680a100ae005401b805d0c96008416785b100b2469414182610211008601b804d000e028410f801500ce01743258501068204ac010822901f50056003804d002e14c402c805d000e00545324067809a005c037805582f602cc0b2404d806e176c00380a1200e40a4363804d226215a40c7877f05be0174037805518f608742c385f300d218642f58d47011a15e40338cd9059e021a02ec0a1020a092c00380a1002e03dc02b8fc7011e3fac089805d0231023e0a980c9148102360a981c680df03f409781b9007901b610680ac80d30d6c047815b02a5019e02c81690af2116c7764037821a207402c402d819207f2014c1590059006e0a980c901d1002e05c8f4a800f002c050801b012e00a400381148053006c00580a10052042c0ab80ff00b2005c02b8c068053006c04b802900160d0408780a10602081c02b8dfb0ac2062a00dc00b0052006c1a0800b014200dc03487fb011a04da01bc03700160284097812510a6047200dc00b014200a40e283410386214c00d4037804a002c0508036805300a4033820d0016028402b85db197a0412033c06700160284014830700da0714429901306b6070c174822900b2192c0e4406780ce002c1b180971fd604e40b681ad039d01b67f5809e80cf019c014802500160004098801680cf009400580010142005c8bb81288053002c0508029004a00de000806e805303b407e849b001604bc19684bb039e0d8c00d400b8016026c01b806700da0bb47f580a3005204a2051cfeb05da028c794802903a1028e0148104806f002c04d8037012e034c08a40378136002c036803701de464c07881dd1e5100de033800b013601b40bb8037028a06a407540378612464c01b815e80cf002c04d806701460024069c0d30271028e03381830015019e004809b001604540ca806701b9026e00580a3013604a4004819e8137009400b806d0135028e005834f004a005c03680a3004a025c00b80590aca041c2bd40a380da464c0408109042600240bb400b8146059c005801701c63faa005c0a302ce03d480a8121014e016441b800a8147064c0368009014e126c05180250c6a058a051c121002e026e109808080db01b404d81210012028c0c9409b80da026c04b8167202a03d204dc06d04ee064c04d80a70ff6058c012806f80ae0c1a036c06d012e01bc08a836900ce04a428d80ec81af0f2c018406f80da025c03780a38bba0f241e980172262162c086917f00b206340bc800a80df01b404b80a300de)))) (q (q (ReplayFast.packedGroup 6 0x16c00e80331dc6135c6db403389b613546de402f80da126c00c402b804616dc01585e10ba60172015d19700470bac2f180231cc6002c03a4023a242002c037402185d63cb2006c00d0022014c2664001827e000200bc0170001007609980008037051c000400f829a0002006c1430001002600081510049001e890806d00c201a2002d1210011000602090610001000e0ab80988003011401080470002003c003800b00060034002801d003606ac70581a5011a45c4027401b858e019c050801b01650076005803f0041001600585d102fa09dc2ee82b301320f8c0d58cdf003a0674002401d99be17440be86c102aa02546ac400d8006003c000800b0ba205f4010821f0cda09dc2ee82b3014606ac66f800d174600163608d588007000400580030cda0012006c08521f617da002c0210016028c01940038002002c65d8247048a02f40158b31009100060108059000e003c023814f00160f8c0068023028a007405780b101be022c1238411000a000c04e80a9019e0f4c0558000803b008402c8007001e011c0a787f300160f8c011814502fa3ff403e801d005e091400180a907a636a46ea8d591c16068c1098c2480470344006400f8042016400580070172003c85f8023003e040c05a80b71cb226ca011c02109c6008c0268036801f02e4022802109c603e404d800f00460404404880f002701cc794400f80060084038801f001e07bc03980131d363fb465d4071845e4484038409b800e091c12280af013600746f140b9808e008205bd0bf138902d643187fb10dd006e00d8cdc800b3a240028e8a816706d466e40ad80221332055ce891cf20e3c6ea40a78dda2e0405b40a5814e02940b981db19d5029e6768eb9037e3b02052ccef03aa3aea038c06d020201c2013c48b0022104c58e84ab099500060008026801300040044007a06a001a051c1cd000d02860008898813f000420c409d8002065a04dc0010dc902667fc8006812f00040d0408f8002066a046c0010e19022e0008a9481133d2400340879ec2001a041cf3b000d01fe324800680f7191c003407989fe001a03ac001149d01c6000884480df0004462406d8002064a034c0011085019e000838280cb000452240638002293202fc001118d01760008882809713ec00340478a16001a021c6ff000d00fe02c83e2807700f442b4023807a201a00fc03d1051006600080a6801b001c250800d00323a7c2458eac8033007c00680b11ffa0062006c007001a001c01d800300be007c01085031fda19b410f8e97081609dc74f8085075e04f40a487f3029e011c6d58d891aba376c11180e7007e31740f580228077001c00f90c7000e3d6c653401f800e00340038e110042142400f888d0042138c2a4401f9c22008413b801f1cfa00ec6ae80c70532010c671813d0292053c6d58d891bb6318411883090d4a327c37980030552195a021c257009500ee13b87f3000e338c5b486990de6095c06690c716960b5c73482a9215e000a00fc007004230dc00f8d5d0fe60a54149804b062e000c15e807f218e090c0ba802b0065007e00382771c22008401d90c705c60b7402e813d0292053c908807d1b5636246ed8e97003a007c0738c5d0486103c34e80031d3e0ebc021405d800e0084281804b062e000c121802b07d200ca025c0070042140c025405b800e054c06484cb07aa1be41aa8b5900590166281800680af00447b9830c80a71b4c00340518e56001a01ec03d0082014c00081450326070402e8001000e064c890889d001a26a47a4864700a101564a0800680a700040c99121000e010444e800d128226a4028c9ab0b6e0142020cf5b000d00f601e8041000d01460008193224207ec44e403d800200f40a2819300a244844d140519e32001a01ec8d90002001c0c981c121b6268c3248f49006b05ec0fd40298b7226b2000c007068e001c0298055000e014c01e9039008a0004470800d006a237c44380d9054d0006003800100a640e4014800d00a1000602b8053000242fa02bc00700a600f41ca87eb09c6015c02c80011ca6051202cc05700a600a401e8059113a396440040599b6a001a028c0070fd6138c0284057800e014c02ac03d207200a43f584e3101223646f58073001623aa029c007001a001c1ca9039008a00a401e80550142015c029819900d621d45538e5915c1015e0038395007a2234192849f0ff600f4061405580aa028410f4055800e084481c8055007a0f8c7054055800e40e405940538142087c70b4001800200a401e807880a33ca472c8073101d013e0a088eb01b201aa026c0730981012e1f181ab1d2d012620680848053001c1b18db501420e5419881d907560afc1728191070e2f1400383951b6a0cc41b181d901420644024802902a90126003836303b20eac1728331057e36d405080490fd61fcc0a481b305ee014406a4049a072001a01ac915006901168638006807b207c0034033881e0212014c1b30312035200dcf731d1206dc7474011800e054c29685791e761924323861b0c323c3429886750ce21fac006804b003600a40a6813b07d640f42fd8011024613a41c1803d006634cc022819a805301240038f3b0c8e19c4014404b800e3cec3238671009600a625e80290029012e00387eb009601260038f3b0c8e19c4024404b8ce201ec81e874c8093) (ReplayFast.packedGroup 4 0x10400e80010012003403c85450af207c402180270036114a006c009008608cc0008067001a025c04780930141003603c8d328013016400880830c3201ec00b84cc8003000404e8de700020274025800c8003019c7ff80310066002403580010012012c00740339ffe379c09c89b100a208e403540319ffe010c03580311bce00064d8863f000219ea018c0790019007602c800c801f015c00780a480270074018807b004a022427180590066448400c801300d900ce0188055004a016403d8089003a4484032801900da02fc7ac4031803a00c4010912100c500c600e80210062448402f40319f8e0076010801d005f273402a89c5004a01644d980311351007601085e1003a01ec012805501120164015c02b006a2274018889e805700d4451401d914e084400e81ef03f50076035802b138e00c404089ab07920072015c047007217cc11a800f0a85008e02a802500b201ec0448035112e227445180d7113d008602080010bc6008400588a90b6e273a010c0010bc622a400085e3001607ec4e7401d80f2021c0088ab08003448401085950b2218ec2c68f4d061e00042708018800300bc24c80190066128c0a980a71b6e007400081f080430084011802b01b2158c31d801902e2165a015c0230056131c019c0190946126c036807903e2)) (q (ReplayFast.packedGroup 3 0x1cc0f98041001d001600480070082001400a801d0202040c007401d801a44844184001800200a200dc0011355006600089a8802f000444e40058002010401e8005003d005602080070002002402a91210055001e000803b0082001c7438011801a00ba003c041105e00160008005000d003e0069121114d002602080130011003601088168007042c0014009997e0062000c051000200746f340018012000402c801b015900060008059002900060068009000201e4008808309961d3c266807f07aa09ec05d809f00ee0242006c00d005a2d64852800e801b0034007c059022d003603c85428013186402c80828003) (q (ReplayFast.packedGroup 2 0x4c04486310cf10006005800100820044890800880030004003802509c600140068ae300050036003802509c6001422b80092242010401140018002002489080410031000600480010082448400b4001801205ec89080410001001e004800d000e0104890801a800f01040048013000e438c00840078012) (ReplayFast.packedGroup 0 0x580010082)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31786 : (runProg 6 (evenMask 217) (s31786,get4 s31786 0) p31786).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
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
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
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
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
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
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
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
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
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
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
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
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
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
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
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
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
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
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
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
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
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
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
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
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h46 h47 h54 h63 h64 h76 h77 h84 h90 h102 h104 h107 h116 h117 h120 h127 h128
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
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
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
  have u12 := (R u76 Z546 76)
  have u13 := (R u77 Z599 77)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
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
  have u164 := (R Z3653 u208 208)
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
  have good : Claims4 f s31786 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4906 u84 84),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z854 65),Z5564,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1790,(R Z6438 u47 47),Z1790,Z1790⟩,⟨(R u57 Z2941 57),(R Z7509 u47 47),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5058 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1097 u30 30) u150 150),(R Z5694 u117 117),(R (R Z1097 u30 30) u150 150),(R (R Z1097 u30 30) u150 150)⟩,⟨(R u7 Z1993 7),(R (R Z6680 u47 47) u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3317,(R (R Z7695 u28 28) u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u26 Z459 26),(R Z5176 u84 84),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),Z5972,(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u76 Z2283 76),(R Z6866 u47 47),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3647⟩,⟨⟨(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),Z5429,(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z675 u13 13) u30 30) u46 46) u142 142)⟩,⟨Z1600,(R Z6160 u47 47),Z1600,Z1600⟩,⟨Z2605,(R Z7097 u28 28),Z2605,Z2605⟩,Z4319⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4935,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R Z5608 u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1824,Z6500,Z1824,Z1824⟩,⟨(R u121 Z2960 121),(R Z7544 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z5094 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1127,Z5769,Z1127,Z1127⟩,⟨(R u57 Z2093 57),(R Z6745 u47 47),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3375,(R Z7750 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z517 u12 12),Z5227,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1374,Z6008,Z1374,Z1374⟩,⟨(R u77 Z2336 77),Z6892,(R u77 Z2336 77),(R u77 Z2336 77)⟩,Z3824⟩,⟨⟨Z705,Z5452,Z705,Z705⟩,⟨Z1646,Z6206,Z1646,Z1646⟩,⟨Z2657,Z7195,Z2657,Z2657⟩,(R Z4453 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4984,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z964 u84 84),(R Z5628 u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1840 u164 164),(R (R Z6564 u28 28) u116 116),(R Z1840 u164 164),(R Z1840 u164 164)⟩,⟨(R u57 Z3032 57),(R Z7590 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z334,(R Z5119 u84 84),Z334,Z334⟩,⟨(R u71 Z1165 71),(R Z5800 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6803 u47 47),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3425,(R Z7787 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z583 76),(R Z5268 u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u76 Z1426 76),Z6046,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6957 u116 116),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z4091⟩,⟨⟨Z774,(R Z5484 u117 117),Z774,Z774⟩,⟨(R u65 Z1701 65),(R Z6310 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2681,Z7398,Z2681,Z2681⟩,Z4559⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5022 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z5670,Z1032,Z1032⟩,⟨(R (R (R Z1921 u69 69) u102 102) u117 117),(R Z6636 u104 104),(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7633 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z5152 u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 Z1223 120),Z5838,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R (R Z2215 u47 47) u171 171),(R Z6841 u28 28),(R (R Z2215 u47 47) u171 171),(R (R Z2215 u47 47) u171 171)⟩,⟨Z3506,(R Z7827 u47 47),Z3506,Z3506⟩⟩,⟨⟨(R u77 Z626 77),Z5292,(R u77 Z626 77),(R u77 Z626 77)⟩,⟨(R u126 Z1541 126),Z6110,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2507,(R (R Z6998 u28 28) u47 47),Z2507,Z2507⟩,(R Z4165 u84 84)⟩,⟨⟨Z800,Z5516,Z800,Z800⟩,⟨Z1758,Z6370,Z1758,Z1758⟩,⟨Z2825,(R Z7458 u47 47),Z2825,Z2825⟩,Z4631⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4912 u84 84) u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u26 Z869 26),Z5570,(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1803,Z6452,Z1803,Z1803⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7520 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u38 Z267 38),(R (R Z5064 u84 84) u107 107),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1103,(R Z5753 u107 107),Z1103,Z1103⟩,⟨(R u71 Z2019 71),(R Z6692 u47 47),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3324,(R Z7733 u28 28),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z470 76),(R Z5185 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1341,Z5980,Z1341,Z1341⟩,⟨(R u76 Z2287 76),(R (R Z6875 u47 47) u104 104),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3670⟩,⟨⟨(R u77 Z679 77),Z5435,(R u77 Z679 77),(R u77 Z679 77)⟩,⟨(R Z1604 u127 127),Z6178,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2611,(R (R Z7132 u28 28) u104 104),Z2611,Z2611⟩,(R Z4353 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4956,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,Z5612,Z917,Z917⟩,⟨Z1828,(R Z6534 u28 28),Z1828,Z1828⟩,⟨(R u121 Z2964 121),(R Z7554 u47 47),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z5098 u84 84) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1135 7),(R Z5775 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),(R Z6761 u47 47),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3382,(R (R Z7757 u28 28) u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z522 76),Z5237,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1378,Z6016,Z1378,Z1378⟩,⟨(R u126 Z2380 126),(R Z6896 u104 104),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3868⟩,⟨⟨(R u77 (R u71 Z733 71) 77),Z5467,(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R Z1656 u128 128),(R Z6216 u104 104),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2661 u116 116),(R Z7249 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4463⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4992,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,(R Z5634 u117 117),Z969,Z969⟩,⟨Z1859,Z6588,Z1859,Z1859⟩,⟨(R u121 Z3048 121),(R (R Z7594 u28 28) u47 47),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5123 u84 84) u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1172 71),(R (R Z5807 u107 107) u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2180,Z6811,Z2180,Z2180⟩,⟨Z3469,(R (R Z7794 u47 47) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z587 76),Z5272,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6070,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R Z6968 u47 47),(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2475 u46 46) u47 47) u64 64) u176 176)⟩,Z4115⟩,⟨⟨(R Z781 u12 12),(R Z5490 u117 117),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1712,Z6322,Z1712,Z1712⟩,⟨(R Z2689 u56 56),Z7416,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z4582⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5029,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1051,(R Z5675 u107 107),Z1051,Z1051⟩,⟨(R u38 Z1928 38),(R Z6646 u116 116),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u126 Z3199 126),(R (R Z7647 u28 28) u104 104),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R Z5158 u84 84) u107 107),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨Z1235,Z5845,Z1235,Z1235⟩,⟨Z2245,(R (R Z6846 u28 28) u116 116),Z2245,Z2245⟩,⟨Z3524,(R Z7837 u47 47),Z3524,Z3524⟩⟩,⟨⟨(R u77 Z632 77),(R Z5299 u117 117),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨(R u63 Z1557 63),Z6122,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2535 121),(R Z7019 u47 47),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4199⟩,⟨⟨Z808,(R Z5523 u107 107),Z808,Z808⟩,⟨Z1762,Z6386,Z1762,Z1762⟩,⟨(R Z2848 u56 56),(R Z7472 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z4655⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4916 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z879 26),(R Z5582 u117 117),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1816 u107 107),Z6466,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2952 121),(R (R Z7526 u28 28) u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z290,(R Z5068 u84 84),Z290,Z290⟩,⟨Z1114,(R (R Z5757 u107 107) u117 117),Z1114,Z1114⟩,⟨(R Z2024 u104 104),Z6713,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3351,(R (R Z7738 u28 28) u47 47),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z481 76),(R Z5213 u107 107),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1361,(R Z5990 u28 28),Z1361,Z1361⟩,⟨(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R Z6881 u47 47) u116 116),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173),(R (R (R (R Z2316 u46 46) u47 47) u61 61) u173 173)⟩,Z3694⟩,⟨⟨(R u77 Z685 77),(R Z5439 u117 117),(R u77 Z685 77),(R u77 Z685 77)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6186,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2620,(R Z7147 u104 104),Z2620,Z2620⟩,Z4403⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4961,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z928,(R Z5618 u107 107),Z928,Z928⟩,⟨Z1832,(R Z6546 u28 28),Z1832,Z1832⟩,⟨Z3018,(R (R Z7564 u47 47) u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z322 71),(R Z5108 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1143 7),(R Z5789 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),(R Z6788 u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3388,(R (R Z7763 u28 28) u47 47),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z574 76),Z5245,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1385,(R Z6024 u116 116),Z1385,Z1385⟩,⟨(R u126 Z2393 126),Z6900,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z4055⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R Z5474 u107 107),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨(R u1 Z1666 1),(R Z6226 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2665,(R Z7262 u47 47),Z2665,Z2665⟩,Z4486⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5000,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z976,Z5641,Z976,Z976⟩,⟨(R Z1868 u116 116),Z6602,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z7602 u47 47),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5131 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1187,(R Z5819 u117 117),Z1187,Z1187⟩,⟨Z2187,(R Z6816 u116 116),Z2187,Z2187⟩,⟨Z3475,(R Z7808 u104 104),Z3475,Z3475⟩⟩,⟨⟨(R u76 Z591 76),(R Z5278 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R Z6082 u104 104),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1471 u13 13) u30 30) u61 61) u157 157)⟩,⟨Z2484,(R Z6979 u47 47),Z2484,Z2484⟩,(R Z4135 u84 84)⟩,⟨⟨Z788,Z5497,Z788,Z788⟩,⟨Z1726,(R Z6332 u104 104),Z1726,Z1726⟩,⟨Z2738,Z7427,Z2738,Z2738⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨Z164,(R Z5038 u117 117),Z164,Z164⟩,⟨(R (R Z1073 u69 69) u117 117),Z5681,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R (R (R (R u38 Z1948 38) u46 46) u54 54) u166 166),(R Z6656 u104 104),(R (R (R (R u38 Z1948 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1948 38) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3207 126),Z7659,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5163 u84 84) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R Z5864 u117 117),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2253,(R Z6853 u47 47),Z2253,Z2253⟩,⟨Z3548,(R (R Z7844 u104 104) u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u77 Z644 77),(R Z5308 u117 117),(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u63 Z1566 63),Z6138,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u121 Z2548 121),Z7026,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4231⟩,⟨⟨(R u1 Z823 1),Z5530,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1767,Z6404,Z1767,Z1767⟩,⟨(R u120 Z2908 120),(R Z7491 u28 28),(R u120 Z2908 120),(R u120 Z2908 120)⟩,Z4675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4928 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z897,Z5591,Z897,Z897⟩,⟨Z1820,Z6478,Z1820,Z1820⟩,⟨(R u121 Z2956 121),(R Z7530 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R Z5089 u84 84),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1123,Z5763,Z1123,Z1123⟩,⟨Z2083,(R Z6728 u47 47),Z2083,Z2083⟩,⟨Z3357,(R Z7744 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z509,Z5217,Z509,Z509⟩,⟨Z1369,Z5998,Z1369,Z1369⟩,⟨(R u77 Z2325 77),Z6888,(R u77 Z2325 77),(R u77 Z2325 77)⟩,Z3795⟩,⟨⟨Z692,Z5447,Z692,Z692⟩,⟨Z1637,(R Z6196 u28 28),Z1637,Z1637⟩,⟨Z2651,(R Z7158 u104 104),Z2651,Z2651⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4972,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z942,(R Z5623 u107 107),Z942,Z942⟩,⟨Z1836,(R Z6554 u28 28),Z1836,Z1836⟩,⟨(R u57 Z3022 57),(R Z7585 u47 47),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5113 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),(R Z5794 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6795,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3415,(R Z7777 u104 104),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z579 76),Z5252,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1390,Z6034,Z1390,Z1390⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6949 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z4075⟩,⟨⟨(R u71 Z749 71),(R Z5479 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),Z6298,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2674,(R (R Z7285 u104 104) u116 116),Z2674,Z2674⟩,(R Z4498 u117 117)⟩⟩,⟨⟨⟨Z88,Z5016,Z88,Z88⟩,⟨Z983,Z5665,Z983,Z983⟩,⟨(R u38 Z1877 38),(R Z6620 u47 47),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z7625 u104 104) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z5148 u84 84) u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1206 u56 56),Z5826,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2198,(R Z6836 u47 47),Z2198,Z2198⟩,⟨Z3500,(R Z7821 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u76 Z595 76),(R Z5283 u107 107),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1495,(R Z6092 u47 47),Z1495,Z1495⟩,⟨(R Z2503 u128 128),(R Z6993 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,(R Z4151 u84 84)⟩,⟨⟨(R u76 Z796 76),(R Z5512 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1746,(R Z6340 u47 47),Z1746,Z1746⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7447 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R (R Z4607 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z5045,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1077,Z5687,Z1077,Z1077⟩,⟨(R u7 Z1981 7),(R Z6666 u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64) u191 191),(R Z7689 u28 28),(R (R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z440,(R Z5170 u84 84),Z440,Z440⟩,⟨(R u121 Z1277 121),Z5960,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2279,Z6859,Z2279,Z2279⟩,Z3611⟩,⟨⟨(R u77 (R Z650 u69 69) 77),Z5424,(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨Z1582,Z6148,Z1582,Z1582⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7032 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4247⟩,⟨⟨(R u65 Z847 65),(R Z5554 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1782,Z6422,Z1782,Z1782⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z7499 u116 116),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,Z4702⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4908 u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),Z5566,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,(R Z6440 u47 47),Z1791,Z1791⟩,⟨(R u57 Z2945 57),(R Z7512 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5060 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5696,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1996 7),(R (R Z6682 u104 104) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3318,Z7698,Z3318,Z3318⟩⟩,⟨⟨(R u26 Z460 26),(R Z5178 u84 84),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),Z5974,(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u76 Z2284 76),(R Z6867 u116 116),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3649⟩,⟨⟨(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),Z5431,(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z676 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R Z1601 u127 127),(R Z6162 u116 116),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2607 u116 116),Z7100,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4952,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5609,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1825,Z6512,Z1825,Z1825⟩,⟨(R u121 Z2961 121),Z7545,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z5095 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1128,(R Z5770 u117 117),Z1128,Z1128⟩,⟨(R u57 Z2095 57),(R Z6746 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3376,(R (R Z7751 u28 28) u47 47),Z3376,Z3376⟩⟩,⟨⟨(R Z518 u12 12),Z5228,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1375,(R Z6010 u104 104),Z1375,Z1375⟩,⟨(R u77 Z2339 77),Z6893,(R u77 Z2339 77),(R u77 Z2339 77)⟩,Z3825⟩,⟨⟨(R u7 Z710 7),(R Z5464 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1649,Z6208,Z1649,Z1649⟩,⟨Z2658,(R Z7199 u47 47),Z2658,Z2658⟩,(R Z4455 u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4985,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z966 u84 84),Z5630,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1846,Z6580,Z1846,Z1846⟩,⟨(R u57 Z3033 57),(R Z7591 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z5120 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1167 71),(R Z5802 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2164,(R Z6804 u116 116),Z2164,Z2164⟩,⟨Z3427,(R (R Z7788 u47 47) u104 104),Z3427,Z3427⟩⟩,⟨⟨(R u76 Z584 76),Z5269,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1427,Z6050,Z1427,Z1427⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6961 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z4095⟩,⟨⟨Z778,Z5486,Z778,Z778⟩,⟨(R u65 Z1703 65),Z6314,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2682,Z7404,Z2682,Z2682⟩,Z4562⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5023 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,(R Z5672 u107 107),Z1044,Z1044⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z6638,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7636,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z5153 u84 84) u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u120 Z1224 120),(R Z5839 u117 117),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2242,(R (R Z6843 u28 28) u104 104),Z2242,Z2242⟩,⟨Z3517,(R Z7828 u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u77 Z628 77),(R Z5294 u117 117),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨(R u126 Z1542 126),Z6112,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2509 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4167 u84 84)⟩,⟨⟨(R u76 Z801 76),(R Z5517 u117 117),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R Z1759 u102 102),Z6374,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u63 Z2836 63),Z7461,(R u63 Z2836 63),(R u63 Z2836 63)⟩,(R Z4635 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4913 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 Z873 26),Z5572,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R Z1813 u107 107),(R Z6454 u28 28),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2949 121),(R Z7523 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z268,(R Z5065 u84 84),Z268,Z268⟩,⟨Z1105,(R Z5754 u107 107),Z1105,Z1105⟩,⟨(R u71 Z2021 71),(R Z6694 u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3325,(R Z7734 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z473,(R (R Z5188 u84 84) u117 117),Z473,Z473⟩,⟨Z1353,Z5982,Z1353,Z1353⟩,⟨(R u76 Z2288 76),(R (R Z6876 u104 104) u116 116),(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3689⟩,⟨⟨(R u77 Z680 77),Z5436,(R u77 Z680 77),(R u77 Z680 77)⟩,⟨(R Z1605 u127 127),Z6180,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2612 u116 116),(R (R Z7134 u28 28) u47 47),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z4362⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4957 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z919,(R Z5613 u117 117),Z919,Z919⟩,⟨Z1829,(R Z6536 u28 28),Z1829,Z1829⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7558 u47 47) u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5100 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),Z5777,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),(R Z6762 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3384,(R (R Z7759 u28 28) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z525 76),Z5239,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1379,(R Z6018 u47 47),Z1379,Z1379⟩,⟨(R u126 Z2384 126),Z6897,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3967⟩,⟨⟨(R u71 Z736 71),Z5468,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1658 u128 128),Z6218,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R Z2662 u116 116),(R (R Z7252 u28 28) u104 104),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4474⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4993 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z971,Z5636,Z971,Z971⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6592 u47 47),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u121 Z3059 121),(R (R Z7595 u28 28) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z5125 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1174 71),(R Z5809 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2183,Z6812,Z2183,Z2183⟩,⟨Z3470,(R Z7798 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R u76 Z588 76),(R Z5273 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1447,Z6074,Z1447,Z1447⟩,⟨(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),(R Z6969 u116 116),(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2477 u46 46) u47 47) u64 64) u176 176)⟩,(R Z4123 u84 84)⟩,⟨⟨Z782,Z5492,Z782,Z782⟩,⟨(R u38 Z1713 38),Z6326,(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R Z2691 u56 56),Z7417,(R Z2691 u56 56),(R Z2691 u56 56)⟩,Z4583⟩⟩,⟨⟨⟨Z141,Z5030,Z141,Z141⟩,⟨Z1054,(R (R Z5676 u107 107) u117 117),Z1054,Z1054⟩,⟨(R u38 Z1931 38),Z6650,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u126 Z3204 126),(R (R Z7649 u28 28) u47 47),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5159 u84 84) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5848 u117 117),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2247,Z6849,Z2247,Z2247⟩,⟨Z3545,(R Z7838 u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u77 Z635 77),Z5301,(R u77 Z635 77),(R u77 Z635 77)⟩,⟨(R u63 Z1560 63),(R Z6130 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2541 121),(R Z7020 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4203⟩,⟨⟨Z811,Z5525,Z811,Z811⟩,⟨(R Z1763 u102 102),(R Z6390 u47 47),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 Z2857 120),(R (R Z7481 u104 104) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4658 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4917 u84 84) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u26 Z882 26),Z5588,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1817 u107 107),Z6468,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2953 121),(R Z7527 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z5069 u84 84) u117 117),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1116,(R Z5759 u107 107),Z1116,Z1116⟩,⟨(R u38 Z2041 38),Z6717,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z3352,(R (R Z7739 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨Z484,Z5214,Z484,Z484⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5992 u28 28),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R (R (R (R Z2318 u13 13) u46 46) u47 47) u61 61) u173 173),Z6884,(R (R (R (R (R Z2318 u13 13) u46 46) u47 47) u61 61) u173 173),(R (R (R (R (R Z2318 u13 13) u46 46) u47 47) u61 61) u173 173)⟩,Z3696⟩,⟨⟨(R u77 Z686 77),Z5441,(R u77 Z686 77),(R u77 Z686 77)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6188,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2623,(R Z7153 u104 104),Z2623,Z2623⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4962 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z938,(R Z5619 u107 107),Z938,Z938⟩,⟨Z1833,(R Z6548 u28 28),Z1833,Z1833⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7568 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z5109 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1145 7),(R Z5790 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2131 u107 107),(R Z6790 u47 47),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3390,(R (R Z7764 u28 28) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z575 76),Z5248,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1386,Z6028,Z1386,Z1386⟩,⟨(R Z2396 u102 102),Z6939,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z4067⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R Z5475 u107 107),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨(R u1 Z1672 1),(R Z6228 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2668,(R Z7273 u104 104),Z2668,Z2668⟩,Z4490⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5012 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z977,Z5645,Z977,Z977⟩,⟨(R (R Z1869 u104 104) u116 116),Z6606,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7613 u104 104),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z343 7),(R Z5132 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1193,Z5821,Z1193,Z1193⟩,⟨Z2188,Z6823,Z2188,Z2188⟩,⟨Z3489,(R (R Z7810 u104 104) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u76 Z592 76),(R Z5279 u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R Z6084 u104 104),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1472 u13 13) u30 30) u61 61) u157 157)⟩,⟨Z2487,(R Z6982 u28 28),Z2487,Z2487⟩,(R Z4139 u84 84)⟩,⟨⟨(R u76 Z790 76),Z5501,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u38 Z1729 38),Z6334,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7437,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,(R Z4598 u107 107)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z5040,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5682,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166),Z6658,(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1949 38) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3208 126),(R Z7668 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z5165 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1248 57),Z5954,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2254,(R Z6854 u116 116),Z2254,Z2254⟩,⟨Z3550,(R (R (R Z7846 u47 47) u104 104) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),Z5419,(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨(R u63 Z1569 63),Z6142,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2560,(R (R Z7028 u47 47) u104 104),Z2560,Z2560⟩,Z4233⟩,⟨⟨(R u65 Z840 65),(R Z5547 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1768,(R Z6410 u28 28),Z1768,Z1768⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),Z7495,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,(R Z4679 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4931,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z5592,Z909,Z909⟩,⟨Z1821,(R Z6484 u47 47),Z1821,Z1821⟩,⟨(R u121 Z2957 121),Z7539,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z5090 u84 84),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1124,(R Z5764 u117 117),Z1124,Z1124⟩,⟨(R u57 Z2086 57),(R Z6729 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3359,(R (R Z7746 u28 28) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z512,(R Z5218 u117 117),Z512,Z512⟩,⟨Z1370,Z6002,Z1370,Z1370⟩,⟨(R u77 Z2330 77),Z6889,(R u77 Z2330 77),(R u77 Z2330 77)⟩,Z3799⟩,⟨⟨Z693,Z5448,Z693,Z693⟩,⟨Z1638,Z6198,Z1638,Z1638⟩,⟨Z2652,(R (R Z7165 u104 104) u116 116),Z2652,Z2652⟩,Z4431⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4975 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z943,Z5625,Z943,Z943⟩,⟨Z1837,(R (R Z6558 u28 28) u47 47),Z1837,Z1837⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7586 u116 116),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5115 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1158 71),(R Z5796 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6796 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3418,Z7778,Z3418,Z3418⟩⟩,⟨⟨(R u76 Z580 76),Z5253,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1391,Z6036,Z1391,Z1391⟩,⟨(R Z2449 u107 107),Z6953,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z4083⟩,⟨⟨(R u71 Z751 71),Z5481,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),Z6302,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2675,(R Z7287 u47 47),Z2675,Z2675⟩,Z4506⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5017 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,Z5666,Z986,Z986⟩,⟨(R u38 Z1879 38),(R Z6622 u116 116),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R Z3120 u128 128),(R Z7627 u47 47),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z363 71),(R Z5149 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1207 u56 56),(R Z5828 u117 117),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2204,(R Z6837 u116 116),Z2204,Z2204⟩,⟨Z3501,(R Z7823 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u76 Z596 76),Z5285,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 Z1530 126),(R Z6094 u116 116),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z6995 u28 28),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u76 Z797 76),Z5513,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1752,(R Z6342 u116 116),Z1752,Z1752⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z7448 u28 28) u104 104),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z5047 u117 117),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1079,Z5688,Z1079,Z1079⟩,⟨(R u7 Z1984 7),Z6672,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R Z7691 u28 28),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u26 Z446 26),(R Z5172 u84 84),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R u121 Z1279 121),Z5962,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2280,(R Z6861 u116 116),Z2280,Z2280⟩,Z3613⟩,⟨⟨(R u77 (R Z651 u69 69) 77),Z5425,(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨Z1584,(R Z6150 u104 104),Z1584,Z1584⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7034 u47 47) u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4314⟩,⟨⟨(R u65 Z849 65),(R (R Z5555 u107 107) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,Z6424,Z1787,Z1787⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z7502 u28 28),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩,Z4703⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4909 u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,Z5567,Z859,Z859⟩,⟨Z1794,Z6446,Z1794,Z1794⟩,⟨(R u57 Z2946 57),Z7516,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z247,(R Z5061 u84 84),Z247,Z247⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5700,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2016 71),(R Z6688 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3319,(R Z7713 u104 104),Z3319,Z3319⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5179 u84 84) u117 117),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),Z5976,(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154),(R (R (R (R u26 Z1312 26) u28 28) u58 58) u154 154)⟩,⟨Z2285,(R Z6869 u104 104),Z2285,Z2285⟩,Z3651⟩,⟨⟨(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),Z5433,(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142),(R (R (R (R Z677 u13 13) u30 30) u46 46) u142 142)⟩,⟨(R Z1602 u127 127),Z6174,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R Z2608 u116 116),Z7101,(R Z2608 u116 116),(R Z2608 u116 116)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4953,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z915 u90 90),Z5610,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1826,(R Z6524 u47 47),Z1826,Z1826⟩,⟨(R u121 Z2962 121),(R Z7547 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z5096 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1129,Z5772,Z1129,Z1129⟩,⟨(R u57 Z2097 57),Z6757,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3378,(R (R Z7752 u28 28) u116 116),Z3378,Z3378⟩⟩,⟨⟨Z519,Z5233,Z519,Z519⟩,⟨Z1376,(R Z6012 u104 104),Z1376,Z1376⟩,⟨Z2342,Z6894,Z2342,Z2342⟩,Z3854⟩,⟨⟨(R u7 Z713 7),Z5465,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1654 u128 128),Z6212,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2659,(R Z7217 u28 28),Z2659,Z2659⟩,Z4461⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4986,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z967 u84 84),Z5632,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1848,(R Z6584 u104 104),Z1848,Z1848⟩,⟨(R u57 Z3034 57),(R (R Z7592 u28 28) u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z5121 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1169 71),(R (R Z5803 u107 107) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2173,Z6807,Z2173,Z2173⟩,⟨Z3428,(R (R Z7789 u104 104) u116 116),Z3428,Z3428⟩⟩,⟨⟨(R u76 Z585 76),Z5270,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u76 Z1430 76),(R Z6062 u28 28),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2454,Z6964,Z2454,Z2454⟩,Z4103⟩,⟨⟨(R Z779 u12 12),Z5488,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1704 65),Z6316,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2686,(R Z7409 u116 116),Z2686,Z2686⟩,Z4567⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5025 u107 107) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1046,(R Z5673 u107 107),Z1046,Z1046⟩,⟨(R (R Z1923 u69 69) u117 117),(R Z6642 u47 47),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u126 Z3197 126),Z7637,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z387,(R Z5155 u84 84),Z387,Z387⟩,⟨(R u120 Z1228 120),Z5841,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2243,(R Z6844 u28 28),Z2243,Z2243⟩,⟨Z3519,(R (R Z7830 u47 47) u116 116),Z3519,Z3519⟩⟩,⟨⟨(R u77 Z629 77),Z5296,(R u77 Z629 77),(R u77 Z629 77)⟩,⟨(R u126 Z1546 126),Z6114,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2512 57),Z7003,(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4170 u84 84)⟩,⟨⟨(R u76 Z802 76),Z5519,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1760 u102 102),Z6378,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u63 Z2839 63),(R Z7469 u104 104),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z4643⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4914 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u26 Z875 26),Z5575,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1814,Z6460,Z1814,Z1814⟩,⟨(R u121 Z2950 121),(R Z7524 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z284,(R Z5066 u84 84),Z284,Z284⟩,⟨Z1112,(R Z5755 u107 107),Z1112,Z1112⟩,⟨(R u71 Z2022 71),(R (R Z6704 u47 47) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3326,(R Z7735 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z477 76),Z5210,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1355,Z5984,Z1355,Z1355⟩,⟨(R Z2289 u107 107),(R Z6878 u47 47),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3690⟩,⟨⟨(R u77 Z682 77),Z5437,(R u77 Z682 77),(R u77 Z682 77)⟩,⟨Z1606,Z6182,Z1606,Z1606⟩,⟨Z2613,(R (R Z7135 u28 28) u116 116),Z2613,Z2613⟩,Z4371⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4958,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z922,Z5615,Z922,Z922⟩,⟨Z1830,(R Z6538 u28 28),Z1830,Z1830⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7559 u104 104) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z5102 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),Z5781,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z6779,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3385,(R (R (R Z7760 u28 28) u47 47) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R Z545 u107 107),Z5241,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1381,(R Z6020 u47 47),Z1381,Z1381⟩,⟨(R u126 Z2386 126),(R Z6898 u47 47),(R u126 Z2386 126),(R u126 Z2386 126)⟩,(R Z4050 u84 84)⟩,⟨⟨(R u71 Z739 71),(R Z5469 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1659,(R Z6222 u47 47),Z1659,Z1659⟩,⟨(R Z2663 u116 116),(R (R Z7254 u28 28) u47 47),(R Z2663 u116 116),(R Z2663 u116 116)⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4996,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z973,Z5638,Z973,Z973⟩,⟨(R Z1866 u104 104),(R Z6594 u116 116),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z7596 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5128 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1175 71),(R (R Z5812 u107 107) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2185,(R Z6813 u104 104),Z2185,Z2185⟩,⟨Z3471,Z7799,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z589 76),Z5275,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6078,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R Z6972 u28 28),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176),(R (R (R (R Z2478 u46 46) u47 47) u64 64) u176 176)⟩,(R Z4130 u84 84)⟩,⟨⟨(R Z783 u12 12),Z5494,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u38 Z1723 38),Z6328,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R Z2692 u56 56),(R Z7420 u47 47),(R Z2692 u56 56),(R Z2692 u56 56)⟩,(R Z4591 u107 107)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5034,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1070 u69 69),(R Z5678 u107 107),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u38 Z1937 38),Z6652,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u126 Z3205 126),(R (R Z7650 u28 28) u116 116),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5160 u84 84) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z5855,(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2248,(R Z6851 u104 104),Z2248,Z2248⟩,⟨Z3546,(R (R Z7840 u47 47) u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u77 Z638 77),(R Z5303 u117 117),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R u63 Z1562 63),Z6134,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u121 Z2542 121),(R Z7024 u47 47),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4206⟩,⟨⟨(R u1 Z814 1),Z5526,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1764 u102 102),(R Z6392 u47 47),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 Z2858 120),(R (R Z7486 u47 47) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩,Z4666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4919 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 Z884 26),(R Z5589 u107 107),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1818,Z6472,Z1818,Z1818⟩,⟨(R u121 Z2954 121),(R (R Z7528 u28 28) u47 47),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R Z5071 u84 84),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1118,Z5761,Z1118,Z1118⟩,⟨(R u38 Z2045 38),Z6718,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z3353,(R Z7741 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R Z491 u90 90),Z5215,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5994,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R (R (R (R Z2319 u13 13) u46 46) u47 47) u61 61) u173 173),Z6886,(R (R (R (R (R Z2319 u13 13) u46 46) u47 47) u61 61) u173 173),(R (R (R (R (R Z2319 u13 13) u46 46) u47 47) u61 61) u173 173)⟩,Z3756⟩,⟨⟨(R u77 Z687 77),Z5444,(R u77 Z687 77),(R u77 Z687 77)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6192,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2632,(R Z7155 u47 47),Z2632,Z2632⟩,Z4414⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4964,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z940,(R Z5620 u107 107),Z940,Z940⟩,⟨Z1834,(R (R Z6550 u28 28) u104 104),Z1834,Z1834⟩,⟨(R u57 Z3020 57),(R Z7578 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z5110 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1146 7),(R Z5791 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,(R Z6791 u116 116),Z2136,Z2136⟩,⟨Z3412,(R (R (R Z7766 u28 28) u47 47) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z577 76),(R Z5249 u107 107),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1388,Z6030,Z1388,Z1388⟩,⟨Z2429,Z6946,Z2429,Z2429⟩,Z4071⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R Z5476 u107 107),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨(R u65 Z1689 65),Z6232,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2669,(R Z7275 u47 47),Z2669,Z2669⟩,Z4491⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5014,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z980,(R Z5648 u117 117),Z980,Z980⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6610 u104 104),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z3107,(R Z7615 u47 47),Z3107,Z3107⟩⟩,⟨⟨(R u7 Z344 7),(R Z5133 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1203,Z5823,Z1203,Z1203⟩,⟨Z2191,(R Z6829 u28 28),Z2191,Z2191⟩,⟨Z3495,(R Z7811 u104 104),Z3495,Z3495⟩⟩,⟨⟨(R u76 Z593 76),(R Z5280 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u77 Z1476 77),Z6086,(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2493,Z6986,Z2493,Z2493⟩,(R Z4142 u84 84)⟩,⟨⟨(R u76 Z791 76),(R Z5504 u117 117),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1740,Z6336,Z1740,Z1740⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7445 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z5042,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5683 u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166),Z6660,(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1950 38) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3209 126),(R Z7675 u47 47),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z5166 u84 84),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨(R u121 Z1274 121),Z5956,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2256,Z6856,Z2256,Z2256⟩,⟨Z3551,(R (R Z7849 u47 47) u116 116),Z3551,Z3551⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R Z5422 u107 107),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨Z1574,Z6144,Z1574,Z1574⟩,⟨Z2576,(R (R Z7029 u104 104) u116 116),Z2576,Z2576⟩,(R Z4239 u117 117)⟩,⟨⟨(R u65 Z843 65),Z5549,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1770,(R Z6412 u28 28),Z1770,Z1770⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z7496 u104 104),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,Z4687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4932,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5593,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1822,(R Z6486 u116 116),Z1822,Z1822⟩,⟨(R u121 Z2958 121),(R Z7541 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z5092 u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1125,Z5766,Z1125,Z1125⟩,⟨(R u57 Z2089 57),Z6741,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3372,(R Z7748 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R Z514 u12 12),Z5220,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1372,Z6004,Z1372,Z1372⟩,⟨Z2332,Z6890,Z2332,Z2332⟩,Z3800⟩,⟨⟨Z696,Z5449,Z696,Z696⟩,⟨Z1640,Z6200,Z1640,Z1640⟩,⟨Z2655,(R (R Z7170 u47 47) u116 116),Z2655,Z2655⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4977,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z958,Z5626,Z958,Z958⟩,⟨Z1838,(R (R Z6560 u28 28) u47 47),Z1838,Z1838⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7588 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5117 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1161 71),(R Z5797 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2160 u58 58) u170 170),Z6800,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3422,(R Z7779 u47 47),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z581 76),(R Z5254 u117 117),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1392,Z6042,Z1392,Z1392⟩,⟨(R (R Z2450 u107 107) u127 127),Z6955,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,(R Z4086 u107 107)⟩,⟨⟨Z758,Z5482,Z758,Z758⟩,⟨(R u65 Z1698 65),Z6304,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2676,(R Z7288 u116 116),Z2676,Z2676⟩,(R Z4554 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5019,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z989,Z5667,Z989,Z989⟩,⟨Z1897,Z6632,Z1897,Z1897⟩,⟨(R Z3121 u116 116),(R (R Z7630 u47 47) u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z365 71),(R Z5150 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u120 Z1212 120),Z5830,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2210 u47 47) u171 171),(R Z6839 u28 28),(R (R Z2210 u47 47) u171 171),(R (R Z2210 u47 47) u171 171)⟩,⟨Z3503,(R (R Z7824 u47 47) u104 104),Z3503,Z3503⟩⟩,⟨⟨(R u76 Z597 76),Z5287,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u126 Z1535 126),Z6102,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2505 u104 104) u128 128),(R (R Z6996 u28 28) u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,(R Z4162 u84 84)⟩,⟨⟨Z798,Z5514,Z798,Z798⟩,⟨Z1753,Z6350,Z1753,Z1753⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z7451 u28 28) u116 116),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z4623⟩⟩,⟨⟨⟨(R Z190 u84 84),Z5049,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1082,Z5691,Z1082,Z1082⟩,⟨(R u7 Z1987 7),(R Z6674 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64) u191 191),(R (R Z7692 u28 28) u104 104),(R (R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u26 Z450 26),(R Z5173 u84 84),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R u121 Z1280 121),Z5964,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u76 Z2281 76),(R Z6864 u104 104),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3642⟩,⟨⟨Z652,Z5426,Z652,Z652⟩,⟨Z1585,Z6154,Z1585,Z1585⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7035 u47 47),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4315⟩,⟨⟨(R u65 Z851 65),(R Z5557 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,Z6428,Z1788,Z1788⟩,⟨(R u57 Z2939 57),Z7504,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4715 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4911 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R Z5568 u117 117),Z864,Z864⟩,⟨Z1797,Z6448,Z1797,Z1797⟩,⟨(R u57 Z2947 57),(R Z7517 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u38 Z265 38),(R Z5063 u84 84),(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5703 u117 117),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u71 Z2018 71),(R Z6690 u47 47),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3323,(R (R Z7725 u104 104) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z467 76),(R Z5181 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),Z5978,(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u76 Z2286 76),(R Z6874 u104 104),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3663⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5434 u107 107),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1603 u127 127),Z6176,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2610 u116 116),(R Z7104 u47 47),(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z4342⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4954,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5611,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1827,(R Z6526 u116 116),Z1827,Z1827⟩,⟨(R u121 Z2963 121),(R Z7552 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z5097 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1132 7),Z5774,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2099 57),(R Z6759 u104 104),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3380,(R Z7753 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z520 76),Z5235,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1377,Z6014,Z1377,Z1377⟩,⟨(R u126 Z2377 126),Z6895,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3866⟩,⟨⟨(R u7 Z722 7),Z5466,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1655 u128 128),(R Z6214 u104 104),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2660 u116 116),(R Z7224 u47 47),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4462⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4989,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z968 u84 84),Z5633,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1853,Z6586,Z1853,Z1853⟩,⟨(R u121 Z3046 121),(R Z7593 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),(R Z5122 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1171 71),(R Z5805 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2177,(R Z6808 u28 28),Z2177,Z2177⟩,⟨Z3430,(R Z7791 u47 47),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z586 76),Z5271,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u76 Z1439 76),Z6066,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2472,Z6965,Z2472,Z2472⟩,Z4114⟩,⟨⟨(R Z780 u12 12),Z5489,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1706,Z6318,Z1706,Z1706⟩,⟨(R Z2687 u56 56),(R Z7413 u28 28),(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z4571⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5027 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1049,(R Z5674 u107 107),Z1049,Z1049⟩,⟨(R u38 Z1925 38),(R Z6644 u47 47),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u126 Z3198 126),(R Z7646 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5157 u84 84) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1229 u84 84),(R Z5843 u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2244,(R (R Z6845 u28 28) u47 47),Z2244,Z2244⟩,⟨Z3521,(R Z7831 u47 47),Z3521,Z3521⟩⟩,⟨⟨(R u77 Z631 77),Z5298,(R u77 Z631 77),(R u77 Z631 77)⟩,⟨Z1553,Z6118,Z1553,Z1553⟩,⟨(R u57 Z2518 57),(R Z7017 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4195⟩,⟨⟨(R u76 Z803 76),Z5522,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1761 u102 102),(R Z6382 u104 104),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u63 Z2840 63),(R Z7471 u47 47),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4915 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z877,Z5579,Z877,Z877⟩,⟨(R Z1815 u107 107),Z6462,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2951 121),(R Z7525 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z287,(R Z5067 u84 84),Z287,Z287⟩,⟨Z1113,(R Z5756 u107 107),Z1113,Z1113⟩,⟨(R u71 Z2023 71),(R Z6708 u47 47),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3328,(R (R Z7736 u28 28) u104 104),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z479 76),Z5212,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1358,Z5988,Z1358,Z1358⟩,⟨Z2295,(R Z6879 u116 116),Z2295,Z2295⟩,Z3691⟩,⟨⟨(R u77 Z683 77),Z5438,(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1614,Z6184,Z1614,Z1614⟩,⟨Z2619,Z7146,Z2619,Z2619⟩,Z4399⟩⟩,⟨⟨⟨Z35,Z4960,Z35,Z35⟩,⟨Z926,(R Z5617 u107 107),Z926,Z926⟩,⟨Z1831,(R Z6542 u28 28),Z1831,Z1831⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7561 u47 47),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5103 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),(R Z5784 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6780,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3386,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z573 76),(R Z5243 u117 117),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1384,(R Z6022 u116 116),Z1384,Z1384⟩,⟨(R u126 Z2390 126),(R Z6899 u116 116),(R u126 Z2390 126),(R u126 Z2390 126)⟩,(R Z4051 u84 84)⟩,⟨⟨(R u71 Z740 71),Z5471,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1663 1),(R Z6224 u47 47),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2664 u116 116),(R (R Z7255 u28 28) u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4483⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4997,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z974,(R Z5639 u117 117),Z974,Z974⟩,⟨(R (R Z1867 u104 104) u116 116),Z6600,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z3071,Z7599,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5129 u84 84) u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1182,Z5817,Z1182,Z1182⟩,⟨Z2186,(R Z6815 u47 47),Z2186,Z2186⟩,⟨Z3472,(R Z7801 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u76 Z590 76),(R Z5277 u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),Z6080,(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157),(R (R (R (R Z1470 u13 13) u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),Z6976,(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,(R Z4131 u84 84)⟩,⟨⟨(R u76 Z785 76),(R Z5495 u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u38 Z1724 38),(R Z6330 u104 104),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2735,(R Z7421 u116 116),Z2735,Z2735⟩,(R Z4594 u107 107)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z5036,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5680,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166),(R Z6654 u104 104),(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166),(R (R (R (R u38 Z1945 38) u46 46) u54 54) u166 166)⟩,⟨(R u126 Z3206 126),(R Z7657 u47 47),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5858 u117 117),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2250,Z6852,Z2250,Z2250⟩,⟨Z3547,(R (R Z7843 u47 47) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R u77 Z641 77),Z5305,(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R u63 Z1563 63),Z6136,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u121 Z2547 121),(R Z7025 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4227⟩,⟨⟨(R u1 Z817 1),(R Z5528 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R Z6394 u116 116),Z1765,Z1765⟩,⟨(R (R Z2877 u117 117) u127 127),Z7490,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4667⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4927,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z887,Z5590,Z887,Z887⟩,⟨Z1819,(R Z6476 u104 104),Z1819,Z1819⟩,⟨(R u121 Z2955 121),(R (R Z7529 u28 28) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R Z5088 u84 84),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1121,Z5762,Z1121,Z1121⟩,⟨(R Z2055 u56 56),(R Z6726 u104 104),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3355,(R (R Z7743 u28 28) u104 104),Z3355,Z3355⟩⟩,⟨⟨Z493,Z5216,Z493,Z493⟩,⟨Z1368,Z5996,Z1368,Z1368⟩,⟨(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),Z6887,(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173),(R (R (R (R Z2320 u13 13) u46 46) u61 61) u173 173)⟩,Z3793⟩,⟨⟨Z689,(R Z5445 u107 107),Z689,Z689⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6194 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2637 u179 179),(R Z7156 u116 116),(R Z2637 u179 179),(R Z2637 u179 179)⟩,Z4415⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4966,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z941,(R (R Z5621 u107 107) u117 117),Z941,Z941⟩,⟨Z1835,(R (R Z6552 u28 28) u104 104),Z1835,Z1835⟩,⟨(R u57 Z3021 57),Z7582,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5111 u84 84) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1148 7),(R (R Z5792 u107 107) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2151,Z6793,Z2151,Z2151⟩,⟨Z3413,(R (R Z7768 u28 28) u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z578 76),Z5250,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1389,Z6032,Z1389,Z1389⟩,⟨Z2431,Z6947,Z2431,Z2431⟩,Z4074⟩,⟨⟨(R u71 Z748 71),(R (R Z5477 u107 107) u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),Z6294,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2670,(R Z7276 u116 116),Z2670,Z2670⟩,Z4494⟩⟩,⟨⟨⟨Z87,Z5015,Z87,Z87⟩,⟨Z982,(R Z5663 u107 107),Z982,Z982⟩,⟨Z1871,Z6614,Z1871,Z1871⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7616 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z5136 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1205 u56 56),(R Z5824 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2193,Z6833,Z2193,Z2193⟩,⟨Z3498,(R Z7813 u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5281 u107 107) u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u77 Z1487 77),(R Z6090 u47 47),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6992 u28 28),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,(R Z4150 u84 84)⟩,⟨⟨(R u76 Z795 76),Z5509,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1741,(R Z6338 u47 47),Z1741,Z1741⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7446 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4603 u107 107)⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z5043 u117 117),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1076,Z5685,Z1076,Z1076⟩,⟨Z1977,(R Z6664 u47 47),Z1977,Z1977⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7676 u116 116),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),(R Z5167 u84 84),(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨(R u121 Z1276 121),Z5958,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2259,(R Z6858 u104 104),Z2259,Z2259⟩,⟨Z3610,(R (R Z7852 u47 47) u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),Z5423,(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨Z1580,Z6146,Z1580,Z1580⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7031 u47 47),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4245⟩,⟨⟨(R u65 Z845 65),(R Z5552 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,Z6416,Z1773,Z1773⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z7498 u47 47),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,(R Z4695 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4933 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),Z5596,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1823,Z6490,Z1823,Z1823⟩,⟨(R u121 Z2959 121),(R Z7543 u47 47),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z5093 u84 84) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1126,Z5768,Z1126,Z1126⟩,⟨(R u57 Z2091 57),(R Z6743 u104 104),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3373,(R (R Z7749 u28 28) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R Z515 u12 12),Z5223,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1373,Z6006,Z1373,Z1373⟩,⟨(R u77 Z2334 77),(R Z6891 u28 28),(R u77 Z2334 77),(R u77 Z2334 77)⟩,Z3823⟩,⟨⟨Z704,(R Z5450 u117 117),Z704,Z704⟩,⟨Z1643,Z6202,Z1643,Z1643⟩,⟨Z2656,Z7189,Z2656,Z2656⟩,Z4439⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4983,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z961,Z5627,Z961,Z961⟩,⟨(R Z1839 u164 164),(R (R Z6562 u28 28) u116 116),(R Z1839 u164 164),(R Z1839 u164 164)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7589 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z5118 u84 84) u107 107),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5798 u107 107) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6801 u104 104),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3424,(R Z7780 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z582 76),Z5256,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1393,Z6044,Z1393,Z1393⟩,⟨(R Z2451 u127 127),(R Z6956 u47 47),(R Z2451 u127 127),(R Z2451 u127 127)⟩,(R Z4087 u107 107)⟩,⟨⟨Z762,Z5483,Z762,Z762⟩,⟨(R u65 Z1700 65),Z6308,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2680,(R (R Z7290 u47 47) u116 116),Z2680,Z2680⟩,(R Z4555 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5021 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1023,(R Z5668 u117 117),Z1023,Z1023⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),(R Z6634 u104 104),(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z7631 u47 47),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),(R Z5151 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 Z1217 120),(R Z5833 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2212 u47 47) u171 171),(R Z6840 u28 28),(R (R Z2212 u47 47) u171 171),(R (R Z2212 u47 47) u171 171)⟩,⟨Z3505,(R (R Z7825 u104 104) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u76 Z598 76),Z5290,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u126 Z1536 126),Z6104,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6997 u28 28),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,(R Z4163 u84 84)⟩,⟨⟨Z799,Z5515,Z799,Z799⟩,⟨Z1754,(R Z6362 u28 28),Z1754,Z1754⟩,⟨(R u126 Z2816 126),Z7454,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4627⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5052 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1088,Z5693,Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R (R Z6678 u47 47) u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64) u191 191),(R (R Z7694 u28 28) u47 47),(R (R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u26 Z457 26),(R (R Z5174 u84 84) u117 117),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R Z1282 u90 90),Z5970,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2282,Z6865,Z2282,Z2282⟩,Z3645⟩,⟨⟨Z663,(R Z5427 u117 117),Z663,Z663⟩,⟨Z1591,(R Z6158 u47 47),Z1591,Z1591⟩,⟨Z2596,(R Z7092 u47 47),Z2596,Z2596⟩,Z4318⟩,⟨⟨(R u65 Z853 65),Z5560,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1789,Z6434,Z1789,Z1789⟩,⟨(R u57 Z2940 57),Z7506,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4904 u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31786 ok31786)
