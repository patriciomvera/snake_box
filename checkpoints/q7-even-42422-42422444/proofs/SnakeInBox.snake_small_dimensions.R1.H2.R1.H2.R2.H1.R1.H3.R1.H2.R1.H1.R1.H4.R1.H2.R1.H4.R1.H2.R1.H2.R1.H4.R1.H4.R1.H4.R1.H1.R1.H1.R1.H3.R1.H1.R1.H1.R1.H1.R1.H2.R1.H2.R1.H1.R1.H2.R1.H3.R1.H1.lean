import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s27193 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9150359765465805717532) (lf 90117) (lf 90117)) (node (lf 12416589961) (lf 1130514568150859812) (lf 12416589961) (lf 12416589961)) (lf 1679437) (lf 3195139)) (node (node (lf 1400971) (lf 9150539925943575281722) (lf 1400971) (lf 1400971)) (node (lf 62125695688749) (lf 101164197412872) (lf 62125695688749) (lf 62125695688749)) (lf 1098997070629994644) (lf 3195211)) (node (node (lf 12013723795) (lf 119853881704534) (lf 12013723795) (lf 12013723795)) (node (lf 16711622837) (lf 999917870841004058) (lf 16711622837) (lf 16711622837)) (lf 57731139264581) (lf 954862086377865268)) (node (node (lf 10625612834976808796176) (lf 1130500272888872972) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 14161584323) (lf 1974385) (lf 116559775957036))) (node (node (node (lf 1204359) (lf 8043735273822407524396) (lf 1204359) (lf 1204359)) (node (lf 6862972516324592599178) (lf 1130512369530224682) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 6375989319) (lf 3293453)) (node (node (lf 139271) (lf 1080966172667363386) (lf 139271) (lf 139271)) (node (lf 132504104607917) (lf 8191020978444014092300) (lf 132504104607917) (lf 132504104607917)) (lf 1794139) (lf 12080734260)) (node (node (lf 1237015) (lf 8412724223781565628506) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 792726999885283370) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 65428391780391) (lf 102263910383674)) (node (node (lf 2617548835) (lf 1130525562193559572) (lf 2617548835) (lf 2617548835)) (lf 14295867589) (lf 2056439) (lf 12483117114))) (node (node (node (lf 4630814725) (lf 1116987273641803820) (lf 4630814725) (lf 4630814725)) (node (lf 103915460059301) (lf 138001998348358) (lf 103915460059301) (lf 103915460059301)) (lf 1974479) (lf 3293467)) (node (node (lf 1695883) (lf 1080969471202246720) (lf 1695883) (lf 1695883)) (node (lf 12550824099) (lf 8191327223218675843084) (lf 12550824099) (lf 12550824099)) (lf 6376087631) (lf 15436177510)) (node (node (lf 18143888236557) (lf 1117015860944126048) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575611) (lf 118759604682840) (lf 12953575611) (lf 12953575611)) (lf 1621361843598311524) (lf 1026937272601968724)) (node (node (lf 15369281699) (lf 137999446966298) (lf 15369281699) (lf 15369281699)) (lf 13893165251) (lf 991351) (lf 126458065109076))) (node (node (node (lf 1122439) (lf 1008905279691817012) (lf 1122439) (lf 1122439)) (node (lf 7449468971) (lf 138001863475268) (lf 7449468971) (lf 7449468971)) (lf 14295916691) (lf 3211569)) (node (node (lf 10805715085) (lf 1080980466318360660) (lf 10805715085) (lf 10805715085)) (node (lf 12819259559) (lf 855785094202769428) (lf 12819259559) (lf 12819259559)) (lf 15101321433) (lf 85771235967004)) (node (node (lf 6375612447) (lf 1130500272620437512) (lf 6375612447) (lf 6375612447)) (lf 106115691389089) (lf 62129856929895) (lf 1117015861950873696)) (node (node (lf 1324114368157466630) (lf 1130496975696117792) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 58829174317131) (lf 2056411) (lf 125359358771296)))) (node (node (node (node (lf 286727) (lf 8412697168098940895260) (lf 286727) (lf 286727)) (node (lf 101166882275464) (lf 1130500274633703462) (lf 101166882275464) (lf 101166882275464)) (lf 5167939596) (lf 3285391)) (node (node (lf 80999653353768227677749252) (lf 8265123232001670463546) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 62126769446929) (lf 666609712409772044) (lf 62126769446929) (lf 62126769446929)) (lf 52232641372183) (lf 3318163)) (node (node (lf 46732801187861) (lf 1035951066443415638) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 999900283084193824) (lf 34638576050203) (lf 34638576050203)) (lf 55531914428452) (lf 1026919680415924276)) (node (node (lf 123705863954589) (lf 1130514566540247052) (lf 123705863954589) (lf 123705863954589)) (lf 15235342531) (lf 7584202800) (lf 11543593004))) (node (node (node (lf 1335435) (lf 94565114232876) (lf 1335435) (lf 1335435)) (node (lf 837765199679471754) (lf 138000118644778) (lf 837765199679471754) (lf 837765199679471754)) (lf 1695943) (lf 3260687)) (node (node (lf 253963) (lf 8043735284817523802176) (lf 253963) (lf 253963)) (node (lf 8855301943827497320592) (lf 909804095509053452) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 51683154083866) (lf 14228185172)) (node (node (lf 86871553228934) (lf 9150593986731289870426) (lf 86871553228934) (lf 86871553228934)) (node (lf 12685107357) (lf 101166479114282) (lf 12685107357) (lf 12685107357)) (lf 131407143297191) (lf 105562445267008)) (node (node (lf 6644129827) (lf 1130493676490096662) (lf 6644129827) (lf 6644129827)) (lf 15369543813) (lf 2056419) (lf 119859653066816))) (node (node (node (lf 13221568645) (lf 8265060178308352278580) (lf 13221568645) (lf 13221568645)) (node (lf 8707709976289488486564) (lf 16845832296) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 16175079629) (lf 3162407)) (node (node (lf 1433759) (lf 8855392030659290234956) (lf 1433759) (lf 1433759)) (node (lf 3557179412) (lf 909808493555564564) (lf 3557179412) (lf 3557179412)) (lf 123710025195727) (lf 16644104312)) (node (node (lf 15944663597068) (lf 9150666049822886068324) (lf 15944663597068) (lf 15944663597068)) (node (lf 12953575583) (lf 130854232637544) (lf 12953575583) (lf 12953575583)) (lf 60480320979018) (lf 1035947770391609434)) (node (node (lf 11611185285) (lf 138000520839194) (lf 11611185285) (lf 11611185285)) (lf 1630405) (lf 974935) (lf 14630469718))) (node (node (node (lf 1122313) (lf 1116991671688314932) (lf 1122313) (lf 1122313)) (node (lf 11879702699) (lf 138001997692998) (lf 11879702699) (lf 11879702699)) (lf 1744981) (lf 3244351)) (node (node (lf 1187977) (lf 9150566961834990714964) (lf 1187977) (lf 1187977)) (node (lf 1107989974287270054) (lf 1071957876316946452) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 123709958062240) (lf 837764092583575559)) (node (node (lf 4228112407) (lf 1130514566271811592) (lf 4228112407) (lf 4228112407)) (lf 869299194305118384) (lf 7449960551) (lf 1080990363735162982)) (node (node (lf 1433767) (lf 1130511269347491872) (lf 1433767) (lf 1433767)) (lf 58829979607107) (lf 2007229) (lf 126459138850916)))) (node (node (node (node (lf 548883) (lf 7084387488397454164012) (lf 548883) (lf 548883)) (node (lf 58827831877675) (lf 1130514568285077542) (lf 58827831877675) (lf 58827831877675)) (lf 130305886871693) (lf 3178761)) (node (node (lf 95118293049477) (lf 8855419042361449857082) (lf 95118293049477) (lf 95118293049477)) (node (lf 11216124835161333678096) (lf 6272559594774731063308) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 53332287348821) (lf 3244399)) (node (node (lf 117108525670533) (lf 1035953265466703958) (lf 117108525670533) (lf 117108525670533)) (node (lf 34088820228122) (lf 765702103586127908) (lf 34088820228122) (lf 34088820228122)) (lf 9003074083391570215076) (lf 918836587893719098)) (node (node (lf 123708011454621) (lf 137998641610772) (lf 123708011454621) (lf 123708011454621)) (lf 1613893) (lf 974931) (lf 12080300084))) (node (node (node (lf 1597603) (lf 981879283881033772) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 1130511270421233712) (lf 24741897609229) (lf 24741897609229)) (lf 14966972619) (lf 3227927)) (node (node (lf 81605370723245044590002182) (lf 8855419045659984740416) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3959840787) (lf 828755799320117260) (lf 3959840787) (lf 3959840787)) (lf 137453652033738) (lf 1138774)) (node (node (lf 50031738740763) (lf 9150621008329054142554) (lf 50031738740763) (lf 50031738740763)) (node (lf 12685058221) (lf 972881985465417790) (lf 12685058221) (lf 12685058221)) (lf 1108012517094375590) (lf 1008918476045942860)) (node (node (lf 15235063971) (lf 138001058545686) (lf 15235063971) (lf 15235063971)) (lf 125908377182341) (lf 1859763) (lf 136352327729216))) (node (node (node (lf 11074183301) (lf 954862084163272756) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488437388) (lf 1130514569895690302) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1974417) (lf 3309863)) (node (node (lf 1187857) (lf 1117004865827684428) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424759972) (lf 8781370836397368541204) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 1008928926708908190) (lf 837755301926486044)) (node (node (lf 103364831715476) (lf 1117024657037197418) (lf 103364831715476) (lf 103364831715476)) (node (lf 1581121) (lf 1071978764487688286) (lf 1581121) (lf 1581121)) (lf 16175177957) (lf 1080983766665396314)) (node (node (lf 15369281669) (lf 138001997414426) (lf 15369281669) (lf 15369281669)) (lf 14564253833) (lf 2039929) (lf 868438))) (node (node (node (lf 145136138895364) (lf 8043645209526441345082) (lf 145136138895364) (lf 145136138895364)) (node (lf 11745452199) (lf 1130534361910591562) (lf 11745452199) (lf 11745452199)) (lf 46734747664404) (lf 3178821)) (node (node (lf 1543675923) (lf 9150593983432754987092) (lf 1543675923) (lf 1543675923)) (node (lf 1107989973884518550) (lf 101165136936982) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 7181492323) (lf 1008900883859898412)) (node (node (lf 12819112095) (lf 1103463281961631756) (lf 12819112095) (lf 12819112095)) (lf 869298094524989600) (lf 110620845065368920025317422) (lf 136348770959466)) (node (node (lf 12416508069) (lf 137999447556128) (lf 12416508069) (lf 12416508069)) (lf 99740291233317385788735498) (lf 7986864191) (lf 131956831289446)))) (node (node (node (node (lf 1204357) (lf 864785693569187884) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 1130500274902138922) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1695823) (lf 3293449)) (node (node (lf 7527046280383705464964) (lf 9150611983537613340730) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16174686383) (lf 7231790286609372577804) (lf 16174686383) (lf 16174686383)) (lf 15101272277) (lf 3187075)) (node (node (lf 954848892909928580) (lf 126450951569494) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227824150620029098) (lf 101166076461092) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 61029942616103) (lf 1008908580441292858)) (node (node (lf 1008911880453079196) (lf 134702523645972) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 14295802051) (lf 679987) (lf 136351522422836))) (node (node (node (lf 1409359877) (lf 1035922479409578028) (lf 1409359877) (lf 1409359877)) (node (lf 24741830492172) (lf 1130525564072607792) (lf 24741830492172) (lf 24741830492172)) (lf 16040845519) (lf 3162395)) (node (node (lf 1433745) (lf 9150611986836148224064) (lf 1433745) (lf 1433745)) (node (lf 12148170899) (lf 792710507210866700) (lf 12148170899) (lf 12148170899)) (lf 6510338135) (lf 15301927012)) (node (node (lf 85232590957989897477251082) (lf 9150612004428334268512) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362592315) (lf 108864000032838) (lf 4362592315) (lf 4362592315)) (lf 66527500755045) (lf 981901276059746388)) (node (node (lf 1351717) (lf 1130514567211335702) (lf 1351717) (lf 1351717)) (lf 12027736546106338197510) (lf 2007269) (lf 14227783764))) (node (node (node (lf 73735) (lf 98963160743988) (lf 73735) (lf 73735)) (node (lf 4228259887) (lf 1130534361105285182) (lf 4228259887) (lf 4228259887)) (lf 6107603027) (lf 3244331)) (node (node (lf 2214731785) (lf 8855473095452583051340) (lf 2214731785) (lf 2214731785)) (node (lf 12819308723) (lf 828755799856988180) (lf 12819308723) (lf 12819308723)) (lf 6510329944) (lf 981870490002604060)) (node (node (lf 1302559) (lf 1130491476527284232) (lf 1302559) (lf 1302559)) (lf 4362469408) (lf 15906676909) (lf 1117012563684425818)) (node (node (lf 8412526040113556504708) (lf 16845176858) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1777801) (lf 8121139288) (lf 125358956118106))) (node (node (node (lf 221195) (lf 8043699252721969889338) (lf 221195) (lf 221195)) (node (lf 16040452263) (lf 138004682096744) (lf 16040452263) (lf 16040452263)) (lf 1098997070630109380) (lf 3227975)) (node (node (lf 5570256915) (lf 9150666041026793046100) (lf 5570256915) (lf 5570256915)) (node (lf 1581241) (lf 101166881308698) (lf 1581241) (lf 1581241)) (lf 15504007363) (lf 1116987274916986924)) (node (node (lf 14966841503) (lf 1130491476795719692) (lf 14966841503) (lf 14966841503)) (lf 5033746499) (lf 1080995317645164718) (lf 125354795368476)) (node (node (lf 12416508041) (lf 1130500274499485732) (lf 12416508041) (lf 12416508041)) (lf 927853687049044106) (lf 7919747134) (lf 136355548954736))))) (node (node (node (node (node (lf 155653) (lf 7527109337371195686940) (lf 155653) (lf 155653)) (node (lf 828759099600830600) (lf 1130525563267301412) (lf 828759099600830600) (lf 828759099600830600)) (lf 42336231399437) (lf 3219847)) (node (node (lf 1663115) (lf 981886979388653626) (lf 1663115) (lf 1663115)) (node (lf 35737416605713) (lf 8191327221019652587528) (lf 35737416605713) (lf 35737416605713)) (lf 52232775721031) (lf 3260747)) (node (node (lf 14161207443) (lf 1080983764853276758) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 122052770775066) (lf 16711688377) (lf 16711688377)) (lf 57731139018789) (lf 981883684142137396)) (node (node (lf 10625756950164884652048) (lf 138001058463756) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 15235326147) (lf 62129856913457) (lf 11543429164))) (node (node (node (lf 1335431) (lf 981879282807259180) (lf 1335431) (lf 1335431)) (node (lf 783720904639398026) (lf 1130514568553513002) (lf 783720904639398026) (lf 783720904639398026)) (lf 7449731143) (lf 3162383)) (node (node (lf 253969) (lf 1116994970223198266) (lf 253969) (lf 253969)) (node (lf 132503030833297) (lf 666609717644263436) (lf 132503030833297) (lf 132503030833297)) (lf 52232909840411) (lf 12483387450)) (node (node (lf 1252017190627065862) (lf 8486511200076538052698) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 12953559227) (lf 909828291207708714) (lf 12953559227) (lf 12953559227)) (lf 61029808136231) (lf 1080966174479351866)) (node (node (lf 2885984291) (lf 1130534358286712852) (lf 2885984291) (lf 2885984291)) (lf 15369609413) (lf 2023651) (lf 131953878499386))) (node (node (node (lf 9463472261) (lf 9150666019036560490540) (lf 9463472261) (lf 9463472261)) (node (lf 95119232770189) (lf 138002266783818) (lf 95119232770189) (lf 95119232770189)) (lf 1843405) (lf 3178785)) (node (node (lf 1302663) (lf 1116998268758081600) (lf 1302663) (lf 1302663)) (node (lf 12550824083) (lf 999876090070286348) (lf 12550824083) (lf 12550824083)) (lf 6376087583) (lf 1138794)) (node (node (lf 15944730714125) (lf 9150666047623862812768) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405487) (lf 1071975470918910040) (lf 106115691405487) (lf 106115691405487)) (lf 61030076801099) (lf 1117009264881107028)) (node (node (lf 125905692565667) (lf 137999715434522) (lf 125905692565667) (lf 125905692565667)) (lf 15503777987) (lf 8121147495) (lf 14227947604))) (node (node (node (lf 1237127) (lf 8855446060660679245876) (lf 1237127) (lf 1237127)) (node (lf 4228243495) (lf 1130534361507938372) (lf 4228243495) (lf 4228243495)) (lf 14698569923) (lf 3244337)) (node (node (lf 11879456909) (lf 1117009263874195540) (lf 11879456909) (lf 11879456909)) (node (lf 12819161239) (lf 909828289731313684) (lf 12819161239) (lf 12819161239)) (lf 123710025179297) (lf 1080949681804935196)) (node (node (lf 2080595991) (lf 138001058430984) (lf 2080595991) (lf 2080595991)) (lf 106115691323553) (lf 7584211051) (lf 1117018061242564708)) (node (node (lf 1324114368627269638) (lf 1130500274231050272) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 50032947060803) (lf 2056379) (lf 126458870415456)))) (node (node (node (node (lf 286731) (lf 1035913683316555804) (lf 286731) (lf 286731)) (node (lf 101166882259080) (lf 138001058676774) (lf 101166882259080) (lf 101166882259080)) (lf 13758980293) (lf 3293443)) (node (node (lf 81000833945388945089052676) (lf 8412697184591615311930) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11215908654132681342992) (lf 5903624713299868942348) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 4353854988144777773126) (lf 3228009)) (node (node (lf 117108525670547) (lf 123152416637014) (lf 117108525670547) (lf 117108525670547)) (node (lf 32439015923739) (lf 101165808025632) (lf 32439015923739) (lf 32439015923739)) (lf 1099008066820260036) (lf 1035926879670681652)) (node (node (lf 123708011454623) (lf 1130525561656688652) (lf 123708011454623) (lf 123708011454623)) (lf 14161633475) (lf 16175194289) (lf 131952938975276))) (node (node (node (lf 1597579) (lf 1116987273641639980) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 1130534359763107882) (lf 1417261) (lf 1417261)) (lf 1827023) (lf 3293455)) (node (node (lf 385055) (lf 9150539929242110165056) (lf 385055) (lf 385055)) (node (lf 1466419) (lf 6272613637970259607564) (lf 1466419) (lf 1466419)) (lf 1126021967331868874) (lf 14228217940)) (node (node (lf 32437539397651) (lf 9150612001129799385178) (lf 32437539397651) (lf 32437539397651)) (node (lf 12953559221) (lf 909828291610361904) (lf 12953559221) (lf 12953559221)) (lf 1108016365720846534) (lf 1080969471201902599)) (node (node (lf 11208532131) (lf 1130494776001740822) (lf 11208532131) (lf 11208532131)) (lf 125908377247941) (lf 2056403) (lf 123158187999296))) (node (node (node (lf 10000375941) (lf 9150503893848021368884) (lf 10000375941) (lf 10000375941)) (node (lf 8707655931444491223180) (lf 138004682702958) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 16174915729) (lf 3211559)) (node (node (lf 1695903) (lf 9150539935839179931724) (lf 1695903) (lf 1695903)) (node (lf 29140413874196) (lf 1071938082556821524) (lf 29140413874196) (lf 29140413874196)) (lf 123160269373646) (lf 16644137080)) (node (node (lf 17594132365324) (lf 1080990361923174502) (lf 17594132365324) (lf 17594132365324)) (node (lf 12819325103) (lf 8191327255104513048646) (lf 12819325103) (lf 12819325103)) (lf 60480320978986) (lf 119853881704455)) (node (node (lf 15369347237) (lf 16845832218) (lf 15369347237) (lf 15369347237)) (lf 14564253893) (lf 16712130791) (lf 15033172054))) (node (node (node (lf 1188959098322862084) (lf 9150666023434607001652) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879702695) (lf 1130534361642156102) (lf 11879702695) (lf 11879702695)) (lf 48933972254741) (lf 3277119)) (node (node (lf 1319057) (lf 8486511196778003169364) (lf 1319057) (lf 1319057)) (node (lf 1107989974287270038) (lf 101165136298006) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 1859683) (lf 837764098019508268)) (node (node (lf 6375596055) (lf 1130525561388253192) (lf 6375596055) (lf 6375596055)) (lf 869299194305118368) (lf 7449960527) (lf 1117019160754192486)) (node (node (lf 15503581351) (lf 1130512368859136032) (lf 15503581351) (lf 15503581351)) (lf 99739700883462732043010058) (lf 1941693) (lf 15301689444)))) (node (node (node (node (lf 548899) (lf 8043618180232095678508) (lf 548899) (lf 548899)) (node (lf 32438747488291) (lf 1130525563401519142) (lf 32438747488291) (lf 32438747488291)) (lf 15906480325) (lf 3211529)) (node (node (lf 112711552966797) (lf 9150566947541339553850) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879702701) (lf 6493920523659648335884) (lf 11879702701) (lf 11879702701)) (lf 66526426882133) (lf 3285391)) (node (node (lf 117110136348821) (lf 125351439925334) (lf 117110136348821) (lf 117110136348821)) (node (lf 32438948806682) (lf 792723701350400036) (lf 32438948806682) (lf 32438948806682)) (lf 1099008066820014244) (lf 954865384912748602)) (node (node (lf 123708011454609) (lf 1130491477332590612) (lf 123708011454609) (lf 123708011454609)) (lf 55531042086981) (lf 974899) (lf 123157382692916))) (node (node (node (lf 7158066364012550996100) (lf 9150566939844758159404) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 1130512369932877872) (lf 26941055082509) (lf 26941055082509)) (lf 16040714443) (lf 3277079)) (node (node (lf 1187979) (lf 9150566950839874437184) (lf 1187979) (lf 1187979)) (node (lf 1482931) (lf 7453250294686092181516) (lf 1482931) (lf 1482931)) (lf 1826911) (lf 14630871130)) (node (node (lf 50031738707987) (lf 1080983764853407834) (lf 50031738707987) (lf 50031738707987)) (node (lf 12685058205) (lf 104465953521726) (lf 12685058205) (lf 12685058205)) (lf 1108016365720617126) (lf 1035940073810214988)) (node (node (lf 11476983971) (lf 1130507970141470742) (lf 11476983971) (lf 11476983971)) (lf 8412670172895966150788) (lf 1728691) (lf 123158993305676))) (node (node (node (lf 13221666949) (lf 9150539922645040398388) (lf 13221666949) (lf 13221666949)) (node (lf 1433647) (lf 1130522266477199422) (lf 1433647) (lf 1433647)) (lf 1080987069697327248) (lf 3326247)) (node (node (lf 1140957193) (lf 8855446073854818779212) (lf 1140957193) (lf 1140957193)) (node (lf 9002857885867424759956) (lf 828752501322055700) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 123160269275294) (lf 918820095219302428)) (node (node (lf 103364831715468) (lf 1130480481410842632) (lf 103364831715468) (lf 103364831715468)) (lf 35738356162593) (lf 16175177933) (lf 1117012562409111559)) (node (node (lf 125906229502117) (lf 138002265882650) (lf 125906229502117) (lf 125906229502117)) (lf 1777861) (lf 66528440295513) (lf 16107044950))) (node (node (node (lf 145136608681990) (lf 8486367067296275890234) (lf 145136608681990) (lf 145136608681990)) (node (lf 12819226795) (lf 1130534362850115672) (lf 12819226795) (lf 12819226795)) (lf 119311307530389) (lf 3195205)) (node (node (lf 1812111379) (lf 9150611997831264501844) (lf 1812111379) (lf 1812111379)) (node (lf 12953526453) (lf 8191327228716233981974) (lf 12953526453) (lf 12953526453)) (lf 15504023779) (lf 1035922481624170540)) (node (node (lf 14966595743) (lf 1130484879725854732) (lf 14966595743) (lf 14966595743)) (lf 1597507) (lf 132507192058031) (lf 1117024658312331376)) (node (node (lf 11208532105) (lf 1130534359092019232) (lf 11208532105) (lf 11208532105)) (lf 120410416455883) (lf 7986733119) (lf 136354877866086)))) (node (node (node (node (lf 1335429) (lf 9150449846254446313516) (lf 1335429) (lf 1335429)) (node (lf 90068884532267570048622602) (lf 138001058709546) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 5302214727) (lf 3178765)) (node (node (lf 7527046286980976582794) (lf 1035930175990972474) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12953460909) (lf 7305577262904345001996) (lf 12953460909) (lf 12953460909)) (lf 16711885013) (lf 3219847)) (node (node (lf 954862087519248530) (lf 1080990361923141718) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1126004373065261234) (lf 972878685722574886) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 57731273252903) (lf 1026922978950807610)) (node (node (lf 1008911880453079184) (lf 1130507970007253012) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 15369543875) (lf 64877763379250) (lf 12482953274))) (node (node (node (lf 2483101701) (lf 8855473077860397006892) (lf 2483101701) (lf 2483101701)) (node (lf 26391299260428) (lf 138000521297968) (lf 26391299260428) (lf 26391299260428)) (lf 1695949) (lf 3195163)) (node (node (lf 1695889) (lf 1035933474525855808) (lf 1695889) (lf 1695889)) (node (lf 1532083) (lf 972878683977744396) (lf 1532083) (lf 1532083)) (lf 6510338127) (lf 15301959780)) (node (node (lf 85232590957989897410068490) (lf 8855473106447699329120) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592303) (lf 999910180299456586) (lf 4362592303) (lf 4362592303)) (lf 66528037642343) (lf 981901276328181844)) (node (node (lf 55528894341157) (lf 1130525562327777302) (lf 55528894341157) (lf 55528894341157)) (lf 12027736550504384708614) (lf 2007253) (lf 119860995244116))) (node (node (node (lf 188423) (lf 1116991671688151092) (lf 188423) (lf 188423)) (node (lf 7449485359) (lf 1130514570298343492) (lf 7449485359) (lf 7449485359)) (lf 6107619411) (lf 3260715)) (node (node (lf 3288473609) (lf 9150621000632472748108) (lf 3288473609) (lf 3288473609)) (node (lf 12819308711) (lf 7453250299084138692628) (lf 12819308711) (lf 12819308711)) (lf 53332622901280) (lf 1008892087766876188)) (node (node (lf 2214846491) (lf 1130493675550572552) (lf 2214846491) (lf 2214846491)) (lf 106115691421873) (lf 15906480301) (lf 1035951068926492768)) (node (node (lf 1368103) (lf 138004682096666) (lf 1368103) (lf 1368103)) (lf 118760544960648) (lf 136905708437720) (lf 14630600794))) (node (node (node (lf 352267) (lf 918836585679126586) (lf 352267) (lf 352267)) (node (lf 16040583343) (lf 5460866824533992112136) (lf 16040583343) (lf 16040583343)) (lf 1098997070630109332) (lf 3260743)) (node (node (lf 10134659219) (lf 1008926169741606998) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 118759604551706) (lf 16711688377) (lf 16711688377)) (lf 15504007331) (lf 837768496066019380)) (node (node (lf 999903581619609750) (lf 1130493675819008012) (lf 999903581619609750) (lf 999903581619609750)) (lf 5570650179) (lf 131957436039342) (lf 131951865233436)) (node (node (lf 12416589989) (lf 138001058660388) (lf 12416589989) (lf 12416589989)) (lf 981897982156300426) (lf 7919616062) (lf 774704903586414620))))) (node (node (node (node (node (lf 286725) (lf 8043618171436002656284) (lf 286725) (lf 286725)) (node (lf 101166882275492) (lf 1130534359360454692) (lf 101166882275492) (lf 101166882275492)) (lf 5167988804) (lf 3227907)) (node (node (lf 1155085) (lf 102261695627322) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 999873891047030792) (lf 62126769446957) (lf 62126769446957)) (lf 52232775720983) (lf 3293515)) (node (node (lf 945853788350218387) (lf 1117012562409111638) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1531963) (lf 8191102054232423186464) (lf 1531963) (lf 1531963)) (lf 57181383442500) (lf 1008905281637974068)) (node (node (lf 10625756967207516225552) (lf 1130507969470382092) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 13624729795) (lf 7584202856) (lf 123156845821996))) (node (node (node (lf 1597575) (lf 1026915279752052780) (lf 1597575) (lf 1597575)) (node (lf 837765199746654346) (lf 1130522265135022122) (lf 837765199746654346) (lf 837765199746654346)) (lf 7449862223) (lf 3211535)) (node (node (lf 385041) (lf 9150666026733141884986) (lf 385041) (lf 385041)) (node (lf 12953460881) (lf 8781316788803793485836) (lf 12953460881) (lf 12953460881)) (lf 50033349713947) (lf 12886040640)) (node (node (lf 10256777031044682629126) (lf 1008926170412744794) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12685107381) (lf 972878685991010346) (lf 12685107381) (lf 12685107381)) (lf 131407143526599) (lf 1116994971498381370)) (node (node (lf 2886000675) (lf 137998775828502) (lf 2886000675) (lf 2886000675)) (lf 15369674949) (lf 2023635) (lf 136351925076026))) (node (node (node (lf 10000343173) (lf 864790091615698996) (lf 10000343173) (lf 10000343173)) (node (lf 97318390243469) (lf 134704671424600) (lf 97318390243469) (lf 97318390243469)) (lf 1974477) (lf 3211553)) (node (node (lf 1433735) (lf 9150666030031676768320) (lf 1433735) (lf 1433735)) (node (lf 1482805) (lf 765693303332225044) (lf 1482805) (lf 1482805)) (lf 6376054863) (lf 16107233392)) (node (node (lf 18143888187405) (lf 9150621013826612281444) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405471) (lf 122058139566174) (lf 106115691405471) (lf 106115691405471)) (lf 61030076604459) (lf 1026940571136852058)) (node (node (lf 125906229436579) (lf 137999849668634) (lf 125906229436579) (lf 125906229436579)) (lf 15503843527) (lf 8121147479) (lf 131955623329876))) (node (node (node (lf 1368199) (lf 9150593965840568942644) (lf 1368199) (lf 1368199)) (node (lf 7449468967) (lf 1130514570432561222) (lf 7449468967) (lf 7449468967)) (lf 14698569875) (lf 3309873)) (node (node (lf 1187981) (lf 8265123246295321624660) (lf 1187981) (lf 1187981)) (node (lf 16577454247) (lf 972878684514615316) (lf 16577454247) (lf 16577454247)) (lf 15101321377) (lf 1116978478823964700)) (node (node (lf 4228112411) (lf 1130507969201946632) (lf 4228112411) (lf 4228112411)) (lf 106115557105825) (lf 7584211047) (lf 126450951569419)) (node (node (lf 10847144907794593103878) (lf 138001058627616) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 58829979623499) (lf 2056429) (lf 131956428636256)))) (node (node (node (node (lf 548875) (lf 8855473069064303984668) (lf 548875) (lf 548875)) (node (lf 1400875) (lf 1130507971215212582) (lf 1400875) (lf 1400875)) (lf 13758980237) (lf 3318163)) (node (node (lf 81000834017446539126980612) (lf 8486484160886587736122) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124826914795126800) (lf 6051198665889813790732) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 4353854987594686316566) (lf 3309929)) (node (node (lf 117110136283283) (lf 1080987063388209238) (lf 117110136283283) (lf 117110136283283)) (node (lf 34088820293674) (lf 999887085186564128) (lf 34088820293674) (lf 34088820293674)) (lf 1099008066820260004) (lf 98965375500340)) (node (node (lf 106113677893777) (lf 1130534357749841932) (lf 106113677893777) (lf 106113677893777)) (lf 15235375299) (lf 132507124990128) (lf 136350985551916))) (node (node (node (lf 1335443) (lf 8412697176895033917484) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 138001058758704) (lf 26941055131685) (lf 26941055131685)) (lf 1958095) (lf 3326223)) (node (node (lf 647199) (lf 981890277923536960) (lf 647199) (lf 647199)) (node (lf 3959857203) (lf 7453205258689818394636) (lf 3959857203) (lf 3959857203)) (lf 137453853434066) (lf 1106006)) (node (node (lf 50029725442067) (lf 1035947768177016922) (lf 50029725442067) (lf 50029725442067)) (node (lf 12953559213) (lf 972878686393663536) (lf 12953559213) (lf 12953559213)) (lf 1108016365720846502) (lf 954875280517398604)) (node (node (lf 11476967587) (lf 1130496975025029142) (lf 11476967587) (lf 11476967587)) (lf 117111747289221) (lf 2056371) (lf 125357211287616))) (node (node (node (lf 11074117765) (lf 8043735278220454035508) (lf 11074117765) (lf 11074117765)) (node (lf 8707709976289488486540) (lf 1130511271360757822) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1974497) (lf 3227943)) (node (node (lf 1695919) (lf 1008918473160179788) (lf 1695919) (lf 1695919)) (node (lf 3557064724) (lf 6272613642368306118676) (lf 3557064724) (lf 3557064724)) (lf 1008928926708908190) (lf 774704907143184412)) (node (node (lf 88521223348365) (lf 1117019159479009382) (lf 88521223348365) (lf 88521223348365)) (node (lf 12819325087) (lf 999917871512141912) (lf 12819325087) (lf 12819325087)) (lf 60480320782378) (lf 119855827992666)) (node (node (lf 12148056197) (lf 138001460477978) (lf 12148056197) (lf 12148056197)) (lf 1777863) (lf 2040055) (lf 15301640278))) (node (node (node (lf 1188959098322862084) (lf 7527136375461634375738) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12819243183) (lf 1130525565817438282) (lf 12819243183) (lf 12819243183)) (lf 48384216547396) (lf 3309887)) (node (node (lf 1450129) (lf 1008922871877861460) (lf 1450129) (lf 1450129)) (node (lf 1107986675349635222) (lf 972878684648833046) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 6913040483) (lf 954857688331354156)) (node (node (lf 6375858207) (lf 137997836943368) (lf 6375858207) (lf 6375858207)) (lf 869299194305052832) (lf 7449960495) (lf 131948912394247)) (node (node (lf 1892519) (lf 1130514567882424352) (lf 1892519) (lf 1892519)) (lf 99740291179273090748661770) (lf 137455329968316) (lf 131956697071716)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764095804915756) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 58827831894059) (lf 137999850209318) (lf 58827831894059) (lf 58827831894059)) (lf 13758931085) (lf 3227913)) (node (node (lf 6346382602072256233604) (lf 9150593969139103825978) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132503030849709) (lf 828743704692031500) (lf 132503030849709) (lf 132503030849709)) (lf 66526963769431) (lf 3342703)) (node (node (lf 117110136283269) (lf 1080989262411497558) (lf 117110136283269) (lf 117110136283269)) (node (lf 105016045559979) (lf 972878685588357156) (lf 105016045559979) (lf 105016045559979)) (lf 1892455) (lf 981886982408585274)) (node (node (lf 864779649745649808) (lf 1130493676355878932) (lf 864779649745649808) (lf 864779649745649808)) (lf 11953868503918561476612) (lf 811091) (lf 125356405981236))) (node (node (node (lf 1089541) (lf 1008900881645305900) (lf 1089541) (lf 1089541)) (node (lf 26391299309604) (lf 1130514568956166192) (lf 26391299309604) (lf 26391299309604)) (lf 14966972615) (lf 3293463)) (node (node (lf 1187975) (lf 1008911876761583680) (lf 1187975) (lf 1187975)) (node (lf 12550840499) (lf 765688909446594572) (lf 12550840499) (lf 12550840499)) (lf 53332690034775) (lf 15033491552)) (node (node (lf 85231410240267290920763402) (lf 1117012562409242714) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12684992669) (lf 999906881764573252) (lf 12684992669) (lf 12684992669)) (lf 9076870067985174806694) (lf 1117004866834595916)) (node (node (lf 15235113123) (lf 1130511268676403222) (lf 15235113123) (lf 15235113123)) (lf 1630279) (lf 9224480056518695862450) (lf 131955086458956))) (node (node (node (lf 13221798021) (lf 981883680853770292) (lf 13221798021) (lf 13221798021)) (node (lf 3288719403) (lf 1130525565012131902) (lf 3288719403) (lf 3288719403)) (lf 1728595) (lf 3162411)) (node (node (lf 2214731789) (lf 9150593979034708475980) (lf 2214731789) (lf 2214731789)) (node (lf 9002839869819446395028) (lf 7453223277486374420500) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 122610177917086) (lf 954848892238331932)) (node (node (lf 103364630315148) (lf 1130485978969063432) (lf 103364630315148) (lf 103364630315148)) (lf 4362584112) (lf 16175177901) (lf 1117012563415990362)) (node (node (lf 125905692565637) (lf 138003205521434) (lf 125905692565637) (lf 125905692565637)) (lf 1613961) (lf 66528373178456) (lf 16643981398))) (node (node (node (lf 1122437) (lf 864793390150582330) (lf 1122437) (lf 1122437)) (node (lf 16040452267) (lf 138003608305758) (lf 16040452267) (lf 16040452267)) (lf 117112149942421) (lf 3162439)) (node (node (lf 1812127763) (lf 9150621005030519259220) (lf 1812127763) (lf 1812127763)) (node (lf 1515701) (lf 765699900402040858) (lf 1515701) (lf 1515701)) (lf 15369789635) (lf 94567328989228)) (node (node (lf 12819095703) (lf 1130485979237498892) (lf 12819095703) (lf 12819095703)) (lf 4765294659) (lf 131957436235982) (lf 10469687324)) (node (node (lf 12416589991) (lf 1130494776941264932) (lf 12416589991) (lf 12416589991)) (lf 120410282221763) (lf 7449862207) (lf 16107044970)))) (node (node (node (node (lf 1597573) (lf 9150503889449974857772) (lf 1597573) (lf 1597573)) (node (lf 90068884532267569981440010) (lf 1130507971483648042) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 6375989323) (lf 3195149)) (node (node (lf 7527046286980775231620) (lf 8855473085556978401338) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16174686381) (lf 7453151215494289850380) (lf 16174686381) (lf 16174686381)) (lf 16711950553) (lf 10470121500)) (node (node (lf 954862087049461892) (lf 1117019159478976598) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1126004373065261226) (lf 999900283486847014) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 56631493189671) (lf 1035930178205564986)) (node (node (lf 1008911880453062800) (lf 1130512368053829652) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 117111747289283) (lf 2056437) (lf 123157785346106))) (node (node (node (lf 4630585349) (lf 9150620983040286703660) (lf 4630585349) (lf 4630585349)) (node (lf 97318390292645) (lf 1130534360165761072) (lf 97318390292645) (lf 97318390292645)) (lf 15101190349) (lf 3244315)) (node (node (lf 1302667) (lf 8855473088855513284672) (lf 1302667) (lf 1302667)) (node (lf 1466531) (lf 999900281742016524) (lf 1466531) (lf 1466531)) (lf 6510338079) (lf 15436144742)) (node (node (lf 1286173) (lf 9150621011627589025888) (lf 1286173) (lf 1286173)) (node (lf 4362592287) (lf 111063023288394) (lf 4362592287) (lf 4362592287)) (lf 66528037642341) (lf 1008922873824018516)) (node (node (lf 11611185315) (lf 137998776467478) (lf 11611185315) (lf 11611185315)) (lf 12027736550504854511622) (lf 2007221) (lf 123159530176596))) (node (node (node (lf 319495) (lf 8265123228703135580212) (lf 319495) (lf 319495)) (node (lf 3154468903) (lf 1130522266879852612) (lf 3154468903) (lf 3154468903)) (lf 14698586323) (lf 3309867)) (node (node (lf 3288604689) (lf 9150666036628746534988) (lf 3288604689) (lf 3288604689)) (node (lf 12819308695) (lf 828759098391920660) (lf 12819308695) (lf 12819308695)) (lf 6510329888) (lf 1026906486276390940)) (node (node (lf 2214846487) (lf 1130494775062216712) (lf 2214846487) (lf 2214846487)) (lf 106115691421857) (lf 1080994217999302828) (lf 123154362876000)) (node (node (lf 1324083581831888902) (lf 1130493677161185312) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 1663051) (lf 136905708437688) (lf 131956025983066))) (node (node (node (lf 614411) (lf 8043735281518988918842) (lf 614411) (lf 614411)) (node (lf 8781505959783715651750) (lf 972878683709308936) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 9002984002601856041108) (lf 3293511)) (node (node (lf 12013707411) (lf 1026940568519524438) (lf 12013707411) (lf 12013707411)) (node (lf 2039993) (lf 122058139484186) (lf 2039993) (lf 2039993)) (lf 1035953273856082082) (lf 864790093830291508)) (node (node (lf 1318945) (lf 1130494775330652172) (lf 1318945) (lf 1318945)) (lf 6644392003) (lf 1080995317645164718) (lf 136349911810076)) (node (node (lf 11879620745) (lf 1130507971080994852) (lf 11879620745) (lf 11879620745)) (lf 981896882577490058) (lf 7382745150) (lf 8043555121041219354652))))) (node (node (node (node (node (lf 548869) (lf 837755299711893532) (lf 548869) (lf 548869)) (node (lf 101166211170440) (lf 1130496976098770982) (lf 101166211170440) (lf 101166211170440)) (lf 5167988748) (lf 3252619)) (node (node (lf 42334217805837) (lf 1116994970223034426) (lf 42334217805837) (lf 42334217805837)) (node (lf 62125695672337) (lf 5534689831825006821388) (lf 62125695672337) (lf 62125695672337)) (lf 48934106488855) (lf 3277151)) (node (node (lf 1220629) (lf 1026943867054456918) (lf 1220629) (lf 1220629)) (node (lf 34638576115739) (lf 972878685319921696) (lf 34638576115739) (lf 34638576115739)) (lf 57181383442468) (lf 1008905281906409524)) (node (node (lf 106113677910173) (lf 1130512367516958732) (lf 106113677910173) (lf 106113677910173)) (lf 14161600707) (lf 62129789796400) (lf 125355869110316))) (node (node (node (lf 1204363) (lf 1035922479141011500) (lf 1204363) (lf 1204363)) (node (lf 837764100167843978) (lf 1130525563669954602) (lf 837764100167843978) (lf 837764100167843978)) (lf 1695947) (lf 3244303)) (node (node (lf 647185) (lf 9150503900445091135552) (lf 647185) (lf 647185)) (node (lf 16174817457) (lf 765688905285713932) (lf 16174817457) (lf 16174817457)) (lf 51683154083914) (lf 13691347020)) (node (node (lf 10256777031044682629126) (lf 8855446081551400173658) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12685107373) (lf 999900283755282474) (lf 12685107373) (lf 12685107373)) (lf 135805726941383) (lf 105560230330379)) (node (node (lf 3422904355) (lf 1130491477466808342) (lf 3422904355) (lf 3422904355)) (lf 14295801989) (lf 2023603) (lf 12885606464))) (node (node (node (lf 11074084997) (lf 7822338320538517733428) (lf 11074084997) (lf 11074084997)) (node (lf 6936768500368374268044) (lf 138003608961118) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1679505) (lf 3244321)) (node (node (lf 1695879) (lf 8265096220299510841420) (lf 1695879) (lf 1695879)) (node (lf 3557179428) (lf 101165002080276) (lf 3557179428) (lf 3557179428)) (lf 105784551419033653416149022) (lf 16107266160)) (node (node (lf 17594132414484) (lf 1117018059967381604) (lf 17594132414484) (lf 17594132414484)) (node (lf 12953575599) (lf 1071978769453793374) (lf 12953575599) (lf 12953575599)) (lf 58830516477995) (lf 1035947770123173978)) (node (node (lf 12148121765) (lf 138000118136858) (lf 12148121765) (lf 12148121765)) (lf 1035941177349128326) (lf 974951) (lf 136353669906516))) (node (node (node (lf 1630343) (lf 9150620987438333214772) (lf 1630343) (lf 1630343)) (node (lf 7449600047) (lf 1130525565549002822) (lf 7449600047) (lf 7449600047)) (lf 981901281160872082) (lf 3211583)) (node (node (lf 10805715081) (lf 8855419056655101018196) (lf 10805715081) (lf 10805715081)) (node (lf 855785096216887446) (lf 999900282278887444) (lf 855785096216887446) (lf 855785096216887446)) (lf 15101272225) (lf 810742500255236140)) (node (node (lf 6375596059) (lf 1130512367248523272) (lf 6375596059) (lf 6375596059)) (lf 106115288670369) (lf 7584211023) (lf 126453166194790)) (node (node (lf 1368227) (lf 1130507970812559392) (lf 1368227) (lf 1368227)) (lf 58829979639883) (lf 2056381) (lf 136354475212896)))) (node (node (node (node (lf 286739) (lf 1080949679992946716) (lf 286739) (lf 286739)) (node (lf 32438747504683) (lf 1130512369261789222) (lf 32438747504683) (lf 32438747504683)) (lf 112713566560397) (lf 3350935)) (node (node (lf 112710479126669) (lf 981886980462428218) (lf 112710479126669) (lf 112710479126669)) (node (lf 91882494649641645491191824) (lf 6124985642184786214924) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1777753) (lf 3342697)) (node (node (lf 99516339626117) (lf 1117015860944044118) (lf 99516339626117) (lf 99516339626117)) (node (lf 34088820293658) (lf 828755800930730020) (lf 34088820293658) (lf 34088820293658)) (lf 1099004218327990436) (lf 1080962875944468532)) (node (node (lf 123705863938193) (lf 1130485979774369812) (lf 123705863938193) (lf 123705863938193)) (lf 8338874188302428700867) (lf 974947) (lf 116560312827956))) (node (node (node (lf 1597587) (lf 8486484153190006341676) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 1130507971886301232) (lf 26941055131661) (lf 26941055131661)) (lf 13893198023) (lf 3162391)) (node (node (lf 647215) (lf 981890278997311552) (lf 647215) (lf 647215)) (node (lf 3959840803) (lf 738667311682322444) (lf 3959840803) (lf 3959840803)) (lf 137453853434058) (lf 704523)) (node (node (lf 50031738724379) (lf 8855473103149164445786) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559197) (lf 999900284157935664) (lf 12953559197) (lf 12953559197)) (lf 1071983720075411622) (lf 981896878281670732)) (node (node (lf 12013838499) (lf 1130500273559961622) (lf 12013838499) (lf 12013838499)) (lf 125907840311429) (lf 1859795) (lf 131954281152576))) (node (node (node (lf 13221601413) (lf 8265096207105371308084) (lf 13221601413) (lf 13221601413)) (node (lf 8707709974640019669132) (lf 1130512370872401982) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1843345) (lf 3260711)) (node (node (lf 7600842271574581133446) (lf 1026932871938097228) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 99517816152213) (lf 7453205263087864905748) (lf 99517816152213) (lf 99517816152213)) (lf 123160269373598) (lf 810733704162213916)) (node (node (lf 87971467526284) (lf 9150666050922397696102) (lf 87971467526284) (lf 87971467526284)) (node (lf 864796144299262110) (lf 8781650096957661364312) (lf 864796144299262110) (lf 864796144299262110)) (lf 58830449360938) (lf 119856096428122)) (node (node (lf 15369412773) (lf 138001863180314) (lf 15369412773) (lf 15369412773)) (lf 1630345) (lf 2023655) (lf 15435874390))) (node (node (node (lf 1188959098322862084) (lf 864793388808405050) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 16040468655) (lf 138002266128458) (lf 16040468655) (lf 16040468655)) (lf 48384216547348) (lf 3350935)) (node (node (lf 1204243) (lf 8855446078252865290324) (lf 1204243) (lf 1204243)) (node (lf 1107989974287171734) (lf 999900282413105174) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 7181475939) (lf 981879286095626284)) (node (node (lf 10805829783) (lf 1130534357481406472) (lf 10805829783) (lf 10805829783)) (lf 869299194036617376) (lf 7449927759) (lf 131950724382826)) (node (node (lf 11879637157) (lf 1130525562998865952) (lf 11879637157) (lf 11879637157)) (lf 99740291233317385855918090) (lf 7986864223) (lf 136354743648356)))) (node (node (node (node (lf 1138821) (lf 9150422824656682041388) (lf 1138821) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 1130534359494672422) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1062962225558880396) (lf 3260681)) (node (node (lf 7526974222789667537028) (lf 1026922976736215098) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12953460911) (lf 7010429357724455305228) (lf 12953460911) (lf 12953460911)) (lf 66526963769429) (lf 3252619)) (node (node (lf 810733704834072708) (lf 1117018059967332438) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015911276715) (lf 999900283352629284) (lf 105015911276715) (lf 105015911276715)) (lf 61029942616135) (lf 981886982677020730)) (node (node (lf 1008894837821505680) (lf 1130500273425743892) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 11953940565911115702276) (lf 811059) (lf 131953475846196))) (node (node (node (lf 872488965) (lf 1026915280154820652) (lf 872488965) (lf 872488965)) (node (lf 26391299309580) (lf 1130522265537675312) (lf 26391299309580) (lf 26391299309580)) (lf 16040714439) (lf 3326231)) (node (node (lf 1302673) (lf 1026926275271098432) (lf 1302673) (lf 1302673)) (node (lf 12148170915) (lf 828759097855049740) (lf 12148170915) (lf 12148170915)) (lf 6510338139) (lf 15033524320)) (node (node (lf 85232590831888008332066826) (lf 9150666044325327929434) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 999907981276201030) (lf 1564735) (lf 1564735)) (lf 62129454243941) (lf 1117004867103031372)) (node (node (lf 8338730055520019054755) (lf 1130512368188047382) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 12027664488512300269574) (lf 2040053) (lf 136353133035596))) (node (node (node (lf 7231862348606289805445) (lf 1008905279020646452) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 3288719399) (lf 138001460822078) (lf 3288719399) (lf 3288719399)) (lf 5839167571) (lf 3195179)) (node (node (lf 3288473613) (lf 9150611993433217990732) (lf 3288473613) (lf 3288473613)) (node (lf 9002857884217955877012) (lf 828753600833699860) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 1843297) (lf 85771235803164)) (node (node (lf 846764701413179532) (lf 137997836304392) (lf 846764701413179532) (lf 846764701413179532)) (lf 4362584096) (lf 15906676941) (lf 1117012562409111563)) (node (node (lf 125906229436549) (lf 138003608223770) (lf 125906229436549) (lf 125906229436549)) (lf 14564237449) (lf 8121139304) (lf 123159932829786))) (node (node (node (lf 106507) (lf 8855301948771138011194) (lf 106507) (lf 106507)) (node (lf 12819226791) (lf 1130534363252768862) (lf 12819226791) (lf 12819226791)) (lf 119311307415701) (lf 3211591)) (node (node (lf 3422773267) (lf 1117009263874359380) (lf 3422773267) (lf 3422773267)) (node (lf 16711622837) (lf 909815090625380378) (lf 16711622837) (lf 16711622837)) (lf 15369789603) (lf 1080958477897957420)) (node (node (lf 14966579351) (lf 137998104739852) (lf 14966579351) (lf 14966579351)) (lf 5033730115) (lf 131957436235950) (lf 123155772080156)) (node (node (lf 11879637129) (lf 1130496975964553252) (lf 11879637129) (lf 11879637129)) (lf 8043708269824413548682) (lf 7919747166) (lf 16643981418)))) (node (node (node (node (lf 1138823) (lf 954857684774584364) (lf 1138823) (lf 1138823)) (node (lf 102816082665643) (lf 1130511270018580522) (lf 102816082665643) (lf 102816082665643)) (lf 7449731147) (lf 3244301)) (node (node (lf 139275) (lf 9150620990736868098106) (lf 139275) (lf 139275)) (node (lf 106114751766673) (lf 7969660049559096819724) (lf 106114751766673) (lf 106114751766673)) (lf 136354476007636) (lf 11543863340)) (node (node (lf 954862087519248516) (lf 136347495776342) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1126003273486450858) (lf 828759099868315690) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 65428391780423) (lf 102263641948218)) (node (node (lf 1335331) (lf 1130514567077117972) (lf 1335331) (lf 1335331)) (lf 125907840311491) (lf 2007219) (lf 125356808634426))) (node (node (node (lf 2483134469) (lf 1080958476085968940) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292621) (lf 138001461477438) (lf 97318390292621) (lf 97318390292621)) (lf 1843407) (lf 3277083)) (node (node (lf 1433739) (lf 9150620994035402981440) (lf 1433739) (lf 1433739)) (node (lf 1466515) (lf 101164465848332) (lf 1466515) (lf 1466515)) (lf 6376087639) (lf 15435874315)) (node (node (lf 18143888236565) (lf 1080987063388291168) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732417495893935505438) (lf 999917876880851032) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1621357445551800420) (lf 1008922874092453972)) (node (node (lf 12148056227) (lf 1130534358420930582) (lf 12148056227) (lf 12148056227)) (lf 98531217821735768159698950) (lf 2023543) (lf 125358553464916))) (node (node (node (lf 581639) (lf 9150566944242804670516) (lf 581639) (lf 581639)) (node (lf 4228243499) (lf 1130525565414785092) (lf 4228243499) (lf 4228243499)) (lf 14295916739) (lf 3178801)) (node (node (lf 9731940489) (lf 981901273039814740) (lf 9731940489) (lf 9731940489)) (node (lf 12416508055) (lf 7453277320681902964756) (lf 12416508055) (lf 12416508055)) (lf 6510280736) (lf 1035913685531148316)) (node (node (lf 4228128799) (lf 1130496974085505032) (lf 4228128799) (lf 4228128799)) (lf 106115691389105) (lf 1957999) (lf 123154631311456)) (node (node (lf 10847144907794593103878) (lf 1130494776672829472) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 50033081294923) (lf 1121531563521802424) (lf 136354072559706))) (node (node (node (lf 1155211) (lf 8412670162993851039802) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 999900281473581064) (lf 1450033) (lf 1450033)) (lf 1098995421161226388) (lf 3342663)) (node (node (lf 14161191059) (lf 1035947767908483158) (lf 14161191059) (lf 14161191059)) (node (lf 12953526453) (lf 12348882970) (lf 12953526453) (lf 12953526453)) (lf 1876069) (lf 918833289358835764)) (node (node (lf 53330676293661) (lf 1130496974353940492) (lf 53330676293661) (lf 53330676293661)) (lf 13624713411) (lf 131407076245678) (lf 112161729380396)) (node (node (lf 12416491657) (lf 1130512369127571492) (lf 12416491657) (lf 12416491657)) (lf 981897982089117834) (lf 3187075) (lf 8855211860285916020764))))))
set_option maxRecDepth 524288 in
private def p27193 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1094058483180fe17844d8805b10622f3c5214bc785b6286a31fc6930c7d20c6130807b0bc2107c2a288310432195c3018625016203744e084a313dd2ece2f385e3016e03845d94bc38bc606cc1144ba7974e0a7a2fec1a300f610542068a6314e201041bb8014853f2f0c5028a17034201742fe822b0bce17942f1829f014602ac0ac8bc713e62f9c51e824904e60d3c5efc35117ed2f4e5be828a853f2f0c5028a17034201745e9807f053e17f42f18bdf147a09b411f8a2b00f609745fd8c01069e0d7c0ee864d0d2e2f7431380cf083202c2600c5fd17a608fc515825d00f601740bc8a77176e2ffe058862717fb181c3268bc497f717f45ef8a3d17ce27cc06c896f17f205d42d685a104020bb25fcc26d0bc60a6c1a74bdf9786281450b81a10bfa179c2f2827f049209cc4ed807917be2f6c06e89f317c6292a5efc5e304e62f4c03f822900460a7c20c8bb7019e05e453b4bdb84ae0174414c82901612f0e5e985fd048609145158a3d00f609545e1815902f205d40b88a77137e27cc5db805b01ba02c431386070c9a2e9c5e28a168c1318243244bd982c6048a5e1cbd30bfa091451e8bf912de036c02c8bc313e6090c5158255053e178c5ec834f032a09dc0a68a1713462f1401c8be50c912f665ed8bc397862fe44b74bc397b209dc50b8bd30bfa091451e82431456069412a8bdf17852fe60ff8a4a97ef0a2c5be81dc97e71a643244bd982fa2f4c2fe82450bce178c1a782f906e12f4e5e980bd17b12f4e4c685fd17e22f9c4f980d500ee179c2f28bf31456093c5ec817902ea29dc4df89db0282016c5db8bc717a602c412e81ef142d2f662fe8bf104da178c5ec834e97eb1a6c31d4bf3931a17f45f88be713e603545e3826d00ee08ac2f185e1047a08a45028031007e276c0a080890c3617fc31c8bf3069e032c0bc817507fe29dc4df8a7101ea128c09b4bf38bfa2f645f8c5e70bca178c1268251010209cc5f7429f8bfa179c2f285e3016602dc05c834f053e0394126825117df06b41144bed886213525f5c6990ce92fa631d869b0c492f9e0b885e304da0d8c1a745fd8bfa292a5e9c0f500b62f4a414c8290c552eee5dd814100fe26325eec5ad0b42018c03282ec8bfb2f5c51585fd17c627cc5ee8a3d05ba0b6c4df8a1700b6069412e81fb04020774502896f0c9200ec06c8be58bfe18440354be38bc605c41b0834e97bb2f5c515825513e62f1c16e82db13b626fc50b80f5034a2f725f0c0f501622f4e31186250c4e17fc30186070c8618ec3188183026e12d409245fd817202fc5eb8a2b0bfa09b451e822d140a08bc4c6804d012a09dc50b81a504a60b744df81ff12de2f7c4f9814d17a52f7e02e81dd0c9217fc30880db178e2f74001806a97bb017409181dd17ab18cc349864e97a7276c07a816300ba268c0ff896f0072036c5e4c12300d6209631786098d3218422fec8250bfa18245ea8bc917ae28ac19b89bf17a617242fc46098bc21bbc5e480b702f205d40b88a77137e276c07a860914e22e14535848910452f6e4f9836114952f661af8a4a97af178c5e5c08117952f3e20683fa8bfb2f3c2f185e10bfa29dc5ea834f019a13525e9cbd301ea276a2fec5fd0946276a5eac2f914952f4e02d85e3069e094c13b8127142e18d40d2882983ba207630686508bfb12fc40e85fd10522f462778548979f179c2f080b7017a032c0bc817114ee276c4f984bf09462eec53883fb0ff610340a94bcd8ca202c4306862a979709cc1124bc993b6058c5e14bc782b6276a5e2c1a503b92f0e41289be97830a2c5dfc0b1177b197c341c6990c4518264ed89f317762edc03c85e70bc2128c3fe813702a6054431f804b01321824200868307d60ddc20a8a62977704f409f8141134626345dcc04b01292ede2f08421083a2ed65358b8514e1207640e85a10b3a0bf42ee4bb386e20d3a40ec337175220725d8c4b709b120762d4859d0bca142c37c85e1106621041d1839b10392ebe2e385f8903b20741fe83e514e12e0e0e78b82975b10d426a4bab8b82175a5d4c5c10bf12e9e16d8a4a904b0b7452545fd866e17f42f0882d097e20925d2c5e304f615fc065834e974717941a382a70b1a2e86216857e973f16ec1d08478828f04bc0a34b9d8b8217ea5ccc5bd17312e6e2e685b705f617725ccc2b305a52e5e0bc834f019a134a2efc5cd0bbd2e562db85dc972705fc1ab45df8b6e0c0c2ef4b9181d60dc22edc5b70bb52e3e2f1831b063a0b041114b8d805a00bc27e4b8b84e608825c4c271044506be0d781ad16f12e1e18d8b79010206b41398222848306b41208220970b020c217838507fd2e0e2de82ff06560b425c0c0fb022d2dfe1468b7d8c922dee34c865e863f178c193831e96f3178c18f4b778176032c0cb4b758cf62dce349863296e30c9415a82d096df03040638032836306bc0d885b496db039c0b7819496d710e40674b69896e13725b3c4a116c22d8a0cec0fb023106660ce80b703312d96137857c96c725a4251896a899f16f40e7851287ef020c1bf83f68997133c06584ca96c305cc272842b09a10fde205842707ed2d7e0eb81c500652d7619785ec96b70f942534b5983660882227c3e50a9910fe21f844f019d238647088ef09262432470c495092e23825abc45f08c200ca5aac4b508b6129a5a9c2850469) (q (ReplayFast.packedGroup 6 0x2e9c6208c49180e314c3068bcf884e2f3a306c25b0bc230a430680dd01b625644ab896916ce15144964c29883e108c532460d985a178c2f0860d141e274453288270a8a193444d892d0c0e04c4625460d98aa209c3288c0f0c1a25a433e8c2898ab178c2f089c5142215141bc889b125a0ee4098860f8cfe02c4307862c981f192432885ff0c1a184433e8c0e98a70024624807f185a2e9c020825b140e28844af842301b6039462980cd179e288c1bc83b90cea19f42ff860d0c221944037800503bd314e0ba89c7180e018c067842b18a3078c5138c4f8c9a059c626c6071897189c0584c4980fe178c139822504860b741014c478162188c31385ff0c0e184433c8c0f981e01ba620c009174e01045308c40988b02c41dc862718871a5c33c4c4180fe178c16e8205143609cc1218224987f0b741024a618b4216a429a825b0bca0f542c68a611877160c3f84a61985a29a45308a1508460dd441383b918671944344867c985b017402f8a0e982b077c52ec19f0451027e04f80a185ba291a04fc0a104b6027c41382dd1415209e0d281de813f029c05086510c1a19f404f82dd1481027e1dc83bd06ea120c1ea83d914b901060048ba71412209c616809f01a201040ba8c331432305461d4c2986f20ee260ac043034a05d44e48265182a192c3018c29147230f621581aa982b099402e8c1498770b741044c2980fe30c432b868118522f3c51a8545094608641f7822b080202625e7c07f0bc22f3a020cc2d0146209c5d380091412099402e89af008230cc50c81a5139207744b6c0f512da193a61cc211113901064d78c2d01a2027c4138ba71862002450482650192032c0bc8171147227244f180f501b2258461b81ff147614640204c378b5a16841764041808601fc02e85e70bca178c4fc81a103be192c32886030c1a180433e8c3700620dcc11480150492010404c8415146130de2f083ff079e28d45198c3586f212241df4c2d904e01fc5d38c3100122824132805d0bc630b40648159139201e405886270c0e193451d851903be067c0d28229143130b6413800914122e9c6168c33143230d406681a504ca017460a89c91862099402e864d0c0e189c0588167035628e261ac00914122e9c4138c331432069403f8c2d1862099402e85e30bc216a42d0834f05f22f745d981dd019e19344e486070c4e02c40b38a39086a10c429a8a33146a148c2a2889b026224b2619c07f0bc609cc1128243069e0be41024c2d80f2272260ac1df0a3228ea413c00914122fc45eb8a19034a26045d38c3104ca01742d485a103ba19343038627182a14b44134c1580ee05640b880b101aa278a413ca0917e22f5c50c81a504ca01740ee864d0c0e189c32586030d02260403b8c310bc216b42d08c150162034406a80d313c625845b08c2d14720bb44d782f903fe066c4fc8a3b09ce08c428c8a37090a209a618c5e1083e108c617ca35170a28ca616c9c900c62fc45eb8a19130201dc2f08b6101d628e421280b101a625846148c2d068e033c0138128985b018c2f38b6d02aa30ae07d8128985310942138429146a28cc612c54506f2128c1f84c158bc227240b3815b147229265b089e28357178426a40098bc609dc0048159069e0be417185e706e2178460a4009974e30940d58bf117ae09dc03285e3149205c45f1834f05c607b4516898306a208bc0048419185203ac0674c298dea15a43794a4984ee179c2f182db06e20d3c1718179145a098403d8983045e035c52389b1084a016c05886230bfe197c14685831491002603d822f01ae0022613cb8514cd30960d58bf117ae2f1a611c0f5138d30864e88b8513a5307e035800302450a3e14780b08cc31a6c3304bf7810620c621380ce835720c40f8883104ee01fc5e18ba7035605640bc817503e626c45168c0717ed307634b8630917b23042b488bc983717942c64c198c621a5c3134bf792c6016c12d80db13962fdc07a862912db2dcc09141ab84ee2ecc418807f178601945d385e70bc60d3c067835106e20b8c0d5822b12d90a3e315828f182f1834332496d8bc225b460acb61182730444eb816b134930460b18167137525b64b68a2c981f001c1dc496d980e1064004842901b617942f081f303da255c4b3858d12da109c5b385830a2e24ba004c25b0bc20a2c5e0865f0012016c02f85ff135a26dc32a8b85043230362a289b8980f01e403d89c6835706ac026807f0bce17942d685ab0b52167404c8c0905a604140ec8b6f073e142a418c27700fe2f0c0328ba70bce17942f185ad0b5609240f38831069e0d4416d82e317660dc40678c09020a301c50d89b1145a272c130816300f2106403f85ab0b52016c5e080db12c6010c213842901322dbc20a838e9817271c0b189ac980f28b460389fa981301fc0a68bb8980f08b450d4c058d020fb2601c6990c5d20c62f385e504ee01fc5e18249174e02dc0ac817902ea05c45e3807b04c220c44fc89a91386277450180dd084a2f844cac07f027a04fc04a804b132920c65d3827700fe2f0c5e3826100f605c40ba817902b220c44f189af147210946008c0312c12f8602d8be0980707e45164c0180b600ec06c868380d602c4341861090632e9c13b807f17862f1c0d1817102ea05e40ac80cb0bce1794124822d05b620c25fdc489024d2fde4d88a4700b6) (ReplayFast.packedGroup 6 0x1634296869114de160c28c87f08d2317845c28c5d0d2220ec5e78bf08d2317845c28c5d0c061fc42c18a61042228a2301c0830bc61784139822900620ffc06585ff85f20d3a144c09f174e01040048289137a26aa144c00900820a1c2d08ba70bc216a43488b850a6a0a242f2858d0bfd0a2600485a10b5217845d38041050e203404f828900b61a445c2853500f6096c0d28bc50c96180c32b82190bca163463b8c67050a29a4291894a8d2317942d485a1142216342968c6714dd0a265d385e312320a245118a11010209cc114851f069e067c4f6815902f2037453689d3084a01e45ed428980b62e9c12d85e10b5216845c2853511b209cc5038a210846148c45d876503c6302c32686070c4e1a4405882890ae123662f08b850106178c1a780cb02f20ffc018822911b2281a48cc5e30bc226e44d6808304e608a41a7803101960ffa406c09f0012203246cca21144e148c2448918901b0be461b474b8bc2020c5c283fb081a261a2ffc5e1142228545c28583141e145c4a5452181ba036c4ac4287808200245d3874b18ca17fc2a2852101ba0a1c1b088d8850f14843a585ff034a2e9c2a2805d00fa010412d85e5178a192c301865704320a0c143858d118114865d385ff0a8a31ac632874b083e01f4020825b001220340ae816318ea23641b085e50b5216842c6852d18ee0a14290894a98ef22ec2b288bc98eb069402e8c73843231c632b8c6f8c06192c5e248d98bca16a42d0858d0a5a319c4f8480d834a2f6a2ffcc6b18ca1d2c02e8ba7083e01f4020825b101a2f5c46c8c6f13c2057405886270c0e19342ff895f03fe28a44fb85190342077a2ffc05d02ba02c431386070c9a188c2ff861100d60014514851903bd31be5d38041013e107c3a58c6518d6203446c8bd71846017412d817117c60d8405c80cd032a04f403e85e11816271c05886250c0618ec09b84a309aa289a46ccbd701a2037406d80d713c2257c4bf817106c2010c03f80990886066a406cc650e9601745d3841f00fa027c020825b0bce1794115880d049207fc514895f0b06036c6058bbe901b2fc403f8c6b0e962e9c20f807d013e010400485e50bc617842d485a104e608a428f819f18da2f6c06e89c10b1a14b44f885830a3224bc406894b07ca024c46c4c6d82ba058c4e04c6b8e962e9c20f807d013e010400485e318d626b404082730452147c0cf89a701ba26940ad8bda98d715144de4c698cae198414649bd8bca16a42d0858d0a5a26f4633c5830a32252a632c009013e30da631c4851201317e116897a8e972e9c0048041013e1d2c50385450bca163450a85830fe91d2e4d5805b083e01f412d85e3010209cc112822b138a058c28f89df01ba2efc2c18a148a3f16b42d08be305d9027e004874b013e002428f8c5f18c628425dfcbbf0519318e0048ba70bc22e1450785171429318606b8bcf12f9317e5d3809f0a3e178428c8c5f170a29ba62fcba718bb148c28c8a68987f17844e289d30a462e144e8451f813e00245d3851f138a148628c89d88a3f2e9c61f8175013e002419b85210a8a31745098c55141e147c2fd4521974e027c19b85210bf6027c5d38c3f0a8a31762f285e1094615942c68932987f05d4603809f174e010412d80090bc2281c4e3805d0a4628845c28c55187e288c513841f02ce128c05886250c4e180c30386810c9a07742f0852314422e14511841f002615a41f84c5b81ca12f60268094813f05d45d3804104b600242f0809f170a315425e874b140e289c4e38a23084a314603e8c3f00ba05d462a8c5098af059c602cc05016130fe06d83cf12bd301631386070c9a078a3a5c5e3010209cc1128229037a30fa25ec175013e31545d3804104b6002425e874b0a8a314c4e28c051425314e03d805d034a209c10c864b189f1a6c32b4c05974e0024020809f0e9615142f085a90b42128c3b6c52d12591d2e03d817518aa17845c289d3142229b40b381a5084a2f6c06d83cf12d112f603d8c550bc22e1412d822b045a08bc3b68583050a0a1c25e89d3142229b40b3805d104e10945e644bd8bc2107c2a28c05097a017462b874a897b107c2a28c0500f6313c25e86070c9a209c50a44c383220dc225ec07f0bc2189c0588167097a058426189c3124a2704457804d01ca064404a4c0580f6262c5018a1300fe013402e80e50132209c20084150c96297c301837718091db662a825b18a6107c2a285710d22181c326876d1426316602e88268edb17942c685e10eda24cc4138c5789462712629c22f045a08ac03d8c550bc22e1412d898914222804536805d104e0134212864b0c9a180c303863b0c4e1a442b8821118a5315621a81aa98a701fc2f08b8513a6096c0728429012a06ac09e8a6d084a059c058813501ba03cc4f68c09133d30e62f18c391295313e03d897d12ee262c62788269893056c0a080b10116310631186990c3530ee03f8043012929862f18563113520362f185e1125e2274097880c8c1b179c021804502a9027e00485a10b5214d45d3804118822fc45eb809f0bca163461d8a28813f31045f88bd7180e00242d085a90a6a2e9c020825b0bc2027c530860d0106109c1fd8445189208bc41dc8390ac620ea624cc2d12fa261c4a988270846303a04fc5e101ba036c06b897912a62d8404f4c41801216842d485350082))) (q (ReplayFast.packedGroup 6 0x276a5d2c1ad174931c60318177025131b61848a2a98d70ffc51a462d8c5a0ef433fc66f0cfd08fe03f85e3047e0892633c6890c81310662080b098cb18940584be9861202c45f48134978728641848a2e9767020441b4ba58bc6020411e822683030a240c04ba38b5216846324b7b861204d2534c0f5024522de1848216912f116c25a84a8908309b41a7483f80f6085a41bc5e3106d191e02c80d902ba06040918c1d0c8d188632e86890c4112f603f80e3048a12f241ccbe7139120de0d982710451182e32e80150d12182a40cc58b0af51ca631580b08e4f2f9c5f84655855a0b222b7c56f14b117fe1ff8a508adf160c52b429384522872107c65516f60a2a0edc1db01920a4c4e485ff139a096410785ad0b4207a44e282e900ba0be42b7827513b61ca44e0815f06a603743938bc10bea108c4eb8c5513a11ca64ed85e10bea2d844eb4313855a0c4a2b7c05d138e301c0d28c7283b717fc149820f0ade076c4e2456f939a1ca42f385e3178615bc40a83390f1220622b7c5e70bca09240f889ca83b70a4c2ff85e703b615bc3c4c2f906d11ca62f385e5010201fc12686f48adf178c3d0856f13821e242ff87eb00c6271414989c9139a083c39480d101ae066c4bb807f087d1ca612c833900ba178c394828b0cc61a5c3268bc503ba29744e3456f8f1217fc4e2805d052627244e68259041e17840af835301ba1c9c457828b1782198c20c84c10d2e275c3268c5503c6308c2b789da8f1317fc3f5878902de27023f5c5ad0b420bc23c4c159138a017414989c90bfe273412c820f0bc216b42d0835301ba1c9c4578bc105e213040bb89d68bff0a4c10785e318ba01044e48ba3138a017412b85ff069e2e9406581710a2a15ec4e081e30b0203745bf45ff8526083c4e48ba3137a2fc403f804118ba179c1a885ff17ba2ecc1b88171181517fe4e2825700ba31742f085ff17c6032c0ac81791382308c4eb80dd170a274c03e841d17810a7e1af89ca8527083c1498c5d0b3a16843c4829b06be0a9c5eb883f138e0a7c0f685dd13b220e429d8840853f271412e8c530a2a15942bb829e8f13083c1498c5d0b3a16b42d485a10bca178c1a78175106e0bb40fd82fd13b214343f587890fee0a7429e87f4906f178c62e834f02f2275c0ba89a502b202f45f389c103de07dc5348bc31386255c5d389c7180e10941308c008527225c4e68339106e0a6c149829d0b5a168463381ed05d222dc4ec4c678aee31dc4ed4837939a225c2ce85ad0b5216842f2833910320a9c17c883f05d207bc0f689d90a1a20e429b8836916f16a42ce81fb0bca143463381f50b42206445b829d0526230429b8c651175319e14d8303054e20fc41b853d1081225e2f18815053a225c4504c658a5a14c421b857a912f16742d485e50bc6272c0fd82fd13b21434451853d112d317e0f782e8841f083c62f4c6198e2087262fc5e30f411a162e484b90bf50c4651f81f103ea27f41168a2e85631d2c52842af94a2107c52c420f8562083c18982af045617842f189c70102089c112801b006206b40d980b9019a094c134827507fe270c4e289c913b6274c119805d03ba01f420f89770ca2026434484010d0a0fb41bb8415139d083e115820f06720c444e58c5f03e207ec4ab89c51392016406d8bc5045e19444bb868900fe013430c80e50132105446cc9cf108b00f403743119386272c2ce85a90bca143417c82f5108a06ec45b42b1861e0c44158820f11b2255c4e58c5f840207fc4e4822d138523664e6805900f6178c62e8c5f069e032c0ac817502f205c44d289d713820364091862f0c661a6434986110c5202c4210841d11b2274a62fc2f91395317613d8c3984da010261bc5ff06e130260708c08985b271c2a289d296c72d8c4ab49bd937a2e8c13f804104f630b41e78208985b10b4611c5a90b423066298857e981710b40674bfb84aa095c5034bdb985a281c51081e30a3628a25d1c27f008209ec53481ed174615da5dcc05b144e2884611816b17f529a60f68ba4937b2f5c13f89bd008209ec5f182dd0bfe032c0ac81790afe15ec603858103da17842d485a11356281c4ef8a130a62016c12a80dd170a2efc20e8a10824f108420e812693ef037c61d4993816e02f45dc4991932626444b9813f12ed26460a281411321264e4c989c1028625e24dec9f7137a09ec0ed85a90b4217fc065857f142b0f3c29849f793ee26f413d8be317ae148413d825703b601742d485a10bfe032c0bc857f0af616042988c07076a28545df880d083a289a2ffc5e30bfd285613d825700ba06945ed84190afe15ec28a858116fe209a4fbc9bd04f6178c0ac85fe937b09fc020494b855a0b1a48ccc6d134a056c4d346038c06317c4bf48d98e9620ee01b806a901b17845118b8514411d9604082730bc608a40cf8bda83cb069429181e48d2301745e281e30a462882303c6970c99180e119822f13ed0a2632382878d2e1852093ca11170a283a04fc05b01623064093404180122e9c2f085a90b42010412d809f050e0a2450889ab18c22e1402d8535141e108c61b8603140e01ec34889df02e22f8c06689c502c603d405886270c0e18c4093848909aa284a348c07b0846016c12d85e502ba163450a85830a2e30e45df4289813e00242d685a105da0a241438ba7008200242f285a90b42) (q (ReplayFast.packedGroup 6 0x6946674cd38196032440c4ccf8452289a4b6ccc3019603244d5857f0a2a090c0b78159017a01642f085e312da270406c8c2118f608a4018819f07fe2f3403e89d298f7301c4e381a5179930862f0841d084230824b6ccc3019603244d5857f0a2a15ec121816f02b201642f08079199e25b46688bcd083a108463d4cd181b6162c4f1496d819202f42f1819f034a25b2667c0790526330c06580c9135615fc28a857b02b202f402c85e10b5216842f180d90a620ed45c28ccf033e0694114880d083a3012667c581179a077c20e86490d32162c32f8c87146933360588353177b2ef414842939986032c06489ab0afe1454121816f02ea1fac0ac8059139a279c1498a5500f203645e68ccb8bc210742108a5119932e145274cc3819603244d5857b048605d405e85e31992098c12b825d143a330c5174cc9819603244d5857b048605d405e85e3141a097c12c8a071412330e14e82249357090c0ba89ab183f307c13282671419307e50b826314b126ae4d5824302de05d43f58159019202f402c85e31986285c4ed89f314b229dc5db80790162188c34c8611199228ac11481ad183e2812664c9db00f2056402c8bb70162189434d86570c76032c05b80bd0bc20c240d2821704562eec09a81390006128c53883fb08023124662cbcf1319330e4d5824302ea1fac2f08cc3142629544eb8cc5144e0c24664841f0846309e6138a6c9993331451381a513ae01e40ac80cb017a01642f080b10c4a189c34d86970cae19e410e854514da2e141ff8a6706e632f2662c9d700f2056406580c9017a01642f085e3045200c40d683ff140629b401d841f0d052f965f28622998726ac1218175198a330c66481750bea0a4a664c42502b220a602c80791051331e2518a34998b090c0ba85f51399330e2fa8a0c998317d450e4cbd8a460ee263cc545111e0fc418586778bde19da33ac5e10bc619d44f34c758a8a223a4d5c24302de05d43f580c90bc2178c06c80db01a627044f389ef13e6278c4bc823f179e278433ac9ed06121514251888e84871fac1218159019202f402c85e3134a26ac4dd8079197a31d433a89ad045200c466089bf04ca330c5e680db01a631e44d74cc38196030c28a8523078e26da660c243134a1fac4dd80bd0196178c0648675135a26ac1128c75197a01e40ac80590afe15ec28a8cbf179a095c14e89ae979b2f340ef467584861fac4dd8c75135632f44d2807902b2032c064805904ba19d44df857f0af614540ef86510d1218ac0588cbf81b6162c4d74675848626ac12e87eb137631d44d2807902b2032402c85e10bc619d44dc84a30a8a223c2f785f5061626cc28f89a701b202c4312869b0d020fc433bc37b06fa166a33accbd134a01e40ac80cb017a01642f08b8507f60ffc4db8401005e00741b9837f0a4626d401e83b90cea19dc33c86990d361a5c33886010c4e0e5400a80b108d203cc06c80d3131e269c4ba814d02311fae0bb81790fd532f606480bd0bc6067c0d28229135932ee2f0841f084631ea65cc0cb019215fc2bd85150b0232be65781e2996f151450e4cb584ae032c064857f0af614542c081df195f2df4148496d84522782121c2430242032465a896d139a147c4e04a5d82e605e44f3496d824216b42d082f1195e090c09080cb0192147c4b6825704ba09944f189e113e62f5c14e857a92db01640ac896d14b932d609085ad0b420cdc1784cb38456085a657c243024203242d685a113be147c178486f897e21ba654c059183d329e1318bc899470c2419f4bef81ea01e431781348527032405e85e3033e0694149483b882a025a322c05900e518be2f0863b0d3619140c1c18309ae132a121c0d90242056402c8ca31076271403c8a690c5e18cc34c86930c2218a45f780b1048632864fa8c1f807601aa121c0d9016e02f402c806b006a00dc4be84bd012a28241218bfa97df16b42d08127194120ee06c8159196220ec4e48bef13862e9465389c697df03640ac80cb019201640d08bc9183e099434489db0ca232ba41dc15919622fbc06c805914d218bc34c8611195220ec4c04cb181b2095c5e44ca980b2056453486330d26193c31786990c22036406580c919522f240358265000a00ec6558caf83c232b628a857e995728ac5d28a049953056406c8ca784ba2f22652c57f1479328e65185e702fa054c5f7c05902b23294534862f0d32184431986930c9e03640ac80cb019201645e4806b04ae0974132800500762fbc0f0823f0a2a15fc5154ca581b205640648bc904ae09744e4823f138d328e2f3817d02a604f4090815900b2271403c80f514d218c434b863d026e328c5e78a10994716b42d084a31943284c0bc82f0993f299464ec44507f5326e5e78a229933206450c4c9780b21a0a64ac25f04aa28ba649c0cb0192106c20f8a6714ee3246294857e991f29dc646c54514d9322e02c8844824f17840934c8984ce28aa643c3530521321606580bd00b217845008b8507fe27fc641c373190312241db4c7f940a07c45254a5d819202f42f18bc503ba29744f04bc980b2307c344865103ba003c0028bc8983f016430c8635183d31f62128bb698f727b45c289ea8cd71a4c3354c79847e25d263ac5e1083a10844dc8b85136d197631582170d121972639c17505d12fbe2f189f9143202045f74c6d98da) (ReplayFast.packedGroup 6 0x30b44ed4c6b866e0564635813d107631b40a0867513e531b64c4898d09460fc62a283f0907702dc05e883a98d70c2409c8c4789462ef62fa8a70976f090c5d98c070bfe056402c85f1118202c431386970c62260e4c18a2a91b3090c5d989c702b2016446c4983938e056402c85f5144e23660bb8a691359230612f8c88872b17fc2f882431766301c0ac80cb017a01642f083fb07fe102c5e78401072a28ac50f82670fff18b4058439586e6007401785ff0be2090c5d98c0702b2016412f80b1072a19c631685f514c518b631186990c22322a1cac2431766301c2ff815900b2097c05886230d3218441ca817308d3211452f439584862ecc60385ff02b2016412f80b10c461a64338861b0bce054c31689e912f200f41ca808b08d204644c8462d84be17fc1218bb3180e0164316817713ae297c3ff898a8c5b097c19b85ff04862ecc603805902f618b44da8975134a1ffe01e8c488c5b090c5d98c070bfe056402c825f0162188c34c861103522364307c30917de05040fa89828bff17c41da82431766056421184211852276c5158ba714ee2f3c52c817302ee263418489f3137e05045f745f199a606a22b3c3ff144514a652e8a5502e227ba1dec2db148d0a3e16d89b08353090c0ac80cb019201640d489c9051e28bc0ba8179001226bc51c857f192203d428a8a33084212240928b7507790a3e12181a90196032405e85e1051e30c451e857b192228cc20d8c9d14690a3e1218bb30352286412f89c90612301c0ac80cb019201642f085e30162189434d8657051e28cc5c28a35192228f41f4c545111e069e10e85f1094a069a1bdc25f06120044009813b07d20872147c2431766301c0d48a1904be056402c80b10c4e1a5c33c80cb017a178451d828f07720dcc1bc8c6a851f032c06485150a2e32920d4c2431766301c0ac80cb019206a42bf857b0a2a14a42c0837b04b20a3c0b781730ace0df41218bb3180e09640ac80590162189434d863b019627445338a21136e0c2407a813b177e128c117874b14c9159e06580bd0bc2159c533841d193d159e06580bd0bc2108420d8c9d14d90a3e1bd8259019603240d4857b048615fc2948515051e2ecc6038159017a17844f5837d083632744f6437d80b2311a1bdc1a90486032c064857f0a5214541478bb3180e056402c8a5d06f627844f389eb13de09540ba8421134e02c4244862c86f70a3c52e81a90486032c064857f0a5214545d98c0702b201640b78171136625b45278a550912108430783bc83530a3c1218bb3180e056402c800912da0dec0d48243176600244b6828f180e056402c85e70bc6159c2f780b106fa189c4e089e106da1a5c18488750cf215142ff45ef883e17ba1bec173051e090c0048bb312da06a42b38c0702b2016405886230d32197c2fa8a27148e07c41be8a028acf090c5d98c0702b201644f98a2b02e629dc5db80b10c461a6432f8c7f06fb08b414541a984862ecc004896d051e301c0ac80cb017a01642f0837d0352276c4f98c6d02de05cc4df8a7701ea2edc05886250c4e1a6c34b863b0cf204ec2518a71170a0ffc6418a6a83530164121828f00122ecc4b6837d180e05640d485670a8a17bc05886270d2e19e42ffc5ef019602f402c85e10bea15a43ff817313da2e141ff85ff13d51ffe06580bd00b217845368b8507fe299c2ffc373077117be2f08cbb084a17ba0d4cc0703b606a42b3c9e102e617d451341a982b2178418485f10bea06a42b386570d3618940588cbb0bdf108c0b98c268adf2e1453645678bca178c10d82850b1a22820d4c5e10bc6223c20f84a50162189434d8657043a069e0d481a70b350df65d98c0702b20dee52e89e7139a296450e8a5502de332c4d980b101ea189434d863b0d020c442a284a307e20dec09d837d0bde0c2c2cd431182b2332c2f08a51170a293c244809e8563090c5d98a1d180e032c05e80590bc200ec0d1801504320dcc2a285fe851f090c06580c9177a15ec004828f05620d4c2b742b1977a090c06580c90af600242f3817d06da0a3c1588bb312da301c0ac80590bc217942f185670622276c5158c6d102221c443a824d17820f9c5e78a708623090c5d98c0702b20164188456784862ecc603815900b22964188c56717810ac606580c90af615bc14280cb019215ec1218bb30bc60ac443a8c6d03da31da158c0cb019215ec1218bb30ac628ac1168c7e851f179c0be8243019603245de857b00120db45d985e10bc60a3c15888b110ee23041088a2b138e28742fa8133025e289c0bb864713590ac65d9835306222872147c2431766032c0648bbd0af600244b685e702fa0db40ac80590bca0a3c1a982b1139a02140a08153049a1ffa147cc070bc60a3c43b88c10ad631b452c42b181960d4c52c8cd5083e108c1584cd584862ecc603815900b22efa5dec5e5177a1632614cc2914d6106c5384ccf94aa05dc4d94cc3979e29425dec243019603244d5c1ed0afd20461a98309102125b664a825914391fae0588bbf0c461a6432f8c87143a08b44fe4293977a02c2121c1590196032402c87eb048605d40b789ab0af616046618293138a277c5068a13024e01e406c80b10c461a6432f896d190e28224b6c0cb019220644d54293819226ac121816f0fd602f402c85e3052625b44f780d919a628e41a98cb5033e)))) (q (q (ReplayFast.packedGroup 6 0x90c5d98c0702b2016405886270d2e18c44c18a1c872b04f401a81a904862ecc60381590196032464889eb136e2884527814104be261c25e8c0113fd0c4601a81a904862ecc603815900b204ac33d831102f60e545d382610162189c34b86310bfe29a44dd45ff8bfe090c5d9803502560c440bd8395174e09840d4867b180e05642f084a312f62e144f68be1137125ee01a82431766301c0ac89eb17c226da2ffc2431766301c0d480350cf6056402c812b062205ec1ca8ba704c202c4312869b0cae178409e812f12f617fc533497b825e04f41218bb3180e06a401a867b02b20164095831102f60e545d382610162189c34b86790c4a1a6c32b85e1094626545c289ed137204fc0a0899f131212f44c9822b12f5265625180cb13d6299441dc1410e950e56121817b05b600d406580c919222902188c243035200d433d8bb30256301c0ac80590bc205d4147830904be02c41ca86250d3618ec32b85f1026a003c10e831114ce29dc5c28c8c862300d4188467b819603242f0881918fa299c649856e872b04f41218bb3006a04ac0ba828f04be0c24603815900b2178405886250d36195c2f8839514ce29dc2ffc9ef170a04fc0a08a6d1342262c2a289930456086a1cac28f0623128c2fa82b18bc22ed2147c5e1149e29545c284a314a104ae40684a3144d00d61218bb3180e056402c85f10bfe00d44ed89c7107609840584035806a17c41218bb30bc2178c147812b0562223c1ca8179143a296418885298a8a29421cac5e1051e04ac2f182b1111e26c42f883b50b5216840bd8ba70ad214ac44642b1851e04ac4d8803502b20ac41ca817914ba2fbc4d94395851e26c42ff85f104862ecc603815900b205ec5d389b5016209841ca80f513590ac614789b10bfe17c409682b102f20e544ca428f936200d42f88243176617840be81710a52287452c831113661224528854509462402095c12b136200d42ff85f104862ecc603815900b22edc14780b10cf617840bd89a9174d0a3e4d8803504862ecc60381590c4a1a6c31d813701ea0a3c4d94bb7825626c401a85ff0be2090c5d98c0702b201640998bb701620e5433dc1790c6728741308a58872b090c5d98159019602f402c85e102f62e9c13089ad144e12242518395144618cc1ff869306e619ec1db4bb7806a05642f086230d32190c4da818314b926d631386970c62056402c8a691362032c05e85e11376128c4dc83ff0c5a0dfc4da49b1806a17fc2f882431766301c0ac8059024205d46678a1d14b2098405886250d361a041888c2514a10c461218bb3180e17fc0ac8059006a17c452c8a1d04c202c406580bd0bc20ffc316837f149904ae01a85f104862ecc60385e1025e04ac4d8817d02de05c429489b3143a296424482611202151418849b1856205e42f882b1174e05d41218bb30bc226544d4c261135a289c244856d12012656158817504860b6c2ff8bb3180e056402c80b10c4e1a5c31889b1072a122452342b1827a00d42ff85f10352090c5d98c0702b2016450e8a5913ce098409f81410162266c4c28625097a264c34d89fd0456180432b82b092f7090c5d98c07042e086c0d18a0514061514642483b8be2032c05e85e119060ffc316837f139d1ffe20083fa8c1f26b44ba89a913260fa60d18cb2872b0164092403584862ecc60385ff02b201642f888c10162189c34b8631130617c41ca8c8304862ecc60385ff02b2016446080b10c4a1a6c32b830907d2085c115803487d317c41218bb3180e17fc0ac8059118202c431186990c2200140374035806a17c41ca8c830612090c5d98c070bfe056402c85f1118202c4312869b0c76188c34c8611035202dc0f7806f000600dc01d813513ba26544bd404f80b21ffa01ac5f1072a320c18482431766301c2ff815900b2230405886270d2e19e4312869b0d02195c31d80b7017a05bc0b98035009e297c4dd8a7714da0ddc07a8545026a086c1f6813d04561004043809b1315013e02c85f514c629c44df8377190100d60b9816f0be20e54641830904862ecc60385ff02b2016446080b10c4a1a6c31d860107d200d40298055009e183c2fa8a71137e28141bc80f503460052307c9bb1342262c07a814302690fa60b985f1072a320c18482431766301c2ff815900b2230405886250d361a0432b863b07d2067c10e8c8f18d60de45de43e982e617c41ca8c8306120fa41218bb3180e17fc0ac8059118202c4312869b0c76030c05e803301de04ec62385f1072a320c184815904862ecc60385ff00b2230405886250d3618ec06183e9017a00cc0778135027a20ec3408657191229b44c5837919150fa62f883951906090c5d98c070bfe056402c88c10162189434d86810cae18ec1da85a90b5600741b9838f176e0c246358c8907d205bc0b989bb14da03d42a281a702750fa618482431766301c0ac80590162189434d86570bc2178c307817707d229b2307c30904862ecc603815900b202c4312869b0cae0cdc2f085e302f6183c1f489b88c1f0c241218bb3180e056402c80b10c4a1a6c34086570c7603d409a813d1076183c4bc89ed1917151410d808707d9183e0d4824302b2183a644c3090352090c0ac8a7702e605dc4f989bf0c1e2fbc09e883a98d70c242f085e318d605bc2fa89bf14e2122425188829907090c5d98c7783b6) (q (ReplayFast.packedGroup 6 0x17842168035144627841ca808307f6036401b84011892094c12c8c98806b10b42d485a1010220dc13a8c18800f0324065800701b6034c01a89c912ee2f3c40c8c82806b001c06980db0486032c06485e10bc600d40b8817303061d2c18583110bde14a452a8a6d14ee0c2463a45298bde0c2c00380d30196060c3a5803502e217842f185f1111e17f42fa85288bfb0c2c2f185e10be203240658243000e036c0c18311006a05bc4df8883090a12e453984e7111117c62f780c90196090c00380db03060c4418580d30e9600d40b8816f0bc20c244d98a5914a215142f88c6314a517c601a8171030617bc18483cd149d17be06480cb0486001c06d8183062200d40b9817106ef2ecc31743118af632442c58a328617001c06980cb03061d2c01a817302e2036c064828f06160c442f78183006a05cc06480cb0486001c06d80d306160c445d9812b02e20a3c18485e30a8a1e82185c30b0af5060e01a817302e205bc00380d304862ecc2f085e306ee060c31785fd0612223c44185ff0a8a17c41f445ff94ee12244df45fd8bc229544d98a59130a12245e785291201060e1bb803502e605c400380d301b60fb42f883e90946060c51c45f1998a17d425ecbcf13150fa62f78a708307090c5d9800701a600d40b9839502e20fb4184816f07d203d41bb80a5180e0de42518a770a8a060c0f78a0287db29544c284a319850fa61ef8bcf12e90e56513897f0946326a1bbc03502e605bc0b8800701b6090c5d980cb019217842f1857b197e0ddc2c58bc3147212244414377800e036c06580c90af600d40b980d30617162c4c08a39179e331a0d4c58b143100d600380d9048600d416d89e4806b001c06c80d312f22f3c4f682431766278401a89f30a8a17842f189e703520c241bb888f13d20f8c20a887a8353001c06c80d312f22f3c4f682431766278401a89f30a8a036c4f180a5180e279c33a830913de05dc4d380f5030607bc4ee418380b200ec0d1860b043900d600380d901960324668857a800f090c06580c90bc200d400389d1170a32446414007806a06a41218bb3180e056406580c900b2060c003816f02e205cc25e867b0162189434d863b0cae1a041f48c910bc20fa45c2862f072a25ec07a813b06120c2c52a8a510cee0fc21cac9bf072a29621f4c9b71442293c1cac0f5061204ea003c183006a090c5d98c0702b2032c06480590bc2178c46c817902ee12f42f88007072a2e141f483ed0c761a6c31280b10c2a0abc184888f17de15ac4f943ed826e04e407a830913650fa606480cb048600d41f640078be223640bb8179030600d41218bb3180e056406580590bc2178c2ff800707d22e1430a82af01ea0c24447813b0ad618f44f982b10d2e05041f08605131a21e42fe8c7e87d327ac41d8c28800f17fc2f880c90196090c01a88d902f212f40bb818303522ecc6038159016e01642f080b10c46189434c869b0c2218ec32b86810c660fa45c2897b01ea04ec1848a51000e0fc24bdc9b313720dec1f843e9949e0c241f445ff8be203240658243006a23641f6c179097a2ecc1f685fe91b3090c5d988d90be203240658035097a2e9c1308bc691b317c412181a9006a19ec0c18bb3180e056402c80b111b20b6c5d3898312f617845c282431766301c0ac80590162189434d86810c461a643088183131e0fc4521498f80b2001e003806c930700d4520497b84862ecc50d48d98c4a1a6c34086570c76301c0ac85e111b204e409b80110c5e0c245278a59170a0fc452848d982b202dc05e85e1027a18bc31988d9149e279c5c2813f028229444cd89850a8a012c1f78401012d23662f085e306120fa44478b850c8717d4646463393e629645dd8309045604ec00782168c5f2874513821b8bea28aa0c1c0350352090c5d98c0702b2032c06480590bc2060c0b88173051e12f4095867b0162189434d86570be2086c5c28311034e17be2fa8a6c834f0c242a281a687bf26ec25189b8862329dc25182b0843707d45204183806a090c0ac80cb01921784188817902ee086c25e81830bde0e545c28c91055e0c2430a8bef07bd18564df841f13710e560bb8179006a090c5d98c0702b227ac31783948bdf2ecc5108c9107d912f625e825f04c2293c6488a58897b2ecc50e8a21192223020c1c21b062205dc0bc803504862ecc60381590196032402c85e10162189434d863b0cae0e545c28c91097a060c09a800f01ea087460689be83070c4410d84bd0c461a64321817902b21784184818313cd12f631386970c6223621cac9b71442293c07a8b7a84370e542f8821b07bf17bc4f9421b84862ecc01a83ed015e04bc09e81a9180e032c05b8059027e050410d841f0e96267c4c484bd13262804115803b0346091610b86590d2e1854036421b828202bc096812f0bc60ac45dd898d07ce0f7c115824510f6086c50285fd0cb21a5c30243ed901a107c5154395862205dc0bc824317660e541f6860f918218ca1f6c31102f205dc1ca812f027a00d40d482431766301c0ac80b7017a01642f080b10c4a189c34d86970c76195c34086310bfe0fa45c2860f13e629744f6837b0a8a0fb410d8401010e08ac04d89788c1f04bc09e81770352090c5d98c0702b2016409f814114d2263c4ba84bd0c1d0fa609e89eb027e05044ce8987097a264c1f489fe8bff) (ReplayFast.packedGroup 6 0x8bc21383fd8ffe0232147c245003e0ff4294828f01a60fb41368614851f007c12283fd0a52020c2f080cd07fe0dcc1298c7d02ce01e402c80b10c4e1a5c33c8c39003e17bc02c828f197a2832294c0830bc203341ff837304a62e1463e816700f2016429480b101a617d466245298bea189c34b867918fa016453584bf076d0ff6122800707fa0f7c30a43fd8256007c1fe85e1048a2e14294861f18fa01e40b385ef04c2016405886270d2e19340f280411419187e0208a4e8a53103412243df810617841ef43fd803e0914095816700f20c242fa83fd01a633121feca17034a097c2f0808318fa016405886230c4a1a6434d86110cae085c2068a3d08d208bc1bf898d081e0ff2206c5e10106001c1efc42701da14a41ff421b8a3629e2095c245003e31f40b38079000e178c10d85ef07be2ecc0958a1d04ee0d3c004839505c60d445f389ad13c203d42448647013e04bc2b6888487bf007c10d85ef18fa059c03c83df081a094c1398269051e283451785230c3b036c1be440d87be09142f080830bc61032305c5630aca2984097880a8bdf2e9c52c43df803e28ac50382650bdd086e12283df019a094c10d82690c1618565e785fc8c17007c2f0824501060ffc1bf8c7d02ce01e402c8671016118162918c0488d301644228a628437007c10d43df848a007c63e816700f201642f0839507be2ecc46080b107ee18b450f43958106001c2f180d101a60e54114802310610f7e00f8337183e091463e816700f2016405886230d32186c2fa83de881b08a4018842707fd023601b808c87bf020c03c85e10bc628ac1128229045600c40d683fd140a1004206803b011a2632122c4a3048a11a4251801f1779091600f84a314e20914511826118fa059c03c805907be02c406c80db13da28d45f385f514a10f7e00f84a314e20914511826102ce016431386970c6219345de8a5103520f7c5084245803e128c5388c7d02ce01e412280db01a628d411f898888d3317452843df85c629a41ef424580b2178c0408837045228440d68265140202c401d8be4835301645e2401f80f2001c02c85e1003e06a423480830866090c1ff8a2706fe297c01e8bcf1316034c2ff825304de09e451c8a13045e069412245ff810610cc2f083ff004a04ce099857a88d306a400f807900b229b42ff825304de09e413d82751472284c52a8a2701b606940b2860514ce11a41f38c6088d3016405886230d320f2430884688c0b106c5e6851b14e917fe21681a914da007c03c800700d215ec2c58a390262289c2ff81651822295416e82e3041117fe12a80db0afe145402c85f114ce324450981a5104e2f3432683e70d2e196410e45f181b6106c1be456785222df45e240a181423042185c35f148d06a60d4827504f209bc12980cd017e128c0b380790bc2159c5c283fb179e0ffc1b985ef0bfa111402c85750a2a17c41858a0e8be301642108c4d0be117f606d80d3130117c602c8679077117be251816700f201641ca880d01a600dc21086828acf09d413c826f04a601645118a351422036c0d28a6f0a3e29941e48a5b007a01bc30886990c92077228fc0db0842146c1be430b834a15d428a84c1179906a6251816700f2001c02c85e3035210b42bd857f0b02162c28a8131061629445118a35069e036c12a83510522198c33286970d1219343158827016228442108c9114c90c2e2f0830a8353128c00f80070bc210b42bd857f0b16145409881a904260c2e04183ff004a04ca109c007085a15ec2c5813104260c2c067806500ce308a185ca350bce17942f1830a8353128c0b38079101a0e540d4842101a609641be41318bc60204114802302610c2e03f8989049a08bc3754213946a288c19b85e70bca178c07580e513da0db40c1c989049a08bc40841338bc2020c2f783fa8263179c2f285e30102089411480cf035a0c2a045c0ef0251007e0978133011604c400f80c504f6084c52a401f9376001c2f1801f14aa0d3c1a8864713de2f8c523401f8bc60c241098a270046007c1144131825e04c403c80590306147c129826f04f609d41f68a1d199628bc0698037045e3104044451f885a001c2f0857b0a3e020c1fd83ff089614a601280ce8a3f10b42bf85150af6162c0c184a3011604cc097813100f2001c2f183df14a228d41a780db06a2191c4f6851f176632445118a6504aa10841be4183894617842f183090306008c00f8025018a031c11485668117018c045821301422952109c0070bce17942f18309144e020413a8225045206b421685288117018c00380590bc2178c251818301160a3c13d834f05c60d4421685fd0af615fc5c285810b1614545088a3501b6095c657408b80c6060c2518133025e04c403c80590bc20ed421085f1085a17f41f68a5101a600dc04183fb07fe10041b9808b0c3e187434b869b0c0a189400a8213016117f621685a90b4209ec2bf82e30a6117c603180070bc210b401a8a23143a020c1fd827b0af617be22580ce8307128c00385e70bca178c18481830256020413a8225045206b41218a65085214a62bd80cf0b160c2e07282508487178c0408275045200c42f0843307fd060e18484a3025e04c403c800700b217841da8421030603ac216803514460e5404183fb01a600dc06784010116094c620418388420ed4251807900b2))) (q (q (ReplayFast.packedGroup 6 0x289c13382b114d925d653489b685630de41f84245848a289a151c16502ce295214ac007052a0a8c158826d174e31f420f83df1852315453642a3852a178c1368007069e0d7c5ee80090bc20a8c4ba80ed07be20640678a11174e02043a78545140d25d614a8009054620645d385e304da001c1a7835f17ba17844ba8a41170a03b452180cf01021d3c2a28a1a92eb0a8c14a85e304da001c1a7835f17ba00242f085a90b420ed430f8ba70a6a148c3a4851d81da033a151c29517ce147421582a28a3b0a542f1826d000e0d3c1af851d08522902302c00704da178c1a7835f17ce279228ec42d052a2e9c2f1826d000e0d3c1af8a0b00f2016413286048547059c0ad89ee852b002400385e1054603b428e841910320abc14a8cc88a3b0a8c00385e10a3a0f8c52a451d854603b40048079000e01642f085e302ce147440c8c1f0bde02c4312869b0d020a545278067170a294441780cf04d231e450e482f8bc2020465b874e852b17bc50685e10b5216842f183b50a4614d43a38749125a2234067856304d224bc50e8295042220ba28ec2a3141a01e402c8427085210b45288a4f183e17bc1bc852318890a8e00385e10546106426a851c8c03178420c800709a230a42b7c0830c0114762f082b118fa29dc211841f0ade21ea158c41910310a8e1f68975103225ec0b2807900b225d440c8c1f016200242f085e305460ed45c282b10a3a0c24321888e8a3b019c00383eb8bea289c1bdc0ed11350ac60b2807900b202c4312869b0d02195c31d80090bc2178c1de82b101da0c240d2837b07d61c5c09c82170802021c09e822b01362632151c009000e17842d485a10bc614d443d851d0a461d1c496888d061217d42b18a27054624ba28ec6250d3618ec0b2800900f217842f18a77077a0c2409d888d0be603e407b851d0b352066137881892eb10b460f8975085221ea4bac5a90b420ed429a897512f7284c2fa8a1692eb059403c80590162189c34b864d019a030400485e10bc625d4291888d061217d460a8a2692eb059403c80590162189434d863b001217842f18a77077a109c5de830911b3223c460c13b0a8e17cc07c80f70b35227634d86809137020413480ce87f7020c1fd42a384d20a8a444c0590162188c34c861100de00145e642a38bc6020411282a3019d21ee53385f514d520ee50381a712f920de10d8a16906326140d38a1c901717bc13d80070bc60d3c2f085e716c230da3d0c5e10f411ffe2d485a104a630623d0cb6113cd1c7e0ad891905c6279a375c5e116c119ee2f083ff81060ffa33bcbdd019d19d62c085650ce3178c530889c8ccb31544f5465980ca09ac06746338bc22922316c5e116c227840d389788c5728ac0d3898c8c3f16a42d0861e851309e4648418586a621d2039c5e1000e106426884d70612059402c83b5083630a45b0821313da09bc51a835300e60a240c2461f84de306230ac0830bc210c400384d10c03110c1fd4543800e06aa004c3ed001114a600385e1175a283a25ec0810c461a6430880590bc608a40d68ca0881b067c5e6430b80b20c2a1f6c00718790f8e21584d4877b189c34b864d1456020441b8a17066e307c02c8cab034207721cac3b5083600d4511428f84b2098c504412b84ea04c2050c5e1000e005200fc5e1002b10e426a40098bc2007c0048015170a299c095828f04ce2954050824594ee0914130842300f201640d2830b8a462f32133c28f00f20594133428f81a612f2133ca7704c217845c28a670846020c02c80b10c461a6430d826714722f3c21383fd1315099e2f08b8514ee299c211826100b202c431386970c9a185453b826114ce01640f28a128257007c0048a770bc200545c28a670846020c03c8a27106e284c1328523051e04ac52a816504cd0a3e0048a27002a036c1ca82691471099e2f08b8506fa299a00ac01f001229dc03c80070b5216842f18a6d002a034406c80db01a627bc51c898b17ce01fc52a81a7144e1514184871f04ce09ac067842914ce14ac53a85171135099e06d8a3901a6262c0d38a27014a29dc50981a5043a196434b864d04ce146453a4267814a0164413423f8a46226a0d3c269047d00560048a6d002a069c52a4245877a284a0d3c01f0012010400385e304da0c2c1a7412b80f2001c02c85e3010220dc1398bd7142608a41a7822b04ca067c1a881dd0ca2192434486990c56197c058828b02b628e45f389ee802b007c0048a77083e01e402c816504ce02c4312869b0cae00545d981a7144d005600f800914ee107c03c816500b2099c05886250d36195c5098015144e151418481a5043900560048a13003e29dc20f807902ca016413380b1002a28e4095858314e904b62a1859a8257020413380b10c4e1a5c32685e3011b2efc1158227033e077200ac0810c4a1a6c30086230d32186c004807900b2178c134823f044a08a44c5822b033e00dc046808907c604b400a4009803e001c122812b051e103429480d307da09dc1ef80088a5304ac00f8245051e10342f78261010631f40b3807900b2178405886230d32186c30f8009145e14a41f643fd845e0ff230fc245051e1856003826b07bd10360b38079081a09ac30a840d04d6187a206c40d000e020c03280d110611036206861f8bea31f412f80590162188c34c861b147a020c2f08cc50a53) (ReplayFast.packedGroup 6 0xac42f78a4f170a2944417854507e20fbc0088013080204dc10c813d045608bc4c280e501350ac61fb896d054601e42f085e30612223c38b813b0272003c079813d042e08ac117822d0e960ef42fa854513263154532426786fa06a4151807900b203dc027808d176625b405886250d361a0431186990c3600242f082670bde0ac45288083179e109c1fe898484cf0df40d482a300f2016407b804f011a2ecc4b680b10c4a1a6c34086570c76002400385e10bc60c2438b813b0272004400780f3027a085c115822f045a099c1de85f513050ef64d1898d140a014425e42678bc6178400483090e2e01e405d842b084e099c63685f5012a268c0288a0486fb06a40468bb30012001c2f08a2b143a0df41fb84d507790df61be808d0352001c5d985e109aa18ba1bec08d176628740d48a2b054601e402c80f7009e25b405886250d361a0421585f504cd06a6151807900b203dc027808d176625b405886250d36195c31d827903520fb4216857f051214541be8a4e87db09e4032800900f2001c2f085e306121c5c09d800f042e08bc21685ff0afe033c109851501ca0a242f88986835309e45d9842d0afe0a2428a837d1441023604682a300f201640d48c1f0162188c34c86110c6e02340d48469142e14a41f64469854606a460f807900b202c431186990c221c7c037408d854601e402c81a9183e02c431386970c9a189434d86570c76188c34c861101ee0ed40468469061228340f285ee88d316842d48535001201e42f085e3111e1c5c09d8139111a003c079813d0ad2085c4d18469045608bc029898d097b039404a408d8b4206a42d483b50a6a307c15180f7001201e402c85e10bc602345068a1d0bde0204291892d179a067c2b18311844e08ac5df408d83520a8c03c8059183e02c40468a17140e0c442a183ed8bea284a188c0cd097902360d482a300f2016460f80b10c4e1a5c32680f70bc60c441f680810a8e160404645478b4216a41da8535001217842a385230c6209122a3c07901ee150c53b851f14f10fb61da869114550c460d482a300f2016460f80b10c4a1a6c34085e30182033421583ed062208a21f6ca2b1982099a0d4c2a3009e01e402c81a907da325405886230d3218442a38637949e0f244228a4c8a8f01e402c80b10c4a1a6c32b863b01ee00242f085e306121c5c09d8139001e04f410b822b045e08b43ff805917fd0fb6216804f000e0fb40958a1c87db0a8c21680f7009e096431b8546854705940ad87a1054506a61f6804f192a03dc004807900b217842f180b10c4a1a6c31d8657035228341848717027604e4007813d042e08ac117822d0fff25f462d89f48353189c34b864d03510fb61da842d006a1ffc50e81650a8d0c460cf882881ef013c07b8311008104c61398130862303dc19b804f00f2001c02c855f085a09ec098857f143214541f683111412202c12e8c5714710fb613d842d0afe16a42d083b50a620b6c51640f7809e03dc1f6860e81ef013c517816511b22ecc07b48d9809e10b45178165001201e400380590bc2178c14780b10c4a1a6c31d892f113a04ac2a18a191786236451c492f809e28bc0b283b5006a03de07b8a18913b1784617471f800a20a2375c225143918de003812a8c63158c496460f945e17ce51e85f5147103de03c8059009e325405886250d3618ec1068009000e17842f18bc30e2a04ec07780f501ed151e03c80590162189c34b864d0c461a643088a0700de00140ee4295876a289c51189ad06f22ee424486370cfe0eda122c5e1126615a449740f7825226ba027c009000e178413f829500ca2ecc135804f083203dc18882450bde03b4067856b0e9d091663e8009000e264c07ccc550c0103de20c826b076a0f7c40c8c28809f0a5402781650e3e2f9c37582a2809f0a541358bb300ca09fc00480070bce17842f1804f01f22f9c1a7835105c603dc1888ba7048a03b41ef80cf00fe1d3c0a985450db227b40a08988848b001c4f089ad01da03d4067864700fe05044bf40f780f2016407b824504c202c431386970c6210a44ba40f9809e0a541358bb300ca09fc004800707ee0c442b6899501f2151a2b6c5ef01da0f7c4cd80ce81f317842f180f88a8f330451543f7885610b41228307077b17d44c943078852293a122c42d085229aa07bc4291441013e14a8bb30012001c2f0804f077a20645d3830701ee135412243bd809e0a545d98009085a2e9c18380f708560912183c04f052a001c13582e31766002403c8059135a0f7c13089b901620ac444e862481ef01e42f080f5091224042b6809e809f0a541358bb3001201e40038059009e206430780b10c4a1a6c34080f7131e01e402c8295176609ac02788190c1e02c40328009000e17842f1830701f30c2438b851c809f0a545d9807900b2013c216860f016203e42158a5481f3189434d8681085a0a545d9842b04cd013e14a826b1766002403c800700b210b430780b10c4a1a6c340804f01ef28742f783df05622942027c07900b202c4312869b0c7600242f085e3060e0c24447804f027617d42f98a6301f203dc1fb8bbd0a8e166a183c5f5077904b6183812c933720bc52849959766002400385e109aa264e2f085e314ce289c53b8b85061231d4536498f8c4a1a6c34082951766001c2f0898389aa099e004807914ee)) (q (ReplayFast.packedGroup 6 0x2441c89c0814b02942f18011000e094c1a78009138a095c14f89c8814b02340088337001227244e989c5014a107420f880b13ad029600489d300fa004402c80b10eca189c5fe89c6811b004400480070bc609b414f834e802300244e680a50012001c2f0812b011a01945d98127026200442f08b85001227440998009000e01642f089c9134a301c4ed80db084602c431386970cf2109c33d8373076e122426a89d68267001c213867b005e04a2098c065086609e4099408d8bc204ac0048007011a00465f68010811b17840958b8500122744052812b051e01bc1ee800900b2276c4e489c5187e108c06d8889181e002c0ef406f8bc22e1400480590866090c33d837f139e27244e889c5138e00f406d806f0c221a64324808d104d04ae09582130256307c05281310012001c4ed80f91392274c4e889c500fa107c10d8c550021086e06d80810012076c02c85e30162189c34b864d180a07742b0819f062104c6095813104272ecc07c41318256029460f83b5185200242f089db13a62714109852300fa002430e89c882570024216813102560a244e8412b814a10b41478009000e17844e989c509aa0024003812b138e01f44e480db00b200444eb8c2117fd04c621680a5001217844e489d304b201f409882790afe14542f8821382be00445b089c08263029400489c9000e178426a8009138a01f412c801113ae147c4ec4127992a25b450c40a58012273405280070bc21354027800913b617d44eb40f9801231da052c0a5019a013c5d9800903b6001c4ed83df18590296004842b014a10a44e840a5819a001c1ef80090022013c60f8419019a030400481db0bc6276c4e289d3185a01f40d3822912ee067c069830a814316b42d081f505d5023628d89d880e72fac308404f885a2062008c16d13ad0026003801101a2036406d8009009e17f44f1807f008209ec2168be30ced013e004801101b21812004c01101b60364027808d00e6001c004804f0bc216a42d080a100ca09ac1ef80a50bde15b45288429060e151452b852b0a2e24b2052c00700120044050826b07be01cc06885e10bc60c2444787170cb210ac32180070012004402780d10142178c2f087170cb210a42ce85a90b4217940f781f50a1a29e429585dd1116223429c8892814301cc00380090022034c02780d10bc216a42d080a1130a17bc03f8bcf14a215143a680a50852033c14c89330aca1db2052ca0d0bde17842d485a10a6a293c291892c814301cc10680090022013c06c85e10bc60c2444780a5076a2e1405085f50a8a264c5b089ec81431784003801101a2178c004807306121c5c38a804f01b6083405080cf0532162444840a58bc6178400480730612013c44785a90b4214d44468569142e086c53540a18bc6178444785a90b4210a41fb8535111a15a441b40738022036c02780d900e60236319860e80e70044069804f01b218b441883770022034c41d80d90c5a013c3158007001201cc046887b00ce0faa046c5e10b5216841da85230a6a1d1c1f540738012013c2d485a1085214d443d85230bc224b42b184410489013e003842d1032004406d808d145e0c242f180090bc203442fe807f0e2a033c13c8a0901b2278c05180a500f201642d685a105d22f1417c82670ca100460278073008201cc0088419009e001c2f1855f04f60d3c2bf857b06a2160405085ff03da0cdc057880b01f204c40938a12826301642b340f9946a107451c40a184f6157c19b800701ee17fc511841d1016289a039c011009e00242f385e10bc602840398c7d026203e4184888f0ad629dc5b0836d13e604e61a9887081f300440398c7d0bc20abc52a8b850c0101ce05080110832001c0398065051209e42ff80f9149e106c52840f9883215ec00385ff001217842f183090426223c38b83e1019e112c43c40738022106400385e100e6332c26a8a5480e701cc07c80a1009e002400385e70bc2178c184813916c20db443883530cc904e614980a101f2004418485e30012178450980ad015e01e400380590b5a16841748bc505f21944438868906a619044f7813901d604f40ca429381420c242f180090bc20044262888284cf1a240ca8641027a04e2039c0f90142004420c80070bc2106c210807314aa29442b784d080e70044210841b009e002418482670c2a01ca133c20d0bce17842f285e314da2f3c126898b035308bc40940f9809e004400380f91466227420e8c55147103e6008804f0836108451a861514710286008804f0012001c0508c7d026206a4211841f01f2178461341a98bce17842f78a7716c20db44f983530f5104c66188a3c81430044027800701ee04c4406841d0142289a098c421072a185451340f7883204aa046c12b1431004602780110082004413d842d0afe07b4008827b009e001c2f180f7011a0954098842d0af616041a783510abe0cdc03c80591016284c0b38292826303dc0468255000e00442f180e584f60d3c1a88059178a192434c865f05221604216857a811b001c008827b009e016421685ff0262023464882e303560a54510408d81ee001c027801104f610b4098857f0a2a17fc511855f066e01e402c85a90b42281c405853117f630146288c12802303dc027800900f2001c02c85e1054602345d9896d0162189434d863b0cae1a040d4837d04ce) (ReplayFast.packedGroup 6 0x178c037843903fe27f40d0812d0b0206ac05e80c90afe14540ef86490d32197c146822b045a1baa096c4390bc204b210bc4390bc21604096c57b01921352037c9e702b6001c4b2807914aa10740378035879e00d2037c00712ca10b451780dd00ba095c05886270d2e193450e806f03fe1faa037c25700ba16042ba8515104d003e2f0806f16c2003a045c4a50b35003e00783e9025a01bc0078011011617cc2fa8a130b5216842f2858d0a5a29d42c18519117a0ce4338408b851e059403c80070b5a16844b78a1714ee018402e84a3048607fc1788a0502de2db40d0813d03ba19443448641011604da096c0110bce1e2207bc22d102501be00785ad0b4203dc0968bbd00de29b2096c0f70b5a16840378011001e04b42f941858a8a29da07bc011001e0a3c0b280790bc203dc5088a3513da0d4c06e8217177a29b426a84190309085e51a89ed06a6001c4b480610bce0db413e8a2303060c2403f80df042606a207bc011001e178407b83e30259061602e80810bc60334112822b178104b6008800f026606144bd85e706da17841a98217025a22bc2b18c1b116104b60b2807901ba0174147841f0162189c34b86790bce0db42fa8353079e129420f805d0b5216842f1853514ce0de429183bf10e622ec2e4812c842f037402e828f02ca01e453b8c7d0162090c31386970c9a07fc0ee81a1140906164f985f513dd03de2f08a3d0bea0f8c51c408d80ba077a00ac0070bc625bc4af89590a8a0c240c2400f8022179c2f285e3001e020413a82250452008c0d68251002a038460580150b5a168404640158022003c04082750bc608a40cf85a90b420054065857f01ee2854003895d12b2148402e8353196903de00385a90b4228544b040158bca179c04082750bc6089411481ad04a2008c11580f7051e059403c8217002a001c4ae89590a4201741a98bc0842f001c4b0801581be302a007c0110b5a168400780151422023451181a500ba28d44f6835301ba32d200ac00f0b5a1684046800f0b5a168400a806f82ee0bc200ac5e700220db409c801506120a4c14c8a1309460a5200ac293140d003e008828f02ca01e42f0806f1422288c02e81a50612005410b8b61000e25a4184828f02ca003c34d866704ce03ce21680e70512066a007c00712d2039c03c863b0cae003c1158c3b181204f4079899e842f288c51a85e70bc217942f1824d131208bc06b8813042e195c34d8625016213045b08a6c802b288c1848a350bce17841b689ed06a600540d442898b5216841e7844d051106a62f085e310e221bc5364183944628d42f385e50bc6060a037c0110bce17842d485a10bca10b41518b6101d60ac418581a900fe01bc0218307048501be2f08b6100220a3c0b28079000e25744b5805d18de01ba133c16506a2328a0d4c30900220a3c0b280790bce17842f285e3049a06a4133822f01ae204c374881509460f9c50980b1034a19720d4c0070bc2178c5b181a912a50c2e18480eb0bc22d8400385e70bca178c2d589611472128c121871703fe09244fc881304622604021809918120f541ec8b9f132e28c451b846b10f90ac607585e116c210b41478165000e179c2d485a10bca257c50c8a07144e017420e84a304860ac403f8043060f07fc1e782490a62026422285748563001c4af85e116c2289c075807912fe035c05886230c4a18a434c869b0d26186c31d86870562065c26b84e7098e289424183cf14410ac606b8079027a04dc0ff80030c060222151c42d0022179c2f085e306da0a8c5038a0913be0c241a9887510e20f94251886d1426110c26842a3885a178426a8292853f18a4058429380ba179c008836d051e059403c85e302720a4c1848299052a128c4f7835301ba21d41f380b10c4a1a6c31d8657001e08b450181ff148d0a562f3836d0b3a17842d485e50bc6090c438835307aa07fc28889e913ba0a544f842998b3a17842d485e50bc628e4251824307aa07fc518851113f228ec14ac50311150a4e147816500f228644f08a2701ba107405886270d2e19341e78bda8273001c2f085e312be25844ac8b63061204e2144c5310ae903ce079813484cf179c2f2824d0bc2178c4c0898b0946204c30181ff048716b42d082e881f3037c03085e7187630ac0a8408d82de0bc2008c0f90b5a1684178804f011a00440bb83cf026504ae02e8c04811b023407cc00701f102362d085ad05e2168400880cb0c3e16b40bb808d026500460088007025508fe0768429019d029622d8b5a8023178c008808104d208a401180a5043703b4109c42b019d029602780a50267001c4b785f512d504ae052896481f325941008a3e8023013c0088c7681570a5c0674011809e004405280aa81cb19d445040ab800e17842d485a10bc625744b2896912de0c242a2888f16c6315429a823f12cd02962d685a1011b0804174406f8cae18ec251800712ba25940d2830911820872008c00712be080450d400f842e003c0d2813b1422128c5094009974615da003c011025601bc04680a5014602ac0088009000e01642f189c5139203940408bd704e608a4115834f033e2f7a072c009014a028c0558011000e178c07c80e5138d04c621c861e814b004409580a500df02340088009138a272412b806f0081029600880a502570b6c00489ca814b029406d80d90022))))) (q (q (q (ReplayFast.packedGroup 6 0x22da1bcc259190d079602f81e486ef107461a43738bc62e1a11fc067047d0db60ae8cb080e30164038406d80b201b209ac0790269077602e81dc843301ec10c413b80f204ea1afc05f0775022602f83b880ef01dc04441e180ba07820f1c05d03c5049602d81248247016c091421d80f60872190c6970d150c763378694863719bc34743198d121a32188c69b0ce501ae06c805900d50c2e184816504be0cfa183c0f500b62f6216bc08117110b560408b8a84830204120409d80fe027204cc07f01310b4e2dc850c85a316f416a42b18b7a0b5a157c08307f108a604082288443020411042238102088a112c08104490a8e0408b588533178c18d42958b7611ea149c5e109590a3e2f084ae85131784258427d8bc212aa04bc07f012d025603f8094813701fc04d412980c604a2133c5b90a1509162dc8512848716e428742278b72144210bc5bb0901083e2dd847c83bf16ec23c41db8b7611fa0d5c5bd05a506a62de82d0834f178c19041858bc60c720c1c5e3063100261ee80088303172c2ed41398b7a2dc2003c00712d104de00389608267001c4af4131800e254a096c20f0431049e2ab85ec80d7060403540f98ab6092207bc0f7028204fc54e40f7955a050c56740f384b203741a9828a81cb198432b40d782ca017453440d589c60662058c067078d01be0b984d2809f2ddc26940498d1219b2008c26300ba059465180111789005663386508023193434b86688013003c13685ad0b42178c02482ed02ea0d3c004829b17ad002600885e3001e09b42d085ad00920bb40ba834f17ce179c2d4804f02a600540ed800918aa04c429a8ba7054e1784058806f025e182c407406f8bc60392004c1db0bc609b40ba834f04da17842d485a1054e07f4004852d174e01bc25180b1848a1594496406f9426289c4c58a0314ea0974118851918a5013e00785a10b5a0bb45f3804f001e05d45fc404f801e05d407c4015801e16842d6804905da05d45ee8be704da179c2d48153002a31540988535174e31dc2a28a0713c225fc51081410a461b7c10d4015802a013c63b4015801e178c13685a10b5a01241768175069e16a400a82a7001214b45d3856304890056251804f0029004600880498402012400785e304da0d7c1a7817904fe0cdc00385e116c60d5445740498092003c2f1826d06be0d3c0bc8be705ba246403e806f174a069c5eb822b0402001c4ab895916c6256c4a980f5007e050406a8089026e186c050c6990c7101be100800712be1514027896e8093003c16e80070402255200fcbc504222f4a00ac185144d00460038962801f001c007801112ae07e44e54011801e001c00a8011001e2ecc2f385e10bca007c024806f03f207cc1248a4316c20c242f085e3145a291c2518813045a27ea037c0490612007c008800f1766001c03780a103e2258a050c00712c2179c2f085e50bc6256c12480f680df001c5b34049801e2ecc003895f03f2286a00fc00f03ee007a01ac16f019d007e00381f512c50046008800f000e00564b281f9147d00462f3801f06da003c5d980070bca178c0088969146a27b4511818306a60c2443a81a9002a29c42b1858d10ed00560218bb30bce179413c84390af602840f982488023179c00f836d001e00541e7800f003e179c1b68015006a035c184804901d22ecc09385e10bca30a4037807f03f207cc00882490132110c265406f861205945d98c070b5216840fc81f30a5602c403785e70bca09342f18a3d13e6180c40840d782ca179c1b68bb3024e301c2f28a191456278420f80dd06a607cc2c68a290b061cac3f5406f8cea01ba01ac035001d01be03780f313c6035c4bc40f381ba03544c040b180be2902050c0e90bc201fc04c8449099501be05886230d32186c03789e313f226040a0803f04620222037c603177d01262f085e50bc60114021860d0092264420b8805100e0f94401403584f210b44d540159766001c2f085e312be25844ac8139061200541a98279087221d4438857b07ca1114436401f801e001c037800f000e00d4027801f001e07dc5d9826b00ca001c2f1896f12be15141848721043605dc050401f801e001c00f806f83ee259201ac1f712d1007e007804f03ee04ca008ca470bea292a007c5e1003e2d8400f800f002227344eb80350bea276a01ac035085a001c4ab80f3079e03246114035938a275c00389570bce16742d485a10bca0da40ff83d51386273c28883d913aa27641e7850313a214c428d84831221007e00789c500ba274c03e8011139a0a3c4e481db0bc627040af835301ba007c01a8c7713b6020420f80b10c461a6432f8bc1190e08ac2b0840d044d00d606e89cd06a6271402e80350836274465c8c54806b01f410b80dd02be0174666401f8022003c4e689c5051e27244e080dd13a601f40af805d13ae308405886230d32197c6438581003e276c2c189d8803f0174216857b0aea09d428a8c7a801f00442f0800f14a201bc5b0812d006a05cc00f403594aa128c51f800712ca16742d485e503fe0f545268511006a27f451785e70bc2179450e8249045a20b42818a5680df003c0088a5113ce01bc15785ef145e03740ad8a0d04ae017403c8a570a323012096ca55094617bc51785a90b4217942c6852d14ae160c122406f947e28bc4f380dd141a095c02e800712ca) (q (ReplayFast.packedGroup 6 0x125c4834447888e033a4b5c9650bb1256e435895b10c925a608e815492cf07b4297495d8336054a48cc38d12b906d60da891892cb124c4854963866e17e24b0c3a30d21257e2b28ba892bb0dfc133495b86fa217a4acc3a30f71141627685370a09255e19385e30bd9255622c868c921312fc4844953892a063a499c3390d0924be14d8250923306b416949118926063a42cc68510b123665708ae90bea2b9a460c53d0d2922f62b28bae917706e416648b789d6153a458c491123d22be08482cc8f73072c1224747892a1ee234bc599059112b60b284ac87bf03ec1ef44e18a7213820b6c05d02d918ee215863a86ef05ac1bb40d784c6035a1bec5630d2d0de60b3874684bf097c1be426181ba0de20f2c26103c922860b781288c3f14dc30f4875856a21d2120c2730481074e19881d2854709c4151489d9106224404c404d809a0762449c3fb055e0e2c149489180360074447c223019a0aba446c52300bd222e14985b316f1220e05c80bb044600c4157487d89e2153a43dc427055d21e615d82e890ef17242fb45db8936077c2d285da90eb0c940c1487381b6017a438c2b5064a0a622bcc37506bd03ce11680f280e710cc13a857880bf01cc02f486f967a2d242a28b2890db0e4c31946ab8d961aac24986b0908b23d41c988da907f01140ce476d88ba0a4a16bc4fb006506ce0d982d68aef00e428745758aea03342bb44e18b86175a25ec5230ed90c5627084bc84830c54120483b900e1b2241cc28506b120de2d781da90631544348482f834a0ee2004c25d18b1001e0048006905b164c164482989c2134a299c4f305a514be29985a30a5d209e2e085f68fff06843ff481986722e72039c013000a01ca40ac32902a1204e2a8826690230cb41508370901f05f426d480d8ab217b2405c5c70aca17da403c2fd023d055e19a8156900b019c032880389e614c23ffc2570771017e02f808c8fd70aec3d4c32705311e860d0876d84ca02323b2c1df02391d3606580bb03351d2e19485ec8e8f128c09d472d82c603d4092472b871a16d238fc3dd051d15ae191856a8e2b1e543bc81090f7d1bae043814a8dd3178c19185ec87cf0f9c1ed469b8a0e163c2eb469982e218ba34bc68d0b2a152234ac5c10ba91a4e2f5815302a2012c04c469189e6099a347c4ed0a091a3625b84a68d1715842788548849b0cd42ad80930499093e1cd83a90065074e03f80810ab2074c127468980fe020414d81c7048d1296252806c8d0f08cc558468181060a3a1fec15b07f919e635984b50d6d19de0dd894a8ceb073c16946738932077a338c1cb048d1976196807f01020a8432e466b865e01fc335466f820e0552336c4ef0a0d195e10881438102195c336814102862b32336c65700fe0204548813f155519ae0c881528cd3020c32f46678d3a1a8408486aa8ccb13bc10883e50a9d198603f81528cbf117414446518662194232ec5550499195e03f8081154e2bd40a28ac48ca3071c12745f18b7a17c2187c2ad061d193639884970e59192622c846e8c87209409146418ad22eba186c211061918ee26980b708a518e6076845282db098c0b68c4a8c6f05c4067423d84d208f40d682208c6713bc2844631850a0d52317c08104e6033a316c0f101ea2a22315c05500650a2e2e785b481cb095414580e5107d18a621185170111189e1598333035518962a583370c4708340c1456b86820612260c4c10ad617da0abc09302ad103620683708c3f13b4283461d88ae1244237461b838e06a208fc5cd1729046e08f8019023518562b185f88c1f077c306c5af04cd182e22e8b9e86070c0c1b48b95066e16fc2fc460588ba077a301c1bb0471180622e82948bff0ad45bc45fd88ba076a2f9c3a5042d14ae2e0852a8be30cac2f645ef85660b422eec3ab044d172e29e85d68b6f158c2a645ad83220daa2cec4b909b1162e27b80328ae317042ec456f854e0dc22b6c46f0b2217622b3c11103b5151e27b84f50065150e22e827c831f17142ec4189831e0624067452b891e1762294c1cf0351149e2df85d88a4b0a6c1b4452189de153a28fc05d0cfa310c40e8c4b00160232289c17301d6084a1bbc05b09120ddc5ba81248a2300f4287c0db00d9143612c83530e52012419f4073811201cc036450b84de162c216857889c7156c20b44d782d2048a10cc22d03460862266c5bb0bd9131e0ba8128898b10ac0bc84d2897b128426644b18856134a257c5250a4e16d21c4c26d05510e1e1c483870b6912b603d825f17d112ae19981a8894b182404640d781ae2f540ee448186ca17b223fc66b061511f615981a888f713940cd4479853627da01ac063006911ae2c582a888d30c240b2813488970d14067440d84da05e410d43f782f20fda1fec037028201aa1fcc2570a32160c2b843f784f62daa1f8c037078d0fbe2db85ec87db095c28c858316fe02321f5c48902490fa601681d8836306c40ec43e7885202c21f1c27b049710dc0674247849617ac123421984aa31a410c43e1805a04a21efc02d020206ac0ec438382b604fc01c806a825b01ec11681a302590e061c183810b690f1e0368825060d0efe07d812885df207430c806c85cf0b9c2d382ee877b078c1ddcc330111007e02e801e825b095409643b980ba2f321dbc07d0be10e5612b851e80bf017c607437d80f6) (ReplayFast.packedGroup 6 0xa2e1f9828e82c30584145885f016a21344888854851702d40b0828b10a61d2c425886508b221a425a8b5a85171d2c0b080b505160ca41908455092e0aec19480b50e9605844d2845589ba211a190c98510a10a2e05a884f1222215a140c8610e0a2124383858f10c606be2a881b512760b04161824e82c31d2c0d7846f125202d44748161092224120b0c833126a0ca43ab875309fe178c15d830312620a2c22a846d072220c449b856309be13642c4858502c212ec06e828106421502237c7bb08de233422c88e3092223441f2895491c723544dc8b5a919b22c44a0446f8f761164237810705762332463cbb112811eee05a88f111ee232c1f288e2835f06bc46389850f7523960f983da8f7702d43dd48c7816a239448888fa835f1d2c0d788c70576125c4d248cd8652256a463c2bb118e0ca446683e516f208342a7859711d523be2a8853291d70ca44db801b0592041c49f48cd8ae2124c46648c792ca15c2456c551048906be0d78329057622462e084b7133d1cf619b8298835f02d446380b511da0f9439f873d0652163c44888ef11d61544418853307520e6c0d788ac934b0ca422c846f020e256e4db801b127f05440aa80e101310a2e2dc84f3051524b60e88244916b16c427b89b69047047441144a7817a2722233c02d08ce129a3c9c793115900a601489b68c4704a417340b5874a02d20dac9b7036a2de2307c85f092a21522edc4f10ac2152a25ac4b510b502d619486230169060621884d2816b176c0c080b50226183c4e988b5120307142b84793818a088a0e2c793092a1e4205ac21703b6118422f85af065220d44e9860f0302090c48081c503ae2d7c5b780b508a5240629588b490470ca4411829902e2054245ac86910be212c1f2895a90ef0a640c2808110ed22b619489b710ef0b041618032906b01fc0aa482382a20554070819a90170f945aa47db83a2090a312c93f106a18c445a438f871e00ca0c0c3290302188e22e86690eda0a2421889c909a516462b1882689bb0f942c844a78b72178c16084f70b690fbe1f2837c83030e940c0430389e215a43128bae830313743ed84a707de188c0c085630606190625c8876860706042b18329120a208c2c4827f050a0c0c4564181926a240425c880b09b206044964623934a240a1f7c3290bc620c41f78931126a13c42b48641066e188a26ec4a7096e0ca426e84d902fa123c0a881df020e16cc16482990b2625a24d2c9c70d091f6e25389cb134a1f6c4e18563104e273625c87c89387254c481440396762cd42018abc934b12dc1948b9d066e26924d9c5cf03da13cc29649a5936616cc14c496387ca2242307c55113490fbe2a883ee894f2734253860f124e158c47d88d38b92258c4e244a791a60eac4e6860f0652270c1d584a691a7273430789d30652234c4e1c5630b1e23344dac4bf10ed163e2b183e5089e26d42c748d391a60f944e1890c93a7155c4d2c3291277099c4d282448b6f0f942db820d1276060a253c8d307ca129a4e8c4bf104d2736492890b1357172425f89c70bf522ee08388ba8c1f0ca44d583a50c1d188e2a582bb0c45183e2f1855107de24a42e0860e9357111419489cd0bc615441f789ab07ca23541d289cb8b821544307c5d9091e183a4d5c5e30aa20fbc4e589ab139f0e9441849cb874a15444e549cd8bc60ca42a883ef12820e944e5c60d136527260648179171d25862ab8960938f0cdc4e24591896e1a342ca85910a9e17ec4dac20d136924ee19b858e894f16e44938891127613cc2f182bb0b9e16d44868455094d271615d866f86520a622c7c5630a92163c2fc458b850a162a047c083085e260404780ce85970b2c11c80850cdd1d2e2dc85570e951676248859c911f0a142c4488b89e6090a1f9c88b111e155c1f949a98b8e15944d449c388b6129a4e0c5c50bad02560258094937f155c13349bb896e17ea4abc55512ad21ee1bf887a92ef12dc4bb44fb8b9e13ec2da49b9897e12dc48749b796f20a641398222936b0cdc0c249b383be076c2478107105926c627b81c105a520b641685d8935f13dc0e182d2935b123c0ef49ab912224f24cec05103b524662a8891891c72d5447149958576069a2cdc27f13391406280859a8e97178c3a5497f8ad2171c2fb4907897e241a33ec1ed13290fee4bf8445084e0fea2b5c3190cf90bee15d856b0682173417d81b305d126a625c85f68b170d644d4823a875f091416983af0b1526a60a282cc934f0a9c1b443218642312a4bfc44512fd0fce194898907e6222c14985af0b660dcc14c822704e6103c1d7822302a6023c0118698934b16c41b949a3857626862e782ec933f0a644b4c3370bf5023e0478968933b05f41ac4181891e0602445c32911151cae1c5872a933706e4299459997560b3416485030b31224627885690a91223e4478891113a0ca44b4499786460aec1a08298932b173c43c4993810e08e2447c02d005e223a4c8c1090d2d16662cc8470931f12e45ce498d871a13f245bc8b7044d262e5658ad102822a924c4c46505251e261a087888d2f1a5c238498788ae0e4c2364985892e15c24c1c17f0972136a4c0c385085e0aba4bfc293071621ea4bec1cb049124be196892e894f12fc253497b8b9212fc2fd4979896e2e724bbc4b911f925d61d6856692df0be4173496d8926))) (q (q (ReplayFast.packedGroup 6 0xbcc5cc475d85e611f2124c4ef0492141a3abc25710e5084e074806102f2084a092c16302490fc61ae85ec81a7034c1f847558d5a20ec4a986b48777108c0d083ba8ea714ec2eb474b80ca018c3a1c5b10b460bb2145c3d303b5092614581b9041a092239ec5550542163239cc09704a11a461d2869089c7024c27147358ab21ee22eec5570bb914362ac89ae842b03ec450415f82be143200fc215003d0eee29183bb09791c1e0e585328c370cc430d470584ce26c412746e981d6302a33ac4f30ce91a1e15f82bd0b9e201427983c3049e1f6c25346858192032c2bd467b867217e220bc07f0106105a337c0830511037e0f982ec8133037c04c400783fa07bc003466d8b62168c175463b89aa13a2165c5c105950c861448321052518962e785308c1f0ccc0a94137842208d2099cb19157e08c45944131826e04cc09845cd963e1a1c587422584d20892110c269044104ce5eb89bd045e04ca2e3c273045116de33d800e898f0bb426382e88b3b26e448284b91251022e05b808a85971724165459186720d5a2c7c4650a6b0a4c294c2c3051113e617684dd820616d225dc0b9016e0d3a15cc2b7057200ca253c2bd094d030e03280c50185129e15f803288cf228c2b4889e88972d5c019810b0529111e2d982e885830b043eb84bf0f9503f607e80ff0b690d3615f82e886970ce445e40c380c6030c1a782e686870d0c22542fb8f02124c3c142d78742085a165c5c71239071627f81a8816b110c011408b81761352018c5370ac2129a011c023011600c43f0408b8046201c018808b128e02d424a8912816b00c44038023011615c44a3408f892a1f32045c0b50b3a022c01180310652254c47e84b709ba164446784451229022e15d8023097500a61c8840480470aec0118029016a167449283290116242a014c0230f0a071401480b5011e15c214cc4f905ad07164038023016a16744948023100e26e4487866f036717244b4408b8e7a25ea014c1b30052071404541b386520bec01480230116060623387bc811715c4014c023100e21940118807065202d408982b10ec2111c01485288047022c01183291121023e24781bb059a18cc08385b68047008c2ce808b0b0a15c2011c08b0b82173401185d9092a125c46f40238116163c223832903020a644db8b790b4a16bc19b834b069a006c011820d0366023c2b88495092e207a047c1bb0b820ca416585fb0b2e12cc25c85070bf20a3c29c853d0abe0fec047853512351736045858f100e173430785708b9b022c2c7832916f2083414c8337173a12cc42c871f0a410d860dd824b859a0b1c083859706c2076a045c24b100e163c194808b096e2de4106832905320cdc4bd85fb1056164c16545b78722085a045c86910b613bc0458b54849702d440383290532092c2cec45d0301163e05a832905f7044c17d4585892a1f22294c1cd037e13fc5ab839903b513fe0df81cd00650f0e2e781ed09f20f0c29844bb900e00c449c832905320cdc3428916816b0aec4cb80b484970cdc3428904816b092c19482b506e602d2253c66d0b0e08b4145446789261f2a22cc33712f5111e194802d136d10ee25985fa87e712444c3408b8b921a1444b808b066e0aac14c42f78b9a0bdc5ca4361872214221a2c4b70972240a180c56305150b2e0dd82ca858312dc4e6418186520a4c14484a703010a2e277854a850312cc407816084970ca423389b683af10ec22341b580ce092a0b0c15102a6012c08e40318516075c0188329056a0dcc09c8b7910e216e42f181610bda06d425383f30582066a0dac28f1126227444180cb12b906be0c0828882c30d141b086e90d2602ec441810f89a60a3a05ac2f5027100c63a58329006217440b082b5016a15440da40b5821e00c42e88161065202d449289270ac6170415a85f906060cdc49185cf03da0bd443c40b5821e02d401885c1035e25ac47641af821e02d401885d102c20ca40d782b50b6e1eca0d7c5c111c21762087c74b006202d408789850f85043e05a8329006217440b082b5021e00a414081af004600943c98875066e25e44c28738850302d401885d102c20a0418082b50ac62614410888f170622a2180c98511cd0a0605a828100610bee17a81aa85030ca44c284b70b2212ec464403189fe00c4140886112821d740d782fb0c4a0cdc22c8874850300c440380b511ee24d445888c6806313fc1948031050221741808928850300c4140816110661d5429481af126d14a615a8563111e2e0c4594281816a13fc294884d0b3a2152018c74b00620a040b088d50ec206bc19482b50b6e250a140c4ff065214a414044598366173417b887886fb127c1f340318e9602d4018816108b2232c3a183e506fa06bc47c44598062058425b84590b1e16140d78b5b0e69163e018837d0b130f943db458588b22d6c46e4031816a00c2294c32906030ad418041af86520ad401481ae86030c042944031865200c20ebc329056a155c0da410f821e075c15844ff858a0a2a25dc4dd11cd0a2e403828a896b0e1c298446f850a161a233c01b005a208a22ac39108d90ea61d4824280630aec2e689b70062119a1f9c329094e1a4c160c0bb09a50a2e3a580b502c20b0431d828a85830ca4160432192320b0e21882ae858322d42a88813036a0ea41cd85b305820b0c5b782af0511) (ReplayFast.packedGroup 6 0x1c0a483050082047442e81d3089e14ec24086750bd617360e7847c890301fc0a786df0ece195c3794149823a051c003807f02921204387860f0dc512060a48041028e001c42e807f004e005c29d848110c113460e78040890301fc24086cf0e160264348448182261b7c0e783a5111505260838041004e005c09e812f022e04640e9841702921a9c043869e882f155c20b4041823a0102227c07f029e1b8c37b8142823b1204003807f0c1e001c03f8481029e218c04c8147004e005c381875b0cc2047437383290df61c3410884d10e12105c37f83e5089e21f42af89b30e1513463868665088a1bfa240c481028e1a82240c0070902218c26884030b9a0bd45cc45cd866217cc34f44d1800e120443181430cd21b5442e89110dad1206222848109a217fc2e6869f0d4e1aec35986c30cca1a8a2e6c07f01021554328459984221662268c445028e001c013801709a112062228147000e009c00b848109a3045c18f4481890211142ff81d30d66173436886d30dc21b3410883e509a21b6c2a785950d1913462a884d08b9b1a7c2ff85cd0d4617ce10886c28b9b17fc3538599810601fc040808715662a9c1f2812f0e4112062228147000e009c00b8119063e17fc0e984810db21bbc3b481428903001c0a38445002e009c08c831f0bfe020c04084810da21b4c37086cd07ca084417a8b228903001c2cc80f6863f1c0c36786ff0e1a0f9407b4147828e0b140038027002e0c7c3348481027a045c07b84450b331acc35383e50d8503de041807f01ee0d9457b814515511206003807f0d3a053c330810706521954351431f858a005c013811d0902001c03f814f0cce217435d82c9055a166438982cd063e1bb2240c007028e0b1400b8027023a01fc0a786670d861a741b28143018202fc03f854513160b340dc88ef0afd0d96041807f01ee2b220a3c00710ba12040a382c5002e009c08e807f029e199c416414790ba1b1c29d8041028e19a41628027002e045c35986c30d8225841b286b10d4e19e405244d1874a1834339448190ba1744355885d0d8e14f41628027002e051c08b86bb091e17ca20bc3ab082d051e42e86c70a76001c03f8099029e1984083832905920ab4166871d1336051a003c4d10d8e001c42e853d0ede1aea0c2c85d0e1e14f429d870912c21c2a003c4d1000e1a040be885d010601fc01380170b9a061438787030dfe14f429d87090e1613cc386884d07ca1b9c2408191022e1b3c1b280870cce2a72240c6fd050a12020c2c4d102fa02f40598185032a19340838835066a1b1c34f88390d49193626881850d0205f435286c70d661a9c36183e505920d642cb85830a9106162e681910c9a061400b8027000e045c3338365893217ca0c2c017004e001c2e68191022e1a04041808105f22b1c56c8ae30ce20d8c1b2818515c20c2438b871107ca1c82338c07f152a020c571808115b22b74338822f0dea1bbc1f2877e8c9b134402045cd8d0205f435b8b690d65134600380bd016611340cd81970b9a134435045cd8cba008a268c4d104fe02f4059844d033619740cb832f0d02217403f808105f20da419b864d0e321bc44a581b9045a1732326c9790d65134605e80b3089a066c32e86810182020c03f8081054e0be42688b1f16562be45978ab709461bbc38b8231129512061ac86fc800f001c352840302fa1642201c5ff0d45051e42e871b0a7a1c8a003c75d002e1e040dc832b0ec20bcc34080c1017a02cc0158147032e044c00384d10902154c1d986bb0c9a100c39d874f10da1cba326c73f0ebe21b4398440390ba020c03f84b70ae2100c32644818f02010642e86bb0a7a1b1a003c75d0d1216f404180070be2030405f808300fe003c098804103e60f3c6114007800e12020a3c32b0ec2041c2ff878103221a040be844d10ba21a429e87450e36051c36e48698e461d440a386e290cb0cac3b046818d02139408748638cd201fc013801710c30464307811c821f030405e8083021d217e27885610a9708442a5485d900e1b2a42dc3290cc11dbe2ab83a3082d1da638b82110e9d1d6e19a8660863f020415d831e8ce301fc04086708e672a342818a9887df1da43ad87670e920fbc3994525865a14922ffc081064a17fa37bc6f70ede084439143af8aae0eba3dec5a30b4e1ef241bc3ab106e177242cc4630511070e27b81c30bb907860d081e090af064427448558fd214ec3f648538f3206ec3f742f18b9e0bc2124c27f049121462dd84f985d20bb40ba84f902511a6e0dd869a909f012c04e484d83961564169484b806e325a04cc5eb02a5010e02180989093014c0ef48478ac6152a383c5590e0d20ee2ab8244906303fc149447d85ea11f2374c08104ea1ba2411c26303c5111e2d28446877b146c13183bc9043108c446481f84ea08a23a0c2f903da0812380c0eb09d11bb638086ed03761d02407c27b0af52016205887a8fb70cbc0a947c982ba01aa3d0c4990529147e043878c81cb068c11680e4825b2a4c546812d15210e160228b808637011408e4089885e0e1405840138a321e84329831b0a7d003628f8089001a004c1dc47c38f4e05fc3ba427d8992109c13e405580aa07623dec1a90bd60b4a3ddc1130c4d0e362d7829305120e3416147b996ae077a3c9c34906dd1d76195875c8f030cac0e7875c8ec3)) (q (ReplayFast.packedGroup 6 0x313c5fa821d02761514100407f82b22a6c03f8a8f0016033401781eb0161056603f8a8f02b229ec02c8a89001609dc54b827115220f8c09280b900f20374077800d08461ca42568c17027a05b41a88353032a2a2a0b6c3e304822a8a0acca89001601fc5478277152e09c45488309152e004c545835307c603940f98a8c80030004551407f81ba01fc211816d153614541e483cf153229ec1dc851080ff01741f18125151201e406e8729182e01fc54b815914f6004c54582610b062a8a0acc125151201e406e800b019a00bc0ac8a9b02e3148c095415981621454444407f87c601fc55141258016033405c8a8901ba008401380a3015a059c0ad816515422a2c54b83f7002609dc5528a7b151e04944108a9a824b00340e98aa2801704940058a96824b2a2408080ef005a0cdc0ac81790c7e049421c843303c62a82092c1790c7e05640b88a89066e0ac45478103020200b44b9897103f214542578a9b024a084e0b280dd01de00bc1848213045304ec20d820189420ffc54e41f98afe05620f1ca9d06f20c2409241ad83f22a6a0bcc1590c2e2a240b2807901ba0ac4547805d02e20a7c0138021001a106421780ce82e30084013800d01a2302a0acc021004e0034552815901a2033c215831c824b04945484159954a0ac454781590a322a8a0b6c423083e10d20acca8902ca0cdc1588a8f00ba040406e802d024a2a440d2830902b208742a28a9d042600bc0108027001a10640eb82ae82b301e406e80ef0cb6313c31f8c650276108c20f84a115362e1454e412584521ea411140f5860a08a206ec0dd03ea2a4c12c83bc81bb00845478265154a0034216837a81af059c54440a1801a04a2044c2650912148c240407d84de302a006c00d152601f41008a7a801b2a8c03e8a7b00262a2c16f8a8f02b2095c06e83d9079e0f5454f8a9b1532146c1ba800d03c610843298aa10cfe05dc1af8487150d01f655182df151e01f406c8a8b02de05c45438a89152e0f1c06b8b73000a185c038407d81120b7c547815900fa2a6c28d800d04c62a5c18388250c8901f60508a9d00fa0b7c5478179154202241e68a9f0c8a18441438c0302da2a5c0ba8a8715121214316812481430b7c5478179011205641e48a990c8a00f430886130c320284188831900022a940d6825d04ae2a4454980f50a1506b616f8a8f00ba05640cf86828003099400040f58a2a0f2454c83cd153e26045c284010886258407a81ad0e6615044b6839681eb12840ac80c90452088c1828a89052604ec2d980f50f5205d45434089814e05e45508421153602241f5c6110c8905e616f8a8f02b205dc0bc8a87194e2a5a0f1c0af05be2a3c28d81e281132fcc05782df151e022428a81e28113029c16f8a8f02b20fac54b8089154205dc6538a8687d705e45508089883a022454e43e381ba036c545801314f50c1e0ac817502f22a1c31683eb1541090612d824085bf050c54682df060d0f1e0b7829185222a1a16fc03514f600ec06d8a9505be2a1c1e38a88877b08ac54b431d8bea2a82183c1f515250a461838a8883eb07d454a42418b060a420e9c067000e033c317825304ee09b45488a8f152606941f1808d01b6194c18e83f90a8a074c54e41f9886e02c2073ca9906ea0902009c013006b07e454a401380260f6454f401380262a3c551800701ce01841ea8a99085a0f3c54d8375006a2a4434c8275152e144c5508421077900d65478aa3079e2a6c28d801307aa2a6400380e700c200d4064827b152e0024329867f0af2120c5508a8908f60d440084035951e069412e842d0a2600d45438aa115121214656848080270f545518a8f154a12f40c28012897b2a8c2c182da80272a34399801287c7001c28d851915360f8c55244a584a609ac54781a5090302345ea872c889f040426e4435953a022454d442f81a203a4205c64514f5100e0c28a8c877318240f1437b84ae0974549837b15210d9e216882886cb0e04315431f8a362a8a041c42101062a8218bc36715290b6e549820184022a52146c22d05190ac616f8a948483145c39986290ad614fa115c2db1529084e03d882e83e3001c551408388362a74041821280ff160c28c807f033f01e4544407f84ae01741dc87ff177e067c0d28a8d04562a4412082d5062e26da000c519000201fa0e9c42f00ce14643178a91034a00241f68bf3045a1844546898108162a642888a7b030b07fc54a400b85ba2a52000c001001612920a7c173086a052627284d2828f2f24543414383e22a5208ec4bd153503de0d48b9900a2046204cc845128901fe1328888808317c4197811a802f07b4104400790ba01fc0038147023a010407b8149002e1c0c387870d10c614ec0a7870b0d9e13cc0a1884d04221b9a00bc0f700820474003885d00fe009c00b818510c613443a8853b0e9214cc4458099074a04620c2c04103a6052418280f7023a001c42e844f0a7612040e786750bd60ac42d9866f0d65052620180f7023a051c00380c1017e01fc38186fb0e1a19a443188150cce1b3c1b281430a8a15ec4c540f7828e001c01380170942052407b86fb030a216c08b40f78292010408e800710ba01fc01380170bfe1c8c390853b0e3a073c4b0853311161c4404c83a507ca1b4408c80f6829312840a485f3030b001c03f814f023a051c0c2831e8be7) (ReplayFast.packedGroup 6 0x2c54b400d82462094654400b833e016c543816900130004068801314f601646258c1d00b60a42002c0eb15150006004800b1536019c00f8021151e095c0098a7b07c60164006842900022a8c00380cf04ea2a4403d800518960a1c28883c915310016000800b1536019c214800d1546001c067827b152e05945444001954a002c54d84290012007c0108a8f002629ec1f1800d000a0004551866303a6090419e8a968013002c54d8067003e00845478257002629ec1f1800d0832016c0388a970c5e2a4400a8aa507922a6401e806d0c222a8c5f985190011005601280151541009600f8021151e095c1f1801314f6016c0388a9700162a6c033800d084a10745528a9d04f62fda00ac05b150e002c54d8013029e0052005c00b001a00d40568129004900d60098a7b003e0f8c0108a8f04ae0c7c02f4025803e00845478257002629ec1f1800d150e009428a8035154a10b402f84211542052400a4035802629ec00f8021151e095c1f18820804b007c0108a8f04ae0f8c0128aa50a46108c35f812a804b2a1c00f8021151e095c0098a7b07c60034551851b0d7e1d5c1db8395153a2a8400a8025152200245f983ea804b1ba40398025088a0b0a010c03504e22a4413c8aa5003e0f8c0098a7b1546160c0a18a8d043200842a28663153a0a1c4028158806b01940068bf7153a00ec01a8a9a807701940068429007500d6032800d006a2a84215803b83e2033a01ac0651546007c0098a7b001a001c067842d154a145c12d80d7076d008612a828c803f2a4c551805d003e001c00685190a362a9454d826f0369007e00f801314f60194547806300d2008454681fb152900860f0803b05dd007e02e801f154a001c009800d0042226c0678a91009200245f986110026102a010c265000e004c53d800d019a1064010805f047e2a6a010c01314f6016c034401f800e0034010401385b60614551801f154a001c03080e9001a01f421480cf151a00d4551858304a60f8c0098a8b0a32068404683ed0c0e08b43318a9104c209cc54b401f9546001c03080e9001a01f421480cf07c609fc0098a8b04f209d413d8a8f15222a5c1a98185151a04b400f80e480fb03a4551800700262a2c030800d153601f403f8aa5085a033c13c827504f62a3c5488a970012181c33180f3080501fe54d8aa30b0606141ea80e680fb03a4551800700c2003428d8517151e2a9413c8c0a800b095c1438607000901c65438169028d01a6543800707c62a4c0068069009208fc54d80d915160344038847b03362a8424486ad087d01c61f18a9301b20c5c545404994f6012402dc00b0141012654383e3152609ac547826f154a14641348a9100122fcc308864f16e6028c091800300e10086076807c802b29ec05380ad015e00540328bc9151d00560f8800d002a09bc10d401595262a2c53d8419001a0054269800d087d005613c836d151d002e544800b01122a940108027001a09bc28e8089085a2a92005ca93002a016c547807f1536002c5438021004e00340248a97013e1064041808b019d027e54983e301122a940058a8702c601e403f8a9b01ba03bc006809f0912121c5508367153d012600a83e300b62a3c01680d5023a012407a8a9081ab002c5438021004e003420c80cf01d2022e0758a7b06da2a2a00ac3e301122a9402d8a8f00162a1c0b1807f15360374077802f019a09ec13a8a9715220c2400a8229023902260448a9307c60352044c08b019a01fc54d805b151e148c0058a8702c603bc006826904da2a4454b81a5094a0c24044848703ca2a8454f864b17ea0c5409d40d580fe2a6c211800b150e058c06e807900b605c4547408b80fe2a6c211805b151e148c0058a8702c601e406e812b00fe2a6c0058a8701de0084013800d01a2033c215842715420ddc54e405b80fe2a6c0058a8701de0084013800d00b603441f18a9304d6196403e821b084e2a945508a9d1546145c1bb405b80f2002c543816301ba016c045829f16e60402045c07f1536002c0108027001a10642118421154a2a8413c80cf057e0414232808a809301fc54d800b150e01e40b180ef01ba027c2438a9f09122a8402d8729009231945fa815f067e04d45458351027a035208ec07f1536002c543807902c603bc06e809f090e2a7c2448aa100b61ca40248c6517ea11a4184830b027a057c1a880d5151500d601a8a8e80ff04745b98617079e29ec03f8125152505662888a98824b0f8c32240058a1e00140ee411d80162a1c08e8163151104760058a87020303bc091407f80162a1c077807f04de09ac1368269154a2a3c54b8a9115461464004881d0c6a135a03fc027001a08fa02ec1f5151d005631e8607034a0772005c02f00fe2a9400a81ad001601fc5528279151e09d454881a501ba017418f808c80bb002c03f8aa504f22a3c02e8a8904f62a5c13a8a91061209bc54983e3024a033403c80dd01de00bc325860717ea08a46254015801601fc5528279151e09d454881a504de2a4c1f1827b152e03345448103020203744b989710a2a12bc54d8213002a023203fc00b00fe2a4c134826b15222a3c0ac864b023a1454004411d82b2192c005807f152609ac54782691522069408e800b019a00bc05841599512002c03f8a9304da2a5c1348a91061209ac54781a5024a033406e80ef005e)))) (q (q (ReplayFast.packedGroup 6 0x97407782c5027a173c2e0857102da03d43d787dd031e1e8c15d8121897e116c0f689d10bf6157c19b896705e20ed4090848c831f12fc40c40ef81aa14f43e980d50a7a1dec06a853d000e0f0c0c7848f02da08fc07787dd0abe2742135c3a70acd09a62e08625076a122a08fc457023d097606a853d049215c2077c1ed0b9e001c4b3852d0b5e03bc14a83cb03b509263f284950fa5035606a87ec84830e1c1ed422b821a00ca06ac0d504b9064e0c982f9054a0dba06ac7cd01aa092412082f903da08ac13481fb0fb203943cf42698b9e202425f81b3104e09962af81588457001c17c85cf03da0f0c11480f50e2a1e54115826389261efa115c1fb0ada195443f40e588b612fc07240d581aa1f320d9c4bf03660ba206ac7ad049208ac3bc87d908b612fc06a879f08b20aec3d481a70f0e083414283590952050411b422b8b9e0924120822b12221efc07ac5e10b761264305860101ea0e3407e422b83da173c15982f5023a0bb4115817504c321041a7801704f6097e1e789668493092442a425d8a761fa2124c24104920be429580e684af0d1c0d042498482092400387bf0f9a1eb424c83c3047e1f6406a89ab0f3d08fe2dd85e108ba08fc080811103c5094e0108251868e093e1a481a0849324443e64241811e1f8211fc5bb0bc2117408081db074e0e841cc858f006508ce1a48128811f023c2b8422f87ae076a115c1ed05ce173c174834d000e0f0c0ee812900ea032405b8017040e052415441fb86820be433e408d811a045a0cdc337041a066a08ec139039a01a419285bd0576178c00385cf03da0bb408e806703f612d2114c2b310ca087407d82ec843b074c3ae40978326025a10dc33502a7024c0a942198ac6030a073c1910cd6039c42b421782fe1baa109c5bb16b908061c88504830b055c2cd81a482bb044c0ae40ab854a02aa071c0e301350186030818482f301840bc417380c205ca0a4c0610291053e030814e81df0184077400b80c2002a073c06101cd028e03080a281170184045408980c202220fdc061053107e60308bf683eb01841b241f180c2151a055c061015507ae03087b880f7018403d412d80c204b20f2c0610685078e030844a83c3018415c41dd80c2129a0ebc06103ad074e03084fe838b018443b41a380c20eba0c4c0610311033e03080ce8343018421f403380c200ca0a6c06116ad031614d81a4818709242c3407d8726141203bc5b30511019e03081c4808317ac020406580fa053408b811b01fe2e7a01fc03f0462068c03b862104bd018e227812880c3201c0d0874b01860194031896f066e018415380670c4a03120dac3750775018603280610412068617c80c2818f0cbc26140c58d921b144af86bc81871d5406280c3093a1b22062c52b0187030c0d0806500ce14bc06380c50af5030e06186bc834311343aa40c383420bf406141a183421b220d6c3910d1d06862e181a10ea61b120d0c4e10b86019c03085d907b6068435c83a50d51069619a80930ab6094208fc50108d9030e0338061034a1aa40d6849907b6047c36481a50d520e9435c84e10d7a019403189a3018506b635a811f0d92018c03282e7066e263c35641a5823e1b2448886ac8343125c22686b4810f021c000419f817a17fc1a7419b864e060a0cac499042d06165ab81da83030e4c20441798bc216d40b9c46508c600ca0b8c2a317960ba20b6c4930f8905963bd81090f2d057e22e84650231053e2ac814f0a1a093a0aec2f50c4d05662d385b10a5905460f38206829f099c2a381d5048905260de81c90065051e380819509d1050e3e3877d02121e6209fc93d12fe250209dc13f0b2104d619c830e801703ac005413187ea2162076c55b12b100160768004825f2fc4098407d829a01f2007c5a10b5215d429884370bc22e14407800e825b0ca443b41258bce054a091c5850fbd047600c83de82030af427d40f5822e046c029860481e70d6c2f640ef8222042c14c40e98abe26ca051c0a30e79013e0b9804e81cf0cbc206802081cb04bc25440e18c920376083815081af07b44b740d5867225ea068c605100a150a066c5b91019002e216800a815f1564196829b12f9007e196801e815b02b44a7856912a102b62b18565129902a6043823a814f113424f40a3885a0cb44d3856f01d6002a050c1ef0b19027e1ee8542812f0a941b8408d80a2081a045c11108ee0e3a044c5b1057e0af412788128107016c27e8b8d0036045a03fc3a3107501f6070804b012d01ee38289b10a8e093c4964073875a076a038c4f3075101b65998b2906122bfa034c331038e11f202fc32b05661d741798c5f06d101762da82f1020604a202dc02f003a045a004c00915722abc1168ab480b317ac1b4404991fe12e4491403b868a249a01ac0350fce1f1c24887d4806b060424b8746804b16942d982ea80430cbc2d6401f85420da200ac28b0529004e2ce85f6801b16c42d182e8801709ec31b400980122c841188b12801308cc1178b10800b09bc2354001800a000402e40059526001412c8a9704ae08ac5474005800a0024547800180b62a1c000801314f603ac0768a8b06da2a4a004c0ad00b62a1c00080d1002629ec0a18a8d0c5a0032002c005151e08ac005400580b62a1c000801500120574002401580b62a1c00080d1002629ec0548bc88017) (q (ReplayFast.packedGroup 6 0xe640ef40b3816602f40cb82710c4507d608680890eba071c0e6809d025e16fc2ef82ff00be0cac0fa8007000a08741cc860504ea16744b441f5821a02243ae81c7039a027409785a10b4a0bfc02f81cf065616f40fa8349048109ce2ce80ad169d09060d7828683eb177c13a412f85fe1d741678273069204a417681ef03e604bc0fa80b30182114a0fac1bf0b7a08740fa82408113043417f805f091e126c2398089053a16fc14f829905150a7e334813104390a2e26585d50b3a15d4145429d85fe1d74167827306920d1c0d7829d000e075a14ec4cb05fe1a542ce8b448113126c239848f021a0bfc02f875d039a073c0e3832b0b7a027404485a10b7e09d419b8349035e0a1c002859d0bf50a1e14383710aba0fc2143c35103fa0d8c14342758b7e0a3417381ef06de15d413d804f04ea0a66002859d052302b42fb428d842a0daa13ac5d504e90a2e0568b5081131d740e381cd013a0bfc02f82cf06560d441398337069204a40d782ed03e60224141828681132ddc044428789960b045618a85161a0ff4581427384e608541754283800a09e613c87f8835f06bc149427d8b3a2cfa13dc04f0ed909e645e87f284ef075c2ae41999262192447a40498332012429b89768333012429b819884eb02b42ce8b5084e70ba4138c1ef06dd00fe0a0803e8017002c408426f8faa12fc3ef41ab957a2c5c1188b268017197400541a985fe2d02091c02f003a0462039c0b90192065a033c32b047e077c14a839d021a01cc033403b868a00ea02fc32b0566173c02f834903da048a01dc90d097e00ea0cec1a9035601440ce4263815a098a066c5e1019907c61d281f0827711740f0837f051104d609a813b0ca909b60028baa838720dc1d581c303aa0182134c5c503c9099e1d5860484cb035408c416582ca1f12131c575168509860e7807e81bf177420b80df106d01ce2d980728083179c02041a3803e068a12fc02f0b1d007e27a801e811711cc04540f7856603da047c08f0fe509762aa84cc83c3197c0c782ae83a70e0402983b2833f16cc230845f03a60b420bac2330ce502fe05f819e81eb0acc2e782f503da0ba41768175065603d2039c2b701de01cc0f042458566173c17a81ed05d20bb40ba80f506560c941304243806a127c5a0423f85fe0cac2d9846108be019a119c3a7073203bc0a687a083cb00142eb41d189321814305845d04fa197c1cc82ae80e30744038416d82da1f4a0e2c1e5038908ae3e684950fc108a608b8033073201820ffc01b037a1ce20e2c327005e00640e241db87f60a3a024c049096e24220e0c55b0999000608d8000803f0e7c4df4005803e00141d2852b000e076c0e081de83e3126433981db0383117c23081c0803f07c429d801f03fd083e108871f0a9907fe0478570803f007c002805d936607b400780070d0e01720f8c01f0f8a007c2b884930fa5031e14d80c6838307440e0803280bb13cc2e785b9100614b41e2805c83b7090c2d781de81bf13d427b80ee80bb173c342880f00b9022631c8b9108a5007e22680050aa2001c4d8807b003207c41d2814d003e042c0ed401f83e200142a8800700f600644d8814d074a0224267801f0a56083a044c1f1000a001c044855100f600bc4e783a50a56037a0f8c5d1006a15c2069c2c101a5037e45683e703fe154413388ad07ce168c06f40d395822a0c57980d31601007e07d811700a2001c12282d3076207c2005c73d0016007a06acb8d01f90016002844d01a9078e13187cc811f1f0424987ce800b00143f0808f000b14e400287e30a7200142b881b3892a1f3a0d3c39903c506664838920831f1db4218865e82b30854173412b830e0daa091c0f505d904861a4834701a1047e2dd85e108ba16d2068c44101a104762f5858c81eb0acc16e812901f606aa077c1150455011e4248294800b0354023844d0009028e3c784930f21011e00382f9054e028c3a08017008e0be40f685cf078608a407a81d881a311440674005800a035448081ed0b9e0acc17a811d05da03bc1744005800a1e9c00289530f5500160f68007078615c42e980050f96174401a848f01a20cdc5c989bb0eea08fc09140d18d5e1f442e88035091e173c28a80d103321f0c3ba8b9306b20ce419e833b0f360aec3f581210f06132c09182c1050613040958b0481a3123c2e889c5047e1e6c0918339137500162b885d1006a174c247800501aa173c24a87e1023e0cdc16c80d102b204862f185bb08ba182c1c685b481a3174401a8b97092a123c09080d10fad05661608b9c823f047c3bb81590f3a0aec3f587850376069c1068993088a1eca0acc18f10321f5c25980d0823f0f0c00389c5047e1e741608818800b17440f685cf01aa15c42478035000a0ba41768175025203ec0818294800b0f0c0f6800702b2077403a8017053a001207ac02d057a0ba411982ec81df05d4420834f002e15cc12f40d581aa14e429e87f101ea03bc0f685cf04ba035429e879705660bd4034811d05d20bb43c587a302ea04a407d82d10fea06e4108899308861ed207ac0d50a7a1f4c07782c5027a173c06a853d04ba170408f816d01ea1f740f689b504ca048208fc0d50a7a09b40fd87a3055a0be407782c5027a07b42e7825d0b82047c3e280f50fba116c2e781b3097e16c4134426d81aa14f43e980d50a7a) (ReplayFast.packedGroup 6 0x1f619a80cc80f704440aa40698682171a029c1770ed900c60c38792805716243ef4007848a001a009c0fb098d001e17b802b000d00260b983f50511001e00384450025001e03d807d00d2004c004800701020b2c0568107006217e419c844300a50206130801280f7023c0dc801301020024034800700f5023e009807d05660bd40348007011e04c433480b701dd023e00480ad0026110c0244081839e037a03ec00700d20bd400485ef0372073c03dc0ad006201ec165867a80f7227c44c861f1149014e44088870c3a2252022c91d110e217c48f4013900e004c0ae83330b9a002423e81b902e9004e009802b864a0bd409c82b50c360dca009c8070056004c2f082b30b7a01ec08c8045039e014a022c0090b7a004c2f082f5056600ac03d811908fa023c2f581e70102074c04c846302be011403e844d06f901f63fc807d0fdd02662f08289131a16d2040c4cf05a60e6c2d7853480f7004c01585a50a6a048c0158013001201a4083800703a20202015c013000e0bd415980090b7a17bc0dc81bf039e073401580f5089a01ec087838d02f101ee17a8b990bde001c00481b9039e004c01580f5014211342d2807b05ce0a4c0bb81ae80f7004c19b85bf0b4a10ec1494067859617ea015c009000e1174334802b0f42123c3d8877d0faa260c3f34053839a0992009c807000e019c02981cf001207d405e81b9020e034c04c84ed0a0e044c09182cb089a029c22080130b3a132c01a80b10a2e2d2a029c00900ce001c03d81f500a611342ce817f059625fc08685fa80a7001c0048069017a041c033805300f70bd423e85eb001201a408a80bd020e001c159807b099e03ec3de82eb09760304226808081830e240604067801201a407b81cf00cd04364618339114503de05e800900d2019c23e85eb021a0024034811500f502f640382f50bde073c0dc8007001202f407b844d0b3a034c04c813f059617dc4bf8467118624cc48f40f785ea17bc0048069022a073c0e681bf037201841c880d381a607d205ec2f50bde073c0dc8007001202f407ac15901ed02f600482f500d217bc08a81cd037e03d405e411381ee051c0b6405381ee014c3fc81130696159429b846f102d05fe48e88f511b60fcc49e4171922e23cc30e893882db14242ca84ed08e223d20acc0d3028f026430f895111ba21b447c411983c21cac32f41158ee21b9439286f90e6e16643ac407d8f6e1fcc03e87c681a7142431984ed129902f63db87d50fbe1f9c40587f6810302043d8405380a62312040c78d0f6e1df410b87e68063231445c8031117d014e45c88bf114e01f4455400980d2002413080090b9a17ac2678009039e0bd42f78053056612ac42781390ba2001c0408123023203fc07d81990f7a0bac17684bb03d2034c22683d307aa00d405e40d3855203061ea820a81030e94004c24505ea0024159832506e604e2004c081088a0022015c19f05290026040844d0ae2001411581b309da05640608571091e06cc1158005001216940d681de801311f42f380c105ea17bc0868571056605c4263848f03ce0bd43dd8005056616f42f7884f022a00ac27e85b508ea0f9c0fb80090d3d02862f581e917420282060c5c10102174422680350bb102fe1eb8294817b132c069408f856612ac1768c7302d90206122800505ea001c04780810bfe1a8c05f806c811f02f40e681bf0ae2023c247814d052a071c4d640bd8ae2001c17a808f0f76123c15985ef027204340db80b702fe02f406086c7017e04a426a8025028e077c5cf822b04020fba0bfc2f50ae2123c04785ef038e05fa0dbc45d0c0a0a241bf83a103c106ce0d987e2822b043408a85bd00660e040bf408f848a023a0b6c2b305d2001c2f781391082087205bc1e7040a02dc1128841001a06da047c5710ba2078c0b6808f0b86172a10ec2ed107e080a0fac94711ae25144b1892a8063230c018881a838f0e6407741a98fee158c3fc419d8ff218c43d840c981921df20ccc529106105fe08a81ea82eb1fdc3db87ef10da1f1a0acc1b90a0d030e29b80c281ef22644a488b90696251207ac14d02e903263f3817f0f6102de06480b70551019e3fb87df0f4a1fbc3db86650f19017e29b883c80930b2c009403b815a2d1a013c0490075001e02f844d10ca0bfc02f8007004219ac128400780be1d74167832b05fe009c07b805f06561d7417f8b9b037e0434033815906d20cdc07a80070ee622f43b540078b82001c2eb41598cd2030405e81ef0c460d8c31d40f78eba017c167832b05fe1264013c0f7033a009c128836903de0b9a089c08f033102ce0b58afc80cf08cc11f867280bf219419582ff1736017c2b789a706920d1c22881970226127c01a8b41000e034202fc06702262e6c24f80350166001402f412f899609f202fc2ff00be2e6c13140b380ce0bfc5cd8113048502260ac836e80cf1d74033832b05fe0b3c0ce80f701fe022419b8b9b006a127c02f8283035102265cd8035093e0bfc02f875d05ce07bc1b7804f0aea0a4c5a0800504e5019e17f805f0eba0b3c2de808901660e845cf80670b4a16ac2d7845f018213e405888e4816702242ef810d05fe017c3ae81cd039e071c0df809d025e16940fa80b3066e0d240ef81af07220e6401983ef043a1dcc2828762843b22f412440b3821a1d7417f80b3043a))) (q (q (ReplayFast.packedGroup 6 0x2afc5858133028201ea00bc1fd042a0efc1c2805301f631c43ed80cb00862d941d08b9f091e0f4400b859d004e1a5200bcb1d162e2d1c59b81b51669002e17c80030012002c04483470692034417c8003006601d401280cd002d0096019800b05f2000c5cd85bb002a0024044834900ca16fc06e81e5004900ce00582f900062e6c2dd800901120d241df8743066e01d408b80fd01ba16fc0f2806680170be400180090b7601d40f3814d00160b8417285b5002e020a005c1e700ea002c00bc3d9016d002e17c836f042a016403a81e7029a07cc02d804f16ee0a4c005892f07b2012a005c99705f207a45cd82a300e6265c05882f90afa0142004c5bb00ea00240f38015024500260a680bf00c1000e5cd82f90006173c0f68017017a0a6c153820701a60764077803680072e6c17c835100160a6c1538033001200d424f8a7d006e046c09e803906920d8c1df8b0700062bb201cc041024900de01a849f14fa265c1a88ae5007200dc1b18b0701ee01ac09e808f028500de58d82e716622bec0088383164a2c1c110816f07c1002617c803300160a9c14d803700760d241df8055042600f4004855c807b04f41b182f906a2132c08a80a3074200f202ac099040d00ee17c82e7077e03ec08682f9011900de17c8351006e0d241b180dd015900de1538b9b05f20b9c02980368067002c153829b17360be40f7803b020e00cc01a849f16822c540028171007f017c0dd80de8067265c2dd803b001607bc0f38297054e0a6c151803f00660d2413b80f280670be40868111016e042c0198297054a0be405583bf078219b40fc8080807f0a9414d8b9b05f2025401f834900ad00fe152829b012a2e6c1538055007e09b422e82f900da1fbc02f836101bd01b6099878c807f0be4012800516662c2c5408b2916322afc57f80d9007d015e055818f04da132c2ce81ab01c9015602d82a705f22ddc027821504f62d940588051804a00141ff80548077002c0f7829b17360be401d8035093e2d0458a8005009b214c3c6403b801607bc1538b9b05f200dc02980d708ba0afc082403785f2132c012800505822d12012c2f90075002e17c800b041100562d280f4801700541a08349068e2e6c17c835103ce0b8c0058035093e2cb453e8aed004a046c09e803700062c1a01bc0db0096063457d8abb019e01e40b180370832325c12d82551686207c5924025965a2bb4036816b098a2cfa005c01505c60b9417081e706920be41a885bb00160094026813d0222042c05b803308ee1cac2588543014600f6160803c809b0be401280150b760b940f3805b0416034c06a8148804b0054005812105ca0b8419b8b9b05f20d44056811f09d6082c0dc8279000a141c04b400b8b76005417282e103ce0d245cd82f9004a0374026820b001601440a685b5010602dc2478571007715d4265859d00750136069820a804b00541ae85bb05ca0b840f3834901d6009402b814d00c216d41cc84fc804b079c17c804d0415005617c820905f20dbc5cd81e9002a009401a849f16622cb453e8aed01b609640b4806d0236063457d8031019e012c03c841910962aea036caed14fa2b942bb80f10c85015659c8b4515e201b4437848911090096012832d05f20164266402585f2005401281e700aa082a00ac2f906de2e6c0b78129020606bc2658015006a127c095c2c1167d005617c836f02de04a40818215002900661018129005a00640ec40f782b62bea048c2f903da2c6c2e780bd03f614541a88b310122208c14d82210c9e2bec23f8b24807b29fc59a803d161102b626582c114fe2c2457e838315cd026e49c8945122e26a44a4409784561a52001c64700061f22043c50d006607540d140698ab20cb414d80af0a4a025c0ff806880f71ff425f87fa80e307c4007825300e1003e2dc800e80e3110c5cd80ad059617e419b819300bb1e343db811b0286026c043877c809304844d3832f00e5003e2e7868703da13cc4d9800f09f101160248035093e01142dc85cf00e21a1c02e84f3017a05e407b4045932e02b403d8641008a20aa024c9970092173c343869103da13cc2f28850809302b416586410bee0124415891f110e12cc107407b929e210c4a88997015a13c42a588a4807b00f4035405583b201544ce404d83b2013403d40138b9e004a092c28d05cd04762d982bd057e011c14a80b7022d0396072883280bf017c42140e59002205c072882a80e70a9c04889a706de01cc5bb857f0239048e11782948233123c26c40678b3a019a075c0eb032d019613585bb00ca081208ac5bb05360a941b1869301e5044e0ec8204821f16bc0d74009874200240f382e7068e0d240eb410d865e0d2409540f7899616745a640f58b5e16cc27c405380a60372004c5fd08ba25d40858009006503be0f685cf003201d41d384c7040e16cc4ce40df90d614dc43340dd88ba06ba06bc6010bfa0e9c1cc83d702a200ca069c05103b1004e00989a0819b079c0de82048183062c3c9409183da173c1b780d7069a228202bc091039201d41d3811100ad02f601682bd03ce131a05bc1a703d502ce11e8206814f104c20a812516b9028e05180b315d5028e0b1816715dd022e0458b408143037432a409980a20fa408b408f8e2a23040b2408b85f6078c34d80a28103042c0454065800e06c2025c04b00c9) (ReplayFast.packedGroup 6 0xbe00a80070caa001200ac007020e0052014c1b9000e0014021800f132e1ec2010c007059a0012008c00f0f62001c3658002801f0084007802f0095003e00787f9002211243db40218042004407687b6802300443ef800f0ff211343f387f707ca2d543ea4021802200bc3db80250052008420340298052003c02a87f88053004401780250fee003c3fc8007000a00f40058029129621f43f781b911de1fca017c00f088a1fe2014c78d000e001400fc6770079003e3fb8007000a007c3f78029001e1e340268285005e04dc3be80b5007500a600f87ef0b021fdc008802503522f42007c007000a00a4083800f007a252c0dc81850029003e0148107000e003c00ac0510285003e00f87ef000e00143fb855b064e003c3f98029020e00540c2833703920f0c0964029800e00143fb80330081007e003801f005200c40208007000a007c01487f7006200ce16485930556165c423819b0c2900c600481070072050a014c01f0fee0044012868b007d007e3fb80110f1a0a1400f803d001604dc01880250bb6153407487f2803f1e341428581000e00141a880290f6e00c40ce82cd046a0cdc106883904760b1c0a2801e806306e403f40298f1a1fdc00887df07ca1a2c3f98031037200a44454031800e00142c08351033a0cdc14282c716a602a4106801f8efa0aac01b4019807a001c02240138c3a1f52008c007000a004c01d801f0ff200cc3f780190efa00bc3c683270fee00442ad80310f8e050c45786970a060862018c011003e004c01d8007000a00cc3f787f900321df4017878d0bc2011a008c0330fde1fdc277801f035200643be8007000a1edc00887c70faa1724018401980661fbc00f87f9002600ec3fb8329003100ce009803b003e00cc0d488d30fa900ce009803b00660c9c3fb82bb060600fe38387f28067004c01d801f0ff21e341428355066e00cc0108237041a2652019c007000a1df401f80330f8d007e009803b000e0d44222801f089a014c02a877d004203240a5814308ba0c8202ac44d0045014e222801f0d96097c0a7401f802600ec22287b70bc2001c00287ef00a61e34193801f0efa004412e87c6803f0c9c22285e1000e1b2c12f804b03b6255c12e84c9003e058410f818880a711143f78007000a06ec3db87f710da1f1c22e824a8027004c3c68339000e0014156830d0fed004e003800500a6001c009800480a704d43be4051802e0b5a027c7d50fee1edc3ef826f0149012e3f387b70fde012c02487c680971f9c3ea8017004e04ec302404987e61f52023c327038101164a580048087252c01e4041800a195401e403f802e099a01ec80700771e94134879a8073105c0e140378652060a019c109115e1a5c0dc8391107500c62fb84b3013e1522017c1bb0b1500ae14d832d0f11009e3ef802516a9005e295849b0faa12643f384b90a56126c24c81190fcd001600b800513821e42012c02b0fed00863db851f0ef9007e2f4859f16f100662b1830117a208341ee807716f100060a18000802f201c3cc4009866a054c04983350012001c00b802f003a0e7c27184e707161d940aa40178012024c19a85590b7210f42f687270b6d002600b801f0ede021c004874d07fe00243a6806f1311005e1d184e2802b0d5c1aa817d04fe055c45d81a480270cd42c8817d014100461c98990801f1584061400d8b72049a005c78d04221e92001c003001a003c136800a801f0be406380ed00d1002e17c800a801b0be4006804905f22e6c1218005093e00d40078262801b0e9439a801104da0032008c2f9009100365cd82f9008a1f9a005c44d00e1002614d81cb0349000e17c80030012002c006811b0072043412b400d8006094400682f90016265c004800317360d44010852500260a9c00a82e7088e26640088221005a04040948c7101962d9446c401380ea0be429282e7018204a40168112801b002c004800304a20be45cd8351004200340098011002b09b40a1401195ae2b84563801115b1004e17c89970165003617c852505ce030400c400b8012000c17c81e90016046c08681a0801707a412782f90a4a0034005800501150036247857100170be429280211736050c00581ef009a2b4a005c2f903d20032004c2f9000616ec24c80e70012002c00a8047022e03ec12882e680170be400181e9001607dc006c0c10341002e00181e9049e07b40f482f90932039c004805b023a0f9c1d3811704da03ec17585bf0342062c0bd84b3089a2e6c14840098f4206542d28461074e02f4114400397360be40018009006a127c005831b023603fc07d801305ce0d24006401385f207dc018800d968200140d7812e80170be45cd8009093e00d40018075001a002c14d82a703fa2c545a08005007e026a006c2f9173600d424f8013148a173c1e18091017a07741a4810f02f1002e17c8b9b0012127c01a800b001a0d1c1a480d1173600d417c849f002e00145a0401785f200d424f82628027132c095400d948a00541b782e7001a05bc0d780630a4e04ba005c2f91736002424f803515ca07a45a08005028600c406882628013000c03a82f900160f0c0f681dd00260022005c5bb000601d45cd82f90012002c14d82a703ee265c00a801705ce0d24012829703ae0452012c36306920cdc0fe811708f200b406e82d50996019c0028b4515fe)) (q (ReplayFast.packedGroup 4 0xa842aa86cb08a2053c016858d0882071440f40158022083400087f70a42176c01f87ee8023003c3d88001065a1f1c00881b9002a1fbc14d80f9048e1edc0428180802b003c3d880af000100460008011001e02bc3d84011801e1ec400087ef05361fdc3e38007000a21b43db82cd049a050a000c00d0fee001c002878d000200540058231002100563fb8007001a1f1c00c8015009a153c2ca84f10fe6222c01a8454802b001c0028015008500660038005001a06e400881b90031006e29087ee80031e343fb80010372006c0058238803706e400ac007000a0034008c02302860b32000c00d0fee0004011800b002200540d4854c802b001c00287f70f1a0034011800b0c061fbc2a983a3003e1e32000c78d000e050c08d8001002a006c02e809d01c602ec00e82af15aa08b456f401b800e050c00d840f004220ec0264015800e00043c6801500361044207801f84721fdc00388b70099006e003811b02862b5403f804c802b001c08d814300ba027405c80bb0036007411182af15b5004620387b6801b003402785e100210036014800f0f62001c0028015018a1e3400687ef016a007a006c00f0f6200a400a8191065e16e400685570b52029c1134015801e1ec4017803b005600bc01d85e3001e1ec4191800d002a001c002804d0599) (ReplayFast.packedGroup 3 0x403826d0002001422e800307ba0a22001c0030f6e000400284050722005c3024005801a1f9c00180270fa9000e000800f0f62001c3658017173e16ac0014001800e00040a1800d0f8e004c3f34001801a001c00787b1065e00041ee87c70fce00443ef800502fa00d40704005800e001400687f70012008c01e800b0fce0c4c00083dd001e1ec419780110fbe128c01a84da80230a24147803508ca0a02004c0010022002403e80248023004410d817d001a1f9c01a84de80231fbc3db800d0f8e01243f34001800200543fc8011041a1fdc00d800f0f62))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27193 : (runProg 6 (evenMask 217) (s27193,get4 s27193 0) p27193).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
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
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h61 h63 h64 h76 h77 h84 h91 h100 h104 h107 h110 h116 h117 h127 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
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
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s27193 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4935,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z1013 84),Z6380,(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z1924,Z3319⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5549,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1186,(R (R Z6846 u28 28) u116 116),Z1186,Z1186⟩,(R Z2188 u110 110),Z3663⟩,⟨⟨(R u65 Z427 65),(R (R Z5792 u107 107) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1435 84),(R Z7392 u77 77),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2563,Z4276⟩,⟨⟨(R Z779 u12 12),Z6060,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u65 Z1694 65),Z2878,(R (R Z4774 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5269,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1070,Z6468,Z1070,Z1070⟩,(R u7 Z1995 7),Z3378⟩,⟨⟨(R u7 Z303 7),(R Z5581 u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1223,Z6898,Z1223,Z1223⟩,Z2295,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨Z493,Z5817,Z493,Z493⟩,⟨(R Z1499 u77 77),(R Z7641 u116 116),(R Z1499 u77 77),(R Z1499 u77 77)⟩,Z2631,(R Z4408 u117 117)⟩,⟨⟨(R u1 Z814 1),Z6160,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u100 Z1749 100),(R u121 Z2954 121),(R (R (R Z4822 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5308 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1107,(R Z6544 u28 28),Z1107,Z1107⟩,(R u104 (R u100 Z2062 100) 104),Z3447⟩,⟨⟨(R u71 Z326 71),(R Z5647 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1279 121),Z7031,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u63 Z2415 63),(R (R Z4032 u12 12) u76 76)⟩,⟨⟨Z654,(R Z5848 u117 117),Z654,Z654⟩,⟨(R u91 Z1580 91),(R (R Z7764 u28 28) u116 116),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R (R Z2690 u20 20) u36 36),Z4568⟩,⟨⟨(R u84 Z894 84),(R Z6236 u77 77),(R u84 Z894 84),(R u84 Z894 84)⟩,(R u100 Z1792 100),(R u63 (R u57 Z3019 57) 63),(R (R Z4863 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5399 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1145 7),(R Z6624 u116 116),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2119 121),Z3546⟩,⟨⟨(R u71 Z362 71),(R Z5758 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 Z1378 91),(R Z7128 u28 28),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u104 Z2485 104),(R Z4108 u117 117)⟩,⟨⟨(R u7 Z714 7),Z5988,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1638,Z2826,Z4666⟩,⟨⟨(R (R Z941 u20 20) u27 27),Z6304,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,Z1874,(R u126 (R u121 Z3156 121) 126),(R (R Z4883 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z5030,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6408,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z3324⟩,⟨⟨Z268,Z5559,Z268,Z268⟩,⟨Z1202,(R Z6885 u77 77),Z1202,Z1202⟩,Z2207,Z3756⟩,⟨⟨Z459,(R Z5797 u107 107),Z459,Z459⟩,⟨Z1461,(R Z7450 u28 28),Z1461,Z1461⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4292⟩,⟨⟨Z788,Z6080,Z788,Z788⟩,(R u65 Z1701 65),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R Z4780 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5281 u107 107) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1075 u117 117),(R Z6488 u116 116),(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R u104 (R u71 Z2010 71) 104),Z3386⟩,⟨⟨(R u7 Z308 7),Z5609,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1232,(R Z6926 u77 77),Z1232,Z1232⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z4010 u12 12) u76 76)⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5821,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u126 Z1536 126),(R (R Z7650 u28 28) u116 116),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2658,(R Z4456 u117 117)⟩,⟨⟨(R u1 Z830 1),Z6180,(R u1 Z830 1),(R u1 Z830 1)⟩,(R u100 Z1754 100),(R u121 Z2958 121),(R (R Z4830 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5366,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1124,(R (R Z6564 u28 28) u116 116),Z1124,Z1124⟩,(R u104 Z2070 104),Z3498⟩,⟨⟨(R u71 Z330 71),Z5714,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z7062 u77 77),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,Z2429,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5860,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1585 91),(R (R Z7768 u28 28) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4632⟩,⟨⟨(R u84 Z902 84),(R Z6252 u77 77),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u104 (R u100 Z1845 100) 104),(R u63 (R u57 Z3030 57) 63),(R (R (R Z4868 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨Z141,(R Z5413 u117 117),Z141,Z141⟩,⟨(R u71 Z1158 71),(R Z6648 u116 116),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2136,Z3609⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5766,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u91 Z1389 91),(R Z7136 u28 28),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R (R Z2503 u110 110) u128 128),Z4197⟩,⟨⟨(R u7 Z722 7),Z6008,(R u7 Z722 7),(R u7 Z722 7)⟩,(R Z1654 u128 128),(R u63 Z2836 63),Z4700⟩,⟨⟨(R u91 (R u84 Z948 84) 91),Z6320,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,Z1888,(R u126 Z3206 126),(R (R Z4889 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5222,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1032,Z6428,Z1032,Z1032⟩,Z1960,Z3351⟩,⟨⟨Z290,Z5563,Z290,Z290⟩,⟨(R Z1207 u20 20),Z6889,(R Z1207 u20 20),(R Z1207 u20 20)⟩,Z2243,Z3821⟩,⟨⟨Z484,(R Z5802 u107 107),Z484,Z484⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z7510 u116 116),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2611,Z4380⟩,⟨⟨Z800,(R Z6108 u77 77),Z800,Z800⟩,Z1712,(R u57 Z2940 57),(R (R (R Z4790 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5288 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,Z6504,Z1082,Z1082⟩,(R u71 Z2018 71),Z3425⟩,⟨⟨(R u7 Z317 7),Z5629,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1254 57),(R Z6972 u28 28),(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R (R Z2346 u77 77) u110 110),(R (R (R Z4016 u12 12) u76 76) u107 107)⟩,⟨⟨Z615,Z5830,Z615,Z615⟩,⟨(R u126 Z1544 126),(R Z7737 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R Z2663 u116 116),Z4528⟩,⟨⟨(R u65 Z847 65),(R Z6196 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1758,(R u121 Z2962 121),(R (R Z4836 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5378 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1128,Z6580,Z1128,Z1128⟩,(R u104 (R u100 Z2075 100) 104),Z3505⟩,⟨⟨Z334,(R Z5723 u107 107),Z334,Z334⟩,⟨Z1336,Z7081,Z1336,Z1336⟩,(R Z2451 u127 127),Z4068⟩,⟨⟨(R (R Z701 u77 77) u110 110),(R Z5869 u117 117),(R (R Z701 u77 77) u110 110),(R (R Z701 u77 77) u110 110)⟩,⟨Z1606,(R Z7852 u116 116),Z1606,Z1606⟩,(R u126 Z2809 126),Z4640⟩,⟨⟨(R u84 Z906 84),(R Z6268 u77 77),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u100 Z1853 100),Z3071,(R (R (R (R Z4872 u12 12) u76 76) u107 107) u117 117)⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z5513,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R u71 Z1167 71),Z6672,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3632⟩,⟨⟨(R u1 Z389 1),Z5772,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u91 Z1393 91),(R (R Z7255 u28 28) u116 116),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u57 Z2518 57),Z4228⟩,⟨⟨(R u71 Z739 71),Z6030,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1658 u128 128),Z2848,(R Z4716 u117 117)⟩,⟨⟨(R u84 Z998 84),(R Z6344 u116 116),(R u84 Z998 84),(R u84 Z998 84)⟩,Z1897,(R u63 Z3229 63),(R (R Z4895 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5243 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,Z6452,Z1046,Z1046⟩,Z1977,Z3357⟩,⟨⟨Z296,Z5575,Z296,Z296⟩,⟨(R u84 Z1215 84),Z6893,(R u84 Z1215 84),(R u84 Z1215 84)⟩,(R u100 Z2279 100),Z3866⟩,⟨⟨(R Z488 u76 76),(R (R Z5807 u107 107) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1495,(R (R Z7529 u28 28) u116 116),Z1495,Z1495⟩,Z2620,Z4396⟩,⟨⟨(R Z807 u76 76),(R Z6130 u28 28),(R Z807 u76 76),(R Z807 u76 76)⟩,(R u100 Z1740 100),(R u57 Z2947 57),(R (R Z4797 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5303 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6524,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u71 Z2023 71),Z3441⟩,⟨⟨(R u71 Z321 71),Z5641,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1271 121),(R Z6990 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R u63 Z2407 63),(R (R Z4026 u12 12) u76 76)⟩,⟨⟨Z623,Z5841,Z623,Z623⟩,⟨(R u63 Z1557 63),(R (R Z7752 u28 28) u116 116),(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2668,Z4558⟩,⟨⟨Z864,Z6212,Z864,Z864⟩,(R Z1788 u36 36),(R u126 (R u121 Z2996 121) 126),(R (R (R Z4859 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5386 u107 107) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1137 7),Z6600,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2089 57),Z3521⟩,⟨⟨(R u7 Z339 7),Z5744,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 Z1368 91),(R Z7108 u28 28),(R u91 Z1368 91),(R u91 Z1368 91)⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z4092⟩,⟨⟨Z705,Z5972,Z705,Z705⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R u126 Z2816 126),Z4644⟩,⟨⟨Z915,(R (R Z6288 u77 77) u116 116),Z915,Z915⟩,(R u104 (R u100 Z1862 100) 104),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R Z4877 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5534,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1174 71),(R Z6712 u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2183 u110 110),Z3645⟩,⟨⟨(R u1 Z405 1),Z5786,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R (R Z7343 u28 28) u77 77),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,(R u121 Z2547 121),Z4248⟩,⟨⟨(R u71 Z751 71),Z6044,(R u71 Z751 71),(R u71 Z751 71)⟩,(R u1 Z1672 1),(R Z2874 u117 117),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨(R u84 Z1004 84),Z6360,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R Z1920 u117 117),(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191),(R (R Z4901 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4968,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z1017 84),Z6392,(R u84 Z1017 84),(R u84 Z1017 84)⟩,Z1931,Z3320⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5551 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1196,Z6878,Z1196,Z1196⟩,Z2194,Z3666⟩,⟨⟨(R u65 Z428 65),(R Z5793 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1438 84),(R (R Z7395 u77 77) u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2576,Z4284⟩,⟨⟨(R Z780 u12 12),(R Z6064 u28 28),(R Z780 u12 12),(R Z780 u12 12)⟩,(R u65 Z1695 65),Z2885,(R (R (R Z4775 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5277 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1072 u117 117),Z6472,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u7 Z1996 7),Z3382⟩,⟨⟨(R u7 Z304 7),(R Z5582 u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1224,(R Z6899 u116 116),Z1224,Z1224⟩,Z2310,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z5818,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u126 Z1530 126),(R Z7646 u28 28),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2632,Z4412⟩,⟨⟨(R u1 Z817 1),Z6168,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u100 Z1750 100),(R u121 Z2955 121),(R (R Z4823 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5310,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,(R Z6548 u28 28),Z1108,Z1108⟩,(R u104 (R u100 Z2067 100) 104),Z3469⟩,⟨⟨(R u71 Z327 71),(R Z5648 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1280 121),(R Z7034 u116 116),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u63 Z2417 63),(R (R (R Z4036 u12 12) u76 76) u117 117)⟩,⟨⟨Z657,Z5850,Z657,Z657⟩,⟨Z1581,(R Z7765 u28 28),Z1581,Z1581⟩,Z2731,Z4582⟩,⟨⟨Z897,(R Z6240 u77 77),Z897,Z897⟩,(R u100 Z1794 100),(R u57 Z3020 57),(R (R (R Z4864 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5400,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1146 7),Z6628,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2126 121),Z3547⟩,⟨⟨(R u71 Z363 71),(R Z5759 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 Z1384 91),(R Z7131 u28 28),(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2487,Z4112⟩,⟨⟨(R u7 Z716 7),(R Z5992 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1640,(R u63 Z2827 63),Z4688⟩,⟨⟨(R (R Z942 u20 20) u27 27),Z6308,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,Z1876,(R u126 (R u121 Z3157 121) 126),(R (R Z4884 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5047 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z6412 u28 28),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u104 Z1951 104),Z3325⟩,⟨⟨Z269,Z5560,Z269,Z269⟩,⟨(R Z1203 u20 20),Z6886,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R Z2210 u171 171),Z3795⟩,⟨⟨Z473,(R (R Z5798 u107 107) u117 117),Z473,Z473⟩,⟨Z1464,(R (R Z7451 u28 28) u116 116),Z1464,Z1464⟩,(R Z2607 u116 116),Z4296⟩,⟨⟨Z794,Z6092,Z794,Z794⟩,(R u65 Z1703 65),(R u104 Z2914 104),(R (R Z4781 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5283 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,Z6492,Z1076,Z1076⟩,(R u104 (R u71 Z2012 71) 104),Z3388⟩,⟨⟨(R u7 Z314 7),Z5615,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1235,Z6934,Z1235,Z1235⟩,(R Z2342 u110 110),(R (R Z4012 u12 12) u76 76)⟩,⟨⟨Z605,Z5826,Z605,Z605⟩,⟨(R u126 Z1539 126),(R Z7691 u28 28),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z2660 u116 116),Z4457⟩,⟨⟨(R u65 Z840 65),Z6184,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1755,(R u121 Z2959 121),(R (R Z4831 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5371,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1125,(R Z6568 u28 28),Z1125,Z1125⟩,(R u104 Z2072 104),Z3500⟩,⟨⟨(R u71 Z331 71),Z5715,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z7067 u77 77),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R Z2448 u107 107) u127 127),(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5863 u117 117),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1590 91),Z7827,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4633 u117 117)⟩,⟨⟨(R u84 Z903 84),(R (R Z6256 u28 28) u77 77),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u100 Z1846 100),(R u121 Z3046 121),(R (R (R Z4869 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5415,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u71 Z1161 71),Z6652,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2151,Z3610⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5769,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u91 Z1390 91),(R (R Z7178 u28 28) u77 77),(R u91 Z1390 91),(R u91 Z1390 91)⟩,Z2507,Z4200⟩,⟨⟨(R u7 Z723 7),Z6020,(R u7 Z723 7),(R u7 Z723 7)⟩,(R Z1655 u128 128),(R u63 Z2839 63),Z4704⟩,⟨⟨(R u84 Z950 84),Z6324,(R u84 Z950 84),(R u84 Z950 84)⟩,Z1893,(R u126 Z3208 126),(R (R (R Z4890 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5227,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1034,Z6440,Z1034,Z1034⟩,(R u104 Z1962 104),Z3352⟩,⟨⟨Z293,Z5564,Z293,Z293⟩,⟨(R u84 Z1209 84),Z6890,(R u84 Z1209 84),(R u84 Z1209 84)⟩,Z2245,Z3823⟩,⟨⟨Z485,(R (R Z5803 u107 107) u117 117),Z485,Z485⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7520 u116 116),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R Z2612 u116 116),Z4384⟩,⟨⟨Z804,Z6112,Z804,Z804⟩,Z1729,(R u57 Z2941 57),(R (R Z4792 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5290,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,Z6508,Z1088,Z1088⟩,(R u71 Z2019 71),Z3427⟩,⟨⟨(R u71 Z318 71),Z5630,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u91 Z1265 91) 121),Z6976,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2401,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨Z618,(R Z5832 u117 117),Z618,Z618⟩,⟨(R u126 Z1545 126),(R (R Z7739 u28 28) u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R Z2664 u116 116),Z4536⟩,⟨⟨(R u65 Z849 65),Z6200,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1763,(R u121 Z2963 121),(R (R Z4852 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5380,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1129,Z6588,Z1129,Z1129⟩,(R u104 Z2080 104),Z3506⟩,⟨⟨(R u7 Z335 7),Z5735,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1337,(R Z7085 u28 28),Z1337,Z1337⟩,(R (R Z2452 u107 107) u127 127),Z4080⟩,⟨⟨(R (R Z702 u77 77) u110 110),Z5956,(R (R Z702 u77 77) u110 110),(R (R Z702 u77 77) u110 110)⟩,Z1614,(R u126 Z2812 126),Z4641⟩,⟨⟨Z908,(R Z6272 u77 77),Z908,Z908⟩,(R u104 (R u100 Z1855 100) 104),Z3079,(R (R (R Z4873 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z5516,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R u71 Z1169 71),Z6700,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2166,Z3633⟩,⟨⟨(R u1 Z392 1),Z5777,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u91 Z1421 91),Z7287,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u121 Z2535 121),Z4236⟩,⟨⟨(R u71 Z740 71),Z6032,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1659,Z2858,Z4724⟩,⟨⟨(R u84 Z999 84),Z6348,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1899,(R u63 Z3230 63),(R (R Z4896 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5245,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1047,(R Z6456 u28 28),Z1047,Z1047⟩,(R u7 Z1990 7),Z3372⟩,⟨⟨Z297,(R Z5577 u117 117),Z297,Z297⟩,⟨(R u84 Z1219 84),Z6894,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u100 Z2282 100),Z3868⟩,⟨⟨(R Z489 u76 76),(R Z5808 u107 107),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R Z1496 u77 77),(R Z7593 u28 28),(R Z1496 u77 77),(R Z1496 u77 77)⟩,Z2623,Z4400⟩,⟨⟨(R Z809 u76 76),Z6136,(R Z809 u76 76),(R Z809 u76 76)⟩,(R u100 Z1741 100),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R Z4817 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5304,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6528 u116 116),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u104 (R u100 Z2057 100) 104),Z3443⟩,⟨⟨(R u71 Z322 71),(R Z5643 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z6997 u28 28),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R u63 Z2409 63),(R (R Z4028 u12 12) u76 76)⟩,⟨⟨Z625,Z5844,Z625,Z625⟩,⟨(R u63 Z1562 63),(R Z7756 u28 28),(R u63 Z1562 63),(R u63 Z1562 63)⟩,Z2671,Z4560⟩,⟨⟨Z882,Z6224,Z882,Z882⟩,(R Z1789 u36 36),(R u126 (R u121 Z2997 121) 126),(R (R Z4860 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5388 u107 107),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1139 7),Z6608,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2095 57),Z3522⟩,⟨⟨(R u7 Z340 7),Z5745,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1372 91),Z7112,(R u91 Z1372 91),(R u91 Z1372 91)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4096⟩,⟨⟨(R u7 Z707 7),Z5976,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1634,(R u126 Z2818 126),Z4656⟩,⟨⟨Z917,(R Z6292 u77 77),Z917,Z917⟩,(R (R u100 Z1868 100) u116 116),(R (R Z3118 u116 116) u128 128),(R (R (R Z4879 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5538 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1175 71),Z6713,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2185 u110 110),Z3647⟩,⟨⟨(R u65 Z415 65),(R Z5789 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u91 Z1427 91),(R (R Z7358 u28 28) u77 77),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u121 Z2548 121),Z4260⟩,⟨⟨(R Z754 u77 77),Z6048,(R Z754 u77 77),(R Z754 u77 77)⟩,(R u1 Z1677 1),(R (R Z2875 u117 117) u127 127),(R (R Z4748 u12 12) u76 76)⟩,⟨⟨(R u84 Z1007 84),(R Z6364 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R Z1921 u117 117),(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191),(R Z4928 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4971,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z6400,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z3321⟩,⟨⟨Z247,(R (R Z5555 u107 107) u117 117),Z247,Z247⟩,⟨Z1197,(R Z6881 u116 116),Z1197,Z1197⟩,Z2196,Z3668⟩,⟨⟨(R Z436 u77 77),(R Z5794 u107 107),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1447,Z7420,Z1447,Z1447⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4286⟩,⟨⟨(R Z783 u12 12),Z6068,(R Z783 u12 12),(R Z783 u12 12)⟩,(R u65 Z1698 65),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R Z4777 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5279 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1073 u117 117),Z6480,(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R u7 Z1997 7),Z3384⟩,⟨⟨(R u7 Z305 7),Z5584,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1225 84),Z6900,(R u84 Z1225 84),(R u84 Z1225 84)⟩,Z2313,(R (R Z4000 u12 12) u76 76)⟩,⟨⟨(R Z515 u12 12),(R Z5819 u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u126 Z1533 126),(R Z7648 u28 28),(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2651,Z4416⟩,⟨⟨(R u1 Z823 1),(R Z6172 u77 77),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u100 Z1752 100),(R u121 Z2956 121),(R (R Z4824 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5348 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1114,(R Z6554 u28 28),Z1114,Z1114⟩,(R u104 (R u100 Z2068 100) 104),Z3470⟩,⟨⟨(R u71 Z328 71),Z5650,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1288,(R Z7056 u77 77),Z1288,Z1288⟩,(R u63 Z2418 63),(R (R Z4038 u12 12) u76 76)⟩,⟨⟨Z663,Z5855,Z663,Z663⟩,⟨Z1582,(R (R Z7766 u28 28) u116 116),Z1582,Z1582⟩,Z2735,Z4628⟩,⟨⟨Z899,(R Z6244 u77 77),Z899,Z899⟩,(R u100 Z1797 100),(R u57 Z3021 57),(R (R Z4865 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5401,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1148 7),Z6632,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2128 121),Z3550⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5761,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u91 Z1385 91),(R Z7133 u28 28),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u104 Z2489 104),Z4116⟩,⟨⟨(R u7 Z719 7),Z5996,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1646,(R u63 Z2830 63),(R Z4695 u117 117)⟩,⟨⟨(R Z943 u27 27),(R Z6312 u28 28),(R Z943 u27 27),(R Z943 u27 27)⟩,Z1879,(R u126 Z3197 126),(R (R Z4886 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5048,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1023,Z6416,Z1023,Z1023⟩,(R u104 Z1954 104),Z3326⟩,⟨⟨Z270,Z5561,Z270,Z270⟩,⟨(R Z1205 u20 20),Z6887,(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R Z2215 u171 171),Z3799⟩,⟨⟨Z476,(R Z5799 u107 107),Z476,Z476⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z7486 u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R Z2608 u116 116),(R Z4300 u117 117)⟩,⟨⟨Z798,Z6100,Z798,Z798⟩,(R u65 Z1704 65),(R (R Z2926 u116 116) u128 128),(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5286,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,(R Z6496 u28 28),Z1077,Z1077⟩,(R u104 (R u71 Z2013 71) 104),Z3390⟩,⟨⟨(R u7 Z315 7),(R Z5617 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1242 57),Z6940,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R Z2344 u77 77) u110 110),(R (R (R Z4014 u12 12) u76 76) u107 107)⟩,⟨⟨Z606,(R Z5828 u117 117),Z606,Z606⟩,⟨(R u126 Z1541 126),(R Z7693 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2661 u116 116),Z4516⟩,⟨⟨(R u65 Z843 65),Z6188,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1756,(R u121 Z2960 121),(R (R Z4832 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5374,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1126,Z6572,Z1126,Z1126⟩,(R u104 (R u100 Z2073 100) 104),Z3501⟩,⟨⟨(R u71 Z332 71),(R Z5718 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z7070,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R Z2449 u107 107),Z4056⟩,⟨⟨Z689,(R Z5864 u117 117),Z689,Z689⟩,⟨(R u91 Z1591 91),(R Z7849 u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4634 u117 117)⟩,⟨⟨(R u84 Z904 84),(R Z6260 u77 77),(R u84 Z904 84),(R u84 Z904 84)⟩,(R u104 (R u100 Z1849 100) 104),(R u121 (R u91 Z3048 91) 121),(R (R (R Z4870 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5510,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u71 Z1163 71),Z6664,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3611⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5770 u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u91 Z1391 91),(R Z7253 u28 28),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u57 Z2509 57),Z4216⟩,⟨⟨(R u7 Z725 7),(R Z6024 u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,(R Z1656 u128 128),(R u63 Z2840 63),(R Z4709 u117 117)⟩,⟨⟨(R u91 (R u84 Z952 84) 91),Z6328,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,Z1894,(R (R u126 (R Z3210 u110 110) 126) u128 128),(R (R Z4891 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5231 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1038,(R Z6444 u116 116),Z1038,Z1038⟩,(R u104 Z1963 104),Z3353⟩,⟨⟨Z294,Z5570,Z294,Z294⟩,⟨Z1212,(R Z6891 u28 28),Z1212,Z1212⟩,Z2248,Z3825⟩,⟨⟨Z486,(R Z5804 u107 107),Z486,Z486⟩,⟨Z1475,(R Z7527 u28 28),Z1475,Z1475⟩,Z2613,Z4390⟩,⟨⟨(R Z805 u76 76),Z6116,(R Z805 u76 76),(R Z805 u76 76)⟩,(R Z1734 u36 36),(R u57 Z2945 57),(R (R Z4793 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R Z5294 u117 117),Z35,Z35⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6512,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u71 Z2021 71),Z3428⟩,⟨⟨(R u71 Z319 71),(R Z5634 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1268 121),(R Z6980 u116 116),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2402,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨Z620,(R Z5833 u117 117),Z620,Z620⟩,⟨(R u126 Z1546 126),(R Z7745 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2665,Z4546⟩,⟨⟨(R u65 Z856 65),Z6204,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1765,(R u121 Z2964 121),(R (R Z4856 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5382 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1132 7),Z6592,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2083,Z3517⟩,⟨⟨(R u7 Z336 7),Z5736,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1338,Z7089,Z1338,Z1338⟩,(R (R Z2453 u107 107) u127 127),Z4084⟩,⟨⟨(R (R Z703 u77 77) u110 110),Z5964,(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R u126 Z2813 126),Z4642⟩,⟨⟨Z909,(R Z6280 u77 77),Z909,Z909⟩,(R u104 (R u100 Z1857 100) 104),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z4874 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R Z5517 u117 117),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u71 Z1171 71),(R Z6704 u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2171,Z3642⟩,⟨⟨(R u1 Z398 1),Z5781,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z7295 u77 77),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,(R u121 Z2541 121),(R Z4240 u117 117)⟩,⟨⟨(R u71 Z748 71),Z6036,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u1 Z1663 1),(R (R Z2872 u117 117) u127 127),(R (R (R Z4742 u12 12) u76 76) u107 107)⟩,⟨⟨(R u84 Z1001 84),Z6352,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1902,(R u63 Z3231 63),(R (R (R Z4898 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5266,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1049,Z6460,Z1049,Z1049⟩,(R u7 Z1992 7),Z3373⟩,⟨⟨Z298,Z5578,Z298,Z298⟩,⟨(R u84 Z1221 84),Z6895,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u100 Z2285 100),(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R Z490 u76 76),(R Z5809 u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R Z1497 u77 77),(R Z7594 u28 28),(R Z1497 u77 77),(R Z1497 u77 77)⟩,Z2629,Z4404⟩,⟨⟨(R Z810 u76 76),Z6144,(R Z810 u76 76),(R Z810 u76 76)⟩,Z1743,(R u121 Z2950 121),(R (R Z4819 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5305,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1103,Z6532,Z1103,Z1103⟩,(R u104 Z2058 104),Z3445⟩,⟨⟨(R u71 Z324 71),Z5644,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z6998 u28 28),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u63 Z2411 63),(R (R Z4030 u12 12) u76 76)⟩,⟨⟨Z652,Z5845,Z652,Z652⟩,⟨(R u63 Z1563 63),(R (R Z7757 u28 28) u116 116),(R u63 Z1563 63),(R u63 Z1563 63)⟩,Z2677,Z4562⟩,⟨⟨(R u84 Z891 84),(R Z6228 u116 116),(R u84 Z891 84),(R u84 Z891 84)⟩,(R Z1790 u36 36),(R u126 (R u121 Z2998 121) 126),(R (R Z4861 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5390,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1141 7),Z6616,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u121 Z2115 121),Z3524⟩,⟨⟨(R u7 Z342 7),Z5750,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1373 91),(R Z7118 u28 28),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z4100⟩,⟨⟨(R u7 Z710 7),Z5980,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1635,(R Z2821 u117 117),(R Z4658 u117 117)⟩,⟨⟨(R (R Z938 u20 20) u27 27),Z6296,(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,Z1871,(R (R Z3119 u116 116) u128 128),(R (R Z4880 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5543,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1177,(R Z6844 u28 28),Z1177,Z1177⟩,Z2186,Z3649⟩,⟨⟨(R u65 Z421 65),(R Z5790 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R (R Z7359 u28 28) u77 77),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,(R Z2556 u117 117),Z4264⟩,⟨⟨Z758,Z6052,Z758,Z758⟩,(R u1 Z1678 1),(R Z2876 u127 127),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R u84 Z1008 84),Z6368,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R Z1922 u117 117),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z4929⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4975 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6404,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z3322⟩,⟨⟨Z267,(R Z5557 u107 107),Z267,Z267⟩,⟨Z1198,Z6884,Z1198,Z1198⟩,Z2198,Z3754⟩,⟨⟨Z440,(R Z5796 u107 107),Z440,Z440⟩,⟨Z1459,(R Z7449 u28 28),Z1459,Z1459⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4288⟩,⟨⟨Z787,Z6076,Z787,Z787⟩,(R u65 Z1700 65),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R Z4778 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5280 u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1074 u117 117),Z6484,(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R u104 (R u71 Z2007 71) 104),Z3385⟩,⟨⟨(R u7 Z306 7),Z5606,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z1226 84),(R Z6920 u77 77),(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R Z4008 u12 12) u76 76)⟩,⟨⟨(R Z519 u27 27),Z5820,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u126 Z1535 126),(R Z7649 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2656,(R Z4455 u117 117)⟩,⟨⟨(R u1 Z828 1),Z6176,(R u1 Z828 1),(R u1 Z828 1)⟩,(R u100 Z1753 100),(R u121 Z2957 121),(R (R (R Z4829 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5363,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1123,(R Z6560 u28 28),Z1123,Z1123⟩,(R u104 (R u100 Z2069 100) 104),Z3471⟩,⟨⟨(R u71 Z329 71),Z5710,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z7058 u28 28) u77 77),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2423,(R (R Z4040 u12 12) u76 76)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5858 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1584 91),(R Z7767 u28 28),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2738,Z4630⟩,⟨⟨(R u84 Z901 84),(R Z6248 u77 77),(R u84 Z901 84),(R u84 Z901 84)⟩,(R Z1817 u107 107),(R u63 (R u57 Z3029 57) 63),(R (R Z4866 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5410,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1149 7),Z6644,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2131 u107 107),Z3608⟩,⟨⟨(R u71 Z365 71),Z5765,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u91 Z1388 91),(R Z7134 u28 28),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u104 Z2498 104),Z4192⟩,⟨⟨(R u7 Z720 7),Z6004,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1649,(R u63 Z2833 63),(R Z4696 u117 117)⟩,⟨⟨(R u91 (R u84 Z945 84) 91),Z6316,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,Z1885,(R u126 Z3199 126),(R (R Z4887 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5051 u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1025,Z6424,Z1025,Z1025⟩,Z1957,Z3328⟩,⟨⟨Z288,(R Z5562 u117 117),Z288,Z288⟩,⟨Z1206,Z6888,Z1206,Z1206⟩,Z2242,Z3800⟩,⟨⟨Z483,(R Z5800 u107 107),Z483,Z483⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z7502 u28 28),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R Z2610 u116 116),Z4304⟩,⟨⟨Z799,Z6104,Z799,Z799⟩,Z1706,(R u57 Z2939 57),(R (R Z4789 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5287,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,Z6500,Z1079,Z1079⟩,(R u71 Z2016 71),Z3422⟩,⟨⟨(R u7 Z316 7),(R Z5628 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u57 Z1253 57),(R Z6957 u116 116),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R Z2345 u77 77) u110 110),(R (R (R Z4015 u12 12) u76 76) u107 107)⟩,⟨⟨Z609,Z5829,Z609,Z609⟩,⟨(R u126 Z1542 126),(R Z7694 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2662 u116 116),Z4524⟩,⟨⟨(R u65 Z845 65),Z6192,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1757,(R u121 Z2961 121),(R (R Z4835 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5375,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1127,Z6576,Z1127,Z1127⟩,(R u104 (R u100 Z2074 100) 104),Z3503⟩,⟨⟨(R u71 Z333 71),(R Z5719 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1322,Z7076,Z1322,Z1322⟩,(R (R Z2450 u107 107) u127 127),Z4060⟩,⟨⟨(R (R Z700 u77 77) u110 110),Z5866,(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨(R Z1603 u127 127),Z7850,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z4636 u117 117)⟩,⟨⟨(R u84 Z905 84),(R Z6264 u77 77),(R u84 Z905 84),(R u84 Z905 84)⟩,(R u104 (R u100 Z1851 100) 104),(R u121 (R u91 Z3059 91) 121),(R (R (R Z4871 u12 12) u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z5512 u107 107),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u71 Z1165 71),(R Z6668 u116 116),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3613⟩,⟨⟨Z387,Z5771,Z387,Z387⟩,⟨(R u91 Z1392 91),(R Z7254 u28 28),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u57 Z2512 57),Z4224⟩,⟨⟨(R u71 Z736 71),Z6028,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1657 u128 128),(R u63 Z2842 63),(R Z4712 u117 117)⟩,⟨⟨(R u84 Z997 84),Z6340,(R u84 Z997 84),(R u84 Z997 84)⟩,Z1895,(R u63 Z3228 63),(R (R Z4892 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5233,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1044,Z6448,Z1044,Z1044⟩,(R Z1975 u110 110),Z3355⟩,⟨⟨Z295,(R Z5573 u117 117),Z295,Z295⟩,⟨(R u84 Z1213 84),Z6892,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2254,Z3854⟩,⟨⟨(R Z487 u76 76),(R Z5805 u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1484,(R Z7528 u28 28),Z1484,Z1484⟩,Z2619,Z4392⟩,⟨⟨(R Z806 u76 76),Z6128,(R Z806 u76 76),(R Z806 u76 76)⟩,(R Z1738 u36 36),(R u57 Z2946 57),(R (R Z4796 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5299 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6520,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u71 Z2022 71),Z3430⟩,⟨⟨(R u71 Z320 71),(R Z5639 u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1270 121),(R Z6982 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u63 Z2404 63),(R (R Z4024 u12 12) u76 76)⟩,⟨⟨Z621,Z5835,Z621,Z621⟩,⟨Z1553,(R Z7751 u28 28),Z1553,Z1553⟩,Z2667,Z4548⟩,⟨⟨Z859,Z6208,Z859,Z859⟩,(R Z1787 u36 36),(R u126 (R u121 Z2992 121) 126),(R (R Z4857 u12 12) u76 76)⟩⟩,⟨⟨⟨Z87,(R Z5383 u107 107),Z87,Z87⟩,⟨(R u7 Z1135 7),(R Z6596 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2086 57),Z3519⟩,⟨⟨(R u7 Z337 7),Z5741,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1339,(R Z7097 u28 28),Z1339,Z1339⟩,Z2454,(R Z4088 u107 107)⟩,⟨⟨(R Z704 u110 110),(R Z5968 u77 77),(R Z704 u110 110),(R Z704 u110 110)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R u126 Z2815 126),Z4643⟩,⟨⟨Z910,(R Z6284 u77 77),Z910,Z910⟩,(R u100 Z1859 100),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z4876 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5518,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1172 71),Z6708,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2177,Z3644⟩,⟨⟨(R u1 Z404 1),(R Z5784 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u91 Z1424 91),(R Z7301 u77 77),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u121 Z2542 121),Z4244⟩,⟨⟨(R u71 Z749 71),(R Z6040 u77 77),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u1 Z1666 1),(R (R Z2873 u117 117) u127 127),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨(R u84 Z1002 84),Z6356,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1919,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R Z4899 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5268 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1051,Z6464,Z1051,Z1051⟩,(R u7 Z1993 7),Z3375⟩,⟨⟨(R u7 Z302 7),Z5579,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1222,Z6897,Z1222,Z1222⟩,(R (R Z2291 u76 76) u107 107),(R (R Z3984 u12 12) u76 76)⟩,⟨⟨(R Z492 u76 76),(R (R Z5812 u107 107) u117 117),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1498 u77 77),(R Z7633 u28 28),(R Z1498 u77 77),(R Z1498 u77 77)⟩,Z2630,(R Z4406 u117 117)⟩,⟨⟨Z811,Z6148,Z811,Z811⟩,Z1744,(R u121 Z2953 121),(R (R Z4820 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5307 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1105,(R Z6536 u28 28),Z1105,Z1105⟩,(R u104 (R u100 Z2061 100) 104),Z3446⟩,⟨⟨(R u71 Z325 71),Z5645,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z6999 u28 28) u116 116),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R u63 Z2413 63),(R (R Z4031 u12 12) u76 76)⟩,⟨⟨Z653,(R Z5847 u117 117),Z653,Z653⟩,⟨(R Z1574 u27 27),(R Z7763 u28 28),(R Z1574 u27 27),(R Z1574 u27 27)⟩,(R (R Z2689 u20 20) u36 36),Z4564⟩,⟨⟨(R u84 Z892 84),Z6232,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1791,Z3018,(R (R Z4862 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5395,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1143 7),Z6620,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2117 121),Z3545⟩,⟨⟨(R u71 Z361 71),(R Z5753 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 Z1375 91),Z7122,(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z4104⟩,⟨⟨(R u7 Z713 7),Z5984,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1637,Z2825,(R Z4660 u117 117)⟩,⟨⟨(R Z940 u20 20),Z6300,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1873,(R Z3120 u128 128),(R (R Z4881 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5545,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R Z6845 u28 28),Z1182,Z1182⟩,(R Z2187 u110 110),Z3651⟩,⟨⟨(R u65 Z422 65),(R Z5791 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1431 84),(R (R (R Z7360 u28 28) u77 77) u116 116),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2560,Z4272⟩,⟨⟨Z774,Z6056,Z774,Z774⟩,(R u65 Z1692 65),(R (R Z2877 u117 117) u127 127),(R (R Z4773 u12 12) u76 76)⟩,⟨⟨(R u84 Z1010 84),Z6376,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R Z1923 u117 117),Z3318,Z4934⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27193 ok27193)
