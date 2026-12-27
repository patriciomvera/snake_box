import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1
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
private def s20317 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 8043645207327418089526) (lf 90117) (lf 90117)) (node (lf 3557179428) (lf 311328) (lf 3557179428) (lf 3557179428)) (lf 778331) (lf 1026926274868150283)) (node (node (lf 1187979) (lf 8412670166292385923136) (lf 1187979) (lf 1187979)) (node (lf 2097345) (lf 130855037943876) (lf 2097345) (lf 2097345)) (lf 130857723248842) (lf 8412526029114077249560)) (node (node (lf 120407194820755) (lf 1117018066544001114) (lf 120407194820755) (lf 120407194820755)) (lf 14698504387) (lf 3318163) (lf 8043591149838238384156)) (node (node (lf 10846928735012479320070) (lf 891797393312530452) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 123159329734800) (lf 3211601) (lf 8043699245025388494892))) (node (node (node (lf 1597603) (lf 8265123229802647207990) (lf 1597603) (lf 1597603)) (node (lf 135252682399894) (lf 999917870841004064) (lf 135252682399894) (lf 135252682399894)) (lf 53332622835744) (lf 1035944469373550603)) (node (node (lf 5436088337) (lf 1035933474928508992) (lf 5436088337) (lf 5436088337)) (node (lf 55530236715075) (lf 7969876249829001691198) (lf 55530236715075) (lf 55530236715075)) (lf 16040911055) (lf 8486340027006813945880)) (node (node (lf 17594132365324) (lf 2007076) (lf 17594132365324) (lf 17594132365324)) (lf 114912724033677) (lf 3227925) (lf 864776897878818844)) (node (node (lf 26941055131685) (lf 14898937876) (lf 26941055131685) (lf 26941055131685)) (lf 48384216432660) (lf 774704900767711243) (lf 136350985486380))) (node (node (node (lf 1138699) (lf 7822284280641524072506) (lf 1138699) (lf 1138699)) (node (lf 35738356244527) (lf 13959299110) (lf 35738356244527) (lf 35738356244527)) (lf 15369789603) (lf 126451354222603)) (node (node (lf 29139004465171) (lf 136354475016264) (lf 29139004465171) (lf 29139004465171)) (lf 1026937276964839618) (lf 2023635) (lf 136349642981400)) (node (node (lf 6375858207) (lf 7305604284502109274124) (lf 6375858207) (lf 6375858207)) (lf 7449731143) (lf 3227941) (lf 8412697168098940895260)) (node (node (lf 3288719399) (lf 122055857782806) (lf 3288719399) (lf 3288719399)) (lf 5973385289) (lf 918828887084204043) (lf 1008905279020531764))) (node (node (node (lf 112710479126669) (lf 1117012566838296634) (lf 112710479126669) (lf 112710479126669)) (node (lf 105015911309471) (lf 15972810800) (lf 105015911309471) (lf 105015911309471)) (lf 60480052543558) (lf 6862963498122637312024)) (node (node (lf 100066162565266) (lf 1117012568583127124) (lf 100066162565266) (lf 100066162565266)) (lf 126457663250626) (lf 2105589) (lf 981868289167409176)) (node (node (lf 87046201075363972919820304) (lf 107761535320076) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 53331750395977) (lf 3326257) (lf 8043600165833586163756)) (node (node (lf 91882494649641645491191824) (lf 7674611231267590848538) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 52232909840411) (lf 981884780365135883) (lf 1117012566435643444)))) (node (node (node (node (lf 286739) (lf 864791191529979958) (lf 286739) (lf 286739)) (node (lf 16376045746) (lf 13153894432) (lf 16376045746) (lf 16376045746)) (lf 123160269373646) (lf 136352327270411)) (node (node (lf 1302667) (lf 8265123235300205346880) (lf 1302667) (lf 1302667)) (node (lf 5033746499) (lf 122059079008326) (lf 5033746499) (lf 5033746499)) (lf 130857051963562) (lf 7084369463003828371480)) (node (node (lf 8043492070650799079562) (lf 1026943867859796064) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 44535388921869) (lf 3244301) (lf 1116991674103791644)) (node (node (lf 1400875) (lf 108856349032468) (lf 1400875) (lf 1400875)) (lf 745555) (lf 3342673) (lf 8043735273822407524396))) (node (node (node (lf 4630618117) (lf 1117012566569861174) (lf 4630618117) (lf 4630618117)) (node (lf 34088820293658) (lf 393252) (lf 34088820293658) (lf 34088820293658)) (lf 141302345441489) (lf 1026940571136852058)) (node (node (lf 1712273) (lf 1035940071326974024) (lf 1712273) (lf 1712273)) (node (lf 55530505183301) (lf 7969930293024530235454) (lf 55530505183301) (lf 55530505183301)) (lf 7584202832) (lf 7822284261949826400280)) (node (node (lf 10537353356) (lf 16443293766) (lf 10537353356) (lf 10537353356)) (lf 1062963875027697804) (lf 3227927) (lf 1008892084880998428)) (node (node (lf 26391299309604) (lf 6272586621870053474326) (lf 26391299309604) (lf 26391299309604)) (lf 134154915848388) (lf 918820090991050763) (lf 1116992775226048564))) (node (node (node (lf 614411) (lf 864793390553235514) (lf 614411) (lf 614411)) (node (lf 4362592311) (lf 999913472794427430) (lf 4362592311) (lf 4362592311)) (lf 1859779) (lf 16643915787)) (node (node (lf 29139004465157) (lf 136354877718600) (lf 29139004465157) (lf 29139004465157)) (lf 1026937276964839556) (lf 1728691) (lf 8412634115505134338072)) (node (node (lf 12819095703) (lf 9395503116) (lf 12819095703) (lf 12819095703)) (lf 14966989007) (lf 3309863) (lf 8486511165991677591580)) (node (node (lf 4228243499) (lf 8191210135125922136086) (lf 4228243499) (lf 4228243499)) (lf 5973286937) (lf 136350984929291) (lf 136351522029620))) (node (node (node (lf 112711552835717) (lf 1117015865373229114) (lf 112711552835717) (lf 112711552835717)) (node (lf 864796144299262110) (lf 999917870841004080) (lf 864796144299262110) (lf 864796144299262110)) (lf 1108016365720846534) (lf 8043555118842196099096)) (node (node (lf 396334361072549908) (lf 1117015867118059604) (lf 396334361072549908) (lf 396334361072549908)) (lf 48933703852101) (lf 7449862207) (lf 1117018062114816024)) (node (node (lf 2885984291) (lf 118756651761676) (lf 2885984291) (lf 2885984291)) (lf 62127843385361) (lf 3260741) (lf 864785691287486508)) (node (node (lf 3959857203) (lf 999883785980215322) (lf 3959857203) (lf 3959857203)) (lf 50033282596890) (lf 918836583665713163) (lf 1117015864970575924)))) (node (node (node (node (lf 1204357) (lf 100063074910262) (lf 1204357) (lf 1204357)) (node (lf 34638307581975) (lf 14496235552) (lf 34638307581975) (lf 34638307581975)) (lf 123160269275294) (lf 126450682888203)) (node (node (lf 1695903) (lf 1117012567240949824) (lf 1695903) (lf 1695903)) (node (lf 15235326147) (lf 118761215164496) (lf 15235326147) (lf 15235326147)) (lf 15906676941) (lf 8264961083723387158552)) (node (node (lf 18143888236565) (lf 136354475147360) (lf 18143888236565) (lf 18143888236565)) (lf 43985633099788) (lf 3162383) (lf 8043600157037493141532)) (node (node (lf 102815948431523) (lf 311316) (lf 102815948431523) (lf 102815948431523)) (lf 14698569923) (lf 3187075) (lf 1117009267363840044))) (node (node (node (lf 1613957) (lf 1117015865104793654) (lf 1613957) (lf 1613957)) (node (lf 105015911211163) (lf 14496235556) (lf 105015911211163) (lf 105015911211163)) (lf 140752589619408) (lf 1026943867054456843)) (node (node (lf 1812127763) (lf 1035944469373550664) (lf 1812127763) (lf 1812127763)) (node (lf 97926681079912863791333380) (lf 7969903274725300846660) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 811091) (lf 864774698855563288)) (node (node (lf 2214846487) (lf 16443490398) (lf 2214846487) (lf 2214846487)) (lf 5436465227) (lf 3244315) (lf 918820093407363100)) (node (node (lf 130303739125901) (lf 10066624534) (lf 130303739125901) (lf 130303739125901)) (lf 6376022039) (lf 85769423388683) (lf 864790089333997620))) (node (node (node (lf 1663115) (lf 1035930175722291258) (lf 1663115) (lf 1663115)) (node (lf 4228341791) (lf 114360618450986) (lf 4228341791) (lf 4228341791)) (lf 6778798116) (lf 702645109585575960)) (node (node (lf 1237015) (lf 1117009269511323724) (lf 1237015) (lf 1237015)) (lf 6912811079) (lf 2007253) (lf 8265096191712208519192)) (node (node (lf 35736342732825) (lf 9395535884) (lf 35736342732825) (lf 35736342732825)) (lf 16040714443) (lf 3244331) (lf 1035913683719208988)) (node (node (lf 12819226795) (lf 8191291199919214952470) (lf 12819226795) (lf 12819226795)) (lf 123709622493337) (lf 98960878764043) (lf 8043735278220454035508))) (node (node (node (lf 7527046280383705464964) (lf 918839882200711232) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35738356162593) (lf 114361960628286) (lf 35738356162593) (lf 35738356162593)) (lf 2040037) (lf 1116987275788779544)) (node (node (lf 50031738724379) (lf 1117019165652992084) (lf 50031738724379) (lf 50031738724379)) (lf 99739700883462732043010058) (lf 17249018081) (lf 7084324429206577840156)) (node (node (lf 12013887651) (lf 7674737324360576057356) (lf 12013887651) (lf 12013887651)) (lf 101553901350691461298454544) (lf 3227975) (lf 1116998272247398444)) (node (node (lf 12550840499) (lf 122056126218266) (lf 12550840499) (lf 12550840499)) (lf 122060489244874) (lf 102262098051083) (lf 136351522357300)))) (node (node (node (node (lf 1335435) (lf 8412670160794827784246) (lf 1335435) (lf 1335435)) (node (lf 104465887019158) (lf 936856480001851424) (lf 104465887019158) (lf 104465887019158)) (lf 53332689952801) (lf 1026932871938015243)) (node (node (lf 2214731789) (lf 1117015865775882304) (lf 2214731789) (lf 2214731789)) (node (lf 14161633475) (lf 130856380121176) (lf 14161633475) (lf 14161633475)) (lf 7584211047) (lf 837753098406936600)) (node (node (lf 144131132739452940) (lf 136354877800550) (lf 144131132739452940) (lf 144131132739452940)) (lf 114912724082829) (lf 3293455) (lf 864776895194464284)) (node (node (lf 12550791339) (lf 13153894420) (lf 12550791339) (lf 12550791339)) (lf 48933972254741) (lf 1035911484024225803) (lf 981879284283686956))) (node (node (node (lf 581639) (lf 1035927977370370102) (lf 581639) (lf 581639)) (node (lf 104466155389082) (lf 12751192102) (lf 104466155389082) (lf 104466155389082)) (lf 6778806307) (lf 1035953265466703883)) (node (node (lf 14161207443) (lf 119854284357704) (lf 14161207443) (lf 14161207443)) (node (lf 125908377247941) (lf 8781623065464292442182) (lf 125908377247941) (lf 125908377247941)) (lf 2023669) (lf 1008889885857742872)) (node (node (lf 4228112411) (lf 972854491231715340) (lf 4228112411) (lf 4228112411)) (lf 5302214727) (lf 3244321) (lf 8486457122796149047324)) (node (node (lf 129753983303820) (lf 107762206408726) (lf 129753983303820) (lf 129753983303820)) (lf 51682952757270) (lf 819749693805658123) (lf 1116998272784269364))) (node (node (node (lf 80999653353768227677749252) (lf 8265096210403906191418) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 106115691405471) (lf 13288128560) (lf 106115691405471) (lf 106115691405471)) (lf 15906676933) (lf 8486204919017992585240)) (node (node (lf 100615985504407) (lf 1117019165116121164) (lf 100615985504407) (lf 100615985504407)) (lf 13826056386) (lf 16577781943) (lf 1117009266021662744)) (node (node (lf 53330676293661) (lf 7305676342096147333132) (lf 53330676293661) (lf 53330676293661)) (lf 1712209) (lf 3211569) (lf 7822230229749414133804)) (node (node (lf 62126769446957) (lf 936833390257373210) (lf 62126769446957) (lf 62126769446957)) (lf 123159866671256) (lf 136351521865739) (lf 954862084565925940))) (node (node (node (lf 253963) (lf 105560633049152) (lf 253963) (lf 253963)) (node (lf 1581246) (lf 108864805060676) (lf 1581246) (lf 1581246)) (lf 15906463915) (lf 7527082313574408159256)) (node (node (lf 120407194837147) (lf 1008926170815397978) (lf 120407194837147) (lf 120407194837147)) (lf 120410282221763) (lf 3162371) (lf 1116987276057215004)) (node (node (lf 55528894341157) (lf 8191291194421656813580) (lf 55528894341157) (lf 55528894341157)) (lf 1008921229322190992) (lf 3244363) (lf 1026915279751938092)) (node (node (lf 12550824099) (lf 8191291202118238208026) (lf 12550824099) (lf 12550824099)) (lf 1826911) (lf 981890277923356679) (lf 8486340043499488362550))))) (node (node (node (node (node (lf 548869) (lf 8265006136212335362102) (lf 548869) (lf 548869)) (node (lf 3557179412) (lf 11408850976) (lf 3557179412) (lf 3557179412)) (lf 6376087631) (lf 1035933474257108999)) (node (node (lf 1302673) (lf 8486457142587358347328) (lf 1302673) (lf 1302673)) (node (lf 1597507) (lf 111063962566726) (lf 1597507) (lf 1597507)) (lf 130857723248810) (lf 8486313005409049673752)) (node (node (lf 120409073901723) (lf 1117019166055645274) (lf 120409073901723) (lf 120409073901723)) (lf 8043708269824413548682) (lf 3350935) (lf 8412526031313100505116)) (node (node (lf 10847144907794593103878) (lf 936833390257324052) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1728595) (lf 3244369) (lf 8265060173910305767468))) (node (node (node (lf 873787397950750852) (lf 8412697182392592056374) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1107989974220161174) (lf 311332) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 123710025179345) (lf 136353669611531)) (node (node (lf 5436219409) (lf 1117019164310814784) (lf 5436219409) (lf 5436219409)) (node (lf 55530505150531) (lf 7674737351848366751806) (lf 55530505150531) (lf 55530505150531)) (lf 16040911023) (lf 837753101091291160)) (node (node (lf 10537353356) (lf 2007078) (lf 10537353356) (lf 10537353356)) (lf 130306155323533) (lf 3277077) (lf 1116998271173656604)) (node (node (lf 26941055131661) (lf 15972810772) (lf 26941055131661) (lf 26941055131661)) (lf 1098997070630109380) (lf 837755296490422283) (lf 819754093060210740))) (node (node (node (lf 106507) (lf 8043645209526441345082) (lf 106507) (lf 106507)) (node (lf 35738356244511) (lf 14496235558) (lf 35738356244511) (lf 35738356244511)) (lf 1892579) (lf 136354877718539)) (node (node (lf 29139004497941) (lf 1035953265466703944) (lf 29139004497941) (lf 29139004497941)) (lf 954875284410613892) (lf 2023603) (lf 7822338305145354944536)) (node (node (lf 10671579287) (lf 7674539165976971395084) (lf 10671579287) (lf 10671579287)) (lf 7449862223) (lf 3162407) (lf 8486484144393913319452)) (node (node (lf 4228259887) (lf 130851950936086) (lf 4228259887) (lf 4228259887)) (lf 5973385241) (lf 1008900880973791243) (lf 1026919677798449204))) (node (node (node (lf 112711552868493) (lf 8412724206189379584058) (lf 112711552868493) (lf 112711552868493)) (node (lf 7084410014100092207262) (lf 909831583300042800) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 60480052543526) (lf 7084324427007554584600)) (node (node (lf 1253401) (lf 8412724220483030745172) (lf 1253401) (lf 1253401)) (lf 44535120453701) (lf 2105581) (lf 1117012564556595224)) (node (node (lf 87046201075363972919787536) (lf 108861046964236) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 62127843418185) (lf 3350935) (lf 1116992774689177644)) (node (node (lf 11216124835161333678096) (lf 7969759136447480545306) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 51683154083914) (lf 1008906378532012043) (lf 8412724202890844700724)))) (node (node (node (node (lf 548883) (lf 1116998272918487094) (lf 548883) (lf 548883)) (node (lf 16376045746) (lf 13288128544) (lf 16376045746) (lf 16376045746)) (lf 1008928926708908190) (lf 116553870278663)) (node (node (lf 1433739) (lf 8412697187890150195264) (lf 1433739) (lf 1433739)) (node (lf 13356277955) (lf 130855172161606) (lf 13356277955) (lf 13356277955)) (lf 1941733) (lf 819738699897421848)) (node (node (lf 8043618172539944263818) (lf 1117018066946654304) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 42336231399437) (lf 3260685) (lf 6863008536317934354460)) (node (node (lf 90067113590792198824411146) (lf 114354578259988) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14698586323) (lf 3318163) (lf 8265096202707324796972))) (node (node (node (lf 2483200005) (lf 8412724203990356328502) (lf 2483200005) (lf 2483200005)) (node (lf 34088820228122) (lf 108856349163556) (lf 34088820228122) (lf 34088820228122)) (lf 123709958062288) (lf 1035947767908483083)) (node (node (lf 1204243) (lf 112157702848584) (lf 1204243) (lf 1204243)) (node (lf 55531042054213) (lf 8191327250706466537534) (lf 55531042054213) (lf 55531042054213)) (lf 7584202800) (lf 8043645190834743672856)) (node (node (lf 1286284) (lf 16443326538) (lf 1286284) (lf 1286284)) (lf 1062962225558880396) (lf 3277079) (lf 1026906483658915868)) (node (node (lf 26391299309580) (lf 84672461881366) (lf 26391299309580) (lf 26391299309580)) (lf 6376071239) (lf 981870486713761803) (lf 837768491569725492))) (node (node (node (lf 1155211) (lf 1116998273186922554) (lf 1155211) (lf 1155211)) (node (lf 4362592303) (lf 11408900138) (lf 4362592303) (lf 4362592303)) (lf 1859747) (lf 6346382606463792283672)) (node (node (lf 46732801187861) (lf 16643915848) (lf 46732801187861) (lf 46732801187861)) (lf 4899528771) (lf 1108019663920054450) (lf 918817894384107544)) (node (node (lf 14966579351) (lf 891789696731185164) (lf 14966579351) (lf 14966579351)) (lf 16040730831) (lf 3326247) (lf 1008892085954936860)) (node (node (lf 4228243495) (lf 7674737329858134196246) (lf 4228243495) (lf 4228243495)) (lf 53332287332425) (lf 136350985707564) (lf 8412634130898297126964))) (node (node (node (lf 112711552966797) (lf 1117018064396517434) (lf 112711552966797) (lf 112711552966797)) (node (lf 864796144030826654) (lf 107764890763326) (lf 864796144030826654) (lf 864796144030826654)) (lf 16711999717) (lf 8264916047727113371672)) (node (node (lf 14563877015) (lf 1026937270790029396) (lf 14563877015) (lf 14563877015)) (lf 396360752573235268) (lf 901214) (lf 1117019161626460184)) (node (node (lf 2886000675) (lf 122055186694156) (lf 2886000675) (lf 2886000675)) (lf 101553310987325458780586000) (lf 3342661) (lf 8043645201829859950636)) (node (node (lf 3557187603) (lf 111061009776666) (lf 3557187603) (lf 3557187603)) (lf 122610245066907) (lf 954865381221548043) (lf 1117018063993864244)))) (node (node (node (node (lf 1335429) (lf 136351656247350) (lf 1335429) (lf 1335429)) (node (lf 34088551858214) (lf 14898937888) (lf 34088551858214) (lf 34088551858214)) (lf 122610177917086) (lf 16643588107)) (node (node (lf 1695919) (lf 8412724209487914467392) (lf 1695919) (lf 1695919)) (node (lf 13624729795) (lf 122059750096976) (lf 13624729795) (lf 13624729795)) (lf 15906676909) (lf 8486322012608304431128)) (node (node (lf 18143888236557) (lf 1035953266137808996) (lf 18143888236557) (lf 18143888236557)) (lf 42336164282380) (lf 3211535) (lf 7084387479601361141788)) (node (node (lf 11611234467) (lf 393236) (lf 11611234467) (lf 11611234467)) (lf 14698569875) (lf 3219847) (lf 8265123224305089069100))) (node (node (node (lf 13221601413) (lf 8486529194683838267446) (lf 13221601413) (lf 13221601413)) (node (lf 102816351084699) (lf 15972810788) (lf 102816351084699) (lf 102816351084699)) (lf 1859683) (lf 1035951066443415563)) (node (node (lf 3422740499) (lf 116555749425224) (lf 3422740499) (lf 3422740499)) (node (lf 117111747289283) (lf 7969930296323065118788) (lf 117111747289283) (lf 117111747289283)) (lf 811059) (lf 1116998270905221144)) (node (node (lf 4228128799) (lf 16443621486) (lf 4228128799) (lf 4228128799)) (lf 5436465223) (lf 3277083) (lf 1117004868243521564)) (node (node (lf 11611226252) (lf 10066640918) (lf 11611226252) (lf 11611226252)) (lf 5570617367) (lf 136349911056391) (lf 8043645206227906461748))) (node (node (node (lf 1155085) (lf 102262098165818) (lf 1155085) (lf 1155085)) (node (lf 4228309039) (lf 118758665027626) (lf 4228309039) (lf 4228309039)) (lf 55531914428452) (lf 7822122132363240767512)) (node (node (lf 3691192343) (lf 1117012568046256204) (lf 3691192343) (lf 3691192343)) (lf 6912794691) (lf 2007221) (lf 8412670144302153367576)) (node (node (lf 53328528777241) (lf 891789696731217932) (lf 53328528777241) (lf 53328528777241)) (lf 14966972615) (lf 3309867) (lf 1117019161894895644)) (node (node (lf 16040452267) (lf 765696601867157530) (lf 16040452267) (lf 16040452267)) (lf 136903762026649) (lf 918833285130780683) (lf 8265096207105371308084))) (node (node (node (lf 7527046286980775231620) (lf 954868679756546112) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4362584112) (lf 118760007204926) (lf 4362584112) (lf 4362584112)) (lf 16644882660) (lf 6715425574329711493144)) (node (node (lf 85231410240267290920763402) (lf 136353669840980) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 12175202411205714526218) (lf 17249018049) (lf 7822194192156302082076)) (node (node (lf 15235113123) (lf 7969885229540465754124) (lf 15235113123) (lf 15235113123)) (lf 123709085573325) (lf 3342663) (lf 918828887084433452)) (node (node (lf 12550856883) (lf 7674701303260138422298) (lf 12550856883) (lf 12550856883)) (lf 122060489244826) (lf 136351924568075) (lf 837769591081353270)))) (node (node (node (node (lf 1597579) (lf 8486457137089800208438) (lf 1597579) (lf 1597579)) (node (lf 135252682399922) (lf 972885277557686304) (lf 135252682399922) (lf 135252682399922)) (lf 53332287299617) (lf 1035940071326973963)) (node (node (lf 3288473613) (lf 8486529200181396406336) (lf 3288473613) (lf 3288473613)) (node (lf 15235375299) (lf 130856782774366) (lf 15235375299) (lf 15235375299)) (lf 62129856897071) (lf 7527109335172172431384)) (node (node (lf 17594132414484) (lf 16442818572) (lf 17594132414484) (lf 17594132414484)) (lf 112713566560397) (lf 3326223) (lf 7822284264148849655836)) (node (node (lf 12550758563) (lf 13288128532) (lf 12550758563) (lf 12550758563)) (lf 48384216547396) (lf 136349642588167) (lf 1117012565898772524))) (node (node (node (lf 1253509) (lf 1117019163639726134) (lf 1253509) (lf 1253509)) (node (lf 102816283967642) (lf 13153894438) (lf 102816283967642) (lf 102816283967642)) (lf 15504023779) (lf 125351842578443)) (node (node (lf 12013756563) (lf 136354072313928) (lf 12013756563) (lf 12013756563)) (node (lf 117111747289221) (lf 7969930299621600002122) (lf 117111747289221) (lf 117111747289221)) (lf 2007267) (lf 1026904284635660312)) (node (node (lf 6375596059) (lf 82472767504396) (lf 6375596059) (lf 6375596059)) (lf 6375989323) (lf 3277089) (lf 954848890426392604)) (node (node (lf 15839109260) (lf 108861718052886) (lf 15839109260) (lf 15839109260)) (lf 51682550005782) (lf 837764092583575563) (lf 918833285130944564))) (node (node (node (lf 81000833945388945089052676) (lf 1117009268303364154) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106115691372719) (lf 13556596784) (lf 106115691372719) (lf 106115691372719)) (lf 1099008066820260036) (lf 702645112269930520)) (node (node (lf 86871620378770) (lf 136353132970060) (lf 86871620378770) (lf 86871620378770)) (lf 126457663250626) (lf 17249018103) (lf 8265123213309972791320)) (node (node (lf 53330676293657) (lf 9395634188) (lf 53330676293657) (lf 53330676293657)) (lf 62127843434573) (lf 3244337) (lf 8043591158634331406380)) (node (node (lf 62126769446929) (lf 972862187813208090) (lf 62126769446929) (lf 62126769446929)) (lf 136354006204568) (lf 136351522578484) (lf 1117009267900710964))) (node (node (node (lf 385035) (lf 136352327336000) (lf 385035) (lf 385035)) (node (lf 17181450430) (lf 114362363281476) (lf 17181450430) (lf 17181450430)) (lf 16040878251) (lf 7822230218754297856024)) (node (node (lf 102814874558611) (lf 1117015867520712794) (lf 102814874558611) (lf 102814874558611)) (lf 13758980291) (lf 3195139) (lf 6715425576528734748700)) (node (node (lf 55528894275589) (lf 10066509844) (lf 55528894275589) (lf 55528894275589)) (lf 114912791199888) (lf 3260747) (lf 1035922479140896812)) (node (node (lf 12550824083) (lf 8781650062872800903194) (lf 12550824083) (lf 12550824083)) (lf 6510338139) (lf 981890277923356683) (lf 1116994974383554614))))) (node (node (node (node (node (lf 155655) (lf 8412580088802280210486) (lf 155655) (lf 155655)) (node (lf 29140413874196) (lf 393248) (lf 29140413874196) (lf 29140413874196)) (lf 123710025195727) (lf 1035933474257109003)) (node (node (lf 1433745) (lf 954868681635692608) (lf 1433745) (lf 1433745)) (node (lf 4765294659) (lf 114362497499206) (lf 4765294659) (lf 4765294659)) (lf 130857723052202) (lf 810731503327019032)) (node (node (lf 120409073868947) (lf 136354072494170) (lf 120409073868947) (lf 120409073868947)) (lf 1679437) (lf 3178765) (lf 8486313007608072929308)) (node (node (lf 10847144912193109417990) (lf 972862187813158932) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 696403) (lf 3260753) (lf 918828889500385324))) (node (node (node (lf 1409392645) (lf 8486484158687564480566) (lf 1409392645) (lf 1409392645)) (node (lf 1531963) (lf 11408850980) (lf 1531963) (lf 1531963)) (lf 141302345490649) (lf 1008926169741606923)) (node (node (lf 1187981) (lf 136352327663680) (lf 1187981) (lf 1187981)) (node (lf 55531042021443) (lf 7969885257028256448574) (lf 55531042021443) (lf 55531042021443)) (lf 131407076245678) (lf 1116994972370288664)) (node (node (lf 1286298) (lf 2007088) (lf 1286298) (lf 1286298)) (lf 1062963875027697860) (lf 3326229) (lf 918820090991411228)) (node (node (lf 24741897609229) (lf 972885277557686292) (lf 24741897609229) (lf 24741897609229)) (lf 134154915848402) (lf 864776894657298443) (lf 7822239241346715402292))) (node (node (node (lf 221195) (lf 8412580091001303466042) (lf 221195) (lf 221195)) (node (lf 4362592315) (lf 14898937894) (lf 4362592315) (lf 4362592315)) (lf 15504007363) (lf 136354878021734)) (node (node (lf 46731190542357) (lf 125351842578504) (lf 46731190542357) (lf 46731190542357)) (lf 1026932878448541828) (lf 1859795) (lf 8043699234030272217112)) (node (node (lf 12819095707) (lf 7969687071156861091852) (lf 12819095707) (lf 12819095707)) (lf 14027448523) (lf 3211559) (lf 981870488190664732)) (node (node (lf 7449485359) (lf 7305766419586253045782) (lf 7449485359) (lf 7449485359)) (lf 6510288969) (lf 1035922479140667403) (lf 1035926877187407924))) (node (node (node (lf 95118293049477) (lf 8486511182484352008250) (lf 95118293049477) (lf 95118293049477)) (node (lf 864796144299327662) (lf 972885277557686320) (lf 864796144299327662) (lf 864796144299327662)) (lf 16040911047) (lf 774702703623634968)) (node (node (lf 18143619768341) (lf 8486511196778003169364) (lf 18143619768341) (lf 18143619768341)) (lf 48933166964805) (lf 2007277) (lf 1008889886931681304)) (node (node (lf 1335331) (lf 111060070252556) (lf 1335331) (lf 1335331)) (lf 62128917192781) (lf 3178821) (lf 7822257251347178405932)) (node (node (lf 1466419) (lf 8191120065332397817882) (lf 1466419) (lf 1466419)) (lf 51683154083866) (lf 100063074762763) (lf 8486511179185817124916)))) (node (node (node (node (lf 548899) (lf 1026920777310076982) (lf 548899) (lf 548899)) (node (lf 1999029) (lf 13556596768) (lf 1999029) (lf 1999029)) (lf 123160269373598) (lf 116553870278667)) (node (node (lf 1695883) (lf 8486484164185122619456) (lf 1695883) (lf 1695883)) (node (lf 13624713411) (lf 114362765934666) (lf 13624713411) (lf 13624713411)) (lf 1941709) (lf 7822239225953552613400)) (node (node (lf 8043618172539877081226) (lf 1035951067114553440) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 44535388872717) (lf 3293453) (lf 7084369465202851627036)) (node (node (lf 10994466657705893576714) (lf 118753161642004) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 14295916739) (lf 3285391) (lf 8486457131592242069548))) (node (node (node (lf 4630683653) (lf 8486511180285328752694) (lf 4630683653) (lf 4630683653)) (node (lf 32438948806682) (lf 13288128548) (lf 32438948806682) (lf 32438948806682)) (lf 140752589668568) (lf 119854284357643)) (node (node (lf 1543675923) (lf 136353132675144) (lf 1543675923) (lf 1543675923)) (node (lf 55531042086981) (lf 7674737355146901635140) (lf 55531042086981) (lf 55531042086981)) (lf 62129789599792) (lf 8265006119719660945432)) (node (node (lf 1302559) (lf 16443375696) (lf 1302559) (lf 1302559)) (lf 1062963875027648652) (lf 3293463) (lf 136349911416860)) (node (node (lf 24741830492172) (lf 7674539171474529533974) (lf 24741830492172) (lf 24741830492172)) (lf 6376071191) (lf 981870490002604060) (lf 8043618184630142189620))) (node (node (node (lf 1269899) (lf 1008908577555415098) (lf 1269899) (lf 1269899)) (node (lf 4362592287) (lf 891806189405732906) (lf 4362592287) (lf 4362592287)) (lf 1876069) (lf 6715317487938654404632)) (node (node (lf 83417800140907063963435012) (lf 8043735291414593568844) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 56629748359235) (lf 2040053) (lf 1117004867975086104)) (node (node (lf 14966841503) (lf 936825693675978764) (lf 14966841503) (lf 14966841503)) (lf 13893198023) (lf 3162411) (lf 1117015863359963164)) (node (node (lf 7449468967) (lf 7969885235038023893014) (lf 7449468967) (lf 7449468967)) (lf 48933972287513) (lf 837768490630152203) (lf 918833287546896436))) (node (node (node (lf 6346382602072256233604) (lf 1117019163908161594) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 860289795624386718) (lf 108864402407486) (lf 860289795624386718) (lf 860289795624386718)) (lf 1892581) (lf 8486276976612030644248)) (node (node (lf 14496768150) (lf 1117018066141347924) (lf 14496768150) (lf 14496768150)) (lf 48383880929348) (lf 901182) (lf 136349643309080)) (node (node (lf 3422871587) (lf 130851279847436) (lf 3422871587) (lf 3422871587)) (lf 101553901283135817486237712) (lf 3162439) (lf 8265006130714777223212)) (node (node (lf 3959873587) (lf 114359544709146) (lf 3959873587) (lf 3959873587)) (lf 122610245001371) (lf 981886979388424203) (lf 1035926877858742324)))) (node (node (node (node (lf 1597573) (lf 8043699250522946633782) (lf 1597573) (lf 1597573)) (node (lf 34088551858198) (lf 15972810784) (lf 34088551858198) (lf 34088551858198)) (lf 1843297) (lf 16644137032)) (node (node (lf 927837191354318986) (lf 8486511185782886891584) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 14161600707) (lf 130855843250256) (lf 14161600707) (lf 14161600707)) (lf 15906480301) (lf 819738702581776408)) (node (node (lf 15944730714125) (lf 1117019166726733924) (lf 15944730714125) (lf 15944730714125)) (lf 43985633050636) (lf 3244303) (lf 8043618171436002656284)) (node (node (lf 12550774955) (lf 118753161773076) (lf 12550774955) (lf 12550774955)) (lf 981901281160872082) (lf 774702701744422923) (lf 8412697176895033917484))) (node (node (node (lf 188423) (lf 1026920778115612726) (lf 188423) (lf 188423)) (node (lf 104466155454634) (lf 11408850982) (lf 104466155454634) (lf 104466155454634)) (lf 6913040483) (lf 123152819290119)) (node (node (lf 10403111059) (lf 136353669611592) (lf 10403111059) (lf 10403111059)) (node (lf 125907840311491) (lf 7674755370644922777670) (lf 125907840311491) (lf 125907840311491)) (lf 679987) (lf 918817891968155672)) (node (node (lf 6375612447) (lf 9395404812) (lf 6375612447) (lf 6375612447)) (lf 6376005711) (lf 3178785) (lf 8043735265026314502172)) (node (node (lf 15839109290) (lf 10066722838) (lf 15839109290) (lf 15839109290)) (lf 6375923735) (lf 136349911056395) (lf 8486367063997741006900))) (node (node (node (lf 42334217707533) (lf 136351924682810) (lf 42334217707533) (lf 42334217707533)) (node (lf 106115691405495) (lf 122057199960106) (lf 106115691405495) (lf 106115691405495)) (lf 6778552356) (lf 8043483061248158040088)) (node (node (lf 84022336846697872777953286) (lf 1117015866581188684) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 6912860231) (lf 16712130791) (lf 8486457120597125791768)) (node (node (lf 35736342732817) (lf 9395552268) (lf 35736342732817) (lf 35736342732817)) (lf 16040714439) (lf 3326251) (lf 136349911744540)) (node (node (lf 16040583343) (lf 10335027226) (lf 16040583343) (lf 16040583343)) (lf 136904298930329) (lf 98963563118603) (lf 8412670159695316156468))) (node (node (node (lf 139275) (lf 1026926274868215872) (lf 139275) (lf 139275)) (node (lf 4362584096) (lf 122058542137406) (lf 4362584096) (lf 4362584096)) (lf 16040960227) (lf 7084360455804573614104)) (node (node (lf 85232590831888008332066826) (lf 8412724223781565628506) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 120410416455883) (lf 17248821441) (lf 8043555121041219354652)) (node (node (lf 124256760709283) (lf 7969903243938975268876) (lf 124256760709283) (lf 124256760709283)) (lf 123709085556881) (lf 3162443) (lf 954857684640268332)) (node (node (lf 12282388643) (lf 7674737332057157451802) (lf 12282388643) (lf 12282388643)) (lf 122060489179290) (lf 105557948629003) (lf 7822257256844736544822)))) (node (node (node (node (lf 1335443) (lf 954863184077553718) (lf 1335443) (lf 1335443)) (node (lf 1107989974220161174) (lf 936857579513495584) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 53332622901328) (lf 112157702848523)) (node (node (lf 5435957261) (lf 1026926275673751616) (lf 5435957261) (lf 5435957261)) (node (lf 8338874188302428700867) (lf 7305793463174249873470) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 7584211023) (lf 7822257240352062128152)) (node (node (lf 17594132414476) (lf 16442900502) (lf 17594132414476) (lf 17594132414476)) (lf 130305886871693) (lf 3178773) (lf 8043645193033766928412)) (node (node (lf 6862972516324592599178) (lf 13959299092) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 48384216547348) (lf 136349642588171) (lf 1117015864433705004))) (node (node (node (lf 1253521) (lf 136351656575030) (lf 1253521) (lf 1253521)) (node (lf 1564735) (lf 13288128550) (lf 1564735) (lf 1564735)) (lf 1876195) (lf 136354743484427)) (node (node (lf 14161240211) (lf 1035951066443415624) (lf 14161240211) (lf 14161240211)) (node (lf 125907840311429) (lf 8191291228506517274698) (lf 125907840311429) (lf 125907840311429)) (lf 2007251) (lf 1035911484024619032)) (node (node (lf 4228112407) (lf 6272586616372495335436) (lf 4228112407) (lf 4228112407)) (lf 7449731147) (lf 3326241) (lf 1117009266290098204)) (node (node (lf 1433647) (lf 114359276273686) (lf 1433647) (lf 1433647)) (lf 1777753) (lf 864785690750451723) (lf 954862082686779444))) (node (node (node (lf 81000834017446539126980612) (lf 8412697184591615311930) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106115691372703) (lf 13959299120) (lf 106115691372703) (lf 106115691372703)) (lf 1892455) (lf 1116978479695626264)) (node (node (lf 100065759912082) (lf 8486484175180238897236) (lf 100065759912082) (lf 100065759912082)) (lf 15436669122) (lf 17249018073) (lf 8412697165899917639704)) (node (node (lf 87045020344130017658339344) (lf 891789696731316236) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 62127843434569) (lf 3260721) (lf 1116991675177533484)) (node (node (lf 11215908654132681342992) (lf 10335076378) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 136354476007576) (lf 837769590141796363) (lf 8486484157588052852788))) (node (node (node (lf 385055) (lf 1117004870659440704) (lf 385055) (lf 385055)) (node (lf 17181450430) (lf 118760409858116) (lf 17181450430) (lf 17181450430)) (lf 16040681643) (lf 8043591147639215128600)) (node (node (lf 120407060603027) (lf 8486529214475047567450) (lf 120407060603027) (lf 120407060603027)) (lf 14698520779) (lf 3227907) (lf 7084360458003596869660)) (node (node (lf 10773132750418740527108) (lf 936831191234035732) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 1008921229322190992) (lf 3342667) (lf 94565516771372)) (node (node (lf 6863008549520194945170) (lf 294944) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 6510338139) (lf 981890281211904064) (lf 864791188845625398))))) (node (node (node (node (node (lf 548871) (lf 8486367065097252634678) (lf 548871) (lf 548871)) (node (lf 3557064724) (lf 118753161773088) (lf 3557064724) (lf 3557064724)) (lf 123710025195679) (lf 105560632983563)) (node (node (lf 1695889) (lf 1117009268706017344) (lf 1695889) (lf 1695889)) (node (lf 5033730115) (lf 118760544075846) (lf 5033730115) (lf 5033730115)) (lf 129757540335786) (lf 1116991673835356184)) (node (node (lf 6862900449933387776138) (lf 8486529217773582450784) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 44535388921925) (lf 3195149) (lf 810733702350274588)) (node (node (lf 88859811120685952352403462) (lf 262164) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 6107603027) (lf 3293521) (lf 1117004869317263404))) (node (node (node (lf 2483134469) (lf 981884781841825846) (lf 2483134469) (lf 2483134469)) (node (lf 34088820293674) (lf 891806189405683748) (lf 34088820293674) (lf 34088820293674)) (lf 141302345490641) (lf 1008926172627337306)) (node (node (lf 14026940557) (lf 1008918473160097864) (lf 14026940557) (lf 14026940557)) (node (lf 46734412161093) (lf 8191246185913173721150) (lf 46734412161093) (lf 46734412161093)) (lf 62129856716849) (lf 864774696171208728)) (node (node (lf 10537353356) (lf 16443277380) (lf 10537353356) (lf 10537353356)) (lf 936861435992506508) (lf 3162391) (lf 954848888547246108)) (node (node (lf 26941055082509) (lf 972886377069330452) (lf 26941055082509) (lf 26941055082509)) (lf 134154714497220) (lf 85771235688476) (lf 8043600170231632674868))) (node (node (node (lf 352267) (lf 8486367067296275890234) (lf 352267) (lf 352267)) (node (lf 35738356211743) (lf 15972810790) (lf 35738356211743) (lf 35738356211743)) (lf 15504007331) (lf 16643915783)) (node (node (lf 46732801155093) (lf 136354743484488) (lf 46732801155093) (lf 46732801155093)) (lf 1026937276495052932) (lf 1859763) (lf 8265060162915189489688)) (node (node (lf 14966579355) (lf 8191048000041778364428) (lf 14966579355) (lf 14966579355)) (lf 14027448519) (lf 3227943) (lf 1117012564825030684)) (node (node (lf 3154468903) (lf 7969849206241004863510) (lf 3154468903) (lf 3154468903)) (lf 6510288921) (lf 94565516541963) (lf 98963563282484))) (node (node (node (lf 112710479093893) (lf 1008908578629353530) (lf 112710479093893) (lf 112710479093893)) (node (lf 864796144299327646) (lf 972886377069330480) (lf 864796144299327646) (lf 864796144299327646)) (lf 16577781959) (lf 7822194189957278826520)) (node (node (lf 48930482233365) (lf 1008922872280514644) (lf 48930482233365) (lf 48930482233365)) (lf 48933703852103) (lf 17181868268) (lf 1117015863091527704)) (node (node (lf 2617548835) (lf 114358605185036) (lf 2617548835) (lf 2617548835)) (lf 62128917192777) (lf 3227973) (lf 1116994973712465964)) (node (node (lf 3691421747) (lf 10335158298) (lf 3691421747) (lf 3691421747)) (lf 51683154018330) (lf 864793387331960843) (lf 1008905280094470196)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035927976699035702) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1499191) (lf 13959299104) (lf 1499191) (lf 1499191)) (lf 1008928926708908190) (lf 125351037042699)) (node (node (lf 1433759) (lf 981890279399964736) (lf 1433759) (lf 1433759)) (node (lf 14161584323) (lf 118760812511306) (lf 14161584323) (lf 14161584323)) (lf 1941677) (lf 8043600154838469885976)) (node (node (lf 1286173) (lf 1117019166458298464) (lf 1286173) (lf 1286173)) (lf 43985633099844) (lf 3326221) (lf 7822239228152575868956)) (node (node (lf 11745468587) (lf 294932) (lf 11745468587) (lf 11745468587)) (lf 14295916691) (lf 3252619) (lf 954857686519414828))) (node (node (node (lf 1155205) (lf 1008906379606097974) (lf 1155205) (lf 1155205)) (node (lf 105015911276699) (lf 13959299108) (lf 105015911276699) (lf 105015911276699)) (lf 140752589668560) (lf 136354072313867)) (node (node (lf 1812111379) (lf 1008922871206674504) (lf 1812111379) (lf 1812111379)) (node (lf 97926090784102505085681668) (lf 7969885260326791331908) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7583957040) (lf 8486367048604578218008)) (node (node (lf 2214846491) (lf 16443441240) (lf 2214846491) (lf 2214846491)) (lf 1695823) (lf 3162395) (lf 8265060165114212745244)) (node (node (lf 26391299260428) (lf 972859988789952534) (lf 26391299260428) (lf 26391299260428)) (lf 5973270551) (lf 1035913683047514123) (lf 1116994974249336884))) (node (node (node (lf 1400971) (lf 1026922976333332538) (lf 1400971) (lf 1400971)) (node (lf 4228341815) (lf 111062083518506) (lf 4228341815) (lf 4228341815)) (lf 6778798148) (lf 7084252369413516525592)) (node (node (lf 83418980732527781374738436) (lf 954875278705459276) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 5302198343) (lf 2007269) (lf 8043735262827291246616)) (node (node (lf 53330676293663) (lf 972854491231813644) (lf 53330676293663) (lf 53330676293663)) (lf 14966972619) (lf 3195179) (lf 1117018062383251484)) (node (node (lf 7449600047) (lf 7674755344256643710998) (lf 7449600047) (lf 7449600047)) (lf 136904298930389) (lf 864790088797028363) (lf 1117004869854134324))) (node (node (node (lf 7526974222789667537028) (lf 136351925010490) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1581121) (lf 111063425695806) (lf 1581121) (lf 1581121)) (lf 2040039) (lf 774702706307989528)) (node (node (lf 1269787) (lf 1035944470044786772) (lf 1269787) (lf 1269787)) (lf 1663051) (lf 770110) (lf 6641602571436743295004)) (node (node (lf 3422904355) (lf 7969876222341210996748) (lf 3422904355) (lf 3422904355)) (lf 101553901350691461298487312) (lf 3211591) (lf 864785693971841068)) (node (node (lf 12282405043) (lf 118757591285786) (lf 12282405043) (lf 12282405043)) (lf 120410684874907) (lf 1035930175722176523) (lf 1117019163505508404)))) (node (node (node (node (lf 1204363) (lf 1117004869988352054) (lf 1204363) (lf 1204363)) (node (lf 105015642841239) (lf 891820483057057824) (lf 105015642841239) (lf 105015642841239)) (lf 53332690018385) (lf 1008918473160097803)) (node (node (lf 1187857) (lf 1008911877164236864) (lf 1187857) (lf 1187857)) (node (lf 15235342531) (lf 122060286967896) (lf 15235342531) (lf 15235342531)) (lf 1957999) (lf 1116992773347000344)) (node (node (lf 18143888187405) (lf 136354743582820) (lf 18143888187405) (lf 18143888187405)) (lf 114912724082885) (lf 3260687) (lf 1116994972638724124)) (node (node (lf 11745452195) (lf 12751192084) (lf 11745452195) (lf 11745452195)) (lf 1744981) (lf 83572212432920) (lf 8486484153190006341676))) (node (node (node (lf 319495) (lf 1117018064128081974) (lf 319495) (lf 319495)) (node (lf 104466155454618) (lf 393254) (lf 104466155454618) (lf 104466155454618)) (lf 6778806339) (lf 136354475016203)) (node (node (lf 12013723795) (lf 1035947767908483144) (lf 12013723795) (lf 12013723795)) (node (lf 125908377182403) (lf 7969930297422576746566) (lf 125908377182403) (lf 125908377182403)) (lf 6577340466) (lf 954846689523990552)) (node (node (lf 2080595991) (lf 891789696731086860) (lf 2080595991) (lf 2080595991)) (lf 7449747535) (lf 3211553) (lf 8412670146501176623132)) (node (node (lf 129753983303820) (lf 104463671476246) (lf 129753983303820) (lf 129753983303820)) (lf 51682952757318) (lf 810742494416699403) (lf 864790092018352180))) (node (node (node (lf 42334217805837) (lf 1117004870256787514) (lf 42334217805837) (lf 42334217805837)) (node (lf 106115691405487) (lf 13153894448) (lf 106115691405487) (lf 106115691405487)) (lf 15369789637) (lf 8412417942723020161048)) (node (node (lf 100615582834835) (lf 1117018065604477004) (lf 100615582834835) (lf 100615582834835)) (lf 98531217785703672605851654) (lf 16712130743) (lf 954846691403137048)) (node (node (lf 53328528777233) (lf 93467883945996) (lf 53328528777233) (lf 53328528777233)) (lf 16040845519) (lf 3178801) (lf 810742495758942252)) (node (node (lf 62126769446959) (lf 891797393312579610) (lf 62126769446959) (lf 62126769446959)) (lf 136354476007636) (lf 136351521865735) (lf 8486457135990288580660))) (node (node (node (lf 90119) (lf 1035933474257174592) (lf 90119) (lf 90119)) (node (lf 4362469408) (lf 130854635290686) (lf 4362469408) (lf 4362469408)) (lf 15906660523) (lf 810731500642664472)) (node (node (lf 102815008792731) (lf 8486511200076538052698) (lf 102815008792731) (lf 102815008792731)) (lf 13893214411) (lf 141303889002688) (lf 8264916049926136627228)) (node (node (lf 55528894275619) (lf 7969930265536739541004) (lf 55528894275619) (lf 55528894275619)) (lf 123159329751244) (lf 3195211) (lf 1008900880974020652)) (node (node (lf 12282388627) (lf 7674755346455666966554) (lf 12282388627) (lf 12282388627)) (lf 120410617757850) (lf 918839882200645643) (lf 8412553067204515938358)))) (node (node (node (node (lf 1597587) (lf 1117009268034928694) (lf 1597587) (lf 1597587)) (node (lf 135252212596886) (lf 972886377069330464) (lf 135252212596886) (lf 135252212596886)) (lf 53332622901280) (lf 136353132675083)) (node (node (lf 3288604689) (lf 1117018064799170624) (lf 3288604689) (lf 3288604689)) (node (lf 1613893) (lf 7674728344649111994430) (lf 1613893) (lf 1613893)) (lf 7584210991) (lf 8412553050711841521688)) (node (node (lf 15944663597068) (lf 2007072) (lf 15944663597068) (lf 15944663597068)) (lf 130306155323589) (lf 3195157) (lf 8265006121918684200988)) (node (node (lf 1417261) (lf 14496235540) (lf 1417261) (lf 1417261)) (lf 46734747664404) (lf 136349643530264) (lf 1117019162968637484))) (node (node (node (lf 10201727108) (lf 864793387868880954) (lf 10201727108) (lf 10201727108)) (node (lf 35738356244535) (lf 13556596774) (lf 35738356244535) (lf 35738356244535)) (lf 15369789635) (lf 136354743804004)) (node (node (lf 945853788618670227) (lf 123152819290184) (lf 945853788618670227) (lf 945853788618670227)) (lf 125908377182341) (lf 2023651) (lf 83570400493592)) (node (node (lf 6375596055) (lf 84671790792716) (lf 6375596055) (lf 6375596055)) (lf 6375989319) (lf 3195173) (lf 8265123215508996046876)) (node (node (lf 3288719403) (lf 118757322850326) (lf 3288719403) (lf 3288719403)) (lf 6510288981) (lf 94562832187399) (lf 981883680853655604))) (node (node (node (lf 95118293082253) (lf 981886980865081402) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015911309487) (lf 14496235568) (lf 105015911309487) (lf 105015911309487)) (lf 61029808136231) (lf 6641602569237720039448)) (node (node (lf 100066162573463) (lf 981901274516242516) (lf 100066162573463) (lf 100066162573463)) (lf 15436726471) (lf 1153058410315284696) (lf 8486484142194890063896)) (node (node (lf 87046200935750735069642768) (lf 104463000387596) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 62128917192783) (lf 3309873) (lf 819749695013699628)) (node (node (lf 11216124826914795126800) (lf 7231889373497756303386) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1794139) (lf 864791188308672523) (lf 981883682330198068))) (node (node (node (lf 81605370723245044590002182) (lf 8265096213702441074752) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 17181450430) (lf 122058944790596) (lf 17181450430) (lf 17181450430)) (lf 15235375275) (lf 8264952076524132401176)) (node (node (lf 120409073885339) (lf 1026940569324912730) (lf 120409073885339) (lf 120409073885339)) (lf 14698537163) (lf 3293443) (lf 810733699665920028)) (node (node (lf 10773348923200854310916) (lf 10334978068) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 123159329751184) (lf 3178833) (lf 136350985158700)) (node (node (lf 1482805) (lf 118753161674784) (lf 1482805) (lf 1482805)) (lf 794719) (lf 1008911876090232843) (lf 7822284278442500816950))))))
set_option maxRecDepth 524288 in
private def p20317 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ac0954be385720e9a10ac1e7049208525f0c2b908b52f7e0ca823a97bb10f42404bdb847a08da5ecc2fd07e12f5e07f83f297ab0ff41f34bd1808a01241c1838b17a110fe220843f00452f4e1c583f097a30fa43154bcf83b206aa5e6c0cb023d2f2e0ca8482979313442734bc7832a08d25e2c04900862f0e1b2831097830114021815902392efe1c383e884db0744118826c977b012419e85108b1b00cc0374527804a00d404c8bbb0b1a149c2824bbb822e01625dcc44309012ede017806e976b050c05a8106972f01645cb815e9723122c5c84bb3820e042c05e83f09763052406d4b6988962da25d7c3df08152eb61a4841097570f7c2094297852e0a542654ba9868e0b825d3c3350a212e960a48094974712342434ba184d607cc11d425984b202525cfc14d15c915060b4818d0a8205fa5cec4a50886121a5cdc41b06d52e660af805b172f141c29b429185220b1a5cac35716e92b960ea8ae497270d4c16f4b91887a121a5c7c5210a112e361458b8b86a60b625a1c09f022e00945a14b89868e2df25c3c30d00b52d0e0d18b42970b106c0af4b83868e0de25c0c1e9044d2dfe042808304d12df614582d896f700841624b7983da08a258ac51116292d362888b4c96ef0e640674b7583aa129216dc35505b52dce14282d696e3123c0da4b6f891a139a5b6c23d04e92d76053832100e12d6e14582c6968701645a1818c965b011c0d081690a990a46148828f09952c8e0ea826a8aa3079c10045418a82154258dc09b004e069c58d422186c60c3a10cc2190986088258fc19f060a01c22a6c1bf0a992c6e0218b1e962f010c5ad471380861c4a588c0371621164e01b8b168b230264596458f83862c6a2c6c13116b916260e38b2281e701140794181806e060202ec04300b90636023818c81eb011407a42d780720b5a02cc04300b10bce02482f2830f00dc0c34185806e061206ac03501a90bc602482f080b7010c02d457586ca0c3a007c58f001d15062c785408a43163c29045118b22144227cc59109f115ae2c885748ac7158c2c4453f8ac615aa29dc58d0a7513ee2c984fa89fb164c29f400f89fa003a27dc4fb001d13e627c800e963302c401a8b1895e7013c5794adb81522b6a181c051060501ce025807280e3012c038419d809e06721d2c4d1074901be025806e80db012c036445b899e116a1d4c4d107510e8e26883a2874f13441d3420d89a60832104c4d304112b360268acc821301340844107809a041a573c29315cd15362a6818c96d71244273429d887e0a725b4c44900452d9e190837a96cb12540da4b638386027c13881dc96c312541924b5f810e10422bec5630af914be2c8852e8a93010c04d81a7004e016227fc00f09fe15225aec0ad01ca0352585c01f00220b1a56cc03115b101fe03f84a716152d6e0d3809b161d060e01b81828a2f145c03f471395be0172385c70b04921c4a291c58d0a452d66253836c96af09c40ae4b55860a0dea58bcb1700fd15de2c9857696a70fe4277471984e21c625a8c3490846103a5a7c35708252d362bf836c8a37146c03f4b4b847e05721b8c41906e11446288807e96172c2c0f14b119622060a58dc27103c52c5e58d81848b17003c03f8b1709f5154e2c585529657024c1bf45678b1e159a2b9c5630ae52b7e595807e8a27144c03f437180fe0dc456f851096930e241fd83e48317011c0c54b47848a09ca5a2c5890ac6143a5a1c5530b161432281c5030b1113fe2c584fe8a33146403f4aeb83d2080a2a6c54d15d607725a0c1e904592cfe1ff84ee84db05141364b3d80a604aa59dc1ed049e08a259cc1e904512cde1ab840e964f02945934b3583d208022a7c18d00fe2c5c2a74b338b2215322a3c58f0a8d141e2c98506961b2c340ef4b23808e00dc0b58b23031a1514598c5930a9d2c6e58d8546965f0aa422a4b2d825e044c03f805b165714442c885049653026c0d381de964f012c017806c8a0701fc281851a8a2b145403f4b2580fe0b5c28a85718b1e15c2591c16b03052c86058855e963f01640ee85598a0e164c2ac4b1d80a20d1404a455f8abe01fa294c58f0a512c6e2c785148abf145c29580d48a0314042af45278b22149a299c58d0a652c6609b80d4962f164c2894b158a6a057a085c04d0215147e29b85930a3d2c4e28085489623152403f85010a31043602680b502192c3e0ee8b0d80fe2c2e2ab85910a212c261ac832484cf0134086426584ce023c1324b07812209a2582c153083d07be26981ee96070e141ce420b85a20eda0f7c1ef04152c060a682690126104257fc4d715ed2bf61c483e495f7056413a4af981a6085257bc4f309bf133426f4af5878e034c1dc4af383a206721c0c48d05fa0c921bbc377010e0e02578c24904252bbe1e08aed870a0e6a56ec29315b9150e2a18aeb8b22155a295c58d0a552ba6046802295cf0d3416c4ae586ae0252571c33106dd2b861a4837e8adb15b456fc5910afd2b76028834d0605109e21384e695af13d4273440d80a20a3456b42db85160b6a204c40d0122102256dc34706fd2b66054803e95af0c5c1a2830295ab0d1c16c4ad3892a139a568c06702552b3e05e8124959b02f40844acb871a0e3c0114ac983b212ba563c1ed047e089a562c3fb07120f8a561c899078a21ea560c1d903512afe1b1836711a9) (ReplayFast.packedGroup 6 0x13ba675c0a3169916be26685ae99d308f45c04ce7848a21aa672c245167d338e0658c28873b032c1ce4ce1857a116a66fc997134613a44d04cdd8eaa032c4794cdb893213b266cc0cb040d335e26d84ca8743032c1d04cd5848a2ce2669c23d04fd33461ce84b5896a080a667c3cb0f912e5e04c8b968a9b011c2a64cad813e32b264ec099193915e61438578998f0aa462841e38146078a609c34918252d0e0df8b4295cb012c5724cb7891e330202ec02700b92e1e04e8b86977700945dd458f813e163a651c331198d321e0a38c8698d3051c65b4c17804a328a5eec0b518d117462458bdc817b051c05e43118622122c31d85d1091e171c0bc8043008e06b42e3497581fe0fd230cc0ff0c270fcc264823a8c1f01140238b408c1b0d5c2e0c1d301290c4627185d10b82122c021804906262f1430c831106b20d8c30984310c1e183431146138092010c2e0831106b22f1430c84e30c2610c2307c2ad0092010c60b860e8c2717040248043079e305c30946198086011c247848b0b860b24318460d879e183c156860c8b83122c2e0848d0c3117064ba848f091a1702611c1f30435174e0638c228ba317442e94ccd879e137a2e8c049008617442ea8c1786c60c422e9c48d0ba5276e264821e928b06845b1418782d6061a1f5c945182e276a05ec0bd07d52b960528ae49997059c0e58180976f02945db4cc987160fca663c287060e0bc2630c46518c1321e1a78c86998b123422482fb0901330e0a4826a998306540da4cbf806601b265ec3c3078e23a265dc031007d12de0f384b698cb117c6324cad822e32b265cc28905e532760128c9c996f0fb40844cb589a213341eb4cb388520dfa658c42306fd251608b8111128932be18b840d17de0b0a656c1a700b132ae09f80d49953076413b4ca785560f045574ca5872e0b0a651c1170132016a650c5210a61327e1c283b6993b045c5cc494b804a02644a54c9b898a0e9a02ec1a700b9140e281836e9933059c0c04c978932118264ac4991927092427644298852139a648c3b5137d323e0bc8206991b03fc6354b6b899e2daa5c7c46d058d1646022859093af0f1420e494b822e2e3a4a0c94113ae04544a54941822e04444a04c8b896a0eda644c2fd0901321e1f6840e990b059c6364c8385120bc2640c387073531fe0bc8454971f016c5c780ce98fb08f459f4c7b847a13ba63cc49309cd31de24c84ea98eb0dfc5494c73849213ba638c0ff024931be063862098db07045884c6b83e608da634c14318cf03ac06d4c65839a060a631c02f014a00fa00dc0150036008456583a28af30cc418382f1055e159c2bc4c6186aa0b8262fc31b18bb0a3418143eb87d6099a14dc29b0995061e0e381868e6f02e4070470383120bbc24446578e06317432b80c70e6d317606180cb0da51c0e3408703018a1f5262dc0f107c931661d4838d0589315e26b84de98ab0aa42274c5385fa0caa628c435089d2fb65f68202989f0ff41f14c4d892a01ac0db4c4b849209d2624c3d117dd01ce0198072988f13cc1e984de988b07b41134c43818a308a620c1a712ad30fe1b184a8987b014402683f498770a242c54c3986ce12a261bc365083930d61e3841e98670ab42274c31892e1222617c49709d925fe4c3897f022624d2616c0c7040530ae0f38c269853079c1014c278186080a612c1791669307e028804d183d308e1c283c3073930860658202983f0e2c1fb4c1d86b212a2269c4d309cd306e1bf83289833012c02681269287045c0888942982f04544a74c15806601c20b8c17102e6132a609c41101060df2608c35505bd303e24c88ca981b0e1c1f24c0b98060254026823a981307641394c0787c20bc2602c5330a16016a5bbc02d16ed300e02781d101292b7656e8c01891a120a222c44509b2132a5ffc49500c606da5fec1bf02d206840c641e3894e078a5e8c143016a03821a6c34d17a1190e02b83148c8308f40c482348c730954319c1f3046918ae12784ee8c430e141df839c8c3710d425b4611886a11422e2c3d5085916be27984e68b3318e402185c50b5e011408e811f0c860ef430d863302a616641e986210c220ffc1c28aef0c82107230dc5c50b5e190c1e783d50c4203142cc45c58c72171431580450092186c5ea86328c830ef41db82e30c21186e32185c50c56011402483cf177e1882302c04500922f522f7c1d104d517163208643099a0114023861b09ce13cc2e28605025203fc5f485ee97e70f3c5f7461b8092010c246861b06220d8c30845c58c8613c43198bfd0b8a01ac5f94bfd8c8613cc5f3860497ef0d5c2524bf38092010c5e1861a97a30a4c1704abb85562bba558c4cd12ef13c427349758086011c164c17903590b061608015059118e631c861117a218845f986330796010c4ba8bf70c820d9c4bb831706ed25d631c861117a218845f98633079601244ba861b06c20ddc55d46398c222f44310864315620aac31c4ab18c222f443108bf30c660f2c0248043156225bc320836715662fee18c837692eb0124021897506422aec1b3864097f3029c0384bf780660c6c5fac28d058518e6238863897e7190c27884cd09ce18445e886210092010c246861b054e0c4a5e8cbd107492fc61fe841e97df0e2c1d24bed8966113a5f5c38b074d2fa6122822a97cf010c0238bce97cb)) (q (ReplayFast.packedGroup 6 0x6fc0ee4af382e22bca13fc4f504fd39ae27a8bc89cd3020c048837a9ccb00447324e67828e041a49ec047008a24f203fc1c500fd399600f82c4961f011c0df81a1161d398e29f850e9cc3123c5584e5f89e210c25c2c0a11709381e05a8e069cbb037c06e80831cb7004401f4b9b85ce2e6a721c48b1c85396627181b49caf0bf41fb436d86620db272ac34f0605394e0c48b809ca3097413c47498e921c7a669ccd319b5393e18083f084a705041298e4c8e931d3423784f30e9209ec11e8cdb0e9539360518335161d2d660518b588ac3028c0ef836d0ac61582725c0af025e03d20b9c19d02e61202724c0b518d1391e14282e507320aba722c0a9084637c2721c43d09053906521821114e5090612082729c7f110c5e54e3d81de2ce253bca7708be29b271dc2ef090138e60788b48999728f411fc3b51489084e26384bf043d07b60f6823f04252f2e2478bca89ff059c27f8cca84fb13cc13e4cad804a32b20f1c1c503c5338624a8ce097c312445f04ae5829a2b9202ec09b00b9314e2468c528b8b13c42e24bbb81322eea71bc4d71c6313c4718455f806a157a71ac4f5050135466a8827687b713441ed892e9c67125c2544e3187aa137a717c3d1074938b60f48c269c570f442164e298066048a713c04d00a20fda712c0d7043d388e05280709c2b38544434e21848a1eaa220c44102e9387e04484109c3b05341344e1b9bf2008a70cc1f704cd385e01180fb1af138561e0887a84570624077822a9a0306841394c41856e0e341d34a4b949631045124a819a02067253fca6b14fe13a45404e0380a2380a709c40f190e38460a682369c1f09141144e0d975a0fd23e6c0fd0f99382e20883f486fb020c1be4e09946225a40d38a5e9c0f050c06d4b8780522e1a104c1f1041138160a282669c070a340114e01843e2ec410d4dff88020ffc47d4dcb8106372a534c24504e928865108aab04e229a26feca73152e13a454c4dfb81f20fca6fcc0fb0249379626c8df30995202e6f2880a8fe709143f94df787fe21a26fac21f017302e42654df383ea37ca5aec03316b937ce0fb80229be30d241bc480b9096093c4054def848a13ba105c3890802082a6f6cacb074937ae03583289bd3132410d4de794e6297c1388a109b2b0ffc20086da90830efc6ca47ff9082093c3ff4de5849209143fd4de389ae07dc10d4de1848a336a6efc363095d376e02f81268f9b0e4c1f946138f9a0d843e34259887a123c0ca8483090e014430982591a2b06546264259832a10f4247848709060d4468a830284af095c12c46139bb603fc3098b9f047137762478ad69bb7017c0db4dd981fe0fda6d0c179040212cc6d083a89baf129c2814dd589e2315a135c085010609aa6e9c79f02f21fba6e8c28b05b9349e693827286eb0ab41ba4b45968a0dba6e7c7a102f21fc26e6c2d1192f10d464b4dcb810e104a6e4c46f11b9371e1248c089b8b11bc4124375855622b21b9c37506e602526e1cd9f169133e6685823d19f1370615983a69b7f05e46dec201096636841d34db39b6608da6ddc3fd0dc536e65a2836a9b6f15ac2824db58146129c0e28b0c9b6708f46854db181de36be1c48dad88020f926d5c2491041367e0778124988f311c2608d9e9b5331f413e4da7877e346a6d2c23d1811368e06382069b430a7c2294d9f87a60e926cec46f0ef5366e1fd841c9b3305e46cbc201096611426cac3c5078e1ada6c9c3c107861ae21bec09106f92c261778b0895eb0e241fd8af48bdf08ec2f782369b23138c1404d8f86c62b226c6c0ef0245362e06386c09b0f004c01082c298371f243f483cb0fb5020602580510102023460d4d859b0a361a6c4cd73046932f66c383bf197a1b626c3c8e9078223026c2c3bf078a22d26c1c0db04313606220845a9aff0d941b387ba9afb0d3c2084d7b878a0f1c33b4d79846e08e40278d729aef013402782389aeb0d8c18a4d7383f207ec0114d71819e147c0af4b21806a2c826b7c3c5083d35b61ff89d69ad70d9c4eb4cf999f20f926b4c46b11ed359e5d082009acb12642544d63880213aa6b0c3d30751357e0ec8d309a8707646a14d5d86ca356e1df8d529ab308f463544ad83b212b26abc1d9095535560bc8610960b0ffc5824d5387fe10726a8c1a7040d353e1fe8c769a9b126469a4d0d871234326a5c40118ed3526691879a888f136422384ca9a8f019c15d832c9a8b0d8420e4d4382b209da6a0c4c7046934fe14f83a69a7b027c6424d3b849209ca69cc4cd03e6135c2654d3784d608d25d0c1e5046904260848ba1047134d61ff84ea9a67135c10d4d3184ee06bc08b82069a5f092459f4cf3870a0ffc6794d2d9062348c3ce4d2b818e1942694c17919b1349e11e82349a4b05e41004d2382f2154214dc2990535348626c8c228627015c1894d1f81960e7a25ac23d04e50e7e25a839e9a3b0efc4854d1b870a3466156839a9a2f0ffc20f4d15851a116a5d0c1091741344e11a81450211344623484729a1f13542344d0d88020f8a685c40109dd3426048826a9a0f0aec1d34d0583a205141344d0381de2d02113c245044d340600e826699ff10043154cfd81e22d0267dc143016a042267cc0ef046d33de130821c99eb1ec412487a299e70e6c1db82e3083933c606580c70c9d33be0ac841e989f0e1c6274ced87fa) (q (ReplayFast.packedGroup 6 0x1bb44378e9111493bc648883bf11e53bbe16889369ddb09c459647f3891e112c0c98482817f0e4c05f460d809e1832117c145045e1fca775c08301220dfa32dc7070cb6032c3424847866e211a774c2651ae617ba773c08d05fe0fd41fb8b9f098a122254cc8c1078e1b020a7ca9914622a44543814f14853b9627184309dc735941ac842b07f231da770c0bd074927161d583ad138932fe1948cbf064935c617e8e96965335c42628be082eb064c22581748ab301742ac8b289dbf0a7c6754edd86a20c0a76cc4a317711c2e76c870a8abb027c0ee855d02c53b66122824f0e193ae675c86cf019619f273aced91cea031406187da9db31b6432e80cb0d0d3ade75b86ec985b07a46164e9182a229a20e4c1cb039228d25adc16700062d6a73fc6e50d62056432d4e67822229a20a4c15914d102de05b8148876f0e2420083b686df04bc1b74cf3878233ca5adc1cb16b50be617c8e669cdb026c7364b59866e2d62641c3391905280e1838a029c9712ec76c4e2b89ea38aa709c1111c9524f6021893c821b050c0864db5869e384a2e0c3371b69111e0fa84468ae72b9c5c483288a97120424383550b810dbe04c8e9083c700d409e8518829f078c0a7896883c7059c632800314bd053e0b38c650a9615cc22f8b7314fa00cc73f85470ab6158c0e6834114be029405181e306de2c440a78a109cff059c632854b0ae6117c02180490b3225a4547846d1cfe2a445b98a7d1db700cc146831b0589276e26089da9db312fc2638ec29613107458483e29daf153c1164ed583ae126c2554d9b86ce366a769c24f167d39be1e783a49b27036c71b80e098f30f3c39b8e371cdd1cde39b83a4958f087467d82368b13091468544fd899e31e227dc495179107b60f68589158d05f624981b4804f0d2c1bf400382ce00dc0d3802700861514001850709fa13ec2a48e8702f922be24384811083074c25246d19082364c45783c90da1153e023854e81d3034c0744ed1833605d261ac15b07fe30d2619c4351865107e088841e99d7122c6754ecf853e3142731c029055e398c02d4c2f886630bc2414ecd9d9a0d5c71a8eaa9d9b07540a6812706ae09a407f84129d9704c40af4ec981ce2dda38dc0c3018e1c6a6cdc3c51b3525fe19e897e9d8f014c0d18a4a852f0a5c16c46598cb23b1c06280cb0d053b1e36a80c30fad3b160198290970b0d14181451f81ce2e1428f8b76980f0cec603494180922502074c0c301d13b0e14b82dc9bf7101c6fd4c89891a3222760c021033a074c6624ebf88963a8a602c0290132044c60280f48373123c0ca81b899ef03640f98cf69d7b054413a4ebb892a06ea383cebb018a031c3834ebb8e76030c3ec4eb99d721cd406187d09d73031406387009d6f1d5406187f084f7138c13d4eb587fe23da759c3ff11f138660f98e189d6305047264eaf892a0dea756c49308b53aae0a684109d53123c0ca84869d4f314c1598ea58046112c0cd8ea385fa2e8a750c06705760caa6f5c4951bd5382e04f8e0a9d3f045c4c64ba781422e9a74ec4950659380e0198e029d3712941a884869d330bdc74bc48d1771305618d8c149d2b11946084e9396662ff2705c1c50a2909b6136827896e70ccc1718b7299d710f422d4c6185163182673c48f03752d6e108818086e304d41b84b1f802a00fa0a4c14901c1280e198897f850e0bca423c4a719d502e605b80b886e30cd41b848458266070c288454385262b520c2c543030920160d0858886df028c19b84a706de2c7c0ef47f98832280a006c00d12fd1fde673889e8eb31d64402824f10891d6612482450fed1bce4238249048a1fe2377c8870e46032c3dc465f8cbe1d6437980c70ddd1d6606180c50eb1197e333864b0196197a3e5c0c70f952d2e056855e86db0c1c1b64b1980662d6a382c23b028a08d232cc6590e72031c3824089881e022404a47f38176041a294c2490fe503ce05885090a0a142c294852f0a762c645a580f29273054408d43eb87d624e261dc49303750226046808900a201347054b9d973a12124a0c339187524de4a089369d23044c0af4e1f811a387a0fec021003e07f2747c2b919362f82733c01f07220fdc73383f0880b1014746c1911b11101601181051af10bd617a840507e13a2e027805117213a2624982bf08b53a1e0f580c104053a161a88b748d1b1b9c1b286cc8c9b19cc34680cb0c993a0e17b848082db059c0b682009d0312cc1004e7f8632029c1a2837a8c73065431c4e7d82ce060e0e081829cf7032c3e74e798e9a032c4744d1d9a3a23b25adc4cf09a22d6a73bc68702f21ba273ac73d018e1c22723c6eb018e1fba711c02d1c8d01fe051807e9c23093c2764df58886120a111ce07044537a610d821f029237d406d4b7b80262dea6b8c2b9074525d617e8974988b0d5c1a78bb89637051c70849d5883205824c6c27103862c6a4c4c3d1075124fe05681311ae10a8e0178e2282ff093c622400d9312275449f4003834e003400185450a0e13f402e817f086e0a8c2274989822e24fa4c2c4c11bd1211e423824f100d146e09980a10a3526061a382de926f260449b493992722614089898c930326240898980927f2524088893e9ce7007407049d5822a27522aec53b0ab905c60b8819c9ce305141188bb298bb0d3c62e4e6f874a0e3c06d4e6d8346) (ReplayFast.packedGroup 6 0xe2c60f84d1091a2f6472b8ad70566041457080a718a501a603482c69ce3066c6c442b387160acc1c04e3f892e3a5a715c4971c7d350617e8ea91a8213147384bff832a2f1c77a8bff04ad128e0ca8e3f094634da364c4431bc91aee36486d3054e1aea361c6c31e4915862538560828b0514715834901520dea787ce8b1ecd393e1c68f0e86e302841b84c3d987a393a738cf171ce12c8609b8b209dcf021c7734eb9821e3ae2602c12f18093e662688ddc9f2f123c0ca8bcb0e0a1ff474d4f9585de2f0a7aec499187d375e0e28dd69e0b307c1c58de488633d742184221987e088471dc4971c752c1e0498b069dd3122c6fdc4cf15ad09b60be826d024937b67448dec87232b5c07f83911c5235e47828dfb1dd12ece17e8c891d5222bc1ab8091176515760e182710ab91bce29482d10de53e4e17e8c89115e11ec1a58cbe9f2323bc16888b29f1f059c0018c649f1b0bbc7c5c4970ba12c161e38b049f13234402b879088d3110c2344f8785ee02527c2c37715213e0e1df88d49f030f045814f7f92161d3c0ac889e9efb1d341df873c86e70dcc1944f7b9b0a10246ff83d7152d1bae37586ec9ef323c416888b486eb2afc1ba472f86ce0d8c39746c7832606d2242c483090a112418146b58d8e1ad237bc03d0129056e0ad86f69eef10d42314f7586ae22ba7b9c4991aad1bde0a886f69b5736ac4444f718312089a7b7c05703550b6e1a682db090135d602b82a91ae936565e98d949e4b1adc79286ba88eb112c23a4eef96be2eca385c70b0a523bbc379447596d211d40278f5e87e730f477b83f29edb15dc29b46eb89321baa217c4e3085d0e4607f839106020fda684c0931a112ba6232847288f7021404384a488eb2da423d847501162ba255fcabf1eda23b23ffc4f108591fd63ff824504921fd27b6c2a70556235a55fc2a905562342365cabf0d953dae1ff890e9ec7067474d49f1827e27c25c8c4091ec52ba62248f5f15d2129217dc2fb17213da6246808116d108464de8a71042229027b3c43d0916152a365c8cb115a0d9446046b58d7e1ad41b286b88d8f1b2c37283630d8d3d965738c110ba13d6620086e295333d6454c46cb86c20d9c3654f639bfe2a5a74dce9b09053d8657384650ba13d7e241848500a22da2233ca7513820844522429788ce0a5a140c4f305013d761a4842c9eb710044804f59878a0f24373418382ce000c0c14f5787fe2a227aac36111b53ace2008eb29ea70d8c15386429ea30aac1cd84b1089d3d3e15f8bea9ccf33547338aea9e4f0a7c18a4b2987a22ca239cc73905a21c9a62cc12b00ca2f9471783d118b133c60c4817e8edb054c3b6470782a23702354ccf10e361aa232dc65b0e0e1b5a695cf271a561bfa7a6c05f01293d2e050893e9e8b318c0dd4dc18e42056c3a54d7785ba0a541d14191987a06425cdc0a11735275605089d4828b13d47a240db828a036a05bc217016d25061c68dc089ff00dc27f48478072250209cc1c5108d03ce09c80f2908b027c4224ba7826a2e9a629cc1f18a52e6e1998b9a93ab04d44ea44059aee10126c4cd771b113d261508437089d3d1e24a8063037534de3828d368d870aac15486c2963707645a345ef81fe17ba081c1031e8e0fd42648b1a9e8f040c1fb4eb588023ad2772cf471dc909765658e2e81b3097406c8218887f0afc21f4f4796ba04aa0b9c17309093d161e8843096bf020c5af4f4389a22b2c6f24f41874a2b2c15d83a89e7f10440a383f6844707cc11182369d8b0c9476283289e7b32740d74f3b829a025245ccd0b1171316e1c4840118b538960fb8e24964b0a2459240bf81fa02fa79cc2551a4124fe072893e9e6f093c6764f3596a610b2799c06b024d3cc612784ef07f22de40778cc8907f367c59d47fd8942128c04a45298a521ff4294824f107d11a62348bb89e5f030c1034f2d9a461dfa074c153078e03a2795cc63025534ae7938d2a9e5305e4308846f0d793c9e06580c50ced3c9615686b49e472da45e54f2198121dfa234cae708d13c7e6aa87b09e3b11bc45e4bb397660fd2640c43319112c26640829f16113c6e0c484829d4b367c59c4229847a08a2159c2b305763a926a0c1951a823aa2753c2bf074d314e75382bb18a53c660398cea9e2f3c5c1188e569e2f123417e8ea3090a110c5ca4e7197b225d42628e709e2b0d5c2084e7185fa3a8c73883f486eb22d41ba88c69c9f3bdc72780229d4b0b1472b81051d493c4e5b484ca9e23017c0dc4bd7891e139a0c8c61917ae064477b4f0f85660e8a06dc231021502e605c80da9e1b0ffc54b4f09891e120a058c0b11e113c2e1ef83029e130f7c07a49c9892e355a1d6c3ad1391390672089be9e0f32242628bd8938f0eb44e34f0589923bdc781c19b04752c8e0ca8bdf0472131c0f9814d16462f2a119c4cb046605c2780c481090e074c0b8498b854604aa4a6c94d022a044c4c5494d926a04444a64eff88021cfa5b0cbb7164f2d84593407f866e01fa77ecefd12ce028c4ad4efd8136027452e4abd866e0d0c19e8abc9df706844a84ef985162ad604382d8955b0f04443497192e22ad41858aac964301145904aab95960e9a424c24f10912a9e1428b24875b2a9c1da83ad15492a9e55383af15552c9601c834116493bde1c9839100453bd6754835117953ab621e8eac9de7)))) (q (q (ReplayFast.packedGroup 6 0x20ea181c2db060608a441f883a86070e5c18142f39c6a243c17988d91f4a2322179ce3505e6243c2208915041a24647b58beb1206366c46444419d1e0bce16d88f105e60c0e71a890f1f421882179c2db05e61e7c4c58b0d06062452207c3fd189e0eb671d84ea860708a4691883a85e71e7c10687ef045220ec179891906062364245843d19d60a7c11088c8865f125c78d817e8607243c114883b0c8a3b4c43689f1120633b41fe823d09d6125c6628ad102090bce69189148453095443682f303de1fbc0f4812504f203bc11442f385e638d448788c9078a3512179c20d04aa21b43a98303120603c417987ef04aa0cbc436430385e61fbc12a886d0606395c077832f968206245b84303898a2c7a179c7ef017e24546e98255166a21b216dc20d0fdd0a3e18b840d06ee2fcc160425b875a271a0cbc3ed1ca905f608a8025015e011401c8341038a145c28985330a0e03d402d83df060a0c0a0bacae51d9905ce1b280d081af0c2417940d587be102205fc18702e63ab461d803302ea11c47458e35017e008c14782b707ae36144a140bf82e639440718ead087a122c23682db02fa063c61d84711d1638d412a820f0156035c05f830517ca27647478f47081e0c6c0858d8507ae02545478137150e27bc4df8a97065e0f8414482f101aa14ac2bd40bf83ee05cc61d84711c6a0ddc38280bf176d05ce0c384711d1638d412a826f08da096c06c81f50882065c37b848b03ea11040cb8d81087a3d9407181730ba225343828e8f1ef51c1620487048ba3102424585d11e4a10343824173832e05cc1ef819708fa12944a68c1f1c520cbc6c283d71b0e2a1c5488a11151e2a5c18280a108320a2409a82f11eda058a12dc46d091610f412a8f6304b609e23becdf3043d095612a82788e0b37fc3658a928d7f236463b88da8947123465f43c39f2e1d72136cc3b04da2eda17dc14d1805034606888ca857b0af4675427d887a33842678d41032a2f2c75482fb1b1235cc7428bdf17fe1c142518acd0d910346068827d167e22fa13ec4cd09e22dbc068827d079e2fbc45c427d88e2231445580d111660e142778d1907f20f0c2e286be81a30344408824904f9034611e8d8b10a6135c11181f309ae11c44628e37043a22fc0688da910f222cc0f787c71b4215cc3be4879917e0ffc1df88789b530ffc06883bd07a622cc43cc385077109f611e827d10f1362e6c588bf19ca21e42798da89b17362c66688b29b1708343e38e370ba61afa607cc0f1191190632081a89b071e8c0bc875e995721ec1228854821306540844c6d9c421ec2629c0ad195530be7c188d0983b117c1a08c6c976700e402483390a292e460e08c98865b138c19647079b82054c383889696d7134468386c8969b0bf460e8dea963f12345d98f9292eb2f7c2638ea8896712cc7b88c2e8207123417e8dd912ea040c25e84c5084e314a586c4f516d52766236843d09223a8c64482fd1766063c4a68dea938b028c5868b4d033e0c1415145ef8bde104a1d6c9c50759267e5c989810855260e16f82dd010e2c7a2adc1c10ab51b464ec86d108de2a645c8899f17de3cac73a46d193b21b4454c8b9113063ea454346d189ae3e7426f84e3074a1b444cf8c63025638240dd865e93b3061c1ee83d91f3a135c26683a7006200fc26e80831b062dfc0f98e0116de39924c1cbef133e3de46c582d11c8d25361a584a4830f061426781871c6a11c41ee8a991287250c5c8843d1f0d250e3658f848ab7000c64c419d9cee19c20c3c4c11bd1061671a828115320f74137820f18c625a413c825b04aa284404c847308ba13647418a43030e067c52f81c10309061e137820f033a294c0c385470ab639b452f47f78cb6126432c474b9aca19620b5c03702d5071e3fb8d0a82d705ac0e3854e8d1b1a34376472f929a27644a6894313051ca6394872f0e953eae2628e89159537ee2498dfa9f532e4c1a682dd052a0fc21ddcb2107753e9e464879f1232363c46c4ccd89ae33327d2c3c506c2354a584c387161129360d28a4c993710f4644443f887e326a22bc457193505ce17f81729f470bbc2434fa191e2032c3a94f978f22032c37c4f1185de313a666c4f1199906e60f98bc717be097c0dc8f111f2d06e607d8b6900ca06e27cfc6f9018619c26c5cd8b0f9134ce0f982551a653dae14f8f6a9c53307c5e9417583ea05d26f1ce29074d360e6f18d829f3b135c2668de9898a13246f44f5586ee0b041eb8f548ae707cc5e3432b95ce15cc1954f5586ea36143658ab295ff0f4c57f46cb8d9624447aa88ca9f0f2f646448ea31cae2d7c0a3860c9ed73e1c628879e9a8b23647b58d45119102fe06b80be9f3712345ec82fd183d3e1e63f8c510fdd3dd61b38d649ecf04445a44f2585ee05ca768c1f31da11ff63fe8c009e2f064c3e64f1580ca04aa758c23d130906160c281dc9c4f072c75842f59c4e0bd404a4e83803a07d47004e7180620b1a5ccc0991731314e246832909022e8c030860c987b13145b480fd1cad307e7ba848093e337642628c1e8f9b1f3461e49ab8886314a09dcacb1e2504de09b89f1135504de09b813b1381385e6628c010336008a629c7fd18a5376617e8dd898a71234600848103323e1a207c48d081e2cdc7414c1f85fa32244ba81031e290ace5bd8e651c0504167388e16814f) (ReplayFast.packedGroup 6 0x204429a403f948228dc0518007006200fc06d8a3d066610540f08a4506e20a5c0ee845d08da0b04163830505060dac2b682d683bb10545ca8a39108228dc0518a23066600e451a8169034207741b58305058211c422c81b50efd077602381c30b02161c2bf8b310a0214440c5824303b90a5e51b829714810dc651b8a4106ae0a5e523822f894e03420f0c3ab076a21e452141bf88da374206dc0db05162b9c6e882d906a6024400381bf03c23c3c16041e1885e0caa0dfc28b00662e3a06dc0db14022b9c0df89b317ba03ac02c41bf9476290451f8307014210544c880b7026232744aa8b61021e3b2c29b85771405036e4c88a3b005a2904521839905d2036c4d980ad140210ac09883530a3e04444ee8147037d036e51d8a4114860ba44c88399005a10ac1a9814b01b604940dfc41307be0fb42bc8a3e81b710ac5008a3b1482290c174899107321c9c4c88007022e04444aa89dd005e01bc72480da82eb0c1418d837106d50586003837a81630d4c6438147147e02c4205415d8756291206dcb27064d02de50080b70a6626ca05cc30d1cc502de0718e0701c601660038e5b132227740888c631446255451b898d176228e2003c8b90172280405289550152290402c8a45066a036c41d80970832001c51c80b71366057451d8059148a021c1da886c82bb0c346dc8b86800f016452280a9148202944aa800713aa09c451b400780b2291409a80a91482106402183351076025c29a853d0ac60dac2748309148e28fc23e81c9000e144401c8a3c817306fc50040b187be328a02cca01014a25540df8059147602a452080a512aa02e406d8a0110a62e1c282852f02ba02dc1178dcb136602c44ee415d817220ec38c40b98172029409340b9821e016451d80db1402214c26384c3107602a452080970106248c0528a3712aa00a41868b870f7a142c286850f0a7614042b18b59148e05d451c8271038605840ae81e101c60d7c05c883f0e25016606d8a0110a620ec0548a41012e029451b895500862e3451e8039066606fc2fa8991024600943de80590a0a0a5c2888a39038a3b3452345f5940202944aa81bf01b620ec38c80b7136617d401e86508e3328dc5008a3904f21c62429c133026228e405b89b2902328fc02488448f7b036c26384c309920214491819f034608cc51a45f5940214ce072899086e30cc451f41bf822e26420bece95148d036e06d81bf147a02944aa817d147602a4520830d06e105f65008a37014a255402180a9148206fc51e83330072036c04b80870bea0c141848a3f051a31740cb83df13ba04bc4c88e1302fa14cc52388110a2d17d60528955037e28f406d8371940202a452083331076025c5af841506d6160428387bc852f08f4138884504f217d20dfc0db010e248c14b8b9281b7036c0548a41148a106450040db948a036c51e80a512aa28041b88043007202a452083351076025c09a81bf174e144c2bf8b3106d60c2451f8853146d06fe1b880a914820cd451b81c3037e28e451a88bf0b0215dc23e8a3f05120c2460382f1076a27741ef89b30462043245fc83b0152290404b836b061211f451f4371948e28dc02180390152290441d81c5094e0dc450040db948a22fc06d8a3f0fdf28dc0e281bf0fde291a06dc0a914820cd446285810aee141c51b80a91482070c0df8a39146a02944aa80db1df228ea06dcca3170e0f7c1f0810f01b62772462c83b0152290404b836b060e28ec06bca37038a035a45fc007117302944aa4007800e280206bcc61148d001e02180a91482291419a88b90ad62e9c0038ae701ae28fa45cc83b0152290404b857f06d60c245738a3e907702a452080871076290c17482e7147621b65be8a3c907f00d44d9483b90763a5441d8087148e20fc5be8a3a907f21b452280a914820cdc04b80a5146e255450084a7061a20fc20c8b4490db02a452083371076025c0438083171a2b9c51d8a3f05b20124183801f014a319c5008a3712aa26cc41f81c5006a04c456f483b8152290404b8a3d014a00e41998a3712aa2804021883b0a0e21b452381c51167144c455c12f0262228e4ee8bdd136521b651b80a914820ccc50080a512aa20ec282856b166621b44518cb9147d228e51b847d146a3a4c511487981d626ca436c0a914820c2451f885388fa28d45fe8a22907720ec4c8483f80ba288a41dccad144520460df87ef88fa28d23e3ca3b171a28f23decc1713211e7e1278e11092e2d4c78347539f3612f45b7470788de2392382c1290312340a220c0ff032a11021c9c0fd0726395a0ddc48f03762dc40328f168d6f34ac35b872701861ef2322c7071cfd0bce66e87f084fb096413e42db89d21082114c22905b632dc436422985e61d4c3cf822911e208343f78fa11a5224542e8cedf073d08a611488a30f3e17440ec89188ba308343f7879f0452228c17987530ba224546e98d308ba3174474788d88c33354409045d18452228c1828fa68af706245d0452b831208f46b3444196461862179c2db10da0bcc11e82291146092441d81f3046e03bc2208daf1205110611e82db10da08a44518c8d049220ea179c2db10da342c638890285b70b6c11488a3048a3a943a982291cce228a114c22910da32dc179430389da125c6788e4284530c0c481822910763cdc71a890e86070c0c47882291e62)) (q (ReplayFast.packedGroup 6 0x1c65d83d1007d025605c800b12aa290404e88ab00de28fc0388a3d067200e402480b113ba051c04a8357148e28dc0e284a71389025602580a100de28fc14483390072012405b8007081602541ef81bd0a262c542bb82f106ca271451b40b1800e03bc0588a41060a367c06d8ae50e31036e0378a3f007201245238139146d002e4c88117001502e6003809d197603ac4d9806f147e01c451e833913220d242118379060a0c844aa8099022e08fc07980ef0246169a04ec007013a0d2406d837e813b01bc51f8071147a0ce41448a3b01b602742c080b905ae00e40248a4101420db4459845d037a126c5fb8a4681b728ec0378a3f00e228f419c8991016e10542118a4101420c1c1b585810b0a141c29d8c1712aa2d84631810f01d63b2c4d940b980de28fc0388a3d05120ce42b785710b06027420a842314820284183836a813b15dc0378a3f000e0274520834906f20c1406a82f0813b15dc06a8ca280e3001c0388b8d06a60b6414a80b9172611bc04e40cd9e7e102204ec35305b20a545c683a707ad01c61a98cb080df01c44aa8a011322045c005806f06de0582038c3b31402036c18c8a41060a26440388a3b016e02744ee8045015e04bc08887ef05c60ccc1428039014200b428885150b1614742b28571019a0ac422c8b72813b027406d831d00de248c2738425190d036e04e806f12460a8c06d842517ad036e5db809d190e049204ec3b3148a280402cc1dd03c20ed402c89b280e326440388955062e027400540718066001c18d806f051a32ec16183d107a605843658a4080df057403780f512aa036c035899114860c6c51d83990632290417483a900e2277439389910222280206dc0f512aa01bc18d8a3b000e264403889dd015e0c14017806d021e02dc5218b770a4a14fc71183b280df03d44aa802f021628ec07a8955000e01bc0878a011322290c03889dd015e02dc5bb8521025e147c52080db02960a5a085c07101ea255400380b1824a1632038c0f512aa290c028800700e229040588a45069e0fb40a3809518be06f451d82e9032e043c634810b002202ec037806d178e0c140cf8b9f148e28dc19b8560832f01c45208a4301ea25540588a45069e0fb462f8a3b13220e6401681971366280420d8f4a832f03d44aa80b1148a392450083ed021a02d41a78c5f1476051c0038051012a01c45208a43005e065c182831d03be06640828b9f1ebd077e1748991073200b41418293055e28f42b385831735065e07a8955005e02c452283ed021a02d40a3805105462d3c79140719246001c07a895500e205760588a4480e30c641f68147032e007c00a844904ce01c42478bcb084e2cda07aca431322014c0128a010132045c058800b148a03d44ee83ed081a28ec1cc815d136624fc20a8c8682bb04ac72440f5940202c45228991022e002c52182970296036c29082c681b714e407a40b9874e036a058ca4307560eca04ec117140101f65c48a3c80b7288c0d38a368017288c4c8805b015e277402680ad1366002c520809d004a02dc0038cbb146e03ac0d3854914862804286841b172e3a7c280807d026a28e40ef8a45173e10ba02dc30915ce002c0588a430612264401280b7147a016c18280b9019e1474297815d051a26440cb83708173016c182800b00620c241468ca480b7290451e83330162290c184850b013a264401280b700b6142428785210ac602e4067450b85ce0ece5738a3c861302c4521800b148202744c88025016e28fc184805b0a12143c2908563019e0ecc17383cb147a2b8c63084f9946e10be2538a46876726440128a41148628fc184809d00b6143c2b1833101730efc1b540b1877a002c14f8a41013a264405b8007006232ec50080eb136602c451e8333017228fc14683b30262009464e893f060a32921d9c0511482027420a8419148a0d3c64389dd01e605ce1b0817281e700d44c88025016e001c02d859101e606f479d8a3881730c244a583b3073502c60058a01000e32ec07589b3026229044c880b7171a29145738419147e0c2464e400b948228ec5c385050ad6002c1718a3d15ce280c51f400b948228ec5c385050ad6142429080b7061a26440128053085e290c00583970172033427c8a3d01b62b9c51f83271946229c39283fb024602c452244f9970e14242b385710a0a0c340218039050a2dcc15884f908b305dc30840b9932202b405788a280172e1c2848521013a009405c800b019d10be5c385090a4202741cc8b77001602e21b8cc5d13ba0f7c7098a00862f0c5c0b0423f932202dc4d98131047e0c1460b8c9d0a0a10542b58b4919062b6c51e423f936604c44c880b7047e28ec1858c9d082a0dc211fc9b315b22e240768a3d1c8a08fa1b8c007170637c4665436f860a0bbc18b831906e228ec4aa850b0a760dbc4ee8543085d0dbe4c880b7015e0dbc5628c04885f10bc0a383ed16a110be51e81dd148905861a28160858f264408880af016e290c5bb82c714750dc64c883050632305c4aa40f5946e2644057812f0a6203d41ef8007163a0dc452380b7048628e40e8842f147a0a4c56e8443175110be097804500720d047054371816e075451b824314710b1e1468031195d0a5e4d983af0a8628f2121c09f16ad07761da81e11c0e26ca0b1c991016e001c74f82710aba25540b1819f182a) (q (ReplayFast.packedGroup 6 0x6e238801b02ca034465b81630efd05962368c0e82c709546ab887a82c31dfc2368c0f1aad006e238816110aa034423682291bc2336c00d887a82c302fc27b80d110f632ac27e8f2082bb050c23888128287231c0a1828110e9050e0ae880d01a2050c0b0415d841a05720b0cc95118505763e1815d109e07a47338e0f1b3e1caa0aec15d047a034466d81431185057e0f38c9318e615445788343026a32120aec8c71a6621d406885730ef2355c24c8d211185050e23788c6827320b41248894825f315415484330441042e3f484710f82042c3f287e31b9a1f9a085c46f0fd103d66f78e0f17d2100c0b7854e81e705e46af40ed90d211c4434846f10c621344338dcd10c9036e12984aa81af174c00340cf848a229205cc6a90df902de6138746816b1f843a38c2b105102c65e982ef07162f643668d3f0ae902be33b8685015e19fc1b38d7b1aa502be34380af079e02c4340846f0d0602d42608ecf074502d634380af079e13c42378c570ce61a0c3428af7192a19d2058c0af0d0e02c434240af8cee02d433c868506c6359405740b58d0e19dc05a8681157619ea05ac67b016a19dc1e084f108d61a0c05b820b0cf902de21e8752816b19ec33f8cf30ced02c627883cf016211ac34140b198ee0fe421640af8d0611bc34340999f12015c73d40958eba1e441e1839e80fb1adc168865880e31b8c47083cd117501be10687c880db0f24396405b8ece09143b840598916139a01fc3ff070a0efc68b8b031aa613ac277813301420cdc0e78b4b077100be06280c30f4900b61f78acc803708f413f401581de3562005c06b0e0a3132003c8e9000e005443f400784de006c474800b11ca083400387d2803711bc474401591ce13cc6698706801711c4471400791ce21fc6cb81790f16378465b8858800b280401780150016255400d8a3b000a0c14019828b037e0b12002c0150016255400d8a3b000a290420c83f9000e00d401c89b3147a318c075842b18c228dc52384a70c69001e002801514821064050806f147e0cec09a8049132202dc01f8513162a140c598810f022227740178015003628ec520828b000e26cc01684f8800f001c00a800b12aa006c51d803300da067c02580b519f62ed40118405044a08c40b2818b146900fe00d8a3b01ae00ba016c01b1476001463083b51479006e00a800b12aa00145208419014201bc51f833b026a012405b830718c6006c17482e3148628f407589b3146e00d46eb817c80370a7c050836b0b0a14ec0af810f16c100560168a3b000a04d40378a3f132202dc02c801512aa0fec01f4015805e005400d4059803601bc51f802d14762644002833b00b2255400a802f805e28f200ac0071246005202cc2870616305c6db82f0802b2b5400a834719660c8c7578bf8807f0c2c64e401b80de28fc0168a3b000a2644521803f13ba006c0a183f900de248c1d58bd1147a0d1c56a82df052a11141f88e18807f02bc08883e11d923284709402f80b20012016c005005a26cc1da807c805b001456c80eb14860eac03e400580de28fc0028339147a0cf40be401b9322290c1cc806f147e02dc4d980ed015a318c07a8954800b00fc5228005003601c4520401b80b6291c01f80db012a28e40998a4500de28fc0248007003628ec56c80ed02962e343068a3d146a072401c85190a02288c4a28a368037016c523803f148600141728e951479001604a8a3901b6001401781c3146d001601f8a43148a01bc51f8991006a001401c89b3147a006c5208b8d14760e64183802c803700e451e8a4313222e3456a8a3b00360e64305402f812a28e4099806f147e012400385190a22140429a809912aa00bc058810f00da067c5b18a36816304cc0378a3f0092144429a80b7016102660998991016e045c058405b819e25544c88099017228ec04a8a39039e04cc522806f147e01245c68a3d0072144c283805b1775033e05c8a3b007e29140038923019e01c407940cf817228ec04a8a39039e00fc5218a45000e248c5c68a3d0072033c079ca4106922d741908eaf084e0de2067c13300de28fc02480b7000e028420d851b162a158c08781750b1902e604a803f1486264414f8399017200e451e80f30752182a016c06f147e0a1c4c8802d016e0abc2b285690ad6148c17880cf07be043c0888cfb13b903ce14f80f281eb0c2c4a540b9807e290c04a829f01720b9451e80f3947200fc5218a45075228dc13c8b9304e211bc55640b9807e290c04a8a390172036e04f8a36817301bc51f80490266073c1438991073200b405b8515177a159c29a82af060a0c2c4aa8bb7021e02c61218a36812b264401f8a43016228ec1cc8a4500de28fc05b8007012a291c5728b9f12aa0134185894b015e277204ac0b1148a053400380950692300c0378a3f146a28ec0038a3714462ff42aa857d16aa25fa058ca45012a05340038349180628d45118a3702d226440038b4316ce255204ac03f001625545228a4100e2001c0258b9f148e08bc51b407194860ba417387c6807f29140378a3f00e228f401c8339007e025452082e3115628ec51b8a2309de02840378a3f0092058c1b3809d8b1e21142ab4095948a0d24211800706fd00fe522809d00e228f44c88007115602e4520800b12aa00fc04a810f022216344ee8305028e10441ab80da807f) (ReplayFast.packedGroup 6 0x7c09d406780ce00cc6758d61039d019e02f8079081200040248043025208c44b2896b12be11f4274896c8003017c0008079041a07cc11d80fb09ae13340248043008e293c4ab829b1b6a2954512808900ce00cc5c28ceb00ea18c42e181790215022602384cd03e6135c0248a4f053601040cb802280f331c402f407780be17fc03b85fb020617dc5e2860680ef18142ff405f80be01dc0f7808880bf017c0248079017728341388a5a80f3011402489eb0092011c03c8d05149d01e60248a6e80ef017c000804904ca01dc03c85bb0bba09242f881d914c501e603d8077808a179c59d85de80bf017c1fc8001041a022403c80768113179c30785ce80f3017c643804500f617c40ec89e680d70fe46f7405f80d6011c02f8a5480ef16f46f785ba80eb1fe4528405f80be01ac03a80bb08f213342738d0509ba05bc5108a1308362a4a03ac47f08fa017c1a280011dd60ddc1bf808519122a0202fc05f08fa0114021806b128e27ec5fd89f913d2129c3038def0be101ae1ff80ba80bf0114023893d13ca2fec4f0805f099a0834161405f8176105c26e89e2800304ac02280470112000403c810d0bfd000603b808900be019407a806b0c2e017c032810f00ea00040208045008e2f7c247897504a609640ca84c703e607ec0f88e030c623d7c11c89df1dea178c08582ad03aa2e944e98c29127e26a207ac041008a011c5ef848f12ea06540fd8bfb1ebe278411c8b9f13a610644f2408980ee01ac07a81fd0376181c30e80d106c2022411e8249048a179463585f0811301ac0fe805f00ca0114024804713ee27844f981d1060e06441a7814d011106ee0358045008e11040b7829905ae27844f981d11c3a06ea16bc045008e0d945f485e8853301ac14c8365048a17a214cc04513d907f65fd837d1c1905be02280470bce2d0410685ce81fb2f142fb40f5888202ee2ff8045008e043203bc2d709c602ec03b80f901fa017c032816f0902121c0c9860d0f9901ee022804717d101de0cf81fd00ee01e602280470c0a17ec5f485ec80ef01d403b807900f601142ff862501ea03b20fec0bb05ae138c03280fb02de3aa2086cbe901d902ee65b82d700ca02ec26d820d0602043400f8e0500820a642668f13043207f205dc04105ae396403284cd032611fc0118acf0176335a183c045008e2f143038be90be10b5e2668bd68563083415842c788e21802162c4710c750b0e18884e685630c4455840c5818a02ba145ce3505150abe307829685170abc14582810c0a18ba157c28b052b1894149c389008a01241f4428b85160a4c2da8637052a040c30f8bc50c910a5610682950bb10a4e1498297841a1762149c04500860a5c2e48bcd0c460a4c5f542978c6e012402186491786187c02280471a822d042f942958c1e17ca149c29f0092010c02382c90c7a0c4c15c861e8517083418885ae85130e3c1c5838d04a63c54011428781263c92045c04f00a2022c0468b9c84cf3a2c24986c7004502de05b86e284a70084247844b04a50946027825084a7064c128c4831dba121a11fca5914da09c450541e39cea080a0c6cf9f0eb903a60428b2a81af03a406b402f8c9a00bc38780c70df5056e07182d10792260c4d34017802e39920abc3c5152d051e26083a4823f13642344111841a1fc2059c41d077a04ac1d480531e4d02ae055864b0cc6056433540ab82b61db4378400987fe105411f830506ca34d424c849d093e30dc2778ed308420f1c1e2825102ae2f140558377021e08940888057022627e45da89d103c6157c2a98009016606341164111860a2edc4bc40ab860a043c1128c13022210441a783530156044c18a829f154e2edc4b840ab8156047c5da89f7164a27d208fc9cf164a272a055c3af0abe27d405581068223051c0a58111135a00d45a5855f023e002405980571dad04460888b2112f908fe133823f08de35341ff8b050c563394129859918b600fc46e425398b6223436f8aff104908fe13384cd047e1234129810f044a105417e8287163e131426384bf17b22d7c57084a31d8a2fbc1e98f44850f0bf4266848d0886062c26a8f8709920e2c762837f1dd63bba133c23f1a9a08a413382859ae209fe24b8d3484cf0ffc62d8d6b1175094e1ff8d6b047e0ffc6a684eb092e326c71c88bb08d622da121cb3902222baa11fc23f08de0ffc20a88ad0d96275a11fc22f1a9a22a2117c3ff1ad5088610687d6802f007400b8f4116150776352846f0d421a8c0ee8d4d01d9082e23886d083bb082c0ee869e8417082c10680af037e1a94110817908aa0a7c155869d079e0ea2110c1c90d49082e34d81bf04161a7c154820d015e31fc330848f025e1a8a105c1bf0d361a9435183631aca11ac35041e19ece2fc20efc48f025d077623886a4839f083436841c9839213c42668ad2839306fc337846f1b9a19b20dfc0d10d8211c426681bf09e62f5c332820d015e3ca40a141bf8d4e06fc2378c950d7906fe0df8665041a02bc794815c837f1a2c353820d037e1a64122848f015e071672981b4837f123c26685970ae606e411e865115f625dc35c415f849234ec13a81db02bd06f60998242832f112c7684103820627c20c5c4a11d3105f6779875482eb1344782416f888611d20b4c1891581059612284b282bb057400dc01b0285058e43d81d90efd))))) (q (q (q (ReplayFast.packedGroup 6 0x1f240688e35118218540058ce716e222b4365805300ca064c03a8315053e2aac1ba42af984a050a152ce8f11690a760bc8a2c80a3013c0288ba2853707e4781429987f6303420f8b0280f3292c03c8efb12b50a5e6ab849900890a5679e820685270ffc77f428b85b612a20ddcc9318e60d0c12481e704e609d42a88af1013e04d40dd41bd910e06f423788828477028c19a813a837b221c0de823b10e5094e24c84350c222e44231423b9b9a22120dec4711101067609981c3037a14ec0ce4223871a0a720fecc39000d057e25d84cf1a210006000815e813b000404e403f800200fa0fdc001183907c60008b1483d7000469e407f800201fa0f1c0010b1507760008e4c837f00042e041bb800232120cec0010a2d0646000851082df000428a413b80021462007c001001d04a60008b10823b00042c941199afe184a086cfab074903f66fa822881eb342475540db9c5608a2064c4710db9030623888fe81770f2c7a840b188de1f72044c1a3034e289a03cca4b1d8e0694514407781de2bf2021c04300ee1b9a023c1e903c5010e02386e919d60a7c021865d041a02bc21e86ed082a01d43668be1197a0e8436c4043808e1ba421e86ed00861acc77486e701621b3403c86d9037e3dd41b382290952125c04440b18dda010c35980470dd23ba4373807586ca33ac14f85751f1a12a2023c0010dda0834057859b016219740238075040e032406084eb09da05040df8f4909521144255836906ba10e40e1858a80eb0834226819d00861acc65b81dd008e384403a40478162197402386cd091a113410680af092e1bac6b88bb908861b8c1778483031202ec0ce819519fa077205dc6e308a212c47ac83e28163011c366848d089a083405d844317ca19c40ce80b1092e120c0c48b3d035902c602386cd00861acc05884eb07f22f646dd8e350dcd02ee00086ed041a02bc021859b04521bac66d84351aca118c63b8d551c4e12aa058c0010dda011c36680790db208340578383016208a4375861118a2336c21a861b08c605ec15284b703d613fa058c0470d9a01e436c80430d66123425e8ad70dce131413f8089891a35c42408f110dc501e624686ed00861acc2688ad70dce01e43718dbb18ee08a4044838307c60bbc71f8d3481131bb402186b3091a134456b86e70b3e01e46dd8c770452110c3718d071a6a125c662848116d60bbc34b83e70c5633b407786a5047a35e203cc48d05fa0e4c1c58ea11ed23e1a023c047091e19c437680790cba35d4360407980ee08340578047091e11340ce83050dce1a3403c86d9055a01ee740845280f31bb405983f9016236ea03bc0431c6a1aca023c0430d66011c03ac1870d2d011e00086ed00860834057859b008e110c11486eb18ee336c6b28d5501b5011e02381dd065e3842023c20d089a011c65b819c808f08342a880ae8087011c36686ed00861a9465b86711b1e06fa033c48f00b309140e24047808e010c0ee40478dda016424680470dc6019c36c807500ee2f943384077981208f411c823501de131c7d18bbe80eb0164106859f0312065433881d9035230240ce823d19d60af415a810480cf019c74786e880cf12345e4826f09ee019c33881d9041a11340ce84d100b21234057859f0aa21a5c03a819b1b7e3d042148d47159501d60f98d2680cf345402cc20d015e197437680590dd203cc033405980b23a3c36c40598cba083405780590dd234a40334059841a02bc06585d0808f083405780470dd21bb402c865d01e619c40218cb70d49016602386e900861a94106826f0882040c0ce86cd165e1b02023c26f099e011c27b8058808f010c35286ed008e0764033ccb70ce1011e02380430d4a133c2cf848b00ce0e446754067808e010c35284b51919012611e8222808f1bb402386cd08da08a47ae81be808f083405780470db239d42e8404785722faa022c46d0451010e10680af0086399c32e4043848a083475280ae80831f3c38480570eb900061458001009216f40208043008e08342e782c9058d00060248067000208342db400180ce012400080451782170a022c0670092171c03380010092011402180770b2a054403a407780ce01240208e370b7211bc64a859880eb030c08c406780ce0104021804717ce0b241624067841a2f9c2ea405f9a52050a000c28b0002169402485a117ce16c2024c04900ce017c14a40679cc20102024c05f00020114024806717aa16aa033cbc100be0a2c022804917aa17ea02fc0010516019c02f85a50c0e01d46a080090bcd01d602f828b0c0e03f4033405f80ce2f0403380010092010c02f8d410b522f0c2d84067891e0104266828b00ce25dc2ff4067996e123c020800100f6168c07684f109a617340228043179a2fcc2f5405f80020a2c02280470b462fa42d2404180be0a2c30480010b6a0114021811d1782054431b859d1892188c5e682968003000402085c9051618240218047179e1922020c04105161104000805f852618ba020c0010be60abc000c28b0562000403c8077052617842378599192a18b2000c07900be133426b81f3000201040338089053601d2044c00100be02241188077009202ec5374089808a01244f58067099a017c0f984d70536010403c800100eb11fc1ca8d3880cf37e402f404180be00040cd81f309ae133402080671c36) (ReplayFast.packedGroup 6 0x2244414824915f623ea0c0c1090e8a08343808711016a000438e4109830204241198746821308f40c080b50e3a07e40848c090de90426013826104be08f405a85ad03e62f7c0848acd0022007c3648cdb0e85060601381f9016a07cc0c08199112217f43b58233047a097c1308bdf02122b34008801f0d92336c446419983e6066447d84d7158e009c0fc819903021e4c31380b503e608f412f826117be04245668011003e1b2466d88f6833307e40c08198846707cc11b8cfb09ae08720ccc15903321e6c26b8275047a308a0c0c0b5041a06040858d430f65060605a82331b3206046a18f731ad223d2119c8911a8623ea0fcc0b5111e23e43a281591d6635bc005419982b22db42b9418188e2222a0b1c02715a502d614080b4827f11c40e740b78186031c39a40b59c6a1d1c05a886111f6002448240b5816e18e405a40b78f3608343f080b5016e02fc48040b782f2184459a82291e72218205ac20d05021f8441480b51202352414080b7027e1d1c7cc88fb1bfe353400484eb045238ac430415f841a1f8409dcd990f3502de140820d0fc21d1c09d88e0816b0a0410687e11052079c05b800b050211b411480b511a608343f0874702be23ec59488e101963e020afcf75027d02d614080b501a223ea05ac2810e8e04fc0af879b041a02d4021816311c23d4c0054163860a05120afc26d05021d1c10687e102be032c74788e082bf0a04414820d18521f8209fc281120904ee6718828820738b443040db998e002a068cfa50015028e62187d080df112c00e819b03f20a6c7518d12804f01bc068892d124a009c499800b0146133c26684d102760d1c4938921000a260457382d91b0a117449582831cfa0cf455f8545060a15dc17883df124a028c1de84e1123e10b40f5812d0825034600580a305ce0ba4494813b124d028e051892f01d60342051c92f014601be013806e8147028c26784cd09a2139465a8b8d15ce002c2118325157e249a051c4cf099a11cc22e8027124224cc48e8931124a00141a1813f03d6247a037c4b9099a057a013c06f004e028c74a8928814724b4266800b09a20b9c05140278152009a051c3d7125d01be005892500de24b405184cf099a11cc22e8465000a248449481c10306059c19982e7123604a44978c6301d6247c098891c80df0d2c0548925099e1334005837b020611cc490892908ba00140c1891b01b6318c172892f084603ac037416185d2002a0a1c2e7001504ee26884cf0582139458c832a823335941144103899e133457440db924e0c8448d40d1899a0f6a037c931076a2472005c06f00160584558406f841a034403781030f8901be068810300de002c06d88770232311c0c340db81b6050c03780d102c6040c42881f30276366459f877b047a2f1a0b1cce50277034408188bc8233002c0688f1d00de046410780d1020622c4637803e8233002c10680d108de1f12037c10301a2203c0378877041a06ec3e240d1823201bc0688499027608343d88c9509da1e8c11e857318d9046608c80d1093204ec0cf86111aca13b4275817702823ddc25580370396071411d80011626060209dc0db028609642df8233033208540688163093212ac66d8ed503b6094c1268b130275085621a84b7042a0ec4639425982863554119c199041a1d5c7b980d08333002c0cc84f319a603420e2c49909da12a427581411eee12ac0e581dc83331da406d8143041a3c7a0b1c4350932118419f8c7682c30344106816109c6002c2668b6e82c305846c887b102c60764247875682c7123c0b087571b221ec412c8da502c21d5c3dd8163038a07cc00584d7099a08d411b8189033211dc077823307063dbc37f8c8d07ca1efa12ccd9102c21ec412c84e91aad09660b08d9118121ec20e2cd9102c21ec4247875719ea30220b1c48f1b22058410687b10f561d5c1228c0901a1058608c8d9102c2058c246887082c703440b0848f02c612343b941639aae058424c848d001611bc454416181a236440ff848f02c2058c00081c50ebe360c6048ac1040208f42bd8528838b002c2378d990ef630cc0058777199a1dd20b1c48f1b2236643b4416186ca123c00584a9093236646ce415d84922be208cc0db0285040e237800a81b711c4005406f8502002a02fc1190215006e573854b0886392a005c06f001621ec068861500361cb402f848f0002204c0dc815c80033254000405f8016034406d81430efe058c0bc805e81b7002c06d84930206057642a8cab0389040e00d872d04b2036e005887b02c2034202fc0d1001621ec59a8c09035214ac42a401b8036002c733887a8037215400d8cb70efd006e00d800b10f60344079815c8037002c068887b0036058c69d401b83ce002c61088b510f609246158afb008623041e881950036002c43d8afb1182138c79a401b801621ec0688c95192608a424b8df4801708343e4800b0e5a036c3bf8103116a017c22680cb1852006c409410381a2040c0a18e8f1c6a22b403a88c0820708343e480db1b321dfa06dc0db1c6a230206dc00b0e5a03441ff800910aa353406d84ea8017040c0a1800b10aa08343e48255102632dc7964103801621540688e351182122c21e8075115a040c45d840f0549002e10687c91c6a002c15780d1118202fc4098075115a3cdc3cf88ba855f0abc3bf400b841a)) (q (ReplayFast.packedGroup 6 0x85648580b11b8601c2058c0a710d6242c058874f0012245a053c015113e08541c2838911da01c4053822a842b005444f8255106e08dc038821512160ffc2758497041a1fac1158c81096d08de2008015113e0f8c27584ef05de125c11e8afd01de08dc263827b090101de03b8124838f05440618618802b00547ad84ef002a071c038823d049220dc48b8d211a9608a20e3c01500e209bc0e3422b91ae0854068890a842b005444f820d0fd608546148255106d07f67c0800a802b02c43a78239002a0544374820d0fd608540fe88ed020633420fecc49047100560fe822b047202c43a78215185220dc00a8274842b02c410a423984de02c44858f7f1a2e0ef45f78d1c845721ac058874f041a399c3f540b1847202c444f8245041a3a943f540b1841a08ac11d883701622b443f589f110d618fc17e8c3d174606247c38eb1170108ee11580b113e21e7c435422b89ea0424058c98b17ca08343f588d7047608ac064890b122e09e46c8823d167202c407780531f2a0fda11dc0c91216235c48b8365071634746a9422b845621aa11ccc7110d508ce71a889e845718fc07f8195088208e46ed8ee704ad08563a780c301961ba462488ec83fb08343f541c987aa0f3c0e4865683db04cc2ae4027804e3b0a0efc0271e0106de0138de48333009c5794171804e05c20aec0270521055e01384468277009c2134127804e132a08ecdbf021504367b08f648203009c56b40bd87a238bc09589891832316477284c51db600cc5ae8125090e0974215819b017903260138ddc8177101c08083f280e3043423880bb00e2223c05d807111160434060846f111903066e6800a81770a040864071841a01c2058c127045606da038c0bb021a02c405d80710f4e1f7c66d810d09ae02ec11e824518461eb2038c20d01761f7c0388dc70eb501c610680bb00e21eb43ef819f192a07b2038c20f04de01c406084c71796125c64940c1832a123c11a8d371a12075424240719a2a01c205dc0bb0292032205dc10d018204ec71b811d0192002c08688f908123acc1e28a9707a602ec46f411d818204ec0648157023a07640868e37001605740cc8aef1b9204320ccc07105520aac4668be50f11057624c8c51055607f20abc10d1c6e0f4c6b08409053e11bc0058c5111ee3ad40ab411d84ee09cc25784ab0142092c1268499093a0474002413b8182209c0868dc502763534410413b821a171423783f9104e31dc41240c98276032400088fe8193043423881de818306640868233018203240ef846b0429032606481e702b9085610a8826846736640cc42159ee620920efc0c1104506660cc81ff021a082c0cc81df019209bc4108dab0429077e61a80c88333077c08684f103321e5c3cc800b004e126461f8b6f0f0108560f38af883bf009c08684f117ad032608680c903be366433441df80e2067c0ef8be50d89077e0ef866883f330fc00541df821a398436d86e106ca06e66b6800a818304ec03880c10f2a06e442e81c5848a3a920dcc0710c5206e20ccc46f021904ee238810c81830434060810d08e20764005810d08de23f424c82d114c2304452c410d801606644808905021a234c0ef820d0fc2066409d890083770aa40054199920a0434469815b80160d8c2368118821b0434480843d0922056c22d418188da057e0058f750451056e08689010572238414f812195de002a086c07117ca057a07ec497093203f2084c02716dd02d6153800a80e301c405a8747021a399c43089050212240465b82970f35046e1b1800a821301c405a8747021a399c430890501e606ea038c15b016a01c40848e370236209c38884f1021a11c441180f30016377c090876082b702d403881091c6e046c41384f103b21d84238882308de002c4128cc70243058c40a411b821201c408681e702361d1461088df1cde1304718411b816a0004086c20d00e204243f08e370301040e1e0800a816b02d410687b300e2042444883d5033101c60388043019201c4370820d016a01c405786ab02060004347410380e204240218ccd00e21b3c32a820d015e347c05bc2ab0015028e1e8810c80e301c40054015802a046a038c0a300e202dc0ad8cb7020501c60518071120202dc0ad80c3191e1e6a038c0b5014602dc448815102b6030c0388e8f11a62bac430812100ae06ee65b879a82b7083405187e080e3028c10687e101c602dc1068eb9014601c466888e0816f1d1c051c0b701460f24084846f133e1d0c1688a868147042405b80a308de3754061847102b630ac4128dcd104d056e0ad88fc833311bc05a888d0bf20424278847118ae223c44588011a46071205bc109016e0f3c0cc81510e6a11c455d8740833302d4238846f111e222c6e6888c816f028c08483cf016e261a051c20d02121c040cc83cf014506660cc8dd50211066610681818f4e02d43d987df08de32543ee4149842a06ea084c1090302066442f80b5111e05243a24199816a04240cc81811086002438e4199821206040cc8715048a02d4149840914ea002c5838b7f06ce31d20ccc15904ea002c1b3828a8303083408580b5021203b44448e670e7d04260c0810911f202d4444820d0002042a0c0c1810212066405a81f9111e11bc6a6888c821306040848821016a20044138d43196e1d820fcc159189506660c08109016a) (q (ReplayFast.packedGroup 6 0x434059422d82e6354a112c73d055a1cca0fbc8d101961cca0f7c7a105261e720f2c20d0f5231cc3dc41d78f720bfc5a9807081ef083407b410f9c6a01dc43788a5024a03bc0678b79107a33540f787f080e71e8446d8057021e07fc66c820711e63adc4c4807312a106960d280151b321e820d2c7a103ca1d5403b81d710de014c59a81a51b1a2d020f2c7a1021e3c6446d80570d960ddc4b341df984a00520ebc91111b605cc76f831482ff21bc0be80cf1c5e342c11c415f8fe21d740af8b1b0f71057e3f880f102160a140af87da81ff089411c84d902fe03fc3e7417f888612340e5803303bd03fe3f882390886136409381e501fe075c0ee83f901de08b40c48c3109d503fe2ed8225006603fc00a83050472110c26c812703ee055c177811b037609841d38e03025503fe11c815709b2110c2458ea703be05d47a140fb82fe38440c480fc80ef01842458010808b1c5c065885a80470a94085401181fe0044022812501de0b1a008c01100c20ae422b845a802303fc0308c191882004409280fb087a008a008c011057e10fc22d406180c20a6c200807680c30bd40308f5481ef36fc3f84061824a03dc60c84731356018409542a5854a1fc2142c20d05090bd607f83011b620bd2180c20d1c6a03fc174801503ca07cc6858d2505ff1ea412487b885db0bb421642fd9aae05a424c822885f3348417c40238046066c7af848706a23c2a17cc28d0fe10bd66d980fe85e308343dc42ed88622eaa174ccb705d21dc43d080ff1a16358c11e824909321d8c690822885d338d417442eb9b4e0052174ccb7131632dc3d0879d01fe04941fe80fb1a9e13ac114849708862b440344101841a1d72022ccb70f2208343ed88f305d208a41758101037a0764022801502f2154440f81f30c8232dc6048790808b0114174ccb70f2223cc24c82e90202355c0de42eb888603fc00383fd075a03fc562800685d3001c6a780fe85cf125c24c82ef017503fe07f812480eb20f44188075102d0a6e60c80ff0472077414d8de302ea386a172c04b1e990b8e1068032859f03fc799427f8886244416782ef04fe1202031c0630d750b6e3f8811b0f9d0b5e4b38a5d034e28ba168c9bd01ca283a167cac512210986167830f04c10b3e03d87cf0eba190c38442cd920e34bc44d42cb84d634241bf42c984720e9212cc20d04b20b0e3e78d990f0d06ae1ff825d19dd044e11c81d681e31234080407180661d743f88c0900661d743f881d900e201040d58189047a091412487af0c661ea2038c7f100661d740ec82c301de1c2403880f10f5e0b2424680fd031206ac0898ca88593324c3d481f317b63022161c0330eba1fc41618d57058b1fc424b84990452072c74b42c38fe200cc3ae81d905862d1c3d742c385861fc4162870902a202bc2ed82c70fb601bc0d042c788023032162c03319521d72161c11102161c240198d430eb901c60e58070857b3144114400b85d6002a15bc2ed00150ad6166800a85630b2c00542af859e002a155c2e300150aa61ae800a85430a84005429386ce002a148c2e500150a1e168800a84bb0f1400542238796002a038c3f500e107761fb807083970bf4038419385fe01c207cc0f900e105d6180807081ff03fc038412f891a0a1a059c2b7044502660cf809880d3014470b4063889a1b0a019c7f100c6072c00a848f03ba02cc221800b025e1f3c0c98d4105fa0be425487af06b238441c0832900d21ea401981748167018c00a819f0bae08a421a84991aca118c63b84ed016612aa0eec1cb03ba064c5a641dd891e018c00a87cf025e002a0e5c1dd00e2123c0e5849904522ee41778d0c83bb125c0e5cd6300e1064e24b84991ae208a2059c1cb02820a440ee406380c6124c66040638f5e018c6fd82a90fe1018e05980630f9e1fc43ed8d5d021502ce03187cf0326042c3f8836504ba0ffc059425d8326042c3f887af00121c220c9c2930bb609747a784fd087a2dc40c987cd084a37b212ec4931cd61ebc03187cf0fe2176c00583630e1210f474482ab04ba38cc3f942ab8f723a4402142938fe201c4149810b0f5e0324154c7b91bc2011213ec43b09b208da031cbe50e12176c3f8827d0f5e018c004810a80c72f942ed827d0f5e10f46708dfb00c61ee42c4807080c7123417e8b1f05f23b64031428582160ffc3f8810b18ee08a4221828500e20e2c7c342859b36002a0afc48d02be01c41fe8ccf1611057e142815e854f042c11787f0854b0d943e742939a6a3e345624291847a091464987af0ae61ea2146cf730451068e717804282d305e46ab849702d237d20d0c3d11e8102260d1808912b206844ae40898112293205dcbb90451018e05d80630045016602c871685171be40ac87708513002c37987f5194e1d6213dc28d1ce1068e5138953034628aa136c3d1008509863e781790f0d096662a800a84af07646ef800a84a711b400a42519b320052120c3c9001508be117800a84773d4400542318462341211cc38b00e108de0f98126833b027c0ce423388860144042808f031e1ff2115c38b071a13142478251051108565f5807080d312541948069064902ee0c98ebe80c7004424a82fd1dee02ec1b9806305e9075e1f88070817b332403840b183ae0902053c44d0179005605380150465029e053886b016201c410a8c5b0e9d) (ReplayFast.packedGroup 6 0xabc158824d10de014e6cb817702f6049474381e280a3342c0088b5300a900fe71a80bb00a200fc0298cff1061014e20080bf05263cdc41e4051807e1004028886f01da0a4c05f403f807e0044064805301e102ce11c80cc80a700fc12980510176036405986cb03760c540298ce681b300fc00880c983160192028ccb700a101fe0dc891080a300fc106805101fa094a028c0510986083413780c9002a2cfc69a825d1a2e06e411e813303de0a4c11a86471b9e062403f81a880a300fc078801100ee250407d82bb088601bc02880d881f700441d38215070603ea07ec01102161e740bc8c7f08a20a7c25883a7042a03ee264840119f103c606480bb01e21b2c0dc40f1841a0054696810a81b32b2c6b981268177095405d848f007e11b400a820d01b21fc46e78b3510dd0366106803f08da005406c822f0215036611780ed184a1e7205fc25d083902ee05d86cb007e004405f823901b203360898c4501990366008803f017602fc06484d9030e036471280f11afa02f2078c239020e0e9c159812a817f02ec1bb80be819311b401f404d847206dc0268e1f017902fe20080d5152502ee01f846d030a00fc04080bb01b2062c11986f68177005405d879d03de06e205dc20d1b320a9a059c8d5102e3b4c42b40b18372235204cc2391b7902560d287f080cb08e40e580cd00a900fe01f80111d1e11ca02ac1cb022500fe008803f05ba01540a2806480f71e8446d80570ea901963658377007e0b741148287150901561148e3507ba2a641bb86cb050e2ada01fc011007e0154059847280ab3d942394047853e0af201fce3502ea0354200834d04520a1c544402387fe1e72008c0550022083471a803f0fb6042c60d807707fe356c38484eb00460a641624011807e08343ed8385008e1ebc008801502be1f3c0818d188023083401f87af0022015405f848b01f61ea2023c03f05c5011624b8499017500fe032803f012a011c07680450c42216a01fc055007e18e404a806500f6001c3a68ce3106101ee01f8011032a123c07e8d34807f00fc04a807b0f3900fe01f8179002a026404a806519d60a7c1804099812a00440c08006807f02c404a80650022015401f80070e7a353469a8229092e3ce4221881f03ce081404c8e9705de2b140e5409980ca02540ff8011013207dc5e18703035900fe0328cd9012a1d346d18551007d02c6023809501da216c03280450c41025671a8054808f07a4023820300ca015471a8e78808f01940ff804701c6019417a801100121cf203dc06503fe1e441e1862080cb01ec65b806500aa03240768c7d04f1019603d8be500f6004402a80c900ca00540cf826f012a0dd416086cb06ee12bc0bb8a19013e1534674827880cb0154064801117ca30ec0328ceb050a2fd47c5407b80aa01ec77480b1002201ec02a848b017e03c4149810f044633ac14f82b6821f004407d881e81e303ec41840b1802201dc42d80ed04460a4c6fb841c80f7025402a8e3500c200540bc87670f2203c43ce401180f6043c00880b1122223cc310820905e505966e78b34821f23cc43780b1122208343f880f1985a0bd2058c07b01e2015203dc07b00aa032448880b1017e32dc41e8ed310dd02c602a88f311b601ec06482eb122101ee47988db041a1fc405a807b10de07a405880151b9e0802058c8f311b608343f880b500f621bc02a80bf107a093c181407b80ee347c3aa4059841a373a02ac0b100aa23cc0888cdd03f9015602a80590ee205940588723037a347c694829f19d6005202cc16503fe02c402a86ef15d632dc42540558162059402c8055196e0ae202ac059021e02c40b28169002a015466c807b091a08920b4c48b00ab02c402c8165021e336410385b30df2031c6548ac1058e07646048133031206bc125829501fa01540f8835b095902566cb801480b3043c058816503fe016404a801502f20f0c0fe40958162059402c81ff19d60a7c14b809480b305940588cb7091e01640b2810f01960e7c14f8ceb057d043e087816501621cf465b879101e605a2087c16503fe043c42d416585e20834058807107f200cc3ae8c7718e608a43d48c09163608f469087ae82ab0834038412583b6055413b410f837a02c439e8e670fb502c6106816505d202c43b3875d00b63a92058c0b102ca0ba4087812510b606d4114811b016a040c15241b584a6040c68d41258066071409240b1824a059417480b10f9e071442b412582ca0ba43b8884b041a1ee4247812501de2d040c481b482cb01dc0b280b110fa043c178815b90962cd40bc815b002905a614b801482cb01dc08780b103b209cc122825710ad02c60878169041a2f9405887b916361d72058c1690536059459a8ceb053e2bac015844d03d22f9408780b11636385457640b18ee202c42a0822682cb05a45f2848d002a0c1c0bc87910ee2059405b844e860f2cd40b4429b97ca05a408781bd16361e420b4c20d021e2f9400887670022212c3d7828d091a05a2008c48d0021043e08888a500ee21bc067830711b6043c14d430790de07a45f28227166a34043d0416982d2094a180cd1f1efa2bb217aced3007d0b1e6378d2f007d0afe05b801485732cd40228206855b072c45741f791a230bc0fb8b02854b0a1c005429b91e63bc405a8aec850b1b2c254426181de0fe405e410d82ea)))) (q (q (ReplayFast.packedGroup 6 0x3a9c02681d700fe000403a40438046359404a400b804601dc0228043001501163b3885704ae21ba021c01519aa0044077806b0179008e00a8009002208e45f1401588020e241f18d6305de3e2c004c043002a00240118047091e3144114804504fd011e0218cb70046011c02980150376162442b4043841a011c00480230802035400a82c30376036c22a83770d96373c5248315030612ba011c009008e00540088239004632dc10682c301a201a40854023841a010c0088239002a008c3d78dbf0ecd008e021801104720e9c14f80470012014c00a8455048a13bc36580591592008a021c009008e005400886cb016206ec06d830f04520bbc24780b2801300440048cb700c2083402d83d100aa1d747cf804280b7011c00a801100aa1e843c3875d0df2010c08d81bb04b20c5416484b1022a36b202ac04700a6005403980ba8087011c00a878703762fb2004c20d00aa014c00a804300b6091400480bb017e1be2021c053008e002e3ae82db15921fc2004c05500a6011c02d80090f0e2c6c46d4009802a059400a81bb0022029c021800902360904005405b808e00543b38857037631fa02ac04700120054008803300aa3164021806510ae016c437406580660714029405b848206ec02d405580a6019c0298047002a399c42b886f0376046c254830f091e0b9a029c03f00a632dc425820d0f720154391804700a221f202ac03f0022014c02a8c5900860054023887d001206ec12088a500b7046c0054055807e011c43e80d11131014e00a803f01e61dc2023c009007e011c02a805315860eda029c05300b601b403286f880db014c023806503561e72032c20d04a2019202ac20d0022015465b80650472011c00a806900da01c612e8d1680db0054008805b008e08e401f8055196e01940348dbf051501a60088dbf0f390196023805b007e042c38481ab0f710156008804700ca014e01f804709ee13ec008404780a6016c0238cb7092a01b4022c38908020f8c17780451ac5014e008805507f231ec0238cb7002201a4770820d00a608e40e581dc80a7016c0238cb700660224033805b008e32dc1fc806d0112049402982a900e206245b24089807e1c8c62d884a80e3011c65b805b002a00cc004807107120edc57e8241029213bc12583ba80e300fc3918cfd1095014e0238cb700b601b40348053171612540cf8415001212bc09d8a1d15462adc12081ec80db00fc0bf801080d3011c008842509f5014e4a08010808f0834008800900da0f447278099008e013c025808d05b20222023c01100da068400e801301320f4402d803f01921ee4038805301b20fe406684eb008e125c26280688193094404cc01100da0f443ae85cb034200740098011007e1dc402d86f9002a05243b18e670ece011c26282391ac6125c0344047802200541d18157008d01b602d803f00220024021806d0df21d743b8818d0482080c49c8c8b076e0982036c03f0086016c00a806d0e461ee40bc8f2e80db0054021805b00220024078870900da05e41db809880b7018402d80c9041a03da064c05b05c5019602a806506ae04ba02dc05b01922f940ef82450f4213b424680451a16072a064cbe500c21d9c030805b002a21bc24682fc80b7018401f884b002a2f9461287708013034c004806101ba016c06440dd807e202c277405b81a6016c275849701d9034e02d800900220fe42008113017a03e40c98ce716e2063c17240c9850e08a202dc0150192366401f800900c20324008805b0ece13bc1fc84011c7a02f2064c0c9041a00cc3ae40c9841a00fc0048061002200543d787b9048a03ec68580c9014e0a1c11480ff0f9e00540dd8043001201843d7803f0f72091413287a914d6034c73280dd136d03ee0cf800900c203de0af87ae8193002403087af007e1ee4122801101920052029c03f03ad014601f801118b608e41d280cf077a08b444c400980a232dc00a8009041a00cc0338e6710de05243fd805309da336c24b822901db123c08f4053802a0494125824d00a61174002816d055e04a2033ccb700ce1c5a004c03f196e004439188a51096316c004823911320b8c067c01103d2080c06181a280a3014400a803f019e03b403980f3841a36643dc4073841a00540398d990e1101ce00a80f702f203cc03981a481ef091401f823d05fe0be43d740f182a232a40e387f081db00fc067823d002a1dc402d87a10df2092c12682490ec608343ae8d2100a700e411482d505a6014a06cc0150022342c277823907f236fc0aa40cf807e005400880bb0ee21be46858b3f1d7a08e40d1879c817700440678d0b0175033e01f80111812342c11c8dbf05e102ee11c80f680a302ec02840c99a162cfc11c811c817703241558333017600e42468015007e113c21b80d90ee21e8437c824b049a033a06cc01518a208a422a803f1b32016410682ff0f72272408f40cd807e08343dc82450f5d032605d801501921e846cc81108193005405d803f01920a8401c80cd0ee21be4125824d055e033e0298100819b00fc00a8d6509523664114849709d2123408f81e481930054227845500b212c424684a909d2011417783e3039502ee05d8050817f090c13a40bb8176004401f820d0066091439180cf001222645758c5b018608e40d140bb807e32dc10680330072005442587170496) (q (ReplayFast.packedGroup 6 0x25bc01c8333022e0672037c06f154a2aa41558aa080df01bc5518291153d01be0b0814315390076054800f016600b405280870106008400e803f002239c409582e1065a041c03780c8819f00fc738402d805a0b22064c72902e60a4c398402d807e00b2037c3eb126e050c397402d87522dec24680130032007404380a907522dec052832916d203440418baf010a0e94095806f005a004474d402d819e020c0168021010e0b64052801d08fa03244c280e101f6096a080c01d0032004c5b4819b090500ce01982ca817300cc05c40ff80660b3207ec033051103ee019870a81f300cc42440f780662c1a07ac033046103ce01980f48013082c00440f1806604e2077c28f001103b6666800881cf375400440dd8066342206dc0330d510366019864481af31e400440d39b260022068ce5f0011033e0198b7e819b00cc13540c99a1e0022061cc57001102fe2e28008817b00cc58040bb87aa0022059c4f1001102c626b8008815b00cc44a40ab8066180a053c0330379028e0198720813f00cc134409d8066227204cc033112502560198262811f00cc358408980661ab203fc0330f6901ee01987b680ef00cc35740758066226a039c033114101c6019880680db00cc404406b89be0022034c0330edd019e019889680cb1374004405b87a6002202cc3cf00110106000873a806300cc1328d090bdd00ae24682ac803f00cc12e88971126325c44a400f8012007c00780eb137a26740568a2f0056283c0988031151a00140b3803714ba070404f846f108e2a146088b9305ba2a5455e828303c500c6007801f15ce2a14517800502ce004452e80eb137a283c098809f03f62a54742847d14e23bb4528401f801211bc0198031000a28bc020820f05be0b740488d09003e038410840418062010402d8a95039a326416f809114ba0164001896680b70d5425240598096003c01e834d05ba392c662801b091206c4151404181260b7a018c00915222a141488a7b14ba01042388edb000a28bc546803100b22e4402d8a7103aa074454a8a5108be201202cc009150a2a442388a2f052229ec76d8a8d0062023c0028167002e29741078a0f01c2027c00289bd042204c40ea81fb152900c6018820f152229740028a0f00b20ebc4de40598066027c19c8167038200e46618a7100b2027463284a8806300cc0048a91052229ec52e8005038200c45c8854700b629c45078e5f013e0ebc5d989bd025a04d466182691526135c0f9806181aa0b240ae405b8382016404f8a0e80b3151c5d98133141d010677e896714ba00e451782d7000a07040b381830006326463282d5152a01040e981d514a229c40b5824716590106019820f000a07042528bf71a122a4c5388141162e09c4507400f801e2a440088041150a0a4453d8c631976259c23d8a5d000a28bc7c78a94808300444c1400f9e5600440208a7b001e2674106807d1ba22a12020c059001e2674020820d0066002432d80af0d5211c423780630fee355c0e4405987b2003e004801100b22a1401c83cf133a318c4b38471145e29745078025039e00146568e5d02ce060c28489bd056a02b4007405980122b9c1e780411726365454940418082002402c820d01c626747038c630246196c237874a80b300240718059079e04fc72e4059941e2a44073899c80af37446bb40558ffe0022000c00900a611c42378001103a206c060881880030024029820d08e211bc02a800111d600cc0a481bc800300cc0048053041a11bc0008055806606f43d287d9192a1f5a000c0010379014e004820d00aa13c4238846f00a61f6447588ef1aaa036c3c78163119d014e019800900aa083471b846f08e206f402b80530faa03043eb40578da6030436a4055806606f4003815900e2001a029c0c302a2261a028c3bd0475013605b8c50808f0a1c64f40458526354a021c10b105e348c484404185a2267201fc471001100ce140800880470024140820d142202ac0ec802300661ab4085820b018630a440140338012008c0198281041a054c057820b0d12079c10181e1059100ce0048281041a06f41c2803302a60e74057403380120a0410686ad0216035c105880280470024140871f041a1bf4327820b0e1a2bd4004828105921c6c6144015847e0a446f3401188de0022005ce6100130834008801500160024011822b1c5e3caa004c0110012002c21e8e89002a01046208033014600741334033801211b401f800b196e05f41148499008600cc2764043801612640118cb703f2215a019c023001600cc01f824510fa014439140419d16002200ac03f09ee002c27e80088017083401f800b002a008c43e4015801600fc3b880150e4622943dc803f00ee056a00ac03f114a002408d8edf0c85002e00880150472002c0218041008a046c3d0875501e2068a022c00b004600240218011002a08e402082db0f0e236c39980cf0002215c40b827d0519010601180090086004400a8239009a01043c387cf11b6033c0008857095a302440b827d09d21afa020c04d004600240218011002a08e4005804500f6015c0238040809b002c37c8ac90ea9011600480430022005411c80450eba1e84023c0cf00021d9c3b1827d023101160218011002a08e418a829f074603c4136404380461b2c0118011002a08e4005803f0012010c114843b021a) (ReplayFast.packedGroup 6 0x300200ac007041e26e44cc89610a4e2822009c03f039e001e00380130005002600482de802703ac72e4009810e024400d4007807e0024003801100060ef40098015002e08ec00e8c95121100560098003077a0ffc023801f1a5e20ca009c003077a004c022823b0139004e00f8098800f004c00480a7000e000c1de83ff008a31cc40e401380220024001820d00b60054057801300ca00a401280ff1b320082012c029004a34bc64a86e480531a543498d4d0d21009603b808f1a9a022200ac00300b6002400a8ad9042a0354012840114250096001805b002a002456c821501aa009420089c0804b0024001805b002a2b6410a80d501ca10044d04015801e0044001805b1306318c0028efd004a009c0148015140a28244a489fd19763e3c23d8a148053000c02d8c63137224ec4da89b119763e3c23d89c2802b003c19980e5133204c4001805b130632ec4c9898f002a11ec0668a7703d5009e4dd8a0b01ca266a012c037055626ec505896314b228b4098830d005207040d3855905521c4a010c1630cd9007e0288002803b08ec41540198f060a4c3c240138006016c1bb86b5001d002600880030176260c00180bb00b208340048019002601f4004800300b202ec20a89bb18c629b44b180cd004a007450580e5022e04c432980b51731006600980030176265c4bd80dd05be266c4c3813118c624d44c78993000a026c5ba816703f6268a009c20d0006016400480bb002625ec00acc63126a263c4c98b5b0009004e017824901b602e406280a68013000c05d8f2a8007004c001800f0012039c7758bad072e00541118f0c802b0054001800f0022260400480e7121a0a1c04a8a86802b000c007800901ce3bac5d6803f0022004c1cb8015012a2a5c1ff80178476241a00ac0031ac9004e001800f0012039c7758bad0026025478680068027002407380c30006003c1bb84e301023bac0588f41002607d41bf821b01260d2c080809e80130054001800f0022005c7758bad001202b412e8f0c8013000c0078017002a00444c08009007e0a1c24c80a906fe0d2c00f8ab8802f0024001800f016601ac26084bf002e39a402a814d02963b8c00a8003001e00fc0088071091a307c0778e410746040c0534017802a000c0078011130200fc106802101ae034c06f80a71616038c0818385003201d403f80ab002e13bc05b839d09d6299450d8aaf0682067200cc0150042035c05381030006003c0088981003100860138003001e02a4059806b097e00540088071002e008406e834908cd009e7718008804302cc1bd82ed0055005e1fc8054802b00540668003001e037401980b300d60dec02a801116ea12fc17d8c00802b000c00780a9002e2b841a4837b0022260400a8021063e04ea010ca6b14ae09c450440178006003c0088981047e379c02a825d07560a1c07884ee8013000c0078017006600240138021012a09245394027804200fc00888351072013440e40218006003c00b8eeb0066002400880570e6e009c41c8021105d009e001800f1dd62eb4124825a8043097400cc287150d005e059806b09820e940088017041a1fb401f89130006003c4778103016e29f41d082c1064204ac3a84017850e000c00780111302005c00c80b300d6130c0048a870206090402086d7017e0924536814d0061006640e828702062a1a00bc0b3028e01aa004c003001e00440398009016601ac4c084c1050e2a1c08183a5014d0026036801100e6000c00780331dd6019c0048057175a0a1c7ab400980ce000c0078377002201cc01f809d041a01ec0538d55044602dc1d0806914e60e6c05180f9070e0b3a001c00306b200fc008820d001203446e88019002e050c20d8a59000a00dc00f823f01e62a2409a802101ba2dd45454021894e010c0df4017802200246e880190142000c1ac803f150e00e41998a5f1462053c00b802116ea21045398de714a604cc587402181220d5c0708c91152d00260018011001229f41558a8705be2e4c1aa80dd1bf90026001801102c2050c53c82df01ba0082001c0110162000c0048161028629e416f80270126024401081f3013d00260018009002200f406184e314fa0aac54382df069a392c04680910a95000e0088005006e02c40048e25007600fc06184e3041e374400c80a1005a0ccc0a18a5f146207045c885470006022c5b4816f12d204d476d8c1f152d00b6050803701ce02c41078a59145a07045c885470006258c76d8a83066205bc0998135026229b454489bb042e0182004c0e7041a0022011c0b502e6001a010c14314f20d541a98a7e803b32ec53c4013802602c403581970039006650881431415004e054800f010639cc00980211569004e00980a9003203340374019804200b40674013804200b4009801902c2050c0678a16803300b40528097143e281c4d7894f00720aac19981c3027a286c0c88d870a0a0c1402e89fe802700b4009820d010a08f405480210032034407e8e8d012a0364149810b000e00d407180c70046265201ac0a50152021401080d1047a03f40168095006a0aac06780fa81b300f406c4035939a25cc4d38a67006a039408b8271033a028c1af874881fb008400c801302090256081825d000d02160418085012a00b40548087004200fc0088e7105c203f403740fb956626945578a651436))) (q (ReplayFast.packedGroup 4 0x381c09187388027001c07680030176083432f878d02460a1c7038026801f004400380ed014e000c05d80b1195229a43c687650092336a004c01100110036003820f132624d42ad898e801300240098003000e02c4075800d003a02f2006c003002603ac10c80068013002400380b10026000c075821313b6086411b80f716e9002600380030026038c107800914c22a6c51980eb1386268c629852d16262e440024009807e003400a80170362067c0258013000603ac0048007000a084c10c8037090203d45fd8edb026e003c0df8a570556296200bc00d002a004c00180eb000e084c78440158026000c07580070546005c00380b10426276c10c823703310036009800301d600fc003805b002a067c03c801b001e0064006812301ea086200cc04f007a00ec00180eb000e02c400f4015802600fc00c801500423aec1bb402180260054001805b001e0084095800d841a017c00380c900a6003406580f519bd008624a8e9d04f60ca200ac04f007a000c01d80eb000e02c402d80150036007e00f8ec10ef9007e00380b10006016c0f98cf702ba0874193825f05ee302a00dc007016203a400d801d83e6087a00dc0070162276c0b840198026000c075803f00b606cc00d801585820ddc00a800f0046006200dc013000603ac00380178426) (q (ReplayFast.packedGroup 2 0xfc00880ed041a00043ea87d901820882000c00100160022000c007001203b40538011000602ec00086d50dae3dcc33340018002001600480030176318c00680048003001c00480ed007e004400180bb18c6260c0008f9111d60a743c74001800e03b400080a70022000c05d800f01ca004c0ec89b514b2) (ReplayFast.packedGroup 1 0x50002001c0018009007e03b4005820d0176048403180b7016a1f2a005c00901660422000c0070012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20317 : (runProg 6 (evenMask 217) (s20317,get4 s20317 0) p20317).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h54 h58 h61 h63 h64 h68 h74 h80 h84 h94 h100 h107 h110 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u84 (R u68 Z1006 68) 84) 116)
  have u82 := (R u116 (R u84 (R u68 Z1012 68) 84) 116)
  have u88 := (R u116 (R u84 (R u68 Z1015 68) 84) 116)
  have u92 := (R u116 (R u84 (R u68 Z1016 68) 84) 116)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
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
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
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
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u60 := (R (R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s20317 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5435,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z7413 u28 28) u80 80) u83 83) u92 92),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u63 (R u43 Z2413 43) 63),Z4447⟩,⟨⟨(R u71 Z318 71),Z5611,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R (R Z1658 u80 80) u88 88) u92 92) u94 94),(R (R Z7747 u28 28) u92 92),(R (R (R (R Z1658 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1658 u80 80) u88 88) u92 92) u94 94)⟩,(R (R u117 Z2766 117) u125 125),Z4793⟩,⟨⟨Z638,(R Z5826 u60 60),Z638,Z638⟩,(R u117 Z1914 117),Z3326,Z4944⟩,⟨⟨(R Z938 u20 20),(R Z7061 u74 74),(R Z938 u20 20),(R Z938 u20 20)⟩,(R (R Z2082 u100 100) u120 120),Z3690,Z5260⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5481,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1392 u83 83) u92 92),(R Z7483 u80 80),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z4571⟩,⟨⟨(R u7 Z343 7),(R Z5644 u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1715,Z7772,Z1715,Z1715⟩,(R u117 Z2863 117),Z4821⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z6362 u28 28) u82 82) u92 92),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,Z1963,Z3415,(R Z4988 u120 120)⟩,⟨⟨Z1077,(R (R (R Z7134 u28 28) u74 74) u92 92),Z1077,Z1077⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z4055,(R (R Z5310 u60 60) u120 120)⟩⟩,⟨⟨⟨Z194,Z5511,Z194,Z194⟩,⟨Z1555,(R (R (R Z7592 u28 28) u83 83) u92 92),Z1555,Z1555⟩,(R u121 Z2542 121),(R Z4699 u120 120)⟩,⟨⟨Z446,(R (R Z5691 u60 60) u100 100),Z446,Z446⟩,(R Z1759 u100 100),(R u121 Z2956 121),(R (R Z4847 u60 60) u100 100)⟩,⟨⟨(R u7 Z725 7),Z6925,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u7 Z1996 7),Z3491,Z5030⟩,⟨⟨(R u7 Z1135 7),(R (R Z7254 u28 28) u92 92),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u43 Z2244 43),Z4211,(R Z5356 u100 100)⟩⟩,⟨⟨⟨Z288,(R Z5564 u60 60),Z288,Z288⟩,⟨Z1591,(R (R (R Z7696 u28 28) u88 88) u92 92),Z1591,Z1591⟩,(R (R (R Z2634 u52 52) u59 59) u179 179),Z4770⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R Z5766 u60 60),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,(R (R Z1817 u67 67) u107 107),(R u126 Z3200 126),(R Z4880 u120 120)⟩,⟨⟨Z782,(R (R Z6993 u28 28) u92 92),Z782,Z782⟩,Z2041,Z3551,Z5214⟩,⟨⟨Z1206,Z7338,Z1206,Z1206⟩,Z2310,Z4339,(R Z5395 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5440 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z7445 u28 28) u80 80) u92 92),(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,(R (R Z2448 u107 107) u127 127),(R Z4463 u60 60)⟩,⟨⟨(R u71 Z324 71),Z5625,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u1 Z1672 1),(R (R Z7751 u28 28) u92 92),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R u117 Z2771 117) u125 125),Z4800⟩,⟨⟨Z647,(R Z5840 u120 120),Z647,Z647⟩,Z1928,Z3375,(R Z4950 u60 60)⟩,⟨⟨Z1023,(R (R Z7075 u74 74) u80 80),Z1023,Z1023⟩,(R u57 (R u43 Z2095 43) 57),Z3696,Z5269⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5486 u60 60),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R (R Z7512 u28 28) u82 82) u88 88) u92 92),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2497,Z4628⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z5658 u100 100),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1724,Z7787,Z1724,Z1724⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z4828⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),(R (R Z6542 u28 28) u92 92),(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,(R Z1974 u110 110),Z3425,(R Z4995 u100 100)⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z7176,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R (R Z2188 u74 74) u110 110),Z4079,(R Z5325 u60 60)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5518 u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u63 Z1560 63),(R Z7624 u83 83),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u121 (R u117 Z2550 117) 121),(R (R Z4723 u60 60) u120 120)⟩,⟨⟨Z457,(R (R Z5700 u60 60) u100 100),Z457,Z457⟩,(R Z1764 u100 100),(R u121 Z2963 121),Z4853⟩,⟨⟨(R u71 Z748 71),(R (R (R Z6936 u28 28) u80 80) u92 92),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u71 Z2012 71),Z3505,Z5037⟩,⟨⟨(R u7 Z1143 7),Z7262,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u43 Z2251 43),(R Z4247 u60 60),(R (R Z5361 u60 60) u100 100)⟩⟩,⟨⟨⟨Z292,(R Z5570 u60 60),Z292,Z292⟩,⟨(R Z1603 u127 127),(R Z7727 u88 88),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R Z2665 u83 83),Z4776⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z5772 u60 60),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,Z1829,(R u63 Z3231 63),(R Z4892 u60 60)⟩,⟨⟨(R u1 Z817 1),(R (R Z6997 u28 28) u92 92),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2049,Z3637,(R Z5235 u100 100)⟩,⟨⟨(R u57 Z1242 57),(R Z7350 u88 88),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4379,(R Z5401 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5451 u100 100) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1358,(R (R (R Z7449 u28 28) u80 80) u92 92),Z1358,Z1358⟩,(R (R Z2452 u107 107) u127 127),(R Z4495 u100 100)⟩,⟨⟨(R u71 Z331 71),(R Z5630 u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1695 65),(R (R Z7759 u28 28) u92 92),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u126 Z2815 126),Z4806⟩,⟨⟨Z653,(R (R Z5850 u60 60) u120 120),Z653,Z653⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),Z3382,Z4958⟩,⟨⟨Z1054,(R (R (R (R Z7097 u28 28) u74 74) u83 83) u92 92),Z1054,Z1054⟩,(R u121 Z2126 121),Z3866,(R Z5275 u60 60)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z5492 u60 60),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1487,(R (R (R Z7527 u28 28) u82 82) u92 92),Z1487,Z1487⟩,(R (R Z2506 u80 80) u110 110),Z4651⟩,⟨⟨(R u1 Z398 1),(R Z5667 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1735,Z7804,Z1735,Z1735⟩,(R u57 Z2945 57),(R Z4835 u120 120)⟩,⟨⟨(R u7 Z710 7),(R (R Z6558 u28 28) u92 92),(R u7 Z710 7),(R u7 Z710 7)⟩,(R u7 Z1981 7),Z3445,(R Z5009 u120 120)⟩,⟨⟨Z1112,(R (R (R Z7205 u28 28) u82 82) u92 92),Z1112,Z1112⟩,(R u43 Z2202 43),(R Z4111 u120 120),(R Z5340 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5527 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u63 Z1569 63),(R (R Z7647 u28 28) u92 92),(R u63 Z1569 63),(R u63 Z1569 63)⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z4739 u100 100)⟩,⟨⟨Z493,(R Z5715 u60 60),Z493,Z493⟩,(R u43 Z1773 43),(R u126 (R u121 Z2997 121) 126),Z4861⟩,⟨⟨Z770,(R (R (R Z6949 u28 28) u82 82) u92 92),Z770,Z770⟩,(R u71 Z2019 71),Z3521,(R Z5048 u120 120)⟩,⟨⟨(R u71 Z1169 71),Z7284,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2281,(R Z4267 u100 100),Z5374⟩⟩,⟨⟨⟨Z296,(R Z5587 u100 100),Z296,Z296⟩,⟨Z1614,(R (R Z7736 u28 28) u92 92),Z1614,Z1614⟩,(R u116 (R u84 Z2707 84) 116),(R Z4782 u60 60)⟩,⟨⟨Z609,(R Z5781 u60 60),Z609,Z609⟩,Z1893,(R u126 Z3302 126),Z4924⟩,⟨⟨(R u65 Z854 65),Z7017,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2055,Z3645,(R Z5245 u60 60)⟩,⟨⟨(R u121 Z1268 121),(R (R Z7359 u28 28) u92 92),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2342 u110 110) u125 125),(R Z4411 u120 120),(R (R Z5415 u60 60) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5467,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1388 u83 83) u92 92),(R Z7463 u80 80),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,Z2463,Z4531⟩,⟨⟨(R u7 Z336 7),(R Z5636 u60 60),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u65 Z1703 65),(R (R Z7765 u28 28) u92 92),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u63 Z2830 63),(R Z4814 u100 100)⟩,⟨⟨(R (R Z673 u30 30) u142 142),(R (R Z5866 u60 60) u120 120),(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,Z1954,Z3388,(R Z4979 u100 100)⟩,⟨⟨(R u117 Z1064 117),(R (R (R Z7129 u28 28) u74 74) u92 92),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2151,Z4031,(R Z5289 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5500 u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z7588 u28 28) u83 83) u92 92),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u57 Z2516 57),Z4675⟩,⟨⟨(R u65 Z428 65),(R (R Z5684 u100 100) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1755,Z7829,Z1755,Z1755⟩,(R u121 Z2949 121),(R Z4842 u100 100)⟩,⟨⟨(R u7 Z719 7),(R Z6897 u74 74),(R u7 Z719 7),(R u7 Z719 7)⟩,(R u7 Z1990 7),Z3471,Z5016⟩,⟨⟨(R (R Z1127 u82 82) u94 94),(R (R Z7249 u28 28) u92 92),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,(R (R (R u43 Z2212 43) u59 59) u171 171),Z4195,(R Z5350 u60 60)⟩⟩,⟨⟨⟨Z268,Z5544,Z268,Z268⟩,⟨Z1582,(R (R (R Z7690 u28 28) u88 88) u92 92),Z1582,Z1582⟩,(R u116 Z2598 116),Z4746⟩,⟨⟨Z525,(R Z5745 u60 60),Z525,Z525⟩,(R (R (R Z1813 u67 67) u100 100) u107 107),(R u121 Z3059 121),(R Z4866 u60 60)⟩,⟨⟨Z774,Z6975,Z774,Z774⟩,Z2030,Z3546,Z5198⟩,⟨⟨Z1197,(R Z7302 u80 80),Z1197,Z1197⟩,(R (R Z2290 u100 100) u107 107),(R Z4307 u60 60),(R Z5379 u120 120)⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z5595 u100 100) u120 120),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R (R (R Z1653 u80 80) u88 88) u92 92) u94 94),(R (R Z7741 u28 28) u92 92),(R (R (R (R Z1653 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1653 u80 80) u88 88) u92 92) u94 94)⟩,(R u117 Z2755 117),Z4788⟩,⟨⟨Z629,(R Z5820 u120 120),Z629,Z629⟩,Z1902,Z3317,(R Z4935 u60 60)⟩,⟨⟨Z882,Z7028,Z882,Z882⟩,(R Z2078 u100 100),Z3665,(R Z5252 u100 100)⟩,⟨⟨(R u121 Z1279 121),Z7389,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2401,Z4437,Z5426⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5436,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R Z7424 u28 28) u80 80) u92 92),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u63 Z2415 63),Z4449⟩,⟨⟨(R u71 Z320 71),Z5612,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1659,(R (R Z7748 u28 28) u92 92),Z1659,Z1659⟩,(R (R u117 Z2767 117) u125 125),Z4794⟩,⟨⟨Z641,(R Z5830 u60 60),Z641,Z641⟩,Z1919,Z3328,Z4946⟩,⟨⟨(R Z940 u20 20),(R Z7063 u74 74),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2083,Z3691,Z5261⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z5482,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1393 u83 83),(R (R (R (R Z7491 u28 28) u82 82) u83 83) u92 92),(R Z1393 u83 83),(R Z1393 u83 83)⟩,Z2485,(R Z4583 u60 60)⟩,⟨⟨(R u7 Z344 7),(R Z5645 u60 60),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1718,Z7777,Z1718,Z1718⟩,(R u117 Z2864 117),(R Z4823 u120 120)⟩,⟨⟨(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z6410 u28 28) u83 83) u92 92),(R (R (R Z699 u74 74) u80 80) u94 94),(R (R (R Z699 u74 74) u80 80) u94 94)⟩,Z1966,Z3417,(R Z4989 u60 60)⟩,⟨⟨Z1079,(R (R (R Z7136 u28 28) u74 74) u92 92),Z1079,Z1079⟩,(R Z2183 u110 110),Z4067,(R Z5315 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5513,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1556,(R (R (R Z7593 u28 28) u83 83) u92 92),Z1556,Z1556⟩,(R u121 (R u117 Z2544 117) 121),(R Z4703 u60 60)⟩,⟨⟨Z452,(R Z5693 u100 100),Z452,Z452⟩,(R Z1760 u100 100),(R u121 Z2957 121),Z4849⟩,⟨⟨(R u71 Z742 71),Z6927,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1997 7),Z3498,Z5031⟩,⟨⟨(R u7 Z1137 7),(R (R Z7256 u28 28) u92 92),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u43 Z2246 43),Z4227,(R Z5357 u100 100)⟩⟩,⟨⟨⟨Z289,Z5566,Z289,Z289⟩,⟨Z1600,(R Z7699 u88 88),Z1600,Z1600⟩,(R (R (R Z2635 u52 52) u59 59) u179 179),Z4771⟩,⟨⟨Z546,Z5768,Z546,Z546⟩,Z1819,(R u126 Z3201 126),(R Z4881 u60 60)⟩,⟨⟨Z783,(R (R Z6994 u28 28) u92 92),Z783,Z783⟩,Z2042,Z3613,(R Z5220 u60 60)⟩,⟨⟨(R Z1207 u20 20),Z7339,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4343,Z5397⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5441 u60 60),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1337 u74 74) u92 92) u94 94),(R (R (R Z7446 u28 28) u80 80) u92 92),(R (R (R Z1337 u74 74) u92 92) u94 94),(R (R (R Z1337 u74 74) u92 92) u94 94)⟩,(R Z2449 u107 107),(R Z4473 u100 100)⟩,⟨⟨(R u71 Z325 71),Z5626,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u65 Z1689 65),(R (R Z7753 u28 28) u92 92),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u126 (R u117 Z2803 117) 126),(R Z4801 u100 100)⟩,⟨⟨Z649,(R Z5841 u60 60),Z649,Z649⟩,Z1931,Z3376,Z4952⟩,⟨⟨Z1044,(R (R Z7077 u74 74) u80 80),Z1044,Z1044⟩,(R u121 Z2115 121),Z3756,Z5270⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5488,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z7515 u82 82) u88 88),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R (R Z2502 u80 80) u110 110),Z4631⟩,⟨⟨Z387,(R (R Z5660 u100 100) u120 120),Z387,Z387⟩,⟨Z1726,Z7791,Z1726,Z1726⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z4830⟩,⟨⟨(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R Z6546 u28 28) u92 92),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z704 u74 74) u80 80) u94 94) u110 110)⟩,(R Z1975 u110 110),Z3427,(R Z4996 u100 100)⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z7178 u28 28) u92 92),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u43 Z2194 43),Z4091,(R Z5328 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5519 u60 60),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u63 Z1562 63),(R (R (R Z7633 u28 28) u88 88) u92 92),(R u63 Z1562 63),(R u63 Z1562 63)⟩,(R u121 (R u117 Z2551 117) 121),Z4734⟩,⟨⟨Z459,(R (R (R Z5705 u60 60) u100 100) u120 120),Z459,Z459⟩,(R u43 Z1767 43),(R (R u121 Z2964 121) u125 125),(R Z4856 u120 120)⟩,⟨⟨(R u71 Z749 71),(R Z6939 u80 80),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u71 Z2013 71),Z3506,(R Z5039 u120 120)⟩,⟨⟨(R u7 Z1146 7),Z7273,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2253,(R Z4248 u60 60),Z5367⟩⟩,⟨⟨⟨Z293,(R Z5575 u60 60),Z293,Z293⟩,⟨(R Z1604 u127 127),(R (R Z7733 u28 28) u92 92),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u116 Z2694 116),Z4777⟩,⟨⟨(R u68 Z581 68),(R Z5776 u120 120),(R u68 Z581 68),(R u68 Z581 68)⟩,(R (R Z1839 u52 52) u164 164),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R Z4896 u60 60)⟩,⟨⟨(R u1 Z823 1),(R (R Z6998 u28 28) u92 92),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2052,Z3641,Z5239⟩,⟨⟨(R u57 Z1245 57),(R (R Z7356 u28 28) u92 92),(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2334,Z4383,(R Z5406 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5452 u60 60) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z7450 u28 28) u80 80) u92 92),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,(R (R Z2453 u107 107) u127 127),(R (R Z4507 u60 60) u100 100)⟩,⟨⟨(R u71 Z332 71),Z5632,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1698 65),(R (R Z7760 u28 28) u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u126 Z2816 126),Z4808⟩,⟨⟨Z654,(R Z5854 u120 120),Z654,Z654⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3384,Z4966⟩,⟨⟨(R u117 Z1056 117),(R (R (R (R Z7118 u28 28) u74 74) u88 88) u92 92),(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R u121 Z2128 121),Z3868,Z5285⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5494,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1490,(R (R (R Z7530 u28 28) u82 82) u92 92),Z1490,Z1490⟩,Z2507,Z4655⟩,⟨⟨(R u1 Z401 1),(R (R Z5669 u100 100) u120 120),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1743,Z7808,Z1743,Z1743⟩,(R u57 Z2946 57),(R Z4836 u60 60)⟩,⟨⟨(R u7 Z713 7),(R (R Z6566 u28 28) u92 92),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u7 Z1984 7),Z3446,(R Z5010 u60 60)⟩,⟨⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z7217 u28 28) u83 83) u92 92),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,(R u43 Z2204 43),(R Z4113 u60 60),Z5344⟩⟩,⟨⟨⟨Z247,(R (R Z5529 u100 100) u120 120),Z247,Z247⟩,⟨(R u63 Z1571 63),(R (R Z7648 u28 28) u92 92),(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4741⟩,⟨⟨(R u43 Z503 43),(R Z5730 u60 60),(R u43 Z503 43),(R u43 Z503 43)⟩,(R u43 Z1779 43),(R u126 (R u121 Z2998 121) 126),Z4862⟩,⟨⟨Z771,(R Z6952 u82 82),Z771,Z771⟩,(R u71 Z2021 71),Z3524,(R Z5049 u60 60)⟩,⟨⟨(R u71 Z1171 71),(R Z7295 u80 80),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2284,Z4271,Z5375⟩⟩,⟨⟨⟨Z298,(R Z5588 u100 100),Z298,Z298⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z7737 u28 28) u92 92),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R u116 (R Z2713 u100 100) 116) u120 120),Z4784⟩,⟨⟨Z620,(R (R Z5786 u60 60) u120 120),Z620,Z620⟩,(R Z1894 u53 53),(R u126 Z3303 126),Z4927⟩,⟨⟨(R u65 Z856 65),Z7018,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2058,Z3651,(R Z5247 u100 100)⟩,⟨⟨(R u121 Z1274 121),Z7365,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2344 u110 110) u125 125),(R Z4415 u60 60),(R Z5419 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5468,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1389 u83 83) u92 92),(R Z7464 u80 80),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,Z2472,Z4535⟩,⟨⟨(R u7 Z337 7),Z5638,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u65 Z1704 65),(R (R Z7767 u28 28) u92 92),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2832,Z4815⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z6062 u28 28) u92 92),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,Z1957,Z3390,Z4981⟩,⟨⟨(R u117 Z1067 117),(R (R (R Z7130 u28 28) u74 74) u92 92),(R u117 Z1067 117),(R u117 Z1067 117)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z4041 u60 60),(R Z5290 u60 60)⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R Z5501 u60 60),(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z7589 u28 28) u83 83) u92 92),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u121 Z2535 121),(R Z4683 u120 120)⟩,⟨⟨(R u65 Z430 65),(R (R Z5685 u60 60) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1756,Z7833,Z1756,Z1756⟩,(R u121 Z2951 121),(R Z4843 u100 100)⟩,⟨⟨(R u7 Z720 7),(R (R Z6907 u28 28) u92 92),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u7 Z1992 7),Z3472,(R Z5018 u120 120)⟩,⟨⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R Z7250 u28 28) u92 92),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,(R (R (R u43 Z2215 43) u59 59) u171 171),Z4199,(R Z5352 u100 100)⟩⟩,⟨⟨⟨Z269,(R Z5549 u60 60),Z269,Z269⟩,⟨Z1584,(R (R (R Z7691 u28 28) u88 88) u92 92),Z1584,Z1584⟩,(R Z2611 u82 82),(R Z4748 u120 120)⟩,⟨⟨(R (R Z541 u67 67) u107 107),(R (R Z5750 u60 60) u120 120),(R (R Z541 u67 67) u107 107),(R (R Z541 u67 67) u107 107)⟩,(R (R Z1814 u67 67) u100 100),(R u116 Z3102 116),Z4876⟩,⟨⟨Z777,(R (R (R Z6982 u28 28) u88 88) u92 92),Z777,Z777⟩,Z2033,Z3547,Z5200⟩,⟨⟨Z1202,(R Z7303 u80 80),Z1202,Z1202⟩,(R (R Z2292 u100 100) u107 107),(R Z4308 u60 60),(R Z5380 u60 60)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z5596 u60 60) u100 100),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R Z7743 u28 28) u92 92),(R (R (R Z1654 u88 88) u92 92) u94 94),(R (R (R Z1654 u88 88) u92 92) u94 94)⟩,(R u117 Z2758 117),Z4789⟩,⟨⟨Z631,(R Z5821 u60 60),Z631,Z631⟩,(R u117 Z1903 117),Z3319,Z4937⟩,⟨⟨Z884,(R (R (R Z7043 u28 28) u74 74) u92 92),Z884,Z884⟩,(R (R Z2079 u100 100) u120 120),Z3666,(R Z5253 u100 100)⟩,⟨⟨(R u121 Z1280 121),Z7396,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u43 Z2402 43),Z4439,(R Z5429 u60 60)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z5437,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R (R Z7434 u28 28) u80 80) u88 88) u92 92),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2429,Z4451⟩,⟨⟨(R u71 Z321 71),(R Z5614 u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u1 Z1663 1),(R (R Z7749 u28 28) u92 92),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R u117 Z2769 117) u125 125),(R Z4796 u120 120)⟩,⟨⟨Z644,(R (R Z5835 u60 60) u120 120),Z644,Z644⟩,Z1924,Z3372,Z4947⟩,⟨⟨(R Z942 u20 20),(R Z7064 u74 74),(R Z942 u20 20),(R Z942 u20 20)⟩,(R u57 (R u43 Z2086 43) 57),Z3692,(R Z5265 u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5483,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1447,(R (R (R Z7502 u28 28) u82 82) u92 92),Z1447,Z1447⟩,Z2486,Z4623⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z5650 u60 60) u120 120),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨Z1720,Z7778,Z1720,Z1720⟩,(R (R Z2876 u120 120) u127 127),(R Z4824 u60 60)⟩,⟨⟨(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R (R Z6494 u28 28) u88 88) u92 92),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110),(R (R (R (R Z701 u74 74) u80 80) u94 94) u110 110)⟩,(R Z1971 u110 110),Z3420,(R Z4991 u100 100)⟩,⟨⟨Z1082,(R Z7148 u74 74),Z1082,Z1082⟩,(R (R Z2185 u74 74) u110 110),Z4071,Z5317⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5515,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u63 Z1557 63),(R (R (R Z7594 u28 28) u83 83) u92 92),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R u121 Z2547 121),(R Z4704 u60 60)⟩,⟨⟨Z453,(R (R Z5695 u100 100) u120 120),Z453,Z453⟩,(R Z1761 u100 100),(R u121 Z2961 121),Z4851⟩,⟨⟨(R u71 Z745 71),Z6928,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u71 Z2007 71),Z3500,(R Z5033 u120 120)⟩,⟨⟨(R u7 Z1139 7),Z7258,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u43 Z2247 43),Z4235,(R Z5358 u100 100)⟩⟩,⟨⟨⟨Z290,Z5567,Z290,Z290⟩,⟨(R Z1601 u127 127),(R Z7708 u88 88),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u116 Z2645 116),(R Z4772 u100 100)⟩,⟨⟨Z547,Z5769,Z547,Z547⟩,Z1820,(R u126 Z3204 126),(R Z4886 u120 120)⟩,⟨⟨Z811,(R (R Z6995 u28 28) u92 92),Z811,Z811⟩,Z2044,Z3632,Z5225⟩,⟨⟨Z1235,Z7340,Z1235,Z1235⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z4359 u120 120),Z5398⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5448 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R (R Z1340 u74 74) u82 82) u92 92) u94 94),(R (R (R Z7447 u28 28) u80 80) u92 92),(R (R (R (R Z1340 u74 74) u82 82) u92 92) u94 94),(R (R (R (R Z1340 u74 74) u82 82) u92 92) u94 94)⟩,(R (R Z2450 u107 107) u127 127),(R Z4475 u100 100)⟩,⟨⟨(R u71 Z326 71),Z5627,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1692 65),(R (R Z7754 u28 28) u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u126 (R u117 Z2806 117) 126),Z4803⟩,⟨⟨Z651,(R Z5844 u120 120),Z651,Z651⟩,Z1937,Z3378,Z4953⟩,⟨⟨(R Z1046 u53 53),(R (R Z7078 u74 74) u80 80),(R Z1046 u53 53),(R Z1046 u53 53)⟩,(R u121 Z2117 121),Z3823,Z5272⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5489,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z7524 u28 28) u82 82) u92 92),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R (R Z2503 u80 80) u110 110),(R Z4639 u120 120)⟩,⟨⟨(R u1 Z389 1),(R (R Z5661 u60 60) u100 100),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1729,Z7798,Z1729,Z1729⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),Z4831⟩,⟨⟨Z705,(R (R Z6550 u28 28) u92 92),Z705,Z705⟩,(R Z1976 u110 110),Z3428,(R (R Z5000 u60 60) u100 100)⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z7183,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u43 Z2196 43),Z4092,Z5332⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5525 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u63 Z1563 63),(R Z7636 u88 88),(R u63 Z1563 63),(R u63 Z1563 63)⟩,Z2560,Z4736⟩,⟨⟨Z461,Z5709,Z461,Z461⟩,Z1768,(R u126 (R u121 Z2992 121) 126),(R Z4857 u60 60)⟩,⟨⟨(R u71 Z751 71),(R Z6941 u80 80),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2016 71),Z3517,(R Z5040 u60 60)⟩,⟨⟨(R u7 Z1148 7),Z7274,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2257,Z4259,(R Z5370 u120 120)⟩⟩,⟨⟨⟨Z294,(R Z5579 u60 60),Z294,Z294⟩,⟨(R Z1605 u127 127),(R (R Z7734 u28 28) u92 92),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u116 (R u84 Z2696 84) 116),Z4779⟩,⟨⟨(R (R (R Z595 u74 74) u80 80) u92 92),(R Z5777 u60 60),(R (R (R Z595 u74 74) u80 80) u92 92),(R (R (R Z595 u74 74) u80 80) u92 92)⟩,(R (R (R Z1844 u4 4) u52 52) u164 164),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z4901 u60 60) u120 120)⟩,⟨⟨(R u1 Z825 1),(R (R Z7000 u28 28) u92 92),(R u1 Z825 1),(R u1 Z825 1)⟩,Z2053,Z3642,Z5240⟩,⟨⟨(R u57 Z1248 57),(R (R Z7357 u28 28) u92 92),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2336,Z4391,(R Z5409 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5456,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z7452 u28 28) u80 80) u92 92),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,Z2454,(R (R Z4508 u60 60) u100 100)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z5633,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u65 Z1700 65),(R (R Z7762 u28 28) u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u126 Z2818 126),(R Z4810 u120 120)⟩,⟨⟨Z657,(R Z5855 u60 60),Z657,Z657⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3385,Z4971⟩,⟨⟨(R u117 Z1058 117),(R (R Z7124 u74 74) u88 88),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R Z2131 u107 107),Z3983,Z5286⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5496 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z7568 u28 28) u83 83) u92 92),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,(R u57 Z2509 57),(R Z4661 u120 120)⟩,⟨⟨(R u65 Z424 65),(R (R Z5670 u60 60) u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1744,Z7818,Z1744,Z1744⟩,(R u57 Z2947 57),(R Z4838 u100 100)⟩,⟨⟨(R u7 Z714 7),(R (R (R Z6891 u28 28) u74 74) u92 92),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u7 Z1986 7),Z3469,Z5013⟩,⟨⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z7238 u28 28) u88 88) u92 92),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,(R u43 Z2207 43),(R Z4115 u60 60),Z5347⟩⟩,⟨⟨⟨Z263,(R (R Z5530 u60 60) u100 100),Z263,Z263⟩,⟨Z1580,(R (R Z7649 u28 28) u92 92),Z1580,Z1580⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z4743⟩,⟨⟨Z514,(R Z5736 u60 60),Z514,Z514⟩,(R u43 Z1782 43),(R u121 Z3046 121),Z4863⟩,⟨⟨Z772,(R (R (R Z6961 u28 28) u83 83) u92 92),Z772,Z772⟩,(R u71 Z2022 71),Z3525,(R (R Z5054 u60 60) u120 120)⟩,⟨⟨(R u71 Z1175 71),(R (R (R Z7297 u28 28) u80 80) u92 92),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2287,(R Z4303 u120 120),Z5376⟩⟩,⟨⟨⟨(R u7 Z302 7),(R Z5592 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z7738 u28 28) u92 92),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u117 Z2746 117),Z4786⟩,⟨⟨Z621,Z5817,Z621,Z621⟩,Z1899,(R u126 Z3306 126),Z4929⟩,⟨⟨(R (R Z859 u82 82) u83 83),Z7023,(R (R Z859 u82 82) u83 83),(R (R Z859 u82 82) u83 83)⟩,Z2071,Z3661,(R Z5248 u100 100)⟩,⟨⟨(R u121 Z1276 121),Z7378,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2345 u110 110) u125 125),(R Z4423 u100 100),Z5421⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5470 u120 120),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1390 u92 92),(R Z7469 u80 80),(R Z1390 u92 92),(R Z1390 u92 92)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z4543 u120 120)⟩,⟨⟨(R u7 Z338 7),(R Z5640 u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1706,Z7769,Z1706,Z1706⟩,(R u63 Z2833 63),Z4816⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z6194 u28 28) u92 92),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,Z1960,Z3412,Z4983⟩,⟨⟨Z1070,(R (R (R Z7132 u28 28) u74 74) u92 92),Z1070,Z1070⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z4043 u60 60),(R Z5296 u60 60)⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),(R (R Z5506 u60 60) u120 120),(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨Z1553,(R (R (R Z7590 u28 28) u83 83) u92 92),Z1553,Z1553⟩,(R u121 (R u117 Z2538 117) 121),(R Z4687 u60 60)⟩,⟨⟨(R u65 Z431 65),(R Z5688 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1757,Z7834,Z1757,Z1757⟩,(R u121 Z2952 121),(R Z4844 u100 100)⟩,⟨⟨(R u7 Z722 7),Z6920,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u7 Z1993 7),Z3475,(R Z5019 u60 60)⟩,⟨⟨Z1129,(R (R Z7252 u28 28) u92 92),Z1129,Z1129⟩,Z2242,Z4203,(R Z5353 u100 100)⟩⟩,⟨⟨⟨Z270,Z5560,Z270,Z270⟩,⟨Z1585,(R (R (R Z7692 u28 28) u88 88) u92 92),Z1585,Z1585⟩,Z2613,(R Z4749 u60 60)⟩,⟨⟨(R (R Z543 u67 67) u107 107),Z5763,(R (R Z543 u67 67) u107 107),(R (R Z543 u67 67) u107 107)⟩,(R (R (R Z1815 u67 67) u100 100) u107 107),(R u116 Z3114 116),Z4877⟩,⟨⟨Z779,(R Z6985 u88 88),Z779,Z779⟩,Z2036,Z3548,(R Z5206 u60 60)⟩,⟨⟨(R Z1203 u20 20),(R (R (R Z7322 u28 28) u83 83) u92 92),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R Z2293 u100 100) u107 107),Z4315,Z5392⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z5606 u60 60),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R Z7744 u28 28) u92 92),(R (R (R Z1655 u80 80) u92 92) u94 94),(R (R (R Z1655 u80 80) u92 92) u94 94)⟩,(R u117 Z2761 117),Z4791⟩,⟨⟨Z632,Z5823,Z632,Z632⟩,(R u117 Z1905 117),Z3321,Z4939⟩,⟨⟨(R Z885 u20 20),(R Z7048 u74 74),(R Z885 u20 20),(R Z885 u20 20)⟩,(R Z2080 u120 120),Z3670,(R (R Z5255 u100 100) u120 120)⟩,⟨⟨Z1282,(R (R (R (R Z7401 u28 28) u80 80) u82 82) u92 92),Z1282,Z1282⟩,(R u63 Z2404 63),Z4440,(R Z5431 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5438,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z7440 u80 80) u88 88),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2431,(R Z4459 u120 120)⟩,⟨⟨(R u71 Z322 71),(R Z5615 u60 60),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u1 Z1666 1),(R (R Z7750 u28 28) u92 92),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R u117 Z2770 117) u125 125),(R Z4797 u60 60)⟩,⟨⟨Z646,Z5838,Z646,Z646⟩,Z1925,Z3373,(R Z4949 u120 120)⟩,⟨⟨Z943,(R (R (R (R Z7072 u28 28) u74 74) u80 80) u92 92),Z943,Z943⟩,(R u57 Z2089 57),Z3694,(R Z5266 u60 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5485 u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z7505 u82 82),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2488,Z4624⟩,⟨⟨(R u71 Z364 71),(R Z5656 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1723,Z7779,Z1723,Z1723⟩,Z2888,(R Z4826 u100 100)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),(R (R Z6538 u28 28) u92 92),(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,(R Z1972 u110 110),Z3422,(R Z4992 u100 100)⟩,⟨⟨Z1088,(R Z7154 u74 74),Z1088,Z1088⟩,(R (R Z2187 u74 74) u110 110),(R Z4076 u100 100),Z5319⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5516,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1559,(R (R (R Z7596 u28 28) u83 83) u92 92),Z1559,Z1559⟩,(R u121 Z2548 121),(R (R Z4721 u60 60) u120 120)⟩,⟨⟨Z456,(R (R Z5696 u60 60) u100 100),Z456,Z456⟩,(R Z1762 u100 100),(R u121 Z2962 121),Z4852⟩,⟨⟨(R u71 Z746 71),Z6929,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u71 Z2010 71),Z3501,(R Z5034 u60 60)⟩,⟨⟨(R u7 Z1141 7),Z7261,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u43 Z2249 43),(R Z4243 u120 120),(R (R Z5360 u100 100) u120 120)⟩⟩,⟨⟨⟨Z291,(R Z5569 u120 120),Z291,Z291⟩,⟨(R Z1602 u127 127),(R Z7714 u88 88),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u116 Z2647 116),Z4774⟩,⟨⟨Z559,(R Z5771 u120 120),Z559,Z559⟩,Z1823,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z4887 u60 60)⟩,⟨⟨(R u1 Z814 1),(R (R Z6996 u28 28) u92 92),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2047,Z3635,(R Z5233 u60 60)⟩,⟨⟨(R u57 Z1239 57),(R (R (R Z7343 u28 28) u88 88) u92 92),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z4371,(R Z5400 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5449 u100 100),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1341,(R (R (R Z7448 u28 28) u80 80) u92 92),Z1341,Z1341⟩,(R Z2451 u127 127),(R Z4491 u100 100)⟩,⟨⟨(R u71 Z330 71),(R Z5629 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z1694 65),(R (R Z7755 u28 28) u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u126 (R u117 Z2807 117) 126),Z4805⟩,⟨⟨Z652,(R Z5845 u60 60),Z652,Z652⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3380,Z4956⟩,⟨⟨(R u117 Z1053 117),(R (R (R (R Z7085 u28 28) u74 74) u82 82) u92 92),(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R u121 Z2119 121),Z3854,(R Z5274 u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5491 u120 120),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1485,(R (R (R Z7526 u28 28) u82 82) u92 92),Z1485,Z1485⟩,(R (R Z2504 u80 80) u110 110),(R Z4643 u60 60)⟩,⟨⟨(R u1 Z392 1),(R Z5665 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1734,Z7799,Z1734,Z1734⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z4833⟩,⟨⟨(R u7 Z707 7),(R (R Z6554 u28 28) u92 92),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1977,Z3441,Z5005⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z7198 u80 80),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u43 Z2198 43),Z4103,(R Z5338 u60 60)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5526 u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u63 Z1566 63),(R (R Z7646 u28 28) u92 92),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),Z4738⟩,⟨⟨Z462,(R Z5714 u120 120),Z462,Z462⟩,(R u43 Z1770 43),(R u126 (R u121 Z2996 121) 126),Z4860⟩,⟨⟨Z768,(R Z6942 u80 80),Z768,Z768⟩,(R u71 Z2018 71),Z3519,(R Z5045 u60 60)⟩,⟨⟨(R u7 Z1149 7),Z7278,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2280,Z4263,(R Z5371 u60 60)⟩⟩,⟨⟨⟨Z295,(R (R Z5584 u60 60) u120 120),Z295,Z295⟩,⟨Z1606,(R (R Z7735 u28 28) u92 92),Z1606,Z1606⟩,(R u116 (R u84 Z2701 84) 116),(R Z4781 u120 120)⟩,⟨⟨Z599,(R Z5780 u120 120),Z599,Z599⟩,Z1871,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z4921⟩,⟨⟨(R u1 Z828 1),Z7012,(R u1 Z828 1),(R u1 Z828 1)⟩,Z2054,Z3644,(R Z5244 u120 120)⟩,⟨⟨(R u121 Z1265 121),(R (R Z7358 u28 28) u92 92),(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2339,Z4403,(R Z5410 u60 60)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5462 u60 60),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1379,(R Z7461 u80 80),Z1379,Z1379⟩,Z2459,Z4527⟩,⟨⟨Z334,(R Z5635 u120 120),Z334,Z334⟩,⟨(R u65 Z1701 65),(R (R Z7763 u28 28) u92 92),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2825,(R Z4811 u60 60)⟩,⟨⟨Z663,(R (R Z5860 u60 60) u120 120),Z663,Z663⟩,Z1951,Z3386,(R Z4977 u60 60)⟩,⟨⟨(R u117 Z1062 117),(R (R (R Z7128 u28 28) u74 74) u92 92),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2136,(R Z4004 u100 100),Z5287⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5497 u60 60),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R (R Z7578 u28 28) u83 83) u88 88) u92 92),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,(R u57 Z2515 57),(R Z4667 u60 60)⟩,⟨⟨(R u65 Z427 65),(R Z5682 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1746,Z7823,Z1746,Z1746⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R Z4839 u100 100)⟩,⟨⟨(R u7 Z716 7),(R Z6894 u74 74),(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1987 7),Z3470,Z5015⟩,⟨⟨(R (R Z1126 u88 88) u94 94),(R (R Z7248 u28 28) u92 92),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,(R (R (R u43 Z2210 43) u59 59) u171 171),Z4191,(R Z5349 u120 120)⟩⟩,⟨⟨⟨Z267,(R Z5540 u60 60),Z267,Z267⟩,⟨Z1581,(R (R (R Z7689 u28 28) u88 88) u92 92),Z1581,Z1581⟩,(R u116 Z2589 116),Z4745⟩,⟨⟨Z522,(R Z5741 u60 60),Z522,Z522⟩,Z1788,(R u121 Z3048 121),(R Z4865 u120 120)⟩,⟨⟨Z773,(R (R Z6972 u28 28) u92 92),Z773,Z773⟩,(R u71 Z2023 71),Z3545,(R Z5196 u100 100)⟩,⟨⟨Z1191,(R Z7300 u80 80),Z1191,Z1191⟩,(R (R Z2289 u100 100) u107 107),(R Z4305 u60 60),Z5377⟩⟩,⟨⟨⟨(R u7 Z307 7),(R Z5593 u100 100),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z7740 u28 28) u92 92),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u117 Z2752 117),(R Z4787 u100 100)⟩,⟨⟨Z628,Z5818,Z628,Z628⟩,(R u117 Z1900 117),(R (R Z3315 u120 120) u127 127),Z4930⟩,⟨⟨Z873,Z7027,Z873,Z873⟩,(R (R Z2077 u100 100) u120 120),Z3663,(R Z5251 u100 100)⟩,⟨⟨(R u121 Z1277 121),Z7383,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2346 u110 110) u125 125),Z4427,Z5425⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5471 u60 60),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1391 u83 83) u92 92),(R Z7470 u80 80),(R (R Z1391 u83 83) u92 92),(R (R Z1391 u83 83) u92 92)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z4547 u60 60)⟩,⟨⟨(R u7 Z342 7),(R Z5641 u60 60),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1712,Z7771,Z1712,Z1712⟩,(R u63 Z2834 63),Z4820⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z6310 u28 28) u80 80) u92 92),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,Z1962,Z3413,Z4984⟩,⟨⟨Z1076,(R (R (R Z7133 u28 28) u74 74) u92 92),Z1076,Z1076⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z4044 u60 60),(R Z5305 u60 60)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u100 100),(R Z5509 u100 100),(R (R u68 (R Z189 u67 67) 68) u100 100),(R (R u68 (R Z189 u67 67) 68) u100 100)⟩,⟨Z1554,(R (R (R Z7591 u28 28) u83 83) u92 92),Z1554,Z1554⟩,(R u121 Z2541 121),(R Z4688 u60 60)⟩,⟨⟨(R Z436 u74 74),(R (R Z5690 u100 100) u120 120),(R Z436 u74 74),(R Z436 u74 74)⟩,Z1758,(R u121 Z2955 121),(R (R Z4846 u100 100) u120 120)⟩,⟨⟨(R u7 Z723 7),(R (R Z6922 u28 28) u92 92),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u7 Z1995 7),Z3489,Z5029⟩,⟨⟨(R u7 Z1132 7),(R (R Z7253 u28 28) u92 92),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u43 Z2243 43),(R Z4205 u100 100),(R Z5355 u100 100)⟩⟩,⟨⟨⟨Z287,(R Z5563 u120 120),Z287,Z287⟩,⟨Z1590,(R (R (R Z7693 u28 28) u88 88) u92 92),Z1590,Z1590⟩,Z2632,Z4768⟩,⟨⟨(R (R Z544 u67 67) u107 107),(R Z5765 u120 120),(R (R Z544 u67 67) u107 107),(R (R Z544 u67 67) u107 107)⟩,(R (R (R Z1816 u67 67) u100 100) u107 107),(R Z3120 u92 92),Z4878⟩,⟨⟨Z780,(R (R Z6992 u28 28) u92 92),Z780,Z780⟩,Z2038,Z3550,(R Z5210 u100 100)⟩,⟨⟨(R Z1205 u20 20),Z7335,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2295,Z4319,(R Z5394 u120 120)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z5610,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R Z7745 u28 28) u92 92),(R (R (R Z1656 u80 80) u88 88) u94 94),(R (R (R Z1656 u80 80) u88 88) u94 94)⟩,(R u117 Z2764 117),Z4792⟩,⟨⟨Z635,(R Z5825 u120 120),Z635,Z635⟩,(R u117 Z1911 117),Z3325,(R Z4940 u100 100)⟩,⟨⟨(R Z887 u20 20),(R (R (R Z7058 u28 28) u74 74) u92 92),(R Z887 u20 20),(R Z887 u20 20)⟩,(R (R Z2081 u100 100) u120 120),Z3689,(R (R Z5256 u60 60) u100 100)⟩,⟨⟨Z1288,(R (R Z7407 u80 80) u82 82),Z1288,Z1288⟩,(R u63 (R u43 Z2407 43) 63),Z4443,Z5433⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20317 ok20317)
