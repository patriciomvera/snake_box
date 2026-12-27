import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s43392 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3227993) (lf 155653) (lf 155653)) (node (lf 53328528793629) (lf 9150503889449974857772) (lf 53328528793629) (lf 53328528793629)) (node (lf 864796144299262110) (lf 1130494775330652172) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 140752589668572) (lf 8781505937789120135176) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 86321394720901) (lf 1080969472745799744) (lf 86321394720901) (lf 86321394720901)) (node (lf 10847144907794593103878) (lf 9150611980239078457396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15503843527) (lf 137999044313114) (lf 15503843527) (lf 15503843527)) (node (lf 16175177901) (lf 81370840039444) (lf 16175177901) (lf 16175177901))) (node (node (lf 7748434236364146507923) (lf 8043618169236979400728) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 1008911876761583680) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 1103490771497566246) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 104465953177632) (lf 2040053) (lf 2040053))) (node (node (lf 828746454143238280) (lf 7527109337371195686940) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 3557064724) (lf 9150612001129799385178) (lf 3557064724) (lf 3557064724)) (node (lf 16711950553) (lf 134703328591940) (lf 16711950553) (lf 16711950553)) (node (lf 3162383) (lf 107764488208452) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597587) (lf 3342703) (lf 1597587) (lf 1597587)) (node (lf 87046201075363972919820304) (lf 8855446056262632734764) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 140750441873584) (lf 1130488178797658132) (lf 140750441873584) (lf 140750441873584)) (node (lf 57731139264549) (lf 7969660049559096819724) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 647185) (lf 1117012562409111559) (lf 647185) (lf 647185)) (node (lf 96768164659336) (lf 8486421110491804434490) (lf 96768164659336) (lf 96768164659336)) (node (lf 6107537475) (lf 134701180551200) (lf 6107537475) (lf 6107537475)) (node (lf 7449960495) (lf 828747003898052630) (lf 7449960495) (lf 7449960495))) (node (node (lf 99516339626131) (lf 8265060162915189489688) (lf 99516339626131) (lf 99516339626131)) (node (lf 35737416622125) (lf 8486457149184428113996) (lf 35737416622125) (lf 35737416622125)) (node (lf 46734814781461) (lf 138000118448170) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410180837560) (lf 999906875724562464) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 120407194837147) (lf 8265096193911231774748) (lf 120407194837147) (lf 120407194837147)) (node (lf 12953526453) (lf 1035953265735155812) (lf 12953526453) (lf 12953526453)) (node (lf 6376087579) (lf 138004682096720) (lf 6376087579) (lf 6376087579)) (node (lf 3162395) (lf 999907975236288582) (lf 3162395) (lf 3162395)))) (node (node (node (lf 13221568645) (lf 1116976279532273688) (lf 13221568645) (lf 13221568645)) (node (lf 11476983971) (lf 8412580087702768582708) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 134700107169812) (lf 55531042086981) (lf 55531042086981)) (node (lf 61029808365607) (lf 7010456379322219577356) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1187857) (lf 7084252369413516525592) (lf 1187857) (lf 1187857)) (node (lf 837765199746654370) (lf 9150593969139103825978) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 121509793800333) (lf 134704670638112) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129454063665) (lf 6493992586751244533782) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7822230218758660702340) (lf 8412724187497681911832) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16174686383) (lf 9150621000632472748108) (lf 16174686383) (lf 16174686383)) (node (lf 14967054535) (lf 134701986414640) (lf 14967054535) (lf 14967054535)) (node (lf 770110) (lf 8781505953182282924068) (lf 770110) (lf 770110))) (node (node (lf 15944730714125) (lf 9150620974244193681436) (lf 15944730714125) (lf 15944730714125)) (node (lf 34088820293674) (lf 134699301470216) (lf 34088820293674) (lf 34088820293674)) (node (lf 15101304989) (lf 5534689829625983565832) (lf 15101304989) (lf 15101304989)) (lf 3326247))) (node (node (node (lf 1122313) (lf 1026919680147488820) (lf 1122313) (lf 1122313)) (node (lf 99517413499043) (lf 954862084163272756) (lf 99517413499043) (lf 99517413499043)) (node (lf 14295801989) (lf 1130500273559961622) (lf 14295801989) (lf 14295801989)) (node (lf 9076870067985174806694) (lf 882806691430170636) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1543675923) (lf 774702705905336344) (lf 1543675923) (lf 1543675923)) (node (lf 95119232770189) (lf 9150503900445091135552) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 1130512369127571492) (lf 7449731143) (lf 7449731143)) (node (lf 2023669) (lf 101165404782618) (lf 2023669) (lf 2023669))) (node (node (lf 48929945346057) (lf 7527046286976412385308) (lf 48929945346057) (lf 48929945346057)) (node (lf 3557187619) (lf 8855464092651374805076) (lf 3557187619) (lf 3557187619)) (node (lf 1108007568620961942) (lf 134706147819630) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 3285391) (lf 7231979454286396899370) (lf 3285391) (lf 3285391))) (node (node (lf 4228128799) (lf 837764095804915756) (lf 4228128799) (lf 4228128799)) (node (lf 4362592315) (lf 134699301863432) (lf 4362592315) (lf 4362592315)) (node (lf 15101321375) (lf 972852292208558088) (lf 15101321375) (lf 15101321375)) (lf 3162439)))) (node (node (node (node (lf 286739) (lf 3277151) (lf 286739) (lf 286739)) (node (lf 35736342732825) (lf 8486457131592242069548) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738356162593) (lf 134702523580428) (lf 35738356162593) (lf 35738356162593)) (node (lf 6913040483) (lf 5534689831825006821388) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552868493) (lf 1117004866834595916) (lf 112711552868493) (lf 112711552868493)) (node (lf 11879637157) (lf 1080962874132480052) (lf 11879637157) (lf 11879637157)) (node (lf 15503843527) (lf 1130500273828397082) (lf 15503843527) (lf 15503843527)) (node (lf 1080994217999302828) (lf 7231889370199221420052) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 29139004465171) (lf 8855274908481676066840) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702699) (lf 1026926275271098432) (lf 11879702699) (lf 11879702699)) (node (lf 12470404363979179180050) (lf 1130522264866586662) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 16712130791) (lf 118759604551712) (lf 16712130791) (lf 16712130791))) (node (node (lf 972878684850667656) (lf 9150422815860589019164) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1098979476296319140) (lf 1080983764853407834) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16711884953) (lf 138001997496390) (lf 16711884953) (lf 16711884953)) (node (lf 3293455) (lf 12348883024) (lf 3293455) (lf 3293455)))) (node (node (node (lf 872488965) (lf 702645113813434392) (lf 872488965) (lf 872488965)) (node (lf 2617548835) (lf 9150620983040286703660) (lf 2617548835) (lf 2617548835)) (node (lf 581699) (lf 1103473178103300116) (lf 581699) (lf 581699)) (node (lf 55531914428452) (lf 675616912067182604) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 9961593105864873607174) (lf 1117015861950873696) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 8486457139288823463994) (lf 1400875) (lf 1400875)) (node (lf 7181393999) (lf 138000118136864) (lf 7181393999) (lf 7181393999)) (node (lf 132507192058063) (lf 8781343815899115896854) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 99516339658901) (lf 8043735262827291246616) (lf 99516339658901) (lf 99516339658901)) (node (lf 62126769446957) (lf 8412697194487219961932) (lf 62126769446957) (lf 62126769446957)) (node (lf 46734747664404) (lf 138000118644778) (lf 46734747664404) (lf 46734747664404)) (node (lf 2056429) (lf 118754235842592) (lf 2056429) (lf 2056429))) (node (node (lf 102815008776339) (lf 9150539909450900865052) (lf 102815008776339) (lf 102815008776339)) (node (lf 16711622837) (lf 1117018059967381604) (lf 16711622837) (lf 16711622837)) (node (lf 122610245066907) (lf 1130534362850115672) (lf 122610245066907) (lf 122610245066907)) (node (lf 3178785) (lf 118754235842640) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074183301) (lf 1116978478555529244) (lf 11074183301) (lf 11074183301)) (node (lf 15235113123) (lf 9150449850652492824628) (lf 15235113123) (lf 15235113123)) (node (lf 11953940561512599404548) (lf 134700107366420) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407143526599) (lf 855760899175350284) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 5435957261) (lf 8486204919017992585240) (lf 5435957261) (lf 5435957261)) (node (lf 102266259726498) (lf 8855473085556978401338) (lf 102266259726498) (lf 102266259726498)) (node (lf 129757137707148) (lf 16845176864) (lf 129757137707148) (lf 129757137707148)) (node (lf 62129386946608) (lf 6494019608349008805910) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 2080579607) (lf 9150593950447406153752) (lf 2080579607) (lf 2080579607)) (node (lf 16174686381) (lf 8412697198885266473044) (lf 16174686381) (lf 16174686381)) (node (lf 14564253847) (lf 134702926594110) (lf 14564253847) (lf 14564253847)) (node (lf 17249018049) (lf 828759099599880230) (lf 17249018049) (lf 17249018049))) (node (node (lf 15944663597068) (lf 7084360466799689891884) (lf 15944663597068) (lf 15944663597068)) (node (lf 105015911276699) (lf 1103473177297993736) (lf 105015911276699) (lf 105015911276699)) (node (lf 1826911) (lf 675614713043927048) (lf 1826911) (lf 1826911)) (lf 3309867))) (node (node (node (lf 1188963496369373188) (lf 1080962875676033076) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 11611185285) (lf 8412697181293080428596) (lf 11611185285) (lf 11611185285)) (node (lf 125907840311429) (lf 1130507970141470742) (lf 125907840311429) (lf 125907840311429)) (node (lf 66528037642341) (lf 7305766414088694906892) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5570224147) (lf 7084360455804573614104) (lf 5570224147) (lf 5570224147)) (node (lf 792728653582860428) (lf 8486457142587358347328) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040845519) (lf 1130525563267301412) (lf 16040845519) (lf 16040845519)) (node (lf 2007219) (lf 1071941381091754010) (lf 2007219) (lf 2007219))) (node (node (lf 48930482233353) (lf 9150359765465805717532) (lf 48930482233353) (lf 48930482233353)) (node (lf 417811) (lf 9150621005030519259220) (lf 417811) (lf 417811)) (node (lf 53332287332377) (lf 1103500668712976446) (lf 53332287332377) (lf 53332287332377)) (node (lf 3350935) (lf 1071950177185366058) (lf 3350935) (lf 3350935))) (node (node (lf 6375596059) (lf 8043645201829859950636) (lf 6375596059) (lf 6375596059)) (node (lf 4362592303) (lf 1103503963624030216) (lf 4362592303) (lf 4362592303)) (node (lf 1843297) (lf 6493992579054663139336) (lf 1843297) (lf 1843297)) (lf 3293511)))) (node (node (node (node (lf 1106053) (lf 3178857) (lf 1106053) (lf 1106053)) (node (lf 53330676293661) (lf 8265123224305089069100) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362469408) (lf 1130512367516958732) (lf 4362469408) (lf 4362469408)) (node (lf 106993846205060452603936802) (lf 6124985642184786214924) (lf 106993846205060452603936802) (lf 106993846205060452603936802))) (node (node (lf 112711552966797) (lf 1008922873824018516) (lf 112711552966797) (lf 112711552966797)) (node (lf 11879637129) (lf 8043645209526441345082) (lf 11879637129) (lf 11879637129)) (node (lf 14564237449) (lf 1130511268944838682) (lf 14564237449) (lf 14564237449)) (node (lf 62129856929871) (lf 855785094202769428) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 46732801155093) (lf 8043645190834743672856) (lf 46732801155093) (lf 46732801155093)) (node (lf 11745452199) (lf 8855473088855513284672) (lf 11745452199) (lf 11745452199)) (node (lf 14295916691) (lf 1103512761730449446) (lf 14295916691) (lf 14295916691)) (node (lf 8121024600) (lf 882809985133166624) (lf 8121024600) (lf 8121024600))) (node (node (lf 50031738724379) (lf 8412580074508629049372) (lf 50031738724379) (lf 50031738724379)) (node (lf 1098979476296204436) (lf 1026943867457142880) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16711885013) (lf 134703462809670) (lf 16711885013) (lf 16711885013)) (node (lf 3227925) (lf 130854232637544) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1409392645) (lf 918817895927611416) (lf 1409392645) (lf 1409392645)) (node (lf 2886000675) (lf 7084387492795500675124) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 1130500273425743892) (lf 14161584323) (lf 14161584323)) (node (lf 1099008066820260004) (lf 7010438364923710062604) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1695889) (lf 1080990363466727526) (lf 1695889) (lf 1695889)) (node (lf 58827831894059) (lf 8486484160886587736122) (lf 58827831894059) (lf 58827831894059)) (node (lf 1486246157188972620) (lf 16845832224) (lf 1486246157188972620) (lf 1486246157188972620)) (node (lf 1080995317645164718) (lf 855766396733489174) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117110136316053) (lf 954846691000483864) (lf 117110136316053) (lf 117110136316053)) (node (lf 11216124826914795126800) (lf 8412724216084984234060) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510330671253) (lf 1130507971886301232) (lf 121510330671253) (lf 121510330671253)) (node (lf 2105565) (lf 828753601907441700) (lf 2105565) (lf 2105565))) (node (node (lf 837756402579759250) (lf 8486511165991677591580) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 136902151184537) (lf 9150666050922397696102) (lf 136902151184537) (lf 136902151184537)) (node (lf 1126020867820241050) (lf 134706147213416) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3326241) (lf 1071975465952804952) (lf 3326241) (lf 3326241)))) (node (node (node (lf 73735) (lf 1008900883591462956) (lf 73735) (lf 73735)) (node (lf 29140078338053) (lf 8486421107193269551156) (lf 29140078338053) (lf 29140078338053)) (node (lf 15369543875) (lf 1130488178931875862) (lf 15369543875) (lf 15369543875)) (node (lf 135805726941351) (lf 1071933684510359564) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 3288604689) (lf 6641602569237720039448) (lf 3288604689) (lf 3288604689)) (node (lf 24741897609229) (lf 9150666026733141884986) (lf 24741897609229) (lf 24741897609229)) (node (lf 663631) (lf 1130494776941264932) (lf 663631) (lf 663631)) (node (lf 132507124990128) (lf 999900282413105174) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10671546515) (lf 9150611964845915668504) (lf 10671546515) (lf 10671546515)) (node (lf 12953460881) (lf 9150566961834990714964) (lf 12953460881) (lf 12953460881)) (node (lf 16577716423) (lf 138001998348358) (lf 16577716423) (lf 16577716423)) (node (lf 1157561459784024256) (lf 101166210482214) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 86321998758028) (lf 8264952087519248678956) (lf 86321998758028) (lf 86321998758028)) (node (lf 1126004372998078618) (lf 1130500272620437512) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 6510338079) (lf 7969669054559328321544) (lf 6510338079) (lf 6510338079)) (lf 3260721))) (node (node (node (lf 1187977) (lf 102261695397895) (lf 1187977) (lf 1187977)) (node (lf 15369281669) (lf 8412724202890844700724) (lf 15369281669) (lf 15369281669)) (node (lf 1468216364241534982) (lf 134700241387542) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 1621361844068098150) (lf 1071933684510949388) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 10403094675) (lf 8264952076524132401176) (lf 10403094675) (lf 10403094675)) (node (lf 1062946280693858444) (lf 8265123235300205346880) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192781) (lf 1130534359360454692) (lf 62128917192781) (lf 62128917192781)) (node (lf 2023603) (lf 855774093314916384) (lf 2023603) (lf 2023603))) (node (node (lf 119307280507029) (lf 8043591149838238384156) (lf 119307280507029) (lf 119307280507029)) (node (lf 12550824099) (lf 8412724223781565628506) (lf 12550824099) (lf 12550824099)) (node (lf 1549291054346960920) (lf 138001460822078) (lf 1549291054346960920) (lf 1549291054346960920)) (node (lf 3260681) (lf 972874282441506864) (lf 3260681) (lf 3260681))) (node (node (lf 10671579287) (lf 864785693569187884) (lf 10671579287) (lf 10671579287)) (node (lf 4228341791) (lf 1103512759717183496) (lf 4228341791) (lf 4228341791)) (node (lf 53332287299617) (lf 855785093397463048) (lf 53332287299617) (lf 53332287299617)) (lf 3293515)))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 1204359) (lf 1204359)) (node (lf 53330676293649) (lf 8855419034664868462636) (lf 53330676293649) (lf 53330676293649)) (node (lf 106115624272048) (lf 134699570495500) (lf 106115624272048) (lf 106115624272048)) (node (lf 15504007363) (lf 7010429357724455305228) (lf 15504007363) (lf 15504007363))) (node (node (lf 918828892453732493) (lf 1008926172358901850) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416491657) (lf 864793390150582330) (lf 12416491657) (lf 12416491657)) (node (lf 118760544960648) (lf 1130525562596212762) (lf 118760544960648) (lf 118760544960648)) (node (lf 7449960551) (lf 693636808134836246) (lf 7449960551) (lf 7449960551))) (node (node (lf 83418980732527781374738436) (lf 864774698452910104) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 9150666030031676768320) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 1130507971483648042) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315284696) (lf 999903577189629984) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10404368998033204142098) (lf 8265060165114212745244) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 4161159206) (lf 9150621011627589025888) (lf 4161159206) (lf 4161159206)) (node (lf 136904298930329) (lf 138003608223824) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227927) (lf 8191327250706466537534) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630683653) (lf 1035911486239457304) (lf 4630683653) (lf 4630683653)) (node (lf 11208532131) (lf 7527136372163099492404) (lf 11208532131) (lf 11208532131)) (node (lf 1017928977795809475) (lf 1103489670777962516) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 1892455) (lf 675616916899020812) (lf 1892455) (lf 1892455))) (node (node (lf 1433759) (lf 136348502524010) (lf 1433759) (lf 1433759)) (node (lf 10994736881380318601250) (lf 8412724206189379584058) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 5436448781) (lf 134703462531104) (lf 5436448781) (lf 5436448781)) (node (lf 1974385) (lf 999881586956828694) (lf 1974385) (lf 1974385))) (node (node (lf 117110136283269) (lf 8412697165899917639704) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879702701) (lf 8486529206778466173004) (lf 11879702701) (lf 11879702701)) (node (lf 9003002017000365523092) (lf 134701986218032) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1153058959936815324) (lf 855785095276511268) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 981886983952621714) (lf 8486529180390187106332) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34638576115755) (lf 1130484879457419272) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832853197) (lf 6124949611188743929864) (lf 14832853197) (lf 14832853197)) (lf 3211559))) (node (node (node (lf 1122439) (lf 864790093561856052) (lf 1122439) (lf 1122439)) (node (lf 10773348923200854310916) (lf 8043735278220454035508) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 14295867589) (lf 1103473178237517846) (lf 14295867589) (lf 14295867589)) (node (lf 1108016365720846502) (lf 7969759128750899150860) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11879456909) (lf 8043555118842196099096) (lf 11879456909) (lf 11879456909)) (node (lf 24741830492172) (lf 8412634137495366893632) (lf 24741830492172) (lf 24741830492172)) (node (lf 647239) (lf 134702523777060) (lf 647239) (lf 647239)) (node (lf 811091) (lf 882787995705966614) (lf 811091) (lf 811091))) (node (node (lf 13745439023113) (lf 1116976278525526040) (lf 13745439023113) (lf 13745439023113)) (node (lf 8855301943827497320592) (lf 8855446078252865290324) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1108007568621060294) (lf 138003206307928) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 3219847) (lf 1071957877524906022) (lf 3219847) (lf 3219847))) (node (node (lf 120956816359564) (lf 8855247897879028072492) (lf 120956816359564) (lf 120956816359564)) (node (lf 1564735) (lf 1130507969201946632) (lf 1564735) (lf 1564735)) (node (lf 15101321435) (lf 747672307484590088) (lf 15101321435) (lf 15101321435)) (lf 3178821))) (node (node (node (lf 42334217805837) (lf 981890277923356679) (lf 42334217805837) (lf 42334217805837)) (node (lf 125906229436549) (lf 9150593965840568942644) (lf 125906229436549) (lf 125906229436549)) (node (lf 13893165251) (lf 134700241584150) (lf 13893165251) (lf 13893165251)) (node (lf 7181459499) (lf 7010456383720266088468) (lf 7181459499) (lf 7181459499))) (node (node (lf 12013723795) (lf 8855247886883911794712) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 8855419045659984740416) (lf 4228259887) (lf 4228259887)) (node (lf 12396716465226540220432) (lf 134702523793446) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1859795) (lf 891803990382395424) (lf 1859795) (lf 1859795))) (node (node (lf 101715094446217) (lf 810733701947621404) (lf 101715094446217) (lf 101715094446217)) (node (lf 29140480991253) (lf 9150593986731289870426) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777877) (lf 1130512371275055172) (lf 1777877) (lf 1777877)) (node (lf 3195149) (lf 104465953325118) (lf 3195149) (lf 3195149))) (node (node (lf 14966579351) (lf 8265060173910305767468) (lf 14966579351) (lf 14966579351)) (node (lf 106115691405471) (lf 1130485979237498892) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332220182560) (lf 999900281473581064) (lf 53332220182560) (lf 53332220182560)) (lf 3293521))))) (node (node (node (node (node (lf 286725) (lf 3277145) (lf 286725) (lf 286725)) (node (lf 35736342749209) (lf 8043735273822407524396) (lf 35736342749209) (lf 35736342749209)) (node (lf 105565935485086) (lf 1130496974353940492) (lf 105565935485086) (lf 105565935485086)) (node (lf 140752589668568) (lf 972852293282758664) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 95117487743109) (lf 1116998269764829248) (lf 95117487743109) (lf 95117487743109)) (node (lf 15503515811) (lf 1035926877456089140) (lf 15503515811) (lf 15503515811)) (node (lf 1892551) (lf 1130493676758532122) (lf 1892551) (lf 1892551)) (node (lf 15906676941) (lf 7231862348601457147924) (lf 15906676941) (lf 15906676941))) (node (node (lf 1220629) (lf 8264979098121896673304) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 8855446067257749012544) (lf 4228243495) (lf 4228243495)) (node (lf 5704933443) (lf 1130512369261789222) (lf 5704933443) (lf 5704933443)) (node (lf 2007269) (lf 107764488110112) (lf 2007269) (lf 2007269))) (node (node (lf 972861642219094152) (lf 8043618171436002656284) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 101716973740197) (lf 1035947768177016922) (lf 101716973740197) (lf 101716973740197)) (node (lf 15101272217) (lf 1103512763743715396) (lf 15101272217) (lf 15101272217)) (node (lf 3211535) (lf 107764488405060) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597603) (lf 3252619) (lf 1597603) (lf 1597603)) (node (lf 87046201075363972919787536) (lf 9150593961442522431532) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1597507) (lf 137998641659924) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 8191020978444014092300) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 385055) (lf 1117012563415990362) (lf 385055) (lf 385055)) (node (lf 101166211170440) (lf 918836585679126586) (lf 101166211170440) (lf 101166211170440)) (node (lf 7181279299) (lf 137999715434528) (lf 7181279299) (lf 7181279299)) (node (lf 7449927759) (lf 7010456384819777716246) (lf 7449927759) (lf 7449927759))) (node (node (lf 117108525670547) (lf 8412634115505134338072) (lf 117108525670547) (lf 117108525670547)) (node (lf 62125695688749) (lf 954875278302806092) (lf 62125695688749) (lf 62125695688749)) (node (lf 48933972254741) (lf 1130522265135022122) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056411) (lf 108857020432416) (lf 2056411) (lf 2056411))) (node (node (lf 102814874558611) (lf 8412670146501176623132) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115288703129) (lf 8855473108646722584676) (lf 106115288703129) (lf 106115288703129)) (node (lf 6107586587) (lf 1103503968992739416) (lf 6107586587) (lf 6107586587)) (node (lf 3195163) (lf 1071965570347958342) (lf 3195163) (lf 3195163)))) (node (node (node (lf 10000375941) (lf 810733698323546119) (lf 10000375941) (lf 10000375941)) (node (lf 12013854883) (lf 8486367063997741006900) (lf 12013854883) (lf 12013854883)) (node (lf 46734412128261) (lf 137998642053140) (lf 46734412128261) (lf 46734412128261)) (node (lf 61029808136231) (lf 693631313797922828) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1140957193) (lf 7822122132363240767512) (lf 1140957193) (lf 1140957193)) (node (lf 95669055742114) (lf 1026922976736215098) (lf 95669055742114) (lf 95669055742114)) (node (lf 130305886822541) (lf 134705073340448) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129789796432) (lf 7969732112650693017622) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 7822230220957683957892) (lf 8486511163792654336024) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132504104607919) (lf 1117004865827848268) (lf 132504104607919) (lf 132504104607919)) (node (lf 16577716441) (lf 138000521297968) (lf 16577716441) (lf 16577716441)) (node (lf 7382745150) (lf 1071946878650482724) (lf 7382745150) (lf 7382745150))) (node (node (lf 18143888187405) (lf 1080949679992946716) (lf 18143888187405) (lf 18143888187405)) (node (lf 34088820293658) (lf 137997836353544) (lf 34088820293658) (lf 34088820293658)) (node (lf 14832804045) (lf 666607513789169672) (lf 14832804045) (lf 14832804045)) (lf 3162411))) (node (node (node (lf 9739988966106397196292) (lf 1035926879402246196) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125905692565667) (lf 8855392017465150701620) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543813) (lf 134702523662358) (lf 15369543813) (lf 15369543813)) (node (lf 62129454243941) (lf 101164465651724) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812111379) (lf 8855211858086892765208) (lf 1812111379) (lf 1812111379)) (node (lf 130303739125901) (lf 8043735284817523802176) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449862223) (lf 134701180911652) (lf 7449862223) (lf 7449862223)) (node (lf 2056437) (lf 855768595756744730) (lf 2056437) (lf 2056437))) (node (node (lf 18143619751945) (lf 7822194192156302082076) (lf 18143619751945) (lf 18143619751945)) (node (lf 3557187603) (lf 9150611997831264501844) (lf 3557187603) (lf 3557187603)) (node (lf 1108007568218308758) (lf 138004682702958) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 3293443) (lf 7305766430581369323562) (lf 3293443) (lf 3293443))) (node (node (lf 6375612447) (lf 9150422824656682041388) (lf 6375612447) (lf 6375612447)) (node (lf 4362592303) (lf 137997836746760) (lf 4362592303) (lf 4362592303)) (node (lf 14967070927) (lf 74773770272776) (lf 14967070927) (lf 14967070927)) (lf 3211591)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 53328528777241) (lf 954857686116761644) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738289045536) (lf 1130507969470382092) (lf 35738289045536) (lf 35738289045536)) (node (lf 7181475939) (lf 5682263784414951669772) (lf 7181475939) (lf 7181475939))) (node (node (lf 95118293049477) (lf 981901273039798279) (lf 95118293049477) (lf 95118293049477)) (node (lf 12416508069) (lf 1116991671688314932) (lf 12416508069) (lf 12416508069)) (node (lf 14564253893) (lf 138001058578458) (lf 14564253893) (lf 14564253893)) (node (lf 1957999) (lf 765693305882492948) (lf 1957999) (lf 1957999))) (node (node (lf 46732801122323) (lf 9150422813661565763608) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702695) (lf 8855464081656258527296) (lf 11879702695) (lf 11879702695)) (node (lf 1745107) (lf 1130525563401519142) (lf 1745107) (lf 1745107)) (node (lf 2040055) (lf 122058139484192) (lf 2040055) (lf 2040055))) (node (node (lf 972878684850651272) (lf 7822284264148849655836) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1098979476296319124) (lf 1117012562409242714) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101272277) (lf 1103500669249847366) (lf 15101272277) (lf 15101272277)) (node (lf 3326223) (lf 130854232637520) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409359877) (lf 774702707851493400) (lf 1409359877) (lf 1409359877)) (node (lf 2885984291) (lf 1080958476085968940) (lf 2885984291) (lf 2885984291)) (node (lf 680003) (lf 1130494775867523092) (lf 680003) (lf 680003)) (node (lf 57181383196708) (lf 6051207673089068548108) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 1187975) (lf 1035953267681312868) (lf 1187975) (lf 1187975)) (node (lf 58827026571307) (lf 8855392020763685584954) (lf 58827026571307) (lf 58827026571307)) (node (lf 7181393987) (lf 134701985955872) (lf 7181393987) (lf 7181393987)) (node (lf 132507192058031) (lf 738672804677025814) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525703317) (lf 8265096191712208519192) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695672337) (lf 8486484170782192386124) (lf 62125695672337) (lf 62125695672337)) (node (lf 48384216432660) (lf 1130534359763107882) (lf 48384216432660) (lf 48384216432660)) (node (lf 2056413) (lf 1071975465952673824) (lf 2056413) (lf 2056413))) (node (node (lf 120407194820755) (lf 8855419025868775440412) (lf 120407194820755) (lf 120407194820755)) (node (lf 136901614280857) (lf 9150666049822886068324) (lf 136901614280857) (lf 136901614280857)) (node (lf 1126021967399051474) (lf 134705073422430) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3211553) (lf 1071975465952673872) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221666949) (lf 918828891043889196) (lf 13221666949) (lf 13221666949)) (node (lf 8338730055520019054755) (lf 7822338320538517733428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940565910645915652) (lf 137998642249748) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 131407143526567) (lf 891789696731185164) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 2214731785) (lf 702645111867277336) (lf 2214731785) (lf 2214731785)) (node (lf 1417261) (lf 9150620990736868098106) (lf 1417261) (lf 1417261)) (node (lf 1062970472097415308) (lf 134706147213344) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 132507192107185) (lf 855785094336987158) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10256524826167014998022) (lf 8486529178191163850776) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 106114751766673) (lf 8486484175180238897236) (lf 106114751766673) (lf 106114751766673)) (node (lf 16577667223) (lf 138001461477438) (lf 16577667223) (lf 16577667223)) (node (lf 17248952545) (lf 855785095410728998) (lf 17248952545) (lf 17248952545))) (node (node (lf 17594132365324) (lf 7527082324569524437036) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015911211163) (lf 1130494775062216712) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690034767) (lf 6051207670890045292552) (lf 53332690034767) (lf 53332690034767)) (lf 3178801))) (node (node (node (lf 1188963496839159814) (lf 1116991671687872519) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 15369347237) (lf 981883681927544884) (lf 15369347237) (lf 15369347237)) (node (lf 125908377182341) (lf 1103489670912180246) (lf 125908377182341) (lf 125908377182341)) (node (lf 13282196226605860044900) (lf 8781505939988143390732) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 3422773267) (lf 7527082313574408159256) (lf 3422773267) (lf 3422773267)) (node (lf 1062946280693907620) (lf 954868681233039424) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130856783569094) (lf 134701181108260) (lf 130856783569094) (lf 130856783569094)) (node (lf 2056439) (lf 828753601236353050) (lf 2056439) (lf 2056439))) (node (node (lf 396330512580509704) (lf 7084360458003596869660) (lf 396330512580509704) (lf 396330512580509704)) (node (lf 12550840499) (lf 1080980466318524500) (lf 12550840499) (lf 12550840499)) (node (lf 66526426865689) (lf 1130522266477199422) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178761) (lf 855785096081817648) (lf 3178761) (lf 3178761))) (node (node (lf 4228112407) (lf 8265006130714777223212) (lf 4228112407) (lf 4228112407)) (node (lf 4362592287) (lf 1130525561388253192) (lf 4362592287) (lf 4362592287)) (node (lf 53332690018385) (lf 7969732104954111623176) (lf 53332690018385) (lf 53332690018385)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3211625) (lf 1204357) (lf 1204357)) (node (lf 35736342700049) (lf 8412697176895033917484) (lf 35736342700049) (lf 35736342700049)) (node (lf 106115691389105) (lf 137998105182220) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 6272559594774731063308) (lf 15504023779) (lf 15504023779))) (node (node (lf 774704907479523460) (lf 1080980466318344199) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12416508041) (lf 8265006138411358617658) (lf 12416508041) (lf 12416508041)) (node (lf 14497136836) (lf 1130512368456482842) (lf 14497136836) (lf 14497136836)) (node (lf 7584211047) (lf 891813891221798932) (lf 7584211047) (lf 7584211047))) (node (node (lf 29139004465157) (lf 8265006119719660945432) (lf 29139004465157) (lf 29139004465157)) (node (lf 12819226795) (lf 9150620994035402981440) (lf 12819226795) (lf 12819226795)) (node (lf 1794259) (lf 1130534359494672422) (lf 1794259) (lf 1794259)) (node (lf 991336) (lf 891817184522125344) (lf 991336) (lf 991336))) (node (node (lf 50031738740763) (lf 8486367050803601473564) (lf 50031738740763) (lf 50031738740763)) (node (lf 4228276263) (lf 8855464099248444571744) (lf 4228276263) (lf 4228276263)) (node (lf 14564368537) (lf 1103512763877933126) (lf 14564368537) (lf 14564368537)) (node (lf 3277077) (lf 8781532989073698357310) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 954846692946640920) (lf 2483134469) (lf 2483134469)) (node (lf 3422871587) (lf 8264979113515059462196) (lf 3422871587) (lf 3422871587)) (node (lf 15235326147) (lf 134702523645972) (lf 15235326147) (lf 15235326147)) (node (lf 1099004218327990436) (lf 7231799293808627335180) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1302663) (lf 1117019160485757030) (lf 1302663) (lf 1302663)) (node (lf 10994520702001000833058) (lf 981886980462428218) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1486246157188972610) (lf 134702925594656) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 131957436039342) (lf 891795194289324054) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 99516339626117) (lf 8855392002071987912728) (lf 99516339626117) (lf 99516339626117)) (node (lf 91882494649641645491191824) (lf 8486511192379956658252) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002018649834406084) (lf 1103489672657010736) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007277) (lf 7969759141945038684196) (lf 2007277) (lf 2007277))) (node (node (lf 981871590655615122) (lf 1008892085552283676) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 16711622809) (lf 1117024657037197418) (lf 16711622809) (lf 16711622809)) (node (lf 1126021967331868826) (lf 138004682096744) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3178789))) (node (node (node (lf 188423) (lf 1035922481355735084) (lf 188423) (lf 188423)) (node (lf 55528894341157) (lf 918833287144243252) (lf 55528894341157) (lf 55528894341157)) (node (lf 117111747289283) (lf 134700240994326) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143297191) (lf 7010501415318493364236) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 5436088337) (lf 7084324427007554584600) (lf 5436088337) (lf 5436088337)) (node (lf 26941055082509) (lf 7822338327135587500096) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 1130496975964553252) (lf 5436465223) (lf 5436465223)) (node (lf 1153054011731837104) (lf 101165136936982) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 711652314142883974) (lf 8855473066865280729112) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16174817457) (lf 8412724220483030745172) (lf 16174817457) (lf 16174817457)) (node (lf 14966907031) (lf 16443179088) (lf 14966907031) (lf 14966907031)) (node (lf 3162371) (lf 972878685722574886) (lf 3162371) (lf 3162371))) (node (node (lf 120956816408724) (lf 8412526040109193527340) (lf 120956816408724) (lf 120956816408724)) (node (lf 1126004372998013082) (lf 134702523547656) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 6376087631) (lf 675614717875765256) (lf 6376087631) (lf 6376087631)) (lf 3309873))) (node (node (node (lf 1253513) (lf 1116994970222804999) (lf 1253513) (lf 1253513)) (node (lf 99517413499013) (lf 8486511179185817124916) (lf 99517413499013) (lf 99517413499013)) (node (lf 12027736546106338197510) (lf 137998776270870) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1621361844068098148) (lf 675621310113693716) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 12013707411) (lf 8412526029114077249560) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 8412697187890150195264) (lf 1433647) (lf 1433647)) (node (lf 62127843418129) (lf 1130496976098770982) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056419) (lf 972867685371379744) (lf 2056419) (lf 2056419))) (node (node (lf 101715094462601) (lf 8264952078723155656732) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550824083) (lf 8486511200076538052698) (lf 12550824083) (lf 12550824083)) (node (lf 1549304248486494232) (lf 1103512763341062206) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 3293449) (lf 96764003221552) (lf 3293449) (lf 3293449))) (node (node (lf 12819095707) (lf 8855301941074556616748) (lf 12819095707) (lf 12819095707)) (node (lf 516143) (lf 1130534357481406472) (lf 516143) (lf 516143)) (node (lf 53332622901328) (lf 891813890416492552) (lf 53332622901328) (lf 53332622901328)) (lf 3178833)))) (node (node (node (node (lf 1335431) (lf 3244399) (lf 1335431) (lf 1335431)) (node (lf 87045020344130017658339344) (lf 9150566939844758159404) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1153027620231119024) (lf 1130534357749841932) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504007331) (lf 7231790286609372577804) (lf 15504007331) (lf 15504007331))) (node (node (lf 918828892453707908) (lf 1035947770123173978) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12416589961) (lf 8855301948771138011194) (lf 12416589961) (lf 12416589961)) (node (lf 14497136776) (lf 134700510019610) (lf 14497136776) (lf 14497136776)) (node (lf 61030076833871) (lf 6125012669280108625942) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 86321931657363) (lf 8855301930079440338968) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040583343) (lf 8043735291414593568844) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 1130511270018580522) (lf 14698569875) (lf 14698569875)) (node (lf 1153058410315284664) (lf 104460584468512) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10404369013426501156891) (lf 8486421093999130017820) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4161159190) (lf 1080987063388291168) (lf 4161159190) (lf 4161159190)) (node (lf 16711884953) (lf 16442523728) (lf 16711884953) (lf 16711884953)) (node (lf 3277079) (lf 972881980096708670) (lf 3277079) (lf 3277079)))) (node (node (node (lf 4630814725) (lf 83571944275992) (lf 4630814725) (lf 4630814725)) (node (lf 11476967587) (lf 7822284277342989189172) (lf 11476967587) (lf 11476967587)) (node (lf 1613893) (lf 1130511268542185492) (lf 1613893) (lf 1613893)) (node (lf 61029942616135) (lf 8781325796003048243212) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1695903) (lf 1117024658043895920) (lf 1695903) (lf 1695903)) (node (lf 102816082665643) (lf 8486511182484352008250) (lf 102816082665643) (lf 102816082665643)) (node (lf 5167947789) (lf 138001997414432) (lf 5167947789) (lf 5167947789)) (node (lf 62129856913489) (lf 82470351667222) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6641530511650192507012) (lf 981868288764755992) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783085) (lf 8855464088253328293964) (lf 106114751783085) (lf 106114751783085)) (node (lf 9003002018649834291348) (lf 138000521101360) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 7449862207) (lf 101166076264484) (lf 7449862207) (lf 7449862207))) (node (node (lf 1286173) (lf 8855464061865049227292) (lf 1286173) (lf 1286173)) (node (lf 34638576115739) (lf 1103464381204840456) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832853149) (lf 6272523563778688778248) (lf 14832853149) (lf 14832853149)) (lf 3227943))) (node (node (node (lf 1237127) (lf 954862086109429812) (lf 1237127) (lf 1237127)) (node (lf 11611185315) (lf 8265096207105371308084) (lf 11611185315) (lf 11611185315)) (node (lf 15369609413) (lf 1130494776001740822) (lf 15369609413) (lf 15369609413)) (node (lf 1071983720075411622) (lf 7010555458514021908492) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 11879456905) (lf 8264916047727113371672) (lf 11879456905) (lf 11879456905)) (node (lf 26391299260428) (lf 8486421113790339317824) (lf 26391299260428) (lf 26391299260428)) (node (lf 778319) (lf 138001058660388) (lf 778319) (lf 778319)) (node (lf 811059) (lf 972859989864153110) (lf 811059) (lf 811059))) (node (node (lf 48929945346069) (lf 9150666008041444212760) (lf 48929945346069) (lf 48929945346069)) (node (lf 1466419) (lf 9150593983432754987092) (lf 1466419) (lf 1466419)) (node (lf 999917878626533526) (lf 134705074077790) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 3227907) (lf 8781505954281794551846) (lf 3227907) (lf 3227907))) (node (node (lf 1302559) (lf 9150395803058917769260) (lf 1302559) (lf 1302559)) (node (lf 4362592315) (lf 1103489669972656136) (lf 4362592315) (lf 4362592315)) (node (lf 123710025195727) (lf 101164196823048) (lf 123710025195727) (lf 123710025195727)) (lf 3227973))) (node (node (node (lf 9887652997286160605188) (lf 1008911878707740736) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 8412526040113556504708) (lf 8486529193584326639668) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1630403) (lf 137998776467478) (lf 1630403) (lf 1630403)) (node (lf 60480320978986) (lf 101165002129428) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 14161207443) (lf 9150395792063801491480) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 9150566950839874437184) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298487312) (lf 138001058676774) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1859763) (lf 91264834125856) (lf 1859763) (lf 1859763))) (node (node (lf 119307280490633) (lf 8855247889082935050268) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557179428) (lf 8486529214475047567450) (lf 3557179428) (lf 3557179428)) (node (lf 16711885013) (lf 134703328395332) (lf 16711885013) (lf 16711885013)) (node (lf 3244301) (lf 972881985465417790) (lf 3244301) (lf 3244301))) (node (node (lf 14966841503) (lf 8412634126500250615852) (lf 14966841503) (lf 14966841503)) (node (lf 864796144299262110) (lf 1130488178260787212) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1153045214564942040) (lf 101164197412872) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3342673))))) (node (node (node (node (node (lf 548869) (lf 3342681) (lf 548869) (lf 548869)) (node (lf 53328528793625) (lf 8265096202707324796972) (lf 53328528793625) (lf 53328528793625)) (node (lf 105015844126878) (lf 1103478675124649996) (lf 105015844126878) (lf 105015844126878)) (node (lf 140752589652184) (lf 8781623031379431981064) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 95118293082253) (lf 954875280248963148) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503581351) (lf 8855473082258443518004) (lf 15503581351) (lf 15503581351)) (node (lf 127007486173379) (lf 1130494776270176282) (lf 127007486173379) (lf 127007486173379)) (node (lf 15906676909) (lf 738671708118220820) (lf 15906676909) (lf 15906676909))) (node (node (lf 29138736029715) (lf 8412553050711841521688) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468967) (lf 9150593972437638709312) (lf 7449468967) (lf 7449468967)) (node (lf 5704933395) (lf 137999850012710) (lf 5704933395) (lf 5704933395)) (node (lf 2007253) (lf 108863999754272) (lf 2007253) (lf 2007253))) (node (node (lf 972878684850667668) (lf 8264979100320919928860) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 99517816152213) (lf 8855473103149164445786) (lf 99517816152213) (lf 99517816152213)) (node (lf 2040025) (lf 1130534361507938372) (lf 2040025) (lf 2040025)) (node (lf 3244303) (lf 108863999836230) (lf 3244303) (lf 3244303)))) (node (node (node (lf 873787397950718084) (lf 3187075) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 87046201075363972785569808) (lf 1026915280154820652) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 4765294659) (lf 1103472078591655956) (lf 4765294659) (lf 4765294659)) (node (lf 57181383442500) (lf 666609717644263436) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 647199) (lf 123152416636935) (lf 647199) (lf 647199)) (node (lf 101166882275464) (lf 9150503897146556252218) (lf 101166882275464) (lf 101166882275464)) (node (lf 7181393997) (lf 134701314785312) (lf 7181393997) (lf 7181393997)) (node (lf 7449927727) (lf 7231817313704694988822) (lf 7449927727) (lf 7449927727))) (node (node (lf 117110136283283) (lf 8855355973274968883224) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446959) (lf 8855392030659290234956) (lf 62126769446959) (lf 62126769446959)) (node (lf 48384216547396) (lf 1130525563669954602) (lf 48384216547396) (lf 48384216547396)) (node (lf 2056379) (lf 6979977248) (lf 2056379) (lf 2056379))) (node (node (lf 120407060603027) (lf 8486457122796149047324) (lf 120407060603027) (lf 120407060603027)) (node (lf 136902151184565) (lf 9150621013826612281444) (lf 136902151184565) (lf 136902151184565)) (node (lf 51683154083866) (lf 134704670769240) (lf 51683154083866) (lf 51683154083866)) (node (lf 3244315) (lf 8781650087062056714310) (lf 3244315) (lf 3244315)))) (node (node (node (lf 11074117765) (lf 810733703893778460) (lf 11074117765) (lf 11074117765)) (node (lf 15235080355) (lf 864790091615698996) (lf 15235080355) (lf 15235080355)) (node (lf 55531042021381) (lf 1103500665894404116) (lf 55531042021381) (lf 55531042021381)) (node (lf 495453140528414790) (lf 765688905285763084) (lf 495453140528414790) (lf 495453140528414790))) (node (node (lf 2214731789) (lf 8264843990133075312664) (lf 2214731789) (lf 2214731789)) (node (lf 102266259734699) (lf 9150611983537613340730) (lf 102266259734699) (lf 102266259734699)) (node (lf 129757137707204) (lf 138003608223776) (lf 129757137707204) (lf 129757137707204)) (node (lf 62129789796400) (lf 828753600967917590) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 7822230220957885309060) (lf 1008889886529028120) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953460909) (lf 9150666036628746534988) (lf 12953460909) (lf 12953460909)) (node (lf 14967054487) (lf 1103512762401538096) (lf 14967054487) (lf 14967054487)) (node (lf 17249018097) (lf 828755801064947750) (lf 17249018097) (lf 17249018097))) (node (node (lf 17594132414484) (lf 1116978477548781596) (lf 17594132414484) (lf 17594132414484)) (node (lf 32438948806682) (lf 1103472077786349576) (lf 32438948806682) (lf 32438948806682)) (node (lf 14832803997) (lf 828743704423596040) (lf 14832803997) (lf 14832803997)) (lf 3195179))) (node (node (node (lf 9739988966106397196292) (lf 98963160465415) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229436579) (lf 9150539922645040398388) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377247941) (lf 138001058545686) (lf 125908377247941) (lf 125908377247941)) (node (lf 66527500755045) (lf 101164465848332) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5570207763) (lf 9150359763266782461976) (lf 5570207763) (lf 5570207763)) (node (lf 97318390243469) (lf 8265096213702441074752) (lf 97318390243469) (lf 97318390243469)) (node (lf 14966972615) (lf 137999715794980) (lf 14966972615) (lf 14966972615)) (node (lf 2007267) (lf 84667764310042) (lf 2007267) (lf 2007267))) (node (node (lf 48930482233365) (lf 8264916049926136627228) (lf 48930482233365) (lf 48930482233365)) (node (lf 483379) (lf 1035944469642133588) (lf 483379) (lf 483379)) (node (lf 1777753) (lf 1130512370872401982) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 8781505956480817807402) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 7527136367765052981292) (lf 2080595991) (lf 2080595991)) (node (lf 4362592287) (lf 1103500665089097736) (lf 4362592287) (lf 4362592287)) (node (lf 14967070879) (lf 1071931485487104008) (lf 14967070879) (lf 14967070879)) (lf 3227975)))) (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (node (lf 35736342732817) (lf 8855392013067104190508) (lf 35736342732817) (lf 35736342732817)) (node (lf 4362584112) (lf 1130511268005314572) (lf 4362584112) (lf 4362584112)) (node (lf 7181492323) (lf 666609712812425228) (lf 7181492323) (lf 7181492323))) (node (node (lf 112710479093893) (lf 981901276059746388) (lf 112710479093893) (lf 112710479093893)) (node (lf 11208532105) (lf 9150666023434607001652) (lf 11208532105) (lf 11208532105)) (node (lf 13356277897) (lf 1103486372645683226) (lf 13356277897) (lf 13356277897)) (node (lf 62129856929895) (lf 7231916391796985692180) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 29139004497941) (lf 7527136356769936703512) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 9150611986836148224064) (lf 12819243183) (lf 12819243183)) (node (lf 14698586323) (lf 134701315325990) (lf 14698586323) (lf 14698586323)) (node (lf 2023655) (lf 12348882976) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 8043645193033766928412) (lf 1269787) (lf 1269787)) (node (lf 9002839869819446395028) (lf 9150666044325327929434) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136904298930389) (lf 1103503967784779846) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178773) (lf 118759604682840) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483101701) (lf 810731504870522904) (lf 2483101701) (lf 2483101701)) (node (lf 3422855203) (lf 1116987273641803820) (lf 3422855203) (lf 3422855203)) (node (lf 811075) (lf 1130496974890811412) (lf 811075) (lf 811075)) (node (lf 130307497435301) (lf 6272568601973985820684) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1302673) (lf 1080989263955099748) (lf 1302673) (lf 1302673)) (node (lf 58826892337187) (lf 9150539925943575281722) (lf 58826892337187) (lf 58826892337187)) (node (lf 1486237360290627650) (lf 138000520839200) (lf 1486237360290627650) (lf 1486237360290627650)) (node (lf 131957436235982) (lf 747680004065984534) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 99516071190661) (lf 8412670144302153367576) (lf 99516071190661) (lf 99516071190661)) (node (lf 62126769446929) (lf 981896876067078220) (lf 62126769446929) (lf 62126769446929)) (node (lf 117112149942421) (lf 134702523875376) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105589) (lf 122052770775072) (lf 2105589) (lf 2105589))) (node (node (lf 120409073901723) (lf 9150566931048665137180) (lf 120409073901723) (lf 120409073901723)) (node (lf 12953526425) (lf 1080990361923174502) (lf 12953526425) (lf 12953526425)) (node (lf 9224371956933029675162) (lf 138003608305758) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244321) (lf 122052770775120) (lf 3244321) (lf 3244321)))) (node (node (node (lf 13221798021) (lf 954857688062918700) (lf 13221798021) (lf 13221798021)) (node (lf 1351717) (lf 8043699249423435006004) (lf 1351717) (lf 1351717)) (node (lf 13758931139) (lf 1103512760522489876) (lf 13758931139) (lf 13758931139)) (node (lf 127008828350631) (lf 76971182915596) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 3288473609) (lf 8855139800492854706200) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131685) (lf 1080966172667363386) (lf 26941055131685) (lf 26941055131685)) (node (lf 1062970472097415308) (lf 138004682096672) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 140753663541484) (lf 101165136740374) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 10268893331) (lf 1026904285038542872) (lf 10268893331) (lf 10268893331)) (node (lf 132504104607917) (lf 981901274113589332) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967005383) (lf 134703329247300) (lf 14967005383) (lf 14967005383)) (node (lf 17248952513) (lf 882806693175001126) (lf 17248952513) (lf 17248952513))) (node (node (lf 86322065875085) (lf 7822230229749414133804) (lf 86322065875085) (lf 86322065875085)) (node (lf 102816351084699) (lf 1130496974085505032) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510338139) (lf 828744803935240200) (lf 6510338139) (lf 6510338139)) (lf 3211569))) (node (node (node (lf 1122437) (lf 1116991672695062580) (lf 1122437) (lf 1122437)) (node (lf 12148056197) (lf 8855419039062914973748) (lf 12148056197) (lf 12148056197)) (node (lf 8412670172895966150788) (lf 1103490770423824406) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1621357445551800420) (lf 7969885229540465754124) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 5570256915) (lf 7822230218754297856024) (lf 5570256915) (lf 5570256915)) (node (lf 1062946280693907596) (lf 8855392024062220468288) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 62127843434573) (lf 137999715991588) (lf 62127843434573) (lf 62127843434573)) (node (lf 2023651) (lf 7969885237237047148570) (lf 2023651) (lf 2023651))) (node (node (lf 84122774184073) (lf 7527082315773431414812) (lf 84122774184073) (lf 84122774184073)) (node (lf 12148170915) (lf 1117009263874359380) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769369) (lf 1130525565012131902) (lf 66526963769369) (lf 66526963769369)) (node (lf 3211529) (lf 101166881570864) (lf 3211529) (lf 3211529))) (node (node (lf 6375596055) (lf 8412580083304722071596) (lf 6375596055) (lf 6375596055)) (node (lf 4228341807) (lf 134699302060040) (lf 4228341807) (lf 4228341807)) (node (lf 53332690018337) (lf 828753600028393480) (lf 53332690018337) (lf 53332690018337)) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3228009) (lf 1335429) (lf 1335429)) (node (lf 53328528744465) (lf 8486484153190006341676) (lf 53328528744465) (lf 53328528744465)) (node (lf 141300197744817) (lf 1103500665357533196) (lf 141300197744817) (lf 141300197744817)) (node (lf 15369789635) (lf 6493920523659648335884) (lf 15369789635) (lf 15369789635))) (node (node (lf 918820095555379332) (lf 1080980467862077524) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416589989) (lf 8412580091001303466042) (lf 12416589989) (lf 12416589989)) (node (lf 118760544960648) (lf 137999044706330) (lf 118760544960648) (lf 118760544960648)) (node (lf 62129856897103) (lf 7969849205141493235732) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 46732801187861) (lf 8412580072309605793816) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 1080969471202246720) (lf 16040452267) (lf 16040452267)) (node (lf 1728707) (lf 1130500274902138922) (lf 1728707) (lf 1728707)) (node (lf 991320) (lf 104458973855776) (lf 991320) (lf 991320))) (node (node (lf 50031738707987) (lf 864776897476165660) (lf 50031738707987) (lf 50031738707987)) (node (lf 4228276247) (lf 9150612004428334268512) (lf 4228276247) (lf 4228276247)) (node (lf 16711950553) (lf 1130534361642156102) (lf 16711950553) (lf 16711950553)) (node (lf 3162391) (lf 972881979022901310) (lf 3162391) (lf 3162391)))) (node (node (node (lf 4630618117) (lf 1008889888475185176) (lf 4630618117) (lf 4630618117)) (node (lf 3422904355) (lf 837768493851426868) (lf 3422904355) (lf 3422904355)) (node (lf 14161600707) (lf 138001058529300) (lf 14161600707) (lf 14161600707)) (node (lf 9003074083391570215076) (lf 7305586270103599759372) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1433735) (lf 131948912394247) (lf 1433735) (lf 1433735)) (node (lf 10994736874783114616866) (lf 8855419042361449857082) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1679437) (lf 138001460477984) (lf 1679437) (lf 1679437)) (node (lf 1080995317645164718) (lf 82468741054486) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 117108525670533) (lf 9150539907251877609496) (lf 117108525670533) (lf 117108525670533)) (node (lf 11216124835161333678096) (lf 1008918473831350348) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 9003002018649834406036) (lf 1103490772168654896) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007261) (lf 7010555471708161441828) (lf 2007261) (lf 2007261))) (node (node (lf 981886983952629915) (lf 8855446047466539712540) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1116998273120764056) (lf 1130480481410842632) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 15101305051) (lf 5460866824533992112136) (lf 15101305051) (lf 15101305051)) (lf 3195173))) (node (node (node (lf 319495) (lf 1116987273641295879) (lf 319495) (lf 319495)) (node (lf 55528894275589) (lf 8855355988668131672116) (lf 55528894275589) (lf 55528894275589)) (node (lf 125907840311491) (lf 137998775877654) (lf 125907840311491) (lf 125907840311491)) (node (lf 135805189808295) (lf 7969732107153134878732) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 5436219409) (lf 7527046284777389129752) (lf 5436219409) (lf 5436219409)) (node (lf 26391299309604) (lf 8043699256020504772672) (lf 26391299309604) (lf 26391299309604)) (node (lf 6376005711) (lf 1103478676735262756) (lf 6376005711) (lf 6376005711)) (node (lf 140753663541424) (lf 855766397941694486) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1253401) (lf 9150620972045170425880) (lf 1253401) (lf 1253401)) (node (lf 16174686353) (lf 8486511196778003169364) (lf 16174686353) (lf 16174686353)) (node (lf 16577716375) (lf 16845832272) (lf 16577716375) (lf 16577716375)) (node (lf 3187075) (lf 999900283486847014) (lf 3187075) (lf 3187075))) (node (node (lf 120956816408716) (lf 8486313016404165951532) (lf 120956816408716) (lf 120956816408716)) (node (lf 1126002723126591642) (lf 138001058430984) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 6376087583) (lf 8781325793804024987656) (lf 6376087583) (lf 6376087583)) (lf 3326257))) (node (node (node (lf 1155085) (lf 1116994971229945914) (lf 1155085) (lf 1155085)) (node (lf 125906229502117) (lf 1008905279691817012) (lf 125906229502117) (lf 125906229502117)) (node (lf 1468229558850871302) (lf 1103500666028621846) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 7449960547) (lf 828744804740546580) (lf 7449960547) (lf 7449960547))) (node (node (lf 14161191059) (lf 8486313005409049673752) (lf 14161191059) (lf 14161191059)) (node (lf 3288719403) (lf 8486484164185122619456) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192721) (lf 1103478676869480486) (lf 62128917192721) (lf 62128917192721)) (node (lf 2056403) (lf 90166933094432) (lf 2056403) (lf 2056403))) (node (node (lf 119307280507017) (lf 8412526031313100505116) (lf 119307280507017) (lf 119307280507017)) (node (lf 837768498751226002) (lf 1008926170412744794) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1549304248956297240) (lf 1130534361105285182) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 3326217) (lf 972874283515314224) (lf 3326217) (lf 3326217))) (node (node (lf 14966579355) (lf 9150449846254446313516) (lf 14966579355) (lf 14966579355)) (node (lf 516127) (lf 1103463281961631756) (lf 516127) (lf 516127)) (node (lf 53332622901280) (lf 101164197216264) (lf 53332622901280) (lf 53332622901280)) (lf 3211601)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 87046200935750735069642768) (lf 8486511174787770613804) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 140750441922744) (lf 1103464382010146836) (lf 140750441922744) (lf 140750441922744)) (node (lf 1035953273856082082) (lf 7305577262904345001996) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 139271) (lf 119853881704455) (lf 139271) (lf 139271)) (node (lf 828759099600830600) (lf 9150449853951027707962) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14497120392) (lf 137999044902938) (lf 14497120392) (lf 14497120392)) (node (lf 61030076833839) (lf 6272586621870053474326) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 99516071190675) (lf 9150449835259330035736) (lf 99516071190675) (lf 99516071190675)) (node (lf 8781505959783715651750) (lf 8265096220299510841420) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1744981) (lf 1130512369530224682) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812229816) (lf 1071961172301299744) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10404369013426501148690) (lf 9150503880653881835548) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 3355754518) (lf 1117015860944126048) (lf 3355754518) (lf 3355754518)) (node (lf 1794139) (lf 16845176912) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 8191327254005001420868) (lf 3293463) (lf 3293463)))) (node (node (node (lf 9463472261) (lf 1080947482513244184) (lf 9463472261) (lf 9463472261)) (node (lf 12013838499) (lf 8043645206227906461748) (lf 12013838499) (lf 12013838499)) (node (lf 46734412128323) (lf 1103490770289606676) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029942616103) (lf 693631310576697356) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695919) (lf 6346382606463792283672) (lf 1695919) (lf 1695919)) (node (lf 102815948431523) (lf 1008908578226700346) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 16442327072) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129856913457) (lf 1071939182068498454) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7822122132367603810436) (lf 8855419023669752184856) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849709) (lf 9150611993433217990732) (lf 132503030849709) (lf 132503030849709)) (node (lf 14564352199) (lf 1103500667773452336) (lf 14564352199) (lf 14564352199)) (node (lf 901214) (lf 101166076461092) (lf 901214) (lf 901214))) (node (node (lf 18143888236565) (lf 9150611967044938924060) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576050203) (lf 1130485978969063432) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101305045) (lf 6493884492663606050824) (lf 15101305045) (lf 15101305045)) (lf 3260711))) (node (node (node (lf 1368199) (lf 981883680853491719) (lf 1368199) (lf 1368199)) (node (lf 12148056227) (lf 8412670159695316156468) (lf 12148056227) (lf 12148056227)) (node (lf 13758931077) (lf 1130496975025029142) (lf 13758931077) (lf 13758931077)) (node (lf 1108012517094375590) (lf 7969786150348663422988) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 96766755176584) (lf 8412490000317058220056) (lf 96766755176584) (lf 96766755176584)) (node (lf 97318390292645) (lf 918839884214009920) (lf 97318390292645) (lf 97318390292645)) (node (lf 909391) (lf 1130507971080994852) (lf 909391) (lf 909391)) (node (lf 679987) (lf 8781623039076013375510) (lf 679987) (lf 679987))) (node (node (lf 18143619768329) (lf 6641602571436743295004) (lf 18143619768329) (lf 18143619768329)) (node (lf 434227) (lf 8486529211176512684116) (lf 434227) (lf 434227)) (node (lf 1108007568621060246) (lf 138003608961118) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3252619) (lf 7969786166841337839658) (lf 3252619) (lf 3252619))) (node (node (lf 2214846491) (lf 7084387488397454164012) (lf 2214846491) (lf 2214846491)) (node (lf 35738356244527) (lf 1103490769484300296) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025195679) (lf 855758700152094728) (lf 123710025195679) (lf 123710025195679)) (lf 3260741))) (node (node (node (lf 9887797112474236461060) (lf 1035933476472012864) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 1368103) (lf 1026919678201331764) (lf 1368103) (lf 1368103)) (node (lf 15503777987) (lf 1103512760656707606) (lf 15503777987) (lf 15503777987)) (node (lf 16175177957) (lf 855765297221861396) (lf 16175177957) (lf 16175177957))) (node (node (lf 12013756563) (lf 7084387477402337886232) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 8412724209487914467392) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078771728) (lf 1103486373450989606) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 1728691) (lf 972868784883023904) (lf 1728691) (lf 1728691))) (node (node (lf 119309428007061) (lf 9150395794262824747036) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557179412) (lf 1026940568922259546) (lf 3557179412) (lf 3557179412)) (node (lf 14564368537) (lf 1103500669115629636) (lf 14564368537) (lf 14564368537)) (node (lf 3260685) (lf 104465953521726) (lf 3260685) (lf 3260685))) (node (node (lf 999903581552459926) (lf 8486421102795223040044) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 105565935583406) (lf 137998104789004) (lf 105565935583406) (lf 105565935583406)) (node (lf 123709958095064) (lf 1071957875511640072) (lf 123709958095064) (lf 123709958095064)) (lf 3342675))))) (node (node (node (node (node (lf 155655) (lf 3244383) (lf 155655) (lf 155655)) (node (lf 53330676293663) (lf 8412670155297269645356) (lf 53330676293663) (lf 53330676293663)) (node (lf 1581121) (lf 1130500272888872972) (lf 1581121) (lf 1581121)) (node (lf 1859683) (lf 1071931485487693832) (lf 1859683) (lf 1859683))) (node (node (lf 112710479126669) (lf 1008918475777507404) (lf 112710479126669) (lf 112710479126669)) (node (lf 1035923583015338118) (lf 9150620987438333214772) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503777987) (lf 1130496975293464602) (lf 15503777987) (lf 15503777987)) (node (lf 15906480301) (lf 828753600833699860) (lf 15906480301) (lf 15906480301))) (node (node (lf 46730922074131) (lf 837753100688637976) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449600047) (lf 8486529200181396406336) (lf 7449600047) (lf 7449600047)) (node (lf 6107586627) (lf 1103500667102363686) (lf 6107586627) (lf 6107586627)) (node (lf 2007221) (lf 12348686368) (lf 2007221) (lf 2007221))) (node (node (lf 7969822186296669536392) (lf 837755299711893532) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 101716973625493) (lf 9150621008329054142554) (lf 101716973625493) (lf 101716973625493)) (node (lf 1777817) (lf 134703462613062) (lf 1777817) (lf 1777817)) (node (lf 3260687) (lf 1071965575314260038) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 1335331) (lf 9150611975841031946284) (lf 1335331) (lf 1335331)) (node (lf 565315) (lf 1130493676355878932) (lf 565315) (lf 565315)) (node (lf 57181383442468) (lf 8781316788803793485836) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 647215) (lf 123154362876000) (lf 647215) (lf 647215)) (node (lf 101166882259080) (lf 8412670162993851039802) (lf 101166882259080) (lf 101166882259080)) (node (lf 7181295683) (lf 137999849668640) (lf 7181295683) (lf 7181295683)) (node (lf 110620845065368920025317422) (lf 693636812966674454) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 86321931657349) (lf 9150503878454858579992) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737416605713) (lf 9150539935839179931724) (lf 35737416605713) (lf 35737416605713)) (node (lf 48384216547348) (lf 134701583761450) (lf 48384216547348) (lf 48384216547348)) (node (lf 2105595) (lf 130849266335776) (lf 2105595) (lf 2105595))) (node (node (lf 120409073885339) (lf 8855392004271011168284) (lf 120409073885339) (lf 120409073885339)) (node (lf 12416622745) (lf 1080989262411546724) (lf 12416622745) (lf 12416622745)) (node (lf 122610379350171) (lf 1103512765085892696) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277083) (lf 1071965570348154950) (lf 3277083) (lf 3277083)))) (node (node (node (lf 13221601413) (lf 954848891969896476) (lf 13221601413) (lf 13221601413)) (node (lf 12013887651) (lf 8855301945472603127860) (lf 12013887651) (lf 12013887651)) (node (lf 11953868503918561476612) (lf 1130525562193559572) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 495453140528414758) (lf 101164465258508) (lf 495453140528414758) (lf 495453140528414758))) (node (node (lf 3288473613) (lf 8412417942723020161048) (lf 3288473613) (lf 3288473613)) (node (lf 102266125508770) (lf 1035930175990972474) (lf 102266125508770) (lf 102266125508770)) (node (lf 120960037978252) (lf 16442523680) (lf 120960037978252) (lf 120960037978252)) (node (lf 62129789599792) (lf 747680008495218710) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 1237015) (lf 8855446045267516456984) (lf 1237015) (lf 1237015)) (node (lf 11879686289) (lf 8265123246295321624660) (lf 11879686289) (lf 11879686289)) (node (lf 16577667271) (lf 1130534360165761072) (lf 16577667271) (lf 16577667271)) (node (lf 17249018081) (lf 7969759143044550311974) (lf 17249018081) (lf 17249018081))) (node (node (lf 17594132414476) (lf 9150666010240467468316) (lf 17594132414476) (lf 17594132414476)) (node (lf 105015911276715) (lf 1130493675550572552) (lf 105015911276715) (lf 105015911276715)) (node (lf 14832738461) (lf 7969660047360073564168) (lf 14832738461) (lf 14832738461)) (lf 3244331))) (node (node (node (lf 1188959098322862084) (lf 98965107064884) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12148121765) (lf 8265123228703135580212) (lf 12148121765) (lf 12148121765)) (node (lf 117111747289221) (lf 1103486372377247766) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642343) (lf 7231979437793722482700) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1812127763) (lf 6862999526919656341528) (lf 1812127763) (lf 1812127763)) (node (lf 130304007577741) (lf 8412670166292385923136) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714439) (lf 1103500666968145956) (lf 16040714439) (lf 16040714439)) (node (lf 2007251) (lf 999883785980084250) (lf 2007251) (lf 2007251))) (node (node (lf 48929945329673) (lf 774704904928591900) (lf 48929945329673) (lf 48929945329673)) (node (lf 417827) (lf 8855473099850629562452) (lf 417827) (lf 417827)) (node (lf 66526963769429) (lf 138001460625470) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326211) (lf 93465468338218) (lf 3326211) (lf 3326211))) (node (node (lf 4228112411) (lf 7822284272944942678060) (lf 4228112411) (lf 4228112411)) (node (lf 532543) (lf 1130522262853320712) (lf 532543) (lf 532543)) (node (lf 1008928926708908190) (lf 6272631650169745866760) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3260743)))) (node (node (node (node (lf 9518817198302440767492) (lf 3309923) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 53328528777233) (lf 9150539918246993887276) (lf 53328528777233) (lf 53328528777233)) (node (lf 4362584096) (lf 1103490769752735756) (lf 4362584096) (lf 4362584096)) (node (lf 7181459491) (lf 6051198665889813790732) (lf 7181459491) (lf 7181459491))) (node (node (lf 112711552835717) (lf 1008922871206674439) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416589991) (lf 7822284280641524072506) (lf 12416589991) (lf 12416589991)) (node (lf 14564253833) (lf 1130507970409906202) (lf 14564253833) (lf 14564253833)) (node (lf 7584211051) (lf 792714903646765076) (lf 7584211051) (lf 7584211051))) (node (node (lf 46731190542357) (lf 7822284261949826400280) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040468655) (lf 1035933474525855808) (lf 16040468655) (lf 16040468655)) (node (lf 14295916739) (lf 137999850209318) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 130854232637472) (lf 2039929) (lf 2039929))) (node (node (lf 50029725442067) (lf 8265006121918684200988) (lf 50029725442067) (lf 50029725442067)) (node (lf 1098977826827436180) (lf 8486529217773582450784) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123709622493337) (lf 1130525565549002822) (lf 123709622493337) (lf 123709622493337)) (node (lf 3195157) (lf 1071975470918910040) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630585349) (lf 864774695634010119) (lf 4630585349) (lf 4630585349)) (node (lf 6644080675) (lf 9150666019036560490540) (lf 6644080675) (lf 6644080675)) (node (lf 13356277955) (lf 1103478675661520916) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820260036) (lf 6493929530858903093260) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1433745) (lf 1117018060974129252) (lf 1433745) (lf 1433745)) (node (lf 58827831877675) (lf 8265123232001670463546) (lf 58827831877675) (lf 58827831877675)) (node (lf 1486246156383649858) (lf 16443179040) (lf 1486246156383649858) (lf 1486246156383649858)) (node (lf 131957436235950) (lf 101165136347158) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 117108257235077) (lf 8486457120597125791768) (lf 117108257235077) (lf 117108257235077)) (node (lf 11215908654132681342992) (lf 9150566957436944203852) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311307415701) (lf 138001058758704) (lf 119311307415701) (lf 119311307415701)) (node (lf 2105581) (lf 130849266532384) (lf 2105581) (lf 2105581))) (node (node (lf 120409073868947) (lf 8412724189696705167388) (lf 120409073868947) (lf 120409073868947)) (node (lf 16711688377) (lf 1117019159479009382) (lf 16711688377) (lf 16711688377)) (node (lf 1126021967399051418) (lf 1130534363252768862) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3277089) (lf 999917871512141912) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1105927) (lf 981879282806915079) (lf 1105927) (lf 1105927)) (node (lf 29140078338083) (lf 8265060178308352278580) (lf 29140078338083) (lf 29140078338083)) (node (lf 14295802051) (lf 1130534358286712852) (lf 14295802051) (lf 14295802051)) (node (lf 135805726941383) (lf 76972793528332) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 5435957257) (lf 9150287705672744402968) (lf 5435957257) (lf 5435957257)) (node (lf 26941055131661) (lf 1116994970223198266) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 1103473179177041956) (lf 1695823) (lf 1695823)) (node (lf 1153054011731837104) (lf 972878684648833046) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10671562903) (lf 8855464059666025971736) (lf 10671562903) (lf 10671562903)) (node (lf 132503030833297) (lf 8855419056655101018196) (lf 132503030833297) (lf 132503030833297)) (node (lf 14967005335) (lf 134703463465030) (lf 14967005335) (lf 14967005335)) (node (lf 17248821441) (lf 891813892429758502) (lf 17248821441) (lf 17248821441))) (node (node (lf 121506572230805) (lf 8043591158634331406380) (lf 121506572230805) (lf 121506572230805)) (node (lf 1126004372998078634) (lf 1103478674856214536) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6510338127) (lf 7010438362724686807048) (lf 6510338127) (lf 6510338127)) (lf 3244337))) (node (node (node (lf 10268844169) (lf 981886982408585274) (lf 10268844169) (lf 10268844169)) (node (lf 15369412773) (lf 9150566944242804670516) (lf 15369412773) (lf 15369412773)) (node (lf 1630279) (lf 1130512368188047382) (lf 1630279) (lf 1630279)) (node (lf 1621361843598311524) (lf 76972793921548) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 10134659219) (lf 8043591147639215128600) (lf 10134659219) (lf 10134659219)) (node (lf 1062944631225090188) (lf 9150539929242110165056) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192783) (lf 1103512761596231716) (lf 62128917192783) (lf 62128917192783)) (node (lf 2023635) (lf 101166075904032) (lf 2023635) (lf 2023635))) (node (node (lf 101715094462613) (lf 7822230220953321111580) (lf 101715094462613) (lf 101715094462613)) (node (lf 12148170899) (lf 9150666041026793046100) (lf 12148170899) (lf 12148170899)) (node (lf 1549304248956297300) (lf 134702925938750) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3227913) (lf 1071957878195994672) (lf 3227913) (lf 3227913))) (node (node (lf 6375858207) (lf 8486367059599694495788) (lf 6375858207) (lf 6375858207)) (node (lf 516155) (lf 137997836943368) (lf 516155) (lf 516155)) (node (lf 53332689952801) (lf 6494019600652427411464) (lf 53332689952801) (lf 53332689952801)) (lf 3195211)))) (node (node (node (node (lf 1597573) (lf 3309929) (lf 1597573) (lf 1597573)) (node (lf 53330676293657) (lf 981879283881033772) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197695665) (lf 1130525561656688652) (lf 141300197695665) (lf 141300197695665)) (node (lf 15369789603) (lf 828743704692031500) (lf 15369789603) (lf 15369789603))) (node (node (lf 918828891648401540) (lf 1117009264881107028) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879620745) (lf 8486367067296275890234) (lf 11879620745) (lf 11879620745)) (node (lf 13289160840) (lf 1130522264061280282) (lf 13289160840) (lf 13289160840)) (node (lf 7584211023) (lf 8781623037976501747732) (lf 7584211023) (lf 7584211023))) (node (node (lf 46732801122309) (lf 8486367048604578218008) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819226791) (lf 1116998268758081600) (lf 12819226791) (lf 12819226791)) (node (lf 1728659) (lf 138001058709546) (lf 1728659) (lf 1728659)) (node (lf 8121024600) (lf 972881979022753824) (lf 8121024600) (lf 8121024600))) (node (node (lf 10404224882845128286226) (lf 9150449837458353291292) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4228177943) (lf 8855473106447699329120) (lf 4228177943) (lf 4228177943)) (node (lf 15101272217) (lf 134704670638160) (lf 15101272217) (lf 15101272217)) (node (lf 3211543) (lf 999903577189777470) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483200005) (lf 1026904286984699928) (lf 2483200005) (lf 2483200005)) (node (lf 6644129827) (lf 9150422829054728552500) (lf 6644129827) (lf 6644129827)) (node (lf 15235342531) (lf 1130507970007253012) (lf 15235342531) (lf 15235342531)) (node (lf 1099008066820014244) (lf 675616915288408076) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 1695879) (lf 136347495776263) (lf 1695879) (lf 1695879)) (node (lf 10994736881380318609451) (lf 9150566947541339553850) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 5436448837) (lf 134703328296992) (lf 5436448837) (lf 5436448837)) (node (lf 131407076245678) (lf 972859988789952534) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117110136348821) (lf 8265123213309972791320) (lf 117110136348821) (lf 117110136348821)) (node (lf 11216124835161333661712) (lf 9150593979034708475980) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 9002984002601856041108) (lf 1130512369932877872) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1941725) (lf 7969786163542802956324) (lf 1941725) (lf 1941725))) (node (node (lf 981886983818403986) (lf 9150593952646429409308) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1531963) (lf 1103463281693196296) (lf 1531963) (lf 1531963)) (node (lf 14832853205) (lf 6051162634893771505672) (lf 14832853205) (lf 14832853205)) (lf 3162407))) (node (node (node (lf 581639) (lf 1116987274648551468) (lf 581639) (lf 581639)) (node (lf 10773132750418740527108) (lf 9150503893848021368884) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125908377182403) (lf 1130493676490096662) (lf 125908377182403) (lf 125908377182403)) (node (lf 1108016365720846534) (lf 828753600296828940) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 9731940489) (lf 7822194189957278826520) (lf 9731940489) (lf 9731940489)) (node (lf 26391299309580) (lf 8265060184905422045248) (lf 26391299309580) (lf 26391299309580)) (node (lf 7449747535) (lf 1130500274499485732) (lf 7449747535) (lf 7449747535)) (node (lf 140753663525040) (lf 7969849206241004863510) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 18143619768341) (lf 1080947480969691160) (lf 18143619768341) (lf 18143619768341)) (node (lf 132504104607889) (lf 1008922871877861460) (lf 132504104607889) (lf 132504104607889)) (node (lf 16577519767) (lf 134704671424600) (lf 16577519767) (lf 16577519767)) (node (lf 3195139) (lf 101166210678822) (lf 3195139) (lf 3195139))) (node (node (lf 990878240020267148) (lf 810742498040643628) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 9224227823600260169882) (lf 1103486371437723656) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12913153249393756454942) (lf 738665108095631368) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3350935))) (node (node (node (lf 42334217707533) (lf 954868683179196480) (lf 42334217707533) (lf 42334217707533)) (node (lf 125905692565637) (lf 8855446060660679245876) (lf 125905692565637) (lf 125905692565637)) (node (lf 12027736546106338197510) (lf 1130525562327777302) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449960491) (lf 7969669061156398088212) (lf 7449960491) (lf 7449960491))) (node (node (lf 10403111059) (lf 810731502924365848) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 981890278997311552) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502292496) (lf 1130500274633703462) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2056371) (lf 101166210138144) (lf 2056371) (lf 2056371))) (node (node (lf 119309428007063) (lf 8486313007608072929308) (lf 119309428007063) (lf 119309428007063)) (node (lf 1482805) (lf 8855446081551400173658) (lf 1482805) (lf 1482805)) (node (lf 15101272277) (lf 1103490773510832196) (lf 15101272277) (lf 15101272277)) (node (lf 3178765) (lf 8781623053369664536624) (lf 3178765) (lf 3178765))) (node (node (lf 12819095703) (lf 7822338316140471222316) (lf 12819095703) (lf 12819095703)) (node (lf 106115691405487) (lf 1130484879725854732) (lf 106115691405487) (lf 106115691405487)) (node (lf 53332622835744) (lf 972878683709308936) (lf 53332622835744) (lf 53332622835744)) (lf 3244369)))) (node (node (node (node (lf 1335443) (lf 3309935) (lf 1335443) (lf 1335443)) (node (lf 87046201075363972919820312) (lf 1008900881645305900) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 140750441922736) (lf 1130485979774369812) (lf 140750441922736) (lf 140750441922736)) (node (lf 1876069) (lf 666609716033650700) (lf 1876069) (lf 1876069))) (node (node (lf 253969) (lf 1080983766396960858) (lf 253969) (lf 253969)) (node (lf 101166882275492) (lf 8043699252721969889338) (lf 101166882275492) (lf 101166882275492)) (node (lf 7181295693) (lf 1130534358689366042) (lf 7181295693) (lf 7181295693)) (node (lf 7449960527) (lf 6493947550754970746902) (lf 7449960527) (lf 7449960527))) (node (node (lf 117108257235091) (lf 7822338305145354944536) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450033) (lf 8412670172889455689804) (lf 1450033) (lf 1450033)) (node (lf 48933972369429) (lf 134701583564842) (lf 48933972369429) (lf 48933972369429)) (node (lf 1121531563521802424) (lf 972885277557686304) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 102815008792731) (lf 8043735265026314502172) (lf 102815008792731) (lf 102815008792731)) (node (lf 4161060886) (lf 9150666047623862812768) (lf 4161060886) (lf 4161060886)) (node (lf 6376087635) (lf 134706147213392) (lf 6376087635) (lf 6376087635)) (node (lf 3326231) (lf 1071964470836527172) (lf 3326231) (lf 3326231)))) (node (node (node (lf 10000343173) (lf 1116976278524854279) (lf 10000343173) (lf 10000343173)) (node (lf 15235063971) (lf 8265006135112823734324) (lf 15235063971) (lf 15235063971)) (node (lf 55531042021443) (lf 1130512368053829652) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273252903) (lf 828747003226963980) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 927837191354318982) (lf 6641530511643681980440) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 8855446063959214129210) (lf 102816082649251) (lf 102816082649251)) (node (lf 43985633050636) (lf 16844980256) (lf 43985633050636) (lf 43985633050636)) (node (lf 62129856716849) (lf 6272631657866327261206) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7822230220957885309074) (lf 9150566928849641881624) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953460911) (lf 8855473095452583051340) (lf 12953460911) (lf 12953460911)) (node (lf 14564352151) (lf 1130525564072607792) (lf 14564352151) (lf 14564352151)) (node (lf 901182) (lf 7231979450987862016036) (lf 901182) (lf 901182))) (node (node (lf 18143888236557) (lf 8855473069064303984668) (lf 18143888236557) (lf 18143888236557)) (node (lf 32439015923739) (lf 1130488177992351752) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305037) (lf 828739306377019400) (lf 15101305037) (lf 15101305037)) (lf 3309863))) (node (node (node (lf 1630343) (lf 1008905281637974068) (lf 1630343) (lf 1630343)) (node (lf 15369281699) (lf 8486457135990288580660) (lf 15369281699) (lf 15369281699)) (node (lf 15369674949) (lf 1103478675795738646) (lf 15369674949) (lf 15369674949)) (node (lf 1108016365720617126) (lf 855785093665898508) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1204243) (lf 8486276976612030644248) (lf 1204243) (lf 1204243)) (node (lf 97318390292621) (lf 8855355995265201438784) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 1103490771363348516) (lf 6375989319) (lf 6375989319)) (node (lf 6577340466) (lf 747682203089240090) (lf 6577340466) (lf 6577340466))) (node (node (lf 48930482233367) (lf 7084324429206577840156) (lf 48930482233367) (lf 48930482233367)) (node (lf 3959857203) (lf 1026937270387376212) (lf 3959857203) (lf 3959857203)) (node (lf 1108004269683425430) (lf 16443179112) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 3260675) (lf 855785095679164458) (lf 3260675) (lf 3260675))) (node (node (lf 2214846487) (lf 8043618180232095678508) (lf 2214846487) (lf 2214846487)) (node (lf 35738356244511) (lf 1130512367248523272) (lf 35738356244511) (lf 35738356244511)) (node (lf 15101321423) (lf 891787497707929608) (lf 15101321423) (lf 15101321423)) (lf 3342661))) (node (node (node (lf 9887797121270329483268) (lf 105560230330375) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 6912598055) (lf 8855464075059188760628) (lf 6912598055) (lf 6912598055)) (node (lf 1695943) (lf 1130534358420930582) (lf 1695943) (lf 1695943)) (node (lf 16175177933) (lf 972858889278324756) (lf 16175177933) (lf 16175177933))) (node (node (lf 14161240211) (lf 7822257240352062128152) (lf 14161240211) (lf 14161240211)) (node (lf 4228243499) (lf 8486511185782886891584) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1130507971215212582) (lf 1728595) (lf 1728595)) (node (lf 9224480056518695862450) (lf 93463857414176) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 119309428007049) (lf 7084387479601361141788) (lf 119309428007049) (lf 119309428007049)) (node (lf 29140413874196) (lf 8855464095949909688410) (lf 29140413874196) (lf 29140413874196)) (node (lf 1843417) (lf 1130525565414785092) (lf 1843417) (lf 1843417)) (node (lf 3326221) (lf 1071961177267748926) (lf 3326221) (lf 3326221))) (node (node (lf 35736342749213) (lf 8855355984270085161004) (lf 35736342749213) (lf 35736342749213)) (node (lf 105565935583390) (lf 1130493675819008012) (lf 105565935583390) (lf 105565935583390)) (node (lf 1153045214564942040) (lf 7969849198544423469064) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3178841))))))
set_option maxRecDepth 524288 in
private def p43392 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c9484550b5803e0b22857c4dd060a015439280a90f0a1d743dd84050626345411890aea1670c4c16450b1995a07740ef8c89209e3182857c2810c7a350a856c6770852168425950ab8d7e1af46ce50a98d7e254c34c8956a133426405450a780f60cbc852c7792147209c3e6505fa0be0a2c850c7270e4a10841fe509f90461e6284ecb150d322c4284dc7290e4e1b3a84cc78906661f4e3b287d2a12f0014239509581aa03345f1505f862e1c9482f8404a113336c1668d16a0d320943ca505f862e41243b081db03f607dc0f9905f0602422466b8c571906328c67480d109c641a40ae8cdb05262f1a849c1bb037a024c0218c26a1131d8418b904920be0c040fb81fb03b642246568c611a7e138c848909317a141a60299068a1270a4c697509180a600b4065815d211f018c81fc0a9207e1daa844c761062e412482f822b06021c94166908907fa101c19787cb0eaa1f0c846c6770569422606880d5197d417e0fb81fb03b6345462e8d2519520bec02984e301a202a43c087550f960bec39283fd080e0cd435e8d288f4f20743d350498e4a42223b0c7290e4a1d84824904b062e417c175908984820b2282bc72520ad412e8259088a1170c4c2025089a112351c82fc72520be0ff2844d0491a261d841658729063e0bac844908701a23332844c72506260b2400d9033099e136c05f81fb1b5d421e17b80550e4a41f68429044a09341240ed907d0ec20b8469582e51a8e0bd40fd8daf09b607dc63f8053199a034405487810eaa1f2c165832f0e4a421620383fca0931c948249083862e1012824cccd20fa1d841728d4705c234ac689805505ea0b2c392904907fa101c82e5081904a1eda83ecc1b0ec241e466680c50e5241f469582ef210207ec0fb81f31b5e31fc64f908502ba420a842c05309b6412483280a905fa0a2468950818ec241e418687252101420e14b8bf2a103417c200507f904e1e8a83ecc1b0ec241e466680c520920c34165872505ba0b24678801f0066418464f81bf00f61ddc3aa87a120fa10040fd81f71b5e31fc07385a1033141f63b0905f20f31ca439282ed05e20c4c83c507b85e241e611d82c8a0ef20943f0507581521e143ae87e508e141ce05487a320e3209c3c147618ec2358a837c7a904394196073805320c941b681f87a8a0d71c9439181b48ec3413469587250ec2016405980b517e610042098ccd20d6351a3b0c7250ec2351c82bc41307f91d868268d2b0ec20b346789057199a0a645f9906b80a2034482482f520b607ec0fb81f31b5e31fc64f84db02ba41a60739067815241963c290638eba1e640a5506183e640b282bc761209a34ac39280af01720c5c1868d131a8e0b341678cf11836011404981bb07fa101c666905705322fca82bd05702aa058c0ae8c4f18fe03bc0a9505781a2412402a821b0f5a40e63ae876f00d5213e3cd881d0f791e3e3d588270f1d1d863929057109e1d841fe484f8e46213c825904d1a5602b40fd81f703e636bc63f8c9f01ce40e23b0c725080a101c8268d2b0e461c9482b89df142e0ac4427904b015e02f41868d470ec2333282fc4131ac5415e828840720ae412c392840505e60c5c1868d131a8e015482ed03d1b41416e3928404a0b31d943df505783f607cc6d785a1193d4156069821aa0a71efc05487650f11414639283fca09f1c943919046a09b1c9418982c4a0973334824c1db0e4a1c8c0ee81df18fe327c823c0f7037141161979043815241063e5903f904a1e0281ec0d520770cbc3e587550f02134405447618e4a1c8c068832f0f961f443aa87610f021ebc05484db1b5e179c2f48221037640dc0da8c9ea073327c666903709b61c9439185a1142e277c15881990f461d643c180a901a6368281bc1bb037a06fc6278c1b206b010c04950338e4a40c605680af080940be1378ff2a05b1c9439181b887ff1bcc375865887fb0ffc05c83fca0571c1422c85c30a6540a6382857b0e39091612182450dfd409e38085910e3140961a88420a0471b742d250218322071280fc7010e8a1c6280ec23f0049405e380850b0af6405a80dc5010b490eae09483aaa033085c2075017826e14d21d5c70106d60eac1c550158e0a142c2be85c5025614d2809c211081d4046039849aa01f1d2438083af0e394036380871886af1c941e883d306e20b0a1a1c357068602fa805c01f00421872804c249062a0b0a803c3130581401618882c2a007111c00787d9104a1d4a800c7030c5e1cdc2994fff87ce0e627fec23d04760f527fdc3d107aa08ec7fcc31305853fde2a9854d02013fd61c280f302753fce38383a107113fc6077813a96772cec7f886630cd22d027f8cb450cca2cfa59dcb3d1676199c59c47218e8e1c827f7c7b7104a1f2a1eac72507a93fb605680b10bcd3fae0a58fe98fce3f9e40e879a9fcb0dac1c44fe3816e009211fc23d047e1bfa7f0c70b0e313f7e36686d7061e3f7627480be9fb71bb437c855c9fb31d243904fd78e121c7a27dc4d109f53f56077813c9fa716543904fd18e021c827e7c7e11f9b20943f94561861e1ad22adc5610dde156a7e5c7270e5618127e4c5a117d53f1e383826f0c6d3f1613c826500493f0e2b687149f83171c39c4fbf8b7e1ce27dec0ff03653eee287851100493ee62c988f89f6f0d947dac3db07813ece1208311050d) (q (ReplayFast.packedGroup 6 0x323c644910f0e4a0b2c1458299177e033488d8c85017a323c64482f90e4a21c4643831d04620ae43e387c51046209c3dd87cd217a0f9c31c83350d721ab2887c2f90e4a441443882cb058a321c166910f19062efc14580cd190a327411882b90f8e1f1441188270f761f3485e83e70c7218f419a8c9f0d721aba892c2cb0e4a413488590af190e322c40d90c7221e241c640912398a205745df51219a96447e145828f19ba0b34698511d89ba35d288bc725222d446e11d82c6a23307cc2025117858e0b1400f80b92059445611382c6a22700bc0334ced84a619a4676511186ca0f0a887c29b053232241668c82a09f07c482751098e461c94884510d8e461c94014802b181630dc884c0f1039a06da857d10b0e4a07cc88490af0801442e18d830d013942be0f98725215e0cfc20250af83e642bc18d905aa21307cc392831f013a441e18d8404a20b0d941f783c2a2070d7c1e151018cee321a87fc5010dbd3f267e48bbea1fb1c9c39484e921e143ee37986eb21f3197435b50f789d2179a87ac429001d43ce18f87270e52027418d905b017643c636b86b2a1df035c86550ed815a40d2875d0eb21da2fdc0de8bfaa1db070c0df8c20a1d7308c64081c117f943a6613815718ad437602d81f702a51f0e41287c2a143428486e8c02a1cf057403150e190461eea850c2d3059e334a84bc7ad2117208c3b7508780aa422a83ec15d0435227606f80e7113934a606a80a899930d7c1bd489da0c232123aec0bb08091d5620281fb0ac50276857905f0ec241f444e8677013a03443ae409d8ec2227433b809d20fa1374857905f0eaa077c3ae4b3f961e1a4c84e481b8e4a0eb41fe475d8e521c9c37986eb0d9e196486f8cc88eab015417d872501521e043c287550eba1f2c3dd881b2179227604e90a120fa01543b084dd215e0bec59f904d113a32a40ef80a90f0a1d743dd9087179a0a646948cd30c7a08a4140508780aa077c05487850eba1eec3c087550ed6057403180031a5218f4140489da09a227259fc09d214241f402a876109ba42bc17d872905962cfc17582991a522f3435e80cd2086077c6544b3fa0f20b2c04e907d0ec21374857905f0e521c9c39287230de61bac18982c9003e4184870908701a23204367865919921af431e8b85212e2eb42528091167d43860ef81e51901027683e876109ba0274857905f0e4a438462e8313058a0b24165801f18aa41840688c5103ba421a870c67721c143963e290e3a1460cc2870c7290e4e1bcc37586cf0cb231ec86fc6bd0c7a2eb286ec2cd17fd422e0158062a0fb417c653876120be42bc04e8c5b00a6137417d872501a2077c05487810eaa1f2c68786bd20f90276845809ca1b7209c3bc5043a0860cc283ed085066902760fb904f013a417c3b0907d190a18f464e507d87b241f43a050d99b12154c6cc507d813a1d8483e86770e521c9c39185a10d261b3c5c4507d83ee413c04e8761215e0bec82f872519e6321c02a86431a3a154c44e8d2509ba07a405487810eaa1f2c40dc3fd080e1a4c19a4759808a024a04ec1f7209e1d8485782fb20be02742a9881b211633cc6928c8709c6227402a85531a4a1c940f4907d0aa634942d081e900aa1d64054889d81aa34823acc2cb00aa1e0c3c287590eba1e8c3f787bb050200240069033033212b40dd84b500f20264601481b83ee02742a9904f0ec242bc17d905f103619dc86a8c85113a342a86ac055046242f415a87b9116b209c3e2489d8ec2417c33b87230de61bac2d086591705206e2a9904f05f6206c35f86bd06561c8c33b8d99116a015486a889c916b13746cc88b50eba1eec85e8d0e916b1e1405481e91929206e2a9904f05f6137433b86a710361d743dd88b51a16435e02a90bc916b1ca439386cf0e4622d45c490bd21ab168464250d3815201f4868c781104a1dda867c047012d433606382d30661432e01e8092a1771c943478ac6a12f1c943918b85159206444df47b780521d9403382810ed600343aa87e108e5027682f81f7209e42bc3b0809d212e425485d47698fd602a43b4878a8ecb1edc3df87550eca1dac3f48d1aa12f417c84590bf0dd61bcc33081f7209e1d8484b90aea1571e1405450978e521c9c3699096a11707dc8455097a12a0bec3928723190e34746908bcd09c21afc5c28ac903263f2e05487810f0a1d543ae876b0fca346e84b8066813b417c85f86eb0de619840fb904f0ec242bc17d87290e4e1c94391809d21761b4c8558bad170a2b2434f8fcb0922431c1898c871a3a346c0c98425015211cc3c290c990461f92863c1f720b53f2e0fb87250e461bd437584051f9602f42f38558a18b1efc40587e8a17742fc37586f30cc21ca439386d3217542fe02a80571a0542ee17d87250e4642ec26b86bf175a2e1456482af06621f2c3aa87810f6e02a485e8193190942ee6828d89217a138485d409da0be1d8404e90aea1771efc3b287e908e9027606a809d05f61c9485f90bb1a42341418990c38502430611382c8a17f034404e82fb2176329c85ec231050142ee06880a1013a1efc3b287e908ea32ea85cc643216142de0658caca15f42bc65680d31a7542c62148476a15f1d8426e905f19ee0c1402a8725215e02e40ed80a90f0a1d743dd8d430c7a0a04113823105923452857d05f19ee1d8485890aea117) (ReplayFast.packedGroup 6 0x2e43928227046244928cad0630f59464e3bc872507fa0e5c64780e7232305740ed805102961e54412876b02ba463e065918d80a201aa8c5c4070e4a0ff41f38cfea313065c8c3d0630f4946160168062a30300a48c051838c721ada8c0c1bf00f545fe695914319e145ee35b8d46a2930bfc17a8d30a277032c68dc0cf197d1de668d913b03ea07cc0ed87791a1635b4662913d1a4a357417f828b19d24244873c0bb0172136426e8d8f1b5e1eae32986b68ef3346c89d81f303b602e402887230e4a439c8a48cff194e057426d917b22fe33cc88b82c90596007c0db81bb0f56209c3bc807b1802454c67b840905f241123d5c7830f5602a41f1821aa2ff44ec8bd84db1a36329c0ae81f319fe45240ed805105fe423a8bdc029005630048848c2aa2ef01440178064a1cf136c87351718d6e194c6c450e79a3607cc02891710fc220943b59177005a45ec8738cb4a2f745dc01691710fc220943b5913d1a3601448bd8ca921cf032c873517d860e34aa8bdd1710fca208c3c281db00a2018417f917d0152032c84a828f195945de8b887e510461e140f981db00a245fc145917719ba328c17f917aa2ff45c43f288230f0a44f40f981db1a2e45fc8be8cdca2ff44f468b818d0f9a02ec05c87270e520a2433b90f122e945f602882ff196245ee06580a8a2f3102419a5177a27a345c1458cd2a2e344f468d818d0f9a07cc0ed91710cee346465483071a2e0a2c8b9d09119a545c6028917122e618e485891750ca633841458d50a2eb33c41458d62a2e702ec05c80b3050e1adc11c8cf0a2e344f468d81f303b602ec05c91730d6e44f402886392162194c6b28cbb22e234728b9cd75199a34ac8b8c2ff2121346e89d818d0f9a07d40f9904f03b6014462d8c5518d231dc89e80cb09b6317417f80a90f021e1441288230ed61f9433b8c7f017602e402886b70ca618e468d8c6ea2df17bc27e50c1a18232a28b5d0c11a49459e241865ca277459c89d506d815241b4111513ba09e07d463b84db03e631a41818c550196076c02887230e4a02a43c088250eee45ac5fc802922de44ec60f80f1036e06ec03e84b918e545be827916b17f200a40fa8c7709b607cc634830318aa032c0ed916d80a2423a8b5d04f03ea31dc26d81f318d20c0c62a80cb03b601440548781104a1dac8848c1f0056058c0315169a2a62fe28b3c1f3017201443918725072e443465a80cb02ba018c3b5876d104a209c3c0877922ce0bdc17e8d311a32445c8a982c90596302c00f807b037606da8b3c1f3196a032c0fa8d6d03b601448b2c4db0151458e698839718c14586392830d2231457e84f87a4a0e3003c05490710ead1f2640587c8a2bb0c3c35b515ba2b6327a8a1c23b2285456e1de8d2a8fb7208c3ed515984760bb28abc0ef21b945563eb87eaa2a71c9416f82c4a2a34344054514f904e45363c180a89f9b02a427e8fcd0f01452e18786cca293032c65351479a2a0ef4698514588a23f128a1c72505ba0b1a89dc1592275450684b821a99db1bcc3758cec98630ef40cb4c27805200ac6138bf70eb230c25bdd08b0ef52ce65bd84a5167144fe1f0840ca27b1c94897513b82c6315289cc5650bfd44de3fd91358fae1dfa3acc0d905ca1d62897c24106220b22896c80b0ec5449e2418562a24714042b58526a1c71e2405450c7991e413c63450498b0617fa561c15706f9206e1af837c8f9b1f3440d8ac3218e413c8918d3118d2014c65a80d103be438c05c80bb03ea35b48938d19209233fc17b84db20861ae43599128a24f034417a91271aea1acc35b86b90c72410c86a84df19fe194c6b2512789c6449a871d04f224631a465a81df00a634c439187250372007c8978d1921c644d4896512785ea034489351358dd61bd489884e92267139c2b151318e4e1ca487850e39a62346417a80d1017a44c418c8cff21aa08c431c82b50d5a1f1435c90e2a26334c468c912d85ea0344896512fa09e31a40ef80d100a61c9416482f3062a44b66ba84dd224f449c82151299aea449e35f8d66a24b0b2468c51238e4e0f9c20f90ae878b0d7c1e250af8e4a42ba887c6bf1599278639289e107c227c2863cac310361c9c20f8ac3191e1c948958ac307de323a857c3ef15312b0e40d90af21e6322240dc7cd103642bc3e6881b144b1c941fe84131915206e40d83ef15860c7c6b8840d0de61b8c14a87290c62289414786eb13e22c241a48339162a198c6768b0e944b0d141d78353145628943348a2c9587206c1f78d4a90371c944f08349068a0ce454c881b221e1c9456686e30de61bac394828f052a18c456183e71ae2198c5638ced8cb2197427386b290371c9420081f310351f3667690af19da1f34882881b99163204885872510360a6c8639123120d33b63e691050e4a33b48938727083933b618f86e30de61ca439282950c622b0c88f8a99075e0e841a98acf146a33b4566511f87ce10323e6d1050e4a44943e6911f1a6244a4895c3e7153144a6393841ea23f1c94393911b22520f9c19383210596445c827872510e231a468c911f059a0b3c67f8cdd181608c414c910905722f6461b87c7221a0564411876f00c544a639387250836449e54c910f87ce352a3e6cc8b191244148928c8f0e4a1c9c88787cd19060b34643831521362b34194911b883e2a623e6d105224a))) (q (ReplayFast.packedGroup 6 0x1c942058c810196136c68d82c9044e414a68dcc870462414a205d065017602e43de86b70c72076c028840b2322346c8c0519181721c9411382312321102e2059065017602e43de86b70c72076c02880cb2302002426d85a101521e0c41387a307de06728cbc0a9081241068208334a24b0ef4557440ba0ca02ec05c87bd0d6e18e420581f70d2a076c0288cb5224a35b4065918189b6414a832c0bb01721ef4359840b03ee1c94832830305ee0bf468c8cf11a61419605d80b90f7a1acc20581f70e4a33fc17f82f919e633dc678c34905891ef620581f70f7a2cfe59f8305060e33fa59fcd13060635d23ded13b081607dc34a81db0172014439287bd1a2633346ba8daf09b602a43c088250ed62cfc69582c9047633c4826c02d00cd2cfe3bc8c9f03b6014426d80a90f06209c3e287a3015a0ef411882b3059640dc2d0819a8f7b44ec20581f70d2a1de43de8d0b1ada326459f8d25077a137459f8d250462076c02880a90f063fbe41387c51fdd2cfe0ed80b900a21c94164823b19d200b426e91688f7b44ec20581f720ca2cfc3de904d03ee1cec892504d89c6076c02880a90f0220943e581f720a61cec05c87251a3234c416282cb0d260cc259fc727081607dc832841f09c61de40ed904d190a323c6408c890462102459f506589c644ec3bc90650f9a44043bc81db017201448a98bfb005245a605490c18f0220943b58066a0cb102c0fb90650e7632d2832c4e32276076c02880a9209a1e044128777081607dc39d80b90e4a3464162915305964604605504da276138c0ed805101521e0c41387ef09c61c8c39285a10cee2acc2598c7b877e43021c9c3930dbd1a6e39187250d3632d23c4c67715651a6e1de86770b422aca205c6950816076c05c805118b631dc82684db0f12317463d8c7f060a1a6c82980cd018645a46304c7b88161a5463b80bb0e4a02e43c48c5d18b60b1426d904d03b6014435b86b30c7231ec82982f706923182829d05305011e26205869518ee136c62d904d03b602ec05c805105fa465c63f86b70c720a043df880b0f1241928cbc40b18b60bf434a8c7709b61de462881db00a21c8c39285a10cee2acc1df8c55019602a43c188270fde12cc860c42b085a1b7a832c0a918f7032c62a4c2198fe0ae43e288270f0613740544695881607e40fd8c6907ce1a5234dc63d18f51a5620581f918b641343bc8c5103f631a41818c550196076c05d80b900a2308414086390d361adc6308c7f09ba02a43c08783104a209c3bb87c50d2a31741de8fef8cee0ae234dd04d18aa032c63481db00a21c9c18f841f215e3fbc63f869b167d413605c8725044e08c41648c5c984307e42058c550196316c0fd8c690606076c02887bf10161e2405484d118e51a563bc81f918a2315406580b90e4a0b148a982cb23022fe2205cc21072e102c34a8cb4967f0c1402880cd01521e043c2882510461f2c3dd833505021ae43468639167d3fbe17b80bb01721adc35986390d720a047f78334881702e434a840b184202ec828906505ee0bf41828cad19523334826834d0d65419605d80b900a21c946588413195a03348328ccd0d6e1acc31c86b9066a1f3c41187bb050242f48605191859232a2832c68b0139102e34a90650816462e0fd8cb4881702e40a3869520ca33142038c2101761c94828840b05ee0bf4182918b22c5102e892805123220a043df880b09b6102a8c8c0bb017218e435b8d750c7a35c2205c1db00a21e2405480cd0815462e68c8d75058a0d243595065872e308281dc231077a325e16582b298431a54653489d8e461c941f78a908f7b1cec67f4695a076462c34a889d23211dbe028919700d51a560ae80cb00a21a543d688230ede1e64031815d03b60144000814a8d2b41940fd815d0196076c0288223043606ec61087950f36209440e876b0f961e1c3de8063004e000c01486951a7e17bc69d469583b602ec05680b905ee0cbc19a80a905020b2c35c869501261acc60d4c2183b6032c0ae821b0376088c8d087270e4a0ff4832842103f61de4028919d190632642f68c970296037c0708c2100920e1c0be813aa3431c94832815d01961de405c805120c61dac3b7882510461e543e7919d19120bdc19782cb059a0b14643519d83b64656073814aa30b0b2c876506583f60574065877903b6014482b8c8b1aba039c8328cdb232e418a832c7791916057406581db00a2450c68b906505fa4592831c051230940ee3bc918b02ba032c0ed80b900a240ec6428cff01ce0e548ca8c01233a06ec0de8c2b21da0b2c8d08cf305fe0ef48d1875919a208ac15990630f8d468e3bc8c8519fe33cc1de8c2b19f61c9c3948725083e0bac1c3837d14614686165805122a60b8467b8cd105f200b41978063233f422c3e7519da32a30043bc8c852316057406581db01720144392821b23121ebc1f683bd103a33cc3e882c522a60b2c1978cf6a32b1de4642918b02ba032c0ed80b900a21c940df821b23121ebc1de881d19e61df416282cb005201ea8c4c0e7231140ee3bc815d0196076c0288397191e039c81d91938376465410d503b872e032c0a381db015a01446b39199004e00a40168c0b19ba024c3ac82cb22c60bdc81d518b880e464c8c5519ba07e01aa8ccc779191e039c0ae80cb03b6014403291978ed620943ca814aa24b) (q (ReplayFast.packedGroup 6 0x46c683290ad0d36465434b840b227a076c0288195236202a48db91bf83f646f668c83011ae946de205913d0ef207f43b083012367168469251b18d36076c3c288230f3246142e481fb2316468e8da91a2a30b1e0441287a9215a08dc3bc81db0e4a07f482b8cb1230a42160ae90850435461685691138b4231da856c69b232a1a5c205913d03b601440a381f7234634646ba830101521e0c41387ef2159419665181fb194607dc8cc505d994607dc11b9057232a334e0ed805101521e144118799196246d46324ca383761a6c8ca8697046e102c89e81db00a234646ba8cb5060206f40df80a9186e302c3c1875921da209c66e82cb0f8a417261dc0ad0e561ca40498099008e131234dc69b184f1a5c8d7469b881644f48ca81db00a21a5c8be80a90f0220943d4869b184e34ac654918920c9309e34d840b227a46540ed80510d2e45f40548783104e1f143d183bd1946065a34dc779081644f48ca81db00a21a5c8be80a90f06209c3e287a3015a06ec34d8c2721d6334c1de9113033a002407182b318760b2c849c0470125334e65481bd1859309e34d840b227a46540ed80510d2e45f40548783104e1f143d18c27077a0674651c00905660b2c8494c278376102c89e919503b6014434b917d01521e0441287f30ed608dc0568d21195206fc60187590086025466984b5005a13dc10580648d3706ec205913d232a076c028869722fa02a43c188270f8a08dc18f8191236246cc34d8003005a309c6698bff230a0aca611c15900c91a6e205913d0d2e45f48ca81db00a202a43c188270f8a064411b8785104646c48d9818f03761e6434d81f9194646dc62a8c23237705640a551b7837a46d460f4ca3881644f40ed91b9236a2ff465491b7194546e662e8bf918ae46de8768c978456325a8dac05102ba052a8d9c1bf1952328c606c22b05a20aca34dc2370d2e46543bc840b227a076c028917d015246c40c781bb0f06209c3ab83d901661cac37186f503fa1a6c0de81bf236e03bc60691b5236646e42998453004a089c87a51b981de1b8c37b813d028605bc1c451b7989e1cec62351b5846e102c37186f701de05c4606813b051e0e228d9c0ad012a168460b4c0d881644f434b917d232a076c02580432226303234dc40b227a1a5c1ec8ccd19521a6c66251b18512102a849c40b227a46540ed80510d2e45f40548783104e1e8c3c088250ed608dc056828900ce0004014802d032e328c8498bfea227014488951af881644f43bc91ad8f9a440464f44b38cee12ca8c4c779081644f464381db00a246228d5c40b227a32a43bc8c8703b6014460181bf0e7634948c4c1f918ba05748c483db043545f617f917ca227444c054519988de1bac37a8562a2271e04412876b00a2444a8cac69709c2134c6d04feb82ba462234bc4d90d2e02ec05c86b70c72102c89e80511fd611d40ed87e510461e14054917b85fe32a27f5c0510176076c205913d0ef202e435b86390d2e3fac8ba87e50fce208c40e87850f3602a417f8c871a4a07e462e815d232945d602884749fd7014405d81db081644f405c86b70c721a5c8bd86b30d7245bc69082ff1f9528962f78fcc8d2f08dc3bc8697144a323a34bc697196a08dc82b8cb08d2f02ec05c86b70c72076c02886970b9207ec8d1815d01ce45d47f58472a2eb00148cc4697846e1a5c6b690571ab91a5e05d80b90d661ae435b863903b601448d581f722ea039c34b51ab9ace46a62f791a789fa45ee3fb88230fca42c28bac2370ef207f4894d05718c9350e84587f68d2f01440ae8d42846f102c3bc81db017602e40288697191208dc69881f703f6417c6568c611a7e1adc3d5815d01ce18e469b84df1a87052c7f48474846f1a5c05d80b90e4e1ca411b84dd21e2351a11bc40b227a1a5c68a82ff0ef232241de81db017602e402887230e4a02a43c188270f8a350c69b87ab1a8e19dc55982358572168c11b82350dbd448617f83bd001600340ce84ab0571350e205913d0d2e345417f81db00a202a43c288230fca350c85880bb017218e431d917a8d2f02ec05c87270e5243c434b4fcb80a23f2a84cc76908e91a5e34b840b20be32d484c840b227a417c34b87790e4e1c946668c811952107c1de867715314266205869720be0f9c65a4395872a1b7a832c73b1a490efe1df86dea0bb102c89e8d190456423234bc40b017602e483286b320be426434b840922511a5e832840b017602e4359905f0e4e107c84c9121227a1a540ed805120ba076c02886972089448605d80b90d6644a419490af017602e4359840b227a1a3c69582cd22e94266393840b017602e483286b320be107c89e87252132448454d8b15055e0fbc68c5121a27a10248908d18a133102c89e80bb01724194359905f0d2a1c9c20f877903b601448d3872521322a6c58a869f22b635d28d3c4091aea13740ed80512085469626e84d91b29468e6b681f918d146861668d18a33b1e04054519187de27728b5c409077a2772832c7270f7b1ca436b4695a2920be468c440b8816329c065906503b6014434a8d0b09b602a43c088250fe602ec05c87bd0d661ae48b78d048817419405d80b90f7a1adc31c869500a2102c66280cb22d646062688d98a2d7076c054878510461eec05c872520a642f48b5440ba0ca02ec05c87bd0d6e18e43bc81db00a2) (ReplayFast.packedGroup 6 0x2a42d191ab1a7e0e4e1c986bd1b5946be33a86de87270c1c392904305960b1c11390530c820e4a8d5c783104e1d5c3c088250eee168402887250612454c16282c9182e0b2c1138029234745a403d84a1031f063c00751958d8236ca8c5c73b1b41462631f8db2a30f03347e54d758ec235d285bc0cd216d45a6014807e9947190c7e542b78c821b7a0cac5a10b4606540288d99019e134415b82f306320c6c18a8d0b1ada349411881e701521e0c41387c5057219e41c942b78b4236640fe8725056e45a4692918703ce328a8c3c5a103fa1c948b58ca2a2eb13448ba516b8d6e18e426880cf00a20bfc05487830f0a209c41187a30f8a1f943dd912108e6363c3d590bd1a1511ce0288472a2d31acc0fe87270e521c9416282c9003602fc1a786d6856f16846cc82b71afe35b287ac4131ab935fe0fe905a856f16842738d8f085202c426880cf032a01440f390c11a4a0bfc05487810f061e14412882710461fcc3e287e508e618e435786b909f212d425284b709720adc6bf8c170596433a860c0510e4a44f41648d0b04760c0c34b8ce8a15b033426f863f1f9541760548781104a3fae3f984f899a70b3c8b54c97801611c20cac193032a1684669831b192e35b2669c1fd0e4a325c651c4051ad9325e39283bd1a4a44f418a82c91a16089c11d830319d200b46cc8051019e134482980a90c721e0c35b882709ce1d5c87a8d8e988f036436b4c318d6e309e31c90528ef30c541644697815200b4860440ba27a34820fed13b08161de405d80b90d2e07f464987ab235d08de63f8d7501ce0ef40ce41fd83fa1a5c20581db017602e402887230e4a08dc0fd81f9230a309c6188c47192e1e8c41387830152461c88e83bd15663fac34f8ccc992f06640cd80e7077a31a2623c0b90176102c34b81fb230a44f40ed8051192e45a40544c31984e08dc0fd81fd0e461c940dd8c31188e44741de8ab30d3e40e2623c1bb1862309c05c80bb08161a5c11b81fb230a07e40fe81db015a014405487810f062094413876b0f461f143f79173188e039c0ce83bd196a0574259800500c9311e6349121096530c661380b90176102c34b823703f646140fc913d192e328a613c0b90176102c34b823703f646140fc913d0f5634746188d65077a311a11bc40b227a334c61380b901761a5c8c28761060208dc82b8d1699a7309c205823720ba07f489e81db00a202a4856905703ee1d840ed805101521e0c41387ef03fa4624669800b09654626205913d1a2d42b63c188270fde1f143d181db2312066c0cc800b215a0ef42598d74a313076c05681bb215a45cc8c48cb5037a06fc61b8c0b0cee010c25884b50129462639187250f130ef43c45173999a35d481b83bd0596067400482b2a15b3464692873b1a55309e205869720ba076c05d80b900a2309c85687fb03ee1f5c8c2878b8f1602a2894c3bd046b19dc11a47598b4236ba0fec6970816076c05d80b903fa07ec0fc8759230a45cc8c48c310f5644741de91871fd644a28c3c4dd18fd3fae0288fea986307e40fd8697081644f40ed8051197631bc61880e702ba461a8c4d13d1a3a1eac64b5185a30a0bfc1808d650f5635d28c2d13d1a3234743d5917ca2e71d640fe81f903f61a5c205913d03b602ec05c805101521e0c41387a30f8a30c43d5916922e6065c00480e7057219dc63f517383fa1d648b4878510461e640fd85c903b606541de91a3196945a63c088250f5207ec205913d1a3246246544c3198de34746b280e718611d660fe81f903221d640538c4721cd44a626e8ccca1cf137481cc4d11b411d6e411875a992f13746954c478d2e08dc205913d017602e402887ab197631bc68e815d192e40e43e3475983fa07e40fd840b227a311c3ac9085a2fa46f23acc1fd03f607e462381910376076c056805101521e0c3c2882710461e8c3e287ef0f32328c3ac8ccd2316448433b84af056e12d403c82cb01322ff23acc18f032206ec0fc8237081644f40ed81bd037e46d460f8bf90eb246e264bc1bb197606f40df8c3f18221d648768c9719c1328e205913d03b601440548781104a1ea411b8d191952317469591ab0eb245ca623c1bb0d2e08dc205913d03b602ec05c87ab197631bc68e8d65037e0bfc6088759212233820fec779081644f40ed80510e4a46cc82e8ca303fa42b43b0830101521e0441287a9188e168463b90851989311e3bc840b227a41740ed80512366328c0fe90ad0ec20c040548783104e1f140dd81910b42311a856c23708161de40fe90570d2e02ec05c87ab1aa1328e205905d227a46cc0ed805103ee1a6c1de82ff0152328c3c188270f46065c00081db20cb01448b4505d89b6439a651c1bb081644f48d981f70d360bfc1de81db00a202a43c08783104a209c3f987c5184e16846d78c47998a06f40df8c47182e19dc87682cb056d309e34b840b017602e435987ab0d72363c65d916f1b111a6e2d08d6c8d2f309c34d8697081644f4391872520ca328c559905d03f6346433b8d74a0bb42b48cc4ca3a0ca42b434d81db00a2328c82e81fb23163fac634505da15a465434b81db00a241748db80a8a0bb4614651d0ad0d2e063c65181fb236e4172832d065215a1a6c8ca8697081644f40ed8051236244a405491bf233144a6856869b046e076c3c188270f460664073912918d1)))) (q (q (ReplayFast.packedGroup 6 0x2f4267903b1ada35940f484e7167e35d405487810f06209441387770f461fbc8908005001610ac216819d240a0efc68c52058e4a36b41628c0b059612e403f5121896612b468c84b91b5a302a860cd25095a36b425c8c16a0771fac028818f2076133c0f38b3f218202a26c2c783104e1f143d181e7238e44846c250c18f06209c3f791d31b0a1cec0f384cf017a063c8604d858f06209c3f787a303ce133c058818f238e12b41de84b5096e12e40cd8d851836480e0dd9201808e0252860d0c1096634928e9c781104a1dac8ee503b83ce133c05e872509ce340c18180a90f021e0c41288270eee1e8c3e287ef1af212b400291211a3a36b41628c11059601fa6bcc303016212d425b84b91af230446d680471a3a40ec04b47eb80a211bc26987eb209a2cfc8e98d6d23ff07a45ff51d388de1fac8268b3f09a6474a8b4ccf31b5a3002892c7270e5618040c787230e4a36bc66691c70bde44923f5c7eb1ada33fc0f49168a3fb190c84c516989a6063c028842922d245d48fdc63f1ae145a63f187e5104e208c3f78785095a02a425c82fd226b302c6d68d188fd7079c05e84d300a21c9485d80a905fe0c0c67984291b5a0b142388c0105961fac25c913522d135fe18d8d7ea3f30c34202519b863643c26b5cd650aa615046348d6b03ca05848cd51f783fa47928eac7270e52475287dc46f21f5476e05487810f0a2094411876b0fca476c23851c9863247228fac4d300a24724179831b062a346467f8231237a47ce3f087e9104a202c3f987bf09fa0a0435c86390d5947c639281dd080a32d28f7c57f0c09472626986b30d6e1ae48d3c639234d065621484e12391063e0c7819523db17243a04acd95921a4c56650bb8f0a208c3f291be95931c9485d8ac895471afc8214aa18e561ca403a84b909921c945518699154147ae2728d88831f44ec0c751e180ba0c2c05f47ab9b4219dc3d55129982636b4690511b9a5636b460d504d8de61bac82642358f8a08d23d5c46f0de61bac39291291a0913ee18c87aa831f06540c784fb09b2133c1de84dd09a212a488d8da1063245c288dc1fd099e446c8f291e123d30e5c689511b87b21c9c39283e72235479e2048a98a3cb1bcc375830f0d6e46e432e406b80d640e684b822289f7063c17f81e700a202a43c188270f8a08d481c818f05fe079c02880a90f0a208c3cc8781104a1fcc0ca91df1b5213ec87ec72303fa179c2f4831923c643f26d4c0511b2a47842a080e7029605846d451e3861645c435986b909f913ee391819503fa477c2f385e9031e0bfc0f3805101521e1441187990f06209c3e28781104a1fcc1de85c919c208c415c84a5072e478461386ad0d7213ec86cd0d918e5309e0288c26a3c336542a98c7e9863014461851df89ca13a46ca51dd80a2476e0028066846b0ef417f8234a3b3011404d51d5863243c287cc5e909f9413618790f8a073063c17f81e700a202a43c288230fca1e0c41387c50f4644848e44d2389d236820c7d03909ba40e418381e7032a0144054878510461f943cc818f227a46fc15bcd1d0aa63174073854102960584691418fa0720c1c0f381952172063c8ea819503ce0c1c02880a90f0a208c3cc8ce10b460ada670c0511a06154c62d80e70a82052c0b08d08856f0c1c02880a90f0220943e583d90e4a0adc05a8ce10aa6458c82691a3858e0b2c1f3832ea09b1e04412876b00a208ec1cb904d18ad33863c088250f961dac0fe87251a6e468c16582c7003e08ec670839720c631bc8ebc15502a5468e18383310d7e362215bc1fd0e561c8c3938725058a0b2416582270476468c3c288230f761e0441287b3060e0144670802d04ae0a041ae82b6a3ab0c1c8e9c1e723a301445ffc0a90f0a208c3f291bc831f0144054819503fa1c9418491431b5a0b1416482cb044e063c5ff91b98e561c8c39391a389ca46dc2f34bff8f06209c3ab8781104a1ddc0288ce1182200b48d1418f80a202a43c188270eae1e04412877717fe00b48dc8c010852063a8dcc05123612ffe3c188270eae1e04412877700a22ffc2148029031f063c03d50b9860e079c02880a90f0a208c3f28cf3217234742a991c2a173014485c5039832a46e481c8d2b227a344c1ec8b3f03ce0144054878510461f948df8d950aa6473e1cb8c7ea393014423851c78f0220943b58d2b227a344c0fe872522fe0c2483182c902aa006c00f839702a631fa8dcc1fd0e4613a42f385e9237244f418c87ab0d6634748e686b9237e1f8441287f309fa34828dcc1fd09d246e48e591c9238e473626c84d11b11472e17c830319ed47260fe91b909d2079c02880a90f0a208c3f287bb237e472468e90c3062a460a8e4c4e9238f154c8e091c599e6470e1cb8c5ca3831c9c394831521e1430e02887251a06347418a90c2a37f01448dec42908e146e639184e90bce1cac37986eb0e4e0c3c35b865d236f150430251b18c86414a0cac5a1032a033c6cc51ab8c762b1a8a9cd0b1b5e1bcc37587251b1e44a633090f58c862b1a6d6c30922a506562d08dad1ada06542d0809d03fa1c9418690f5080136b60ca85a11b5e137402881e7060e02a43c188270f8a36b489e91291a4936b60ca85a11b5e13740f38051060e02a43c188270f8a342c6d68d250cee0ef411882b89b5b168468581951b5e13740f38051060e) (q (ReplayFast.packedGroup 6 0x63c39186f30dd61c9c394846f18f61b4c259905f209619846b5918b19ee190c34bc68f170512ce0ca87270e5231ec3698697031e07f402887231b0a44f48c284b303ce43046ba85e70d7e35ac2f491a6896731ec6c2913d210a063c02880a90f06209c3f784b318f6361489e908500a202a43c188270f461e0441287f30ed6063c0ca87270e521b4c8c2869703fa42ec8c1c3bd235142ee3918d2b0d7e13f439d85e90bce34926c2c1950e4e1ca463d86d308de063c02886f30dd62cfc33090bb0152079c6ba8d311ad71afc8c54c7b8d2e065439387292336065434b91d503fa1c8c63d81e72182179c2f491f498f706540288d85032a31ec6b591cb05ee33fa6b5cc7b0d2e0144054917b062a460c6b5517b80a202a43c188270f461e0441287cb0ed6063c6798d192076019c31c80010d5a067435c905b87b60cd263dc19522f634c234bc195031e1c8c39387290d2e44f482d905f0da6461463d81e7236f35d468c86bf0cee2e228d4c18f00a246da8c2c7230e4a451c6a38ab322e31a3c55a505b817a07f439284e922e231ee05e81fd0e4a10140ca80511b0a1a5c89e8c7a8d2f11bc0ca818f0de61bac3938729230a1b4c330869703ce35d48c586bf20b634c28c5c72317121a645c25185817a07f439284e90d2e45c620290c08d2f416c34b47e18ed620943f08470a0b707f405e905a8d2f02f40ca80510e4a45c463d82c9047645ec67f8d3119ba0bdc34b517b832a01448e591daa2e306540288d85a292476a63dc19500a2345468c82f923b506560ca913d061631ec26784d109b245c46c284dd1ae9361626d818f03fa44848dc8d8898f7065418581fd1b0a31ea892d1eb1b5243f46b3873b224143f66d08da989ce362263dc195061607f4392840518f536762748d9898f731ec0ca913d031e014439187251ace45ec69040eb877a03aa63dc195061607f463d8d8583ce47c263dcc7b032a07f4185905a98f736140ca830b03fa01446ce918501521e043c2882510461fcc3cc8c7b21fa36a46b691b91ac936a689e818f0e461c948908da90f120ade02882b6a2431c8c3928d250f1236ba87ec4fb21fa363a63dc0511b0a06541858d9d230a02a43c188270fde1e0441287f3227a063c3918725224a448463d51259b0a065427d91e30bde32ea6cecd85032a44f40288d9d224a42148ed5125832a0c2c89e916b224a35b28b5c1fd00a21c8c2f385e9239144968b58d249b3b065489e818f00a2367484280a90f06209c3f79121096734642598d74a243172439d91249b3b06541858d850d6e18e435986b9227a01448d48d9d217335ac0544d85832a0c2c0fe8725080a3612259c429096536168c58d8503ce43042728d649b0b065489e90b9210a063c02887230e4a02a43c188270fde361463dcd191aea19dc8908c7b156536160ca913d2172421402880a92316063c39187270e521c946c2873b237e0ef4559868f0d9a2ad28dfcd2509ca34728c5c195237e079c8c551bf832a44f485c908523a146de0ce800100cd462e1478d4aa173065489e818f00a21c8c39284e909ce430485c8d651a3a45ee1de82ff01d72acc05486790f06209c3d180eb033943060f381e91ad942e602890bb015242e486082ff1a9543060ca913d1a2e42e614781949b3b45ec65a4d6b8f0a208c3f29174832b07f439291f903290efe0fe830d0e4a10042098cb0832b0efc0ca8d66913735d467f87230de61bac392846f0c86198444d8b83156202fc3478309170a346419e82af142930c68fe8d74832b0efc0fe8195099e30c48f28ca389ba3682618c4db1b3106560f383bf03fa01446188ca323ca2cfc054878510461f943cc8d6b032a338461883bf1946079c02881fd23ca2cfc054878510461f943cc8d6b032a17246bcc39721b135ae02891bd1b51328e0c787230de61bac39280bd09ca13a469191eb1a0a19843218b83156219dc1f0868f21722bd45c2834d058930c60f383bf194635ac0fe904d061e1acc02f842d1a0a348418182311861328e1df8ca31ad7462c6cc40ed833a19e4075c0ed01d61b7a651c1e7077e01442738d051b1210a418180a90f0a208c3f284770fd718fc6ce43bf89a21fac67f83bf031e07f402887231946179c8fb85e9167e35d46b587230de61bac23791bf0c8619843f08b83104a1a3c3f984fc9947063c27284e91aca35d4321842922ea44843f18c11904e1fba3f5c4d1077e07f439587230e4e1fac2f391e5167e46dc6084c97861202fa608c72303fa47940f3805101521e1441187e5237e1e0c41387ef0f0220943f9876b0bce17a46ca84f7031e477425c84b3182236b468e47eb83ce0efc02884e509d22cfc054878510461f943f591bf1a051fae0f3805101521e0c41387ef0f8a1e04412876b09d213940c787eb1af2477425647eb83ce0144054878510461f943c188270f46063c3f583bd192e06723f5c1e700a202a465191c6877f063c02887eb077e13448608d6d19fe35940f4805f23a62cfc6ba80a90f021e0c41288270ed61fbc8ee9120a3a707f418786b30d6e10b431c8d1905fa40ea860c3bf240a2cfc0f3805101521e0c41387ef031e474c86084b3224943063c188270fde063c8e3873b21814816826830f09061ada81dc05101521e04412876b00ce000c829442d8e4a0b14215c34f017d0efe3f5818f00a2) (ReplayFast.packedGroup 6 0x3174616879b23750efe3f2913d01d613a43c484cf016244ec1878c8705fe0efc0c784b5096e12e431c8c9117f61abc0238349012d1f9607584e90f12133c18781fd0e461c943f281b9003e0b2461f82ff19cb0c0c6794c3f885244ec02890748fcb03ac2748789099e44ec6428303031e18fc64e44aba2760c3c07581fd0e561c8c39287e5191e41ac0dc801901e221bc07590c7191e1c8c39281fd037203c461b8159221a1f3402884cf09ce12ac6b247e5a2760c3c07581fd0e561c8c3928c3f0fca3254651d06b03720064078886f99ca02fa3f2d13b187e03ac0fe872b0e461c9443787e509f6324c83581b923c203c467247e5a27630fc18786b30fca0bfc07581fd00a247943c484d101521e0441287f30d7244ec07587cd094a13e2437c30f227630fc3f282ff01d611bc269904d22d61e244374c3f81d613a43c484e7099e1f9417f830f03fa0144391872501521e043c2882510461dac3cc8c2310de325482781b918e6037c07891bb1885308e07581fd00a21c8c3928c93209e06e463780f1187e1fae0158c228fcb0c3c07581fd0e561c8c39287eb0fca44f46908c8709a241ac0dc80f119464784672c0d903b1328e0758c87209e3174391872503fa06e40788c2d02b200ac3e6805109ce31dc255c4ab0fc31f840324c13a0ee1daa605c0eb03fa1c8c3928c8f181634623f2c7eb061e03ac0fe87e5209a1adc359805f0c7210b46908cf309a20c0c8dc878920751f963f5830f01d613a42738c1318ee1e2418187e48fd7030c06791288fcb133c187805101521e1441187e510de1fac8584c7781d607f439187251926302c68e4c1381d607f43918725190a33cc605d0b5037121be07587cd094a0efa3c4c1eb03de31dc8278c98877f01440c780a90c721e0435788250d723faa0c7c051217103ae07580cd019e34ec0c780eb01960efa259ccff1aea1c8c37986eb0cc235943218b82832b4624689418f831e03ac06680c3019e065439187251a76359c6d087892251065607580cf01860334060818f03fa1c8c3928d3b1ace44a418783bd10de02fc0ca828f1aa906562738da90e461bcc37587251a0a1fac32e8ab081d70654075809d1afe03ae07584b2846f102454840eb846e133c07581951ace47546828c0b09b635e2605c4d9046d22761f3889c8d2f102444e44b3846e03ac651440b89ba351a15bc4cf238108de0ca8237013a35fc11bc0eb1ace08dc15b80eb032a063c1de87250e462acc39387290da645c46d04237846e44f40758d20856f03ac6058051056e065411b913d0d2a02a43c188270f8a1e8c2058d6701d606540c783bd033a066c00480e303760acc16582cf059a310c6098ce523aa01240588092846f03ac60582b700a212cc59f80a90f021e0c3c28825104e208c3b587cb0f461eec34b8d67031e2cfc3918725077a2acc11b8ce18cee344a11bc0eb1816063c1de819d0002037c392872310de07f402890bd00c6412c0aa8153046d1a5e0758d670d2e03ac605805109662cfc054878510461e646c28d1319c235aa6c2c0eb181601442598b3f056e06540c78d84a0971c8c39286990d26416c5594d858e4e1ca469086d31b42361431c8693231536160548781104a1f2c3929053044e468a34bc0eb096606540c786969ad71cec68546978dd61bcc23786610e461c9c3948d050da63684321869717091fbe02880a90f0220943e58d6a896703ac6058051032a12cc8a480a90f0220943e587ef1b520adc6828d67046235ae613905f0d59302e0f38d668fdf12cc0ca914901d601446828d670462079c3f5905289670adc07587251a0a34846b38303062a0b140f384b1859642ea15bc1951a7603ae268819501d602740ca87270e5203ac36984b3031e0144391872509621fbc89e90852186079c054878510461e6460586bf0e762ad489083bd056d302e07587ef227a4214028818f032a1c9c39486d30962430c0f380a90f06209c3d18781104a1dac0c6904a8fdf12c40ca87270e5203ac36984b3031e36143f781e703ca302c86047ef81d62cfc25881950e4e1ca4369818f00a21c943f78d7519fe430c35f8d6b0c72410c82982cb22291fbe0758b3f00a202a43c088250f9612c40ca87270e521b4c0c787230e4a1fbc35f905b15691fbe0758b3f00a202a43c088250ed612c4033805101521e0c41387ef0f46063c0138005000200a425681992176306c25a81bb0596026a861c723236d42ee02883e72089412e8ad91a89b0b1bcc3758d950cc235aa258c1950e4e1ca407586d30966063c6988d371a8e461489e8cf709621cec69f44b18aa6458a075c1fd0e4a441c2598195031e014439187251b0a12c489e91d50d2a13a427390c11aca03ac68e44b1896612c40f381e521823594605c55318d112c62598d85209606540c78051217633fc8e082f71a3202a41188783184e209c35b86ad0f461fbc05786b920860b2c16782cd181633740228097012612d40dd84b1055e066a85dc1950e4e1ca436b80510966361417c80a90f06209c3d18781104a1dac8c184b31b0a412c359831522f5412e02880bd09d2139c8608d031aca0c0c05487810f0a209441187cb0f76412c31c86af20bf1ae41f38334a097340c02890bd218536160ca87270e5234c469b81e709ce470427d8d1519ee472c1188c2718f71b5c35644b3832a))) (q (ReplayFast.packedGroup 6 0x46f465d47939ace034c65a40ed8f8a1e8c2d083bd0f2603b415c486f81d62f0c0698be28fd703ac5e6829b1a2d120624082ff05fa33fa240cce51a310fc627390bf09d2133c07580a907e212043f587ef977e0a6c64547eb899e139c85f80a90f0a208c3dd84e90fca33fc6b291fb21791f96075889d1f920a6c3f0c5a11ab91e6668587958b4222723c9c009046206742d08d0a89030c3c1a98ced0d5d0fc63c3881d1012133c6438d211a4a32a42d083bf8bde175a0fec81d0f25063e274904c81d703ac885872503fa1014075c0eb077e431c64787230e4a07f40dc80f1186e05640c790b7221a1f341f88cff227a346434a86771aea12048b681ed1ada12c627491d48903133c26c84fb1ac90fc607583bf218e0fc40ef8cb487e3063c1df80eb218e323c391872503fa06e40788c3702b242dc843876b104a1e5406f805102950efe07587cd077e0fc489e8481209e21bc1df83f1227a1204391872503fa06e4078818f216e413c8be80510962439c05444b181d61f3489e87b700a21e04412876b096219dc3f58c2c89631e04412876b00a21fac62743f187e20efc0c78b3f0f32413c60583bf167e063c1f887990fc2439c88b90b7209e12c4630839719ed1f868278d1c8f3303ac64f84811912324c64284dd0f3207ac3c4855318a11e6606680eb00a202a43c088250ed61f2c60f80cd01d61c943cc801f058e0b2c19886bf19291e6602f80eb00a21e6483180631906009c017823b004a10bc648479983fa017c8eb43f1877e063c07587cd07e244f4240904f216e21bc8be87988f37102410d479989021c8c39281fd037203c406f904f08de469407587cd00a202a43c288230f321edc3cd86772376313a3cdc051237630b2255cd150cee351a1f8c18f077e2cfc1f887230e4a07f40dc801f0dd6413c23786f509561e6c65185e68f370efc0c78b3f0fc20fc2255c725017a33821f8c46f0dd61bcc33091a501d61c9c3948c9f190a190c25586d307e22b22255c64301d6461c64443bf831e0efc8ea84ab077e063c3f7904f1816063c1df84ab0fde413c0fe90b70e461c940dc80f101be472c0288c2718b630ac0ac814b0f2a1e6c412881d0ed61e1c3f280a8984f0efc0c787270e5231ec1df872303fa063c25587ef209e42dc39281b901e244c418a91cb00a218e48e190bd04621efc613880b0ee61f9626887e48fdf472c0758c93190a1fbc2a98c1f872e31423f7c0eb2382321c1188c89019a1e2464c84db0fdd2ffe2cf86de89570efc0c791d5077e2ffc8278c0b031e42dc87d83150955302e0f581e118a912ae21484d923961c8c39281fd037203c406f904f00a202a43c087830f0a209441388230ed61d5c3cc84ab1816316c8dd8c2a98171c8c39281fd037203c406f904f00a208c4007802b072e307a255c7230e4a07f40dc80f1209e30b462e84ab19e52ffe1df818f23aa10a426c818f01d6322417c80cd190a43ec18a8c8704622ffc39181fd0bce17a4075805108e247cc64a4bff81d6321417c8789193242b464e4695a2921a5468a47e5a27634146398c430957056484343bf831e13a41df904f0dd61bd489943bf81d613a43c4913b09ce133c0288c8919260be45ff418f81d61f341df818f1aea19dc0c78c0b061234620c7c3bf03fa063c255913d061631dc24044ab89560efc0c781fd0fca413c63b83091a3b308c82780eb0f9a19dc8e247e581d607f43928c930902017c18482c5068e02fa255c18f0e4607f425585e708de0efc59f86eb0dea1f948278ca38afe157a3f2c46f234a03ac0288c9f190a12043218429228611dc64187e90452202c3df828089571bac23786f519461f942554ca3877e11bc8d280eb0f122cfc02880cf23b531de39587230e4a328a240c0eb2359063e07587cd031e120489e8c7721fa19dc6904c77817a02dc1df84ab0e461c940fe81b9003e0a1c37986eb08de195a255c0eb19291206075818f017a0efc0fe87230e4a347464a418f817a02dc1df80eb03fa1c8c392818f18ee1e246b5913d22fa12ac0dc801f050e12042754d6b81d6063c63b8789077e2cfc6b54c77817a03ac3e681fd23be46e433b8c769ad702f40fe87230e4a12ac68ed04f0372007c670c2c901d61f3461fd1c50cee308e8f48c7e8957033c26780bd01d61f340288725193e44048a18dad058a320c5fd82cb015200b425c90d100fd063e37583bf0956063c05b87230e4a07f40dc801f0de611bc05e8657050d063e39280bd0e4607f40dc801f0592413c07587cd031e21be0f587b798fe19dc62e418fa2fa03ac3e6818f0f6e338432191ce831f033c267818e8fc3413c8cc47b79a56190c67944ab81d61f3464f84ab227a4402255c0eb193e0c1c06784cf0f9a3214321910101d601446d687b717f50efe07581fd0e561c8c392830f22760efc647906b03720064078886f01d6431c64787230e4a07f40dc80f1186e05648868051099e139c6b284290fc10efe1df84ab061e308c35944ab861e0efc35984ab03fa413402f83431139308e0fe835523c10efe07586eb0dea13a42738c23077e1f9464a4c2381d613a43c484e7099e44ec187805118ee0bfc0548781104a1dac61147e5a09e158a1dfc7e5227a03ac2748789099e02dc89d830f03fa01443918725077e413c0dc801f01be03c4143863922ea063c3f382ff103a) (q (ReplayFast.packedGroup 6 0x76c240842d238a0ef43f28c5b1a0a329c02980e709a2034c0548783104e1e8c0cb81bb069230ea3f2c0eb072e2f7c5de47978b2e1812216c72b0e521c9426481d5238a0ef43c483971a0a329c2168c008f131c9462a8c73085a2fe23adc0ed017602e4359872519e203b40fc84810eb60ef41ff87971a1608c43c447978e4e168444e829b08391e2602a81f9017202ec35b863903b6460466289011b311d6e393872b0c021c8c3928d21195246cc69285ef07de2aba34dc725182e33146cc842d837e12e44c043ff8e4e1cac30080eb0e461c947e48beb17c62f0c2f78aae80f701ec0c7c0eb0f2501ee07680bb209a2cfc8d290bf03b602e439283ff1846063c15491431b5a0b1416482cb044e10b46818c5b194e45a4668842901ce06fc01980c5001e1d6c03d442d872e31bc62a8bf90c860314829418f8dd61bcc3308725031e340c6798d0f077a19dc8d543ff81da02ec826872703f2065414d841d0fc222720c7c39711360ef462e40ed81da03ac3f740ed831e1c9c394842d1aea03b48dc83ff0d36359c3668d710d76462a076c0ed055210b489a914319ba00cc67f8055031e44746ba872506120b241138d650852190c3c48c6901ce003c3ab88270fc642c23c4ccff031e35d46b286430dd61bcc33080eb17b203b415491350e4a0c24164801f003636b4395872902a613246b3816d0972075c875899a885b063c39280ed06120b141658dad2286079c259842d23721c9c3acc29b083a1f92259c0eb17e613745e58055096510b60f3818f01da10b46d6914306121c9416282cb0592079c3ac86eb0de6198485f822705521e243cb829b19f51e5e1cb8c7317f20fbc550478998fe368488d917f1b2a039c3cb4759a34a42fc259442d8dd6063c3798661234a42fc39280ed06120b2400f801b058a0b2c6d6914305521cac394842d099212cc06d829b017e054c0b681750bbe075c8758d630eb245a46848d05194e17c425c89988eb335446588d551ab2190c2f889b0885b063c39280ed06120b243ac819581d62fcc39d8bea831f1c940768309059203ac37586f5032a13a4273818f085a2efa0c7c0ed032a139c274872506120b2407586eb0dea063c5ec842d8eb2158a0cac72506120b2400d842d0d65063e0ca80ed06121c9416282cb059236b48a190bf031e47342598759031e42fc6d6872506120b2411382c50596450c3c480e710e216841a2889c90e336646c78ce9182e1e5e21480330972032403f800f0eb71d6c3bd47898e521cac26487230e4a444c6398bf909720fbc54f4759803e006c37586f502a605d42ac44b381d62f2c5f18bc7176a0c0c01984b90192064e8a8807e81db1bcc375872501da06548d681e703ca430467f8d191aea31a42a986770cc23594259864303262b1a0cac759191e07ac3c4819518a11d660f381e5218231a40cac553031d03b607580ed032a46b43ac88710f260ef439187250f2e2acc3db867723d11e5e3f58acd0a822f9c6898c5b1a1208d402980e7104e1e5c0a5815f194d2f9e1cb8bdf85363192566c5a122260e5c685487181d621c43c9c79317b121c63ac8195235a03b4240887095930f9c4bf489b8e4a0e5c6378c7f0f6e43d2438c3bd0e461c9444d8ab30cee21c4689489b877a469485f88711a2634145648ca690e342fc118839718aa31cc3db80d318411fae0758bcb072e2ef23acc0ed238a34621ddc3bb0b4646ba1dcc3b917fd0656076819500be139c187886f0eb11e4e14d8d4a8eb303ac5e58bbd072e2f620cdc4e7017d065637586f5031e158a076c7eb01da46b40cd81950aa612043ac869b1aea19dc6b68cb50e561c8c39386011ace17bc5ba4759a35a1d641de855308de051c391872509ba19dc4388ab30b4208d466288270f0602a406990d88eb3154c3ac83f19b5e1cac39383f0842b0cfc05f4195842a036c39587230e4e06546b2889b0b421e4c6b64ab1868202fa0cac72b0e461c9c0ca87938bce15143024195877a065433b873b22a5065637586f30cc236546d785a103290fc630083f11b4113ae33b8acc833703b43f5821509d6154c85f85c9099e12040cd8cff1aca1e4c618419ba17e133c05881470e461c941de8bdf15622acc33b8ccd01a602a43c188270f461f148b9819a97bf1eac86c4ab1877a1bac3798661217e133c3928ab10cee08d456388270f0602a40698ca70c8632ea558c4cf0162016c6898ccd0462034c0548783104e1e8c3e282b3059640dc0cb80df01c6313c0b6815289d713ac23787270e5618042678481156235b46858daf198a366489080551593034c8a7823495631c8c2d0912507e232d46ba85ef0cee2dd21f8c7230e4a0ef439d8aaf0bde33320cac7230e4a0ef439d81951561085607587230de61bac3928bcb17b22fcc1de867715663f242a9866121ea2f7a076c30f00b6120407580ed177e325464080db01a60fc405f40ed861e1fac24080ed209a1adc2a98639042a342c6628d9900aa08c4268890181a6414a10ac553061e016c075821510de3f2210ac7270e56154c300830f00b603ac10a83bd17b221be06d80be842b0c3c02d80eb0e461c9455780bf0a92036c5f385eb17c503b63f58481099e13a427383f10f2603b466280d31b3903b61de886f217e1c9c39586010e461bac39286f50b4203b455788270ab21f8c0ba8901042a) (ReplayFast.packedGroup 6 0x12cc03d913d01d608dc27d819505162f520cac0eb17a21c8c3948725178e0bac0ca44fb81d612c47e4423781d62f44393872917e61b4c11b44eb80f644f40758bcd0526345a259c07b052203ac1478bd489572f641498d4a890305b42af43bb8776358a216c0d1018a301a1dfc4830abd03b627384fa80f703b403d8c8f23963224393841f1902323c64287cd077e0fc62548696877f0fc41df8c9487e303440f08055232d0efe3608c9c846708a406a84d105ee01543ad90530f0218e441286ad0d6e1f2c35c831523420cc2076c0ed00f632d41df911d1aea34c406881dd19fe0bdc02a86f30dd61c9c39486cf0cb235c41f8863d21be168c829867504661b7a1f8cd751a621bcc37587270e521b3c32c8d710d7a462a1dfccff07e20efa205c3150d6d0fc62748d31196a03440ee872719fe0bdc02a87291ace13442598781104a1fcc1f8840b017243c2205cd670e4643e42f343f18d8235c21dfccb503ba34c4068805505ee35b426d80a90f0e207440485a1077e359a1ddc725077a1d621cac6c109f90e4e05486bf20810ade2d186de846f03ac3928bcd17c60ef433b910e832b0b344ef40ed832a02e4393807b083e03b4392823703f20adc1628393059622742d191cb03ce0ae420480d1215e12a41f8867507760e5462d43f19a260eee02a90448573458c67b42b78e4e107c15b82b90727329c1cb8c548573102461f90ae846f1c9c03d841f046e0e4c3c441958e4e01ec20f80ed2396079c3958723032a0ae41c983bb194e33341f8869a87ff188c5d143f180aa137439280bd058a32fc16580d515450eee8e5872b0e461c9c20483f10d36344c37986eb0e4e1ca427286d31a0a19841dd43f181a210240f3872b0e461c9c1f884dd0d36015439280bd058a0b2c82243f18812079c39587230e4e1a6c02a8725017a348c16282cb20790e4e393807b083e03b41f883930f310fc6666873b19890e4e393841f0e4610241f8839315ee1a3c84d8af887270344393841f0f2a168c26e805503ce0e4a1f8cdaf0b421a5a15cc727083e472c0f3872b0e4633dc2058d470f2a34fc15c869a863b015414042b980aa32b439280bd09ca0b2469d8d37044e034c8d842358e521c9483d82c4832b1c9c03d841f01da472c0f386f30dd61ca418e82b7046e0fc402c819501ae02fc27286d3217e19841ff83bd085a1d6c3c188270f461f1415c80090462067411a8d1285731c9415c8677199a10248ca8a9a87ff34ac6548d2108120eee35f909c832b01ec0768727083e0adc39587290e4a0bb40ea83bb113601ec0768727083e0adc39581d507760ef439482ed0fca08dc3918195046201541de91cb03ce13941ff88270f0612cc216c7ab1b110ffe1de87c5046a0acc1678c1a87771c8c3928d2b1952300c20481bf131a25fc1dd899487e303ac3928bf3179a2f0c33b83bd23cd08de03d80ed0e4e107c2168719046e472c24083f11a150ade39284ab228e44aa076c07b01da0c5415b80bb22610ade39483150e4a0b14164823b05e2089c00d82cb2396079c07582b707fe13a405f80d70f7a2f421ffc727083e472c0f3872b0e461e243de80d7017e139c30090bf09d6341465383ff1a1513ae0f391cb09d61e1441187bb0e4e1ca414086390dae1aba3dec0eb17962f0c84a805508124112076c0ed017602e43de86b29137329c6698c008f7b1c9c03d87bc885b1c9c03d841f085921c62bf85fe8fdf1e1c05447898f2a34fa38cc72b0e521c9417681d50e320ef43c487e50b4233146698c168fcb1c8c3928a9113be10241678bfc8f131c8c3928cad180e34fc0df85a113051c663918d15180632a469281bf081216844c6423781d61c8c3928bcd17a22f0c7e483bd046d03b60768cf3077a01ec67b872b0e461c9c392841f194e102454885a10e32342a3adc4d11a51063e3f984f681db01ec07691cb0e561c8c393841f031e120438cc4e90d3747bc2f3448180aa079c21683bd046213ac3c188270f8a0acc165848089d712cc69d8cbf1b3203448b244b389a202a406a80d31959120601e80d70e561bac39486f5012e1314248848d0ab110b6393872b0c021c8c68a8ca91a4a34841ffc4090b4217bc578418f8e4e01ec20f872b0e461ca426481d5031e13a40cac5e70c0a1514216418f8e520bb439587230e4e1c94300818f077a1a6c2d08983153e2abc54889df00f208445fe418f8e4e1cac3008d15180632a46928d21097210242f78ad681db03ac5e58bcd077a03ac39587230e4e0ffc27485e70c0a0e5c2a28bbc80f71c9407680b903b601ec6478c8500aa0c0c0c791ad193e450c6d682c509ba320c5fd82cb006606540c980c91929065625c8c94831f3214181805503b602ec05c87250d6e325431c84d1031e36b41648bfb044e06520c7cc9509a202e405d86b70c7232140ed818f01a632020c7c30300aa346a03dc07b031d0656064905280f71c9407680b909d60b14165872b1b5a07548a182a90dd60654240807b03b61b8c37987270e5212cc26486590c62123c38c875b07de1e241cb8d05154245a23adc7270e521b346d08c1b1b6612e459d44eb832a120427547598cee44aa275c6f30dd61c9c39487250d9a19648e283bd09d6308a0cac0ed03f21204393875903290fc62d0873b07e1120607680bb01721acc3928cf10eb603b405c80bb0d66))))) (q (q (q (ReplayFast.packedGroup 6 0x1da262ac4dd0f4131462dc85b0989f436c3f14c43885230fe23b8c3b9826019a61bc0cd00cd30c62e081d8985b304c0324c2b807a0252613c5e30a2616aa611c687099530862d48fbc983f02c405786b28c07165c2fec6030e6217f260dc0fd06d606c260bc1f102de054a605c5130b6a17642d54c0782a615140c5481d819200d425e807e8c9f0b34115881c8c93192432786fe9807187437f4c018b8a1ce221bc30d06b110d621b84350dfd2ffe285853297fb03bc0b6815297f707dc2014bf989aa1e825f9c05b03ee02fa5f7c029097a01945bdcb7b00f92fae3ba878509f92f9e0b7813a97c707e40a94bdfa0d241ba5ecc6090c512f56061802900c92f462e18738979b0fe405f4bcb83f62b325e3c13d028a03cc1c44bc38af2142c8154bbf8be213da5dec42508e12ee618e800d08ed2ed62748980967f0bdc31e86bd0d4d2b3618d8fdc958f46346a184f6956717c4557d18d212e0872551c4bd00f92a862e18534953f1dac834881e953717c410e4a9186be0f024f0c00508e1277e3d0906e93bb007c13d499b8242097401249838a4604624c0c31b0d6925fe0fd88028333052c8af819892030b2c04b489d876e101244dc3b7032d21fe11f827a904f00b403348258e0e1c041da4823819a4632410c0ef02a5207e0f280e70295207617a90e50569206600f80f9071609ea40bc3d9081d20561db840707f5203e845918c901b06ec877480ba116019a404c43308621bfa402c1e90f41200e18d840290031d147e847fd8d061fee22d84c48fdb031c01982d3214d1fae30a80248fcb431423b406b80a201aa3f0c05520a51d9602b87648fbf077c84847d7819e13da3e2c4d522dd1efe17c91788f7b1c047f047bb8e4a3fea3dbc1df236911ce26984728f6b0bf486a47af8e023f4a033c05100cd01a6028806880cb0144032447180ae11c223bc05708ed11d602b84748297014c0a542b98e020ae23d5c82310291e8e41188008f23208c3c847a1904a46723a9c8250ea51e6641287ec8a131f5c28447958fae20823c9c7d710311e263eb880c8f0f1f5c40247858fae1fea3c1c7d70fbd184640586108f03202c40f47679016205a3b1c81d10051d8640e87ae8eaf209c3ab475f904e1ed2308c80f0c2114263fe8508801f1d9c007475b8ec6003a3acc75f001d1d5e3ab800e8ea71d4c00740638196014403143bb83ba0eea390c5c5202d1c7e38590288e3b1c04390471b8e023f5a38cc0491fe91a6e3808fd88c631c0c318438d8e0e0e321c7c707071d0a1e02e828687a31c941e845358e0a14d22d6c7230b5916be39185ae8b631c8c2d845ab8e4616aa0a9c05b02a518be381862e8c6f1c0c31b46338e0618ca31ac7030c6914ee382853a8a6f1c1429b45338e0a14ca29cc7050a710e2e383838a87231c1c1c843898e0e0e2234bc7010e351a56380871e8cf31c0438e43d78e4a0f5a1e9c72507a50f3e39283ce8b671c8c2d945a382de455a27dc7071fc913ae02e8fb281d703ac5f944b381d62f42254c0eb17b1129e0758bee885b1a0c39c43f182d20872031d14100c50eee07181bd032d01ae2f8806a87731a1c17542b98b0a3f82140c2f901a210241974237a1461f1211ac687098908ce2f385130b610656398841a81db01ec8b0807b061a1c9420280bb07fa1c8c37986eb01da08cc1a986b3171219640ca8760846703b411987cc81db01ec82b8c8b00f60c34392840501760ff437986eb04660d4c35980ec846701ec1868725080a07ec82b87e0832b1a4c5c140ed8cb21d84347918a815320943d0407b8152352c03d8195015212ac0c687cd0e4e106c44e84a9046644f4146869501da1a546978cb103d6014c068840921124112076d04f18aa31841f8840901d908ce03d904f077602a603d819507720a4c14c904f046e063405490c719fe32d46988d7119ba077c17b80d1045208cc81680b9017607d46b684db20a618e431e86b71ae908ce11482f7031a1f3406f80f1186e00dc11990530502129c27d42338c7a18fc6ba8d6509ce08cc6b340a98e4e107c8278237077206343e691cb113a12a425283f109d602e405685a303d6472c8278237046a442415c80d1081202a482287810596209488b90cb0f5206ec2594235885a08d433c84092142411233ccc0719ae34541688033032513ae827823723960fc427585a3872e329a27dc00f225a1efa275c7230e4a06e4078906b037607ac8e5904f046e0ae40688409015241143c082cb104a445c3d484b38436055c87482cd18590fc68278c5518c2315c0f080d10812411416582cd222e31721dcc18d0f9a413c075872717b22f445de82f900a607ac20f909517860ee4204911705960fc482240eda27a015c43f8c6f01da1eda1dcd04f01d62f4484a8bbd1786014c0f5840907722ee40708157096607d45f584db20cd12ce075904f177a014c8c9906a877303ac5e68bd10e461ca4392910901e22ed4176902d059e27844f481f513ba19e41dc8bea832b03ac0ca828f05222f52258c02108d912ae0758bd4832b03ac3c9807b032a0a6c03d904f077731941cb8cfa846f014c02a8c5a832b413c3f5407b81d601ec0ca8bbf0526322a0cac07b01d612ac03d913d0e4e1ca425984eb032a0a4c146841b05d608dc25883ba846f0ef439187251a5e35742d089df059a336a0cac4eb077a) (q (ReplayFast.packedGroup 6 0x2f43574fcd8d823f328d5c35d0dbd20d641a85671aea210287dc64321f546a62e381d8a34f170c29c51a582063cd28d1c6e70dc2158a8cec1df2339468602d805f0ab602dc0598ce50bcd363e6c7855ea33b03446aa519b83be4666070814aa32f0ca4208406383be018a8cac5b90991464e0e180c500f9462e02f805d0e1a19728c4c2d300fd461e33e90d0a30b105c39c51838f161e242eb5181855e3eda8bfc6930c8945f602f805b0df21bb42b1517b8d2645e61f3873ea2e717246ce51718f4235543b5800100c945be11887e0a2db094c1c050d785fa435a8b5c6810e7145a60af81df044545962e18bfea2c7170c2858538a2c3184c318515f84321f828adc6f90dda157a8a9c70d2255197e3a690f48cb7197c376865aa2a3170c6584edf83be3b7a670c68719c1453e1149106a29310a425651478a02149261fc85710da094c4574003801a000c61f51438cfa18ba89ec5b92001446e02d8059223544ee3b5907708e1313e627807ca26b1c2c8725133822214aa898c05f00b2126a896c70b225544968cf83309aeb35d43858585016e02cc02f805b224a179a895c05f00b6142c2af4d7580b616146ba51298d261cf2892c5130abd44866fb815f1b99446e73a911b1b8a016c02c911d82ae373288dc05b1cea01646ed4e75a23605740b18e74a23739ec0ac8eae9e170574785511987ce1d0288bc5bb034e074a423c31f054121164228846a22b16ec39c51138d0a18da887c05f00ba4436309865ca2171dc43f3910988e20014032510785ee1f823b2c765063944062dd81d8a1fb08a487dc3050639202e0a0813b0b8a14ca3f8c4f710161fda3c0c0b1015e1ada2d4c5a903711a9e25786a70f021fc20cec5a103391b56025846d0a5e126a368c6d10e5e1b520ccc1e501ce06f40ab8198a1f30824207485b90b643e44638111134543e608681151259216e4798975021e2972423c82910660454416484590b62114088884690b7043c086885aa1eb1c9439c50f18e9e1ce2815c591205543ae3058624a1d3170430050e78db2148431450e5875e427286cc73721ab07540e98043012d4346309862ea197182431250c786de04941c750c58d0e024417650c388a2118c01244b1802612c2860c3e7081d42fe2c78ce4a17b011c04d50bb89fe1b7a85ccf450cee3d6285bc10306fd42d61338390a16301cc15350af8c1a1b7a856c36521470fbc7f050a18e9238da76cc6090dbd38de2c28fd09c673b6471b84b71c653b6625c84bb1db142763a48696a137094c1bf509588821892848c4410a49422633e8738a10f171c264508586a61b5a83dc68b0e7d41be039858709061262835c5870ab9419e088837ca0bf04541be505b8b1614ca82bc35d20a704341be504f86ba0df2826c70d077d3cd62de85771961396e16882cd1cb5394e72982cf1e69412e3058626a08315a46c4503d8a0215a40888526a06f14342d8502d87663f42814c3b11fa1310e26c8c42a03f183480bc2af0cf53fae1b28fe09c833fac72046118c221d6a7f5cfeb1cfa07047244e419c823b8a800c7070e713fee2e685a49feb144c2d84e43838606f47214e7989e201e473146798e1616243a486789c8339e40e18e409fd706f40df8e189fcb1a6439f4fe1855e0f027eec72d0e4e3f6612382490dfd3f5e37f824907a93f4e02a82290ea53f2632184749f7b16e42d74fb38452095a7cec3a31e4304b41c84f1f80860b7a6d9cdb30bd617c47904db39f3a17bc78f42df81b20b7c04b4daf86120b746d6c23b058136a6334862a9b43199c3894d9d80b635d26ccc5c10aee31762858c5c9b2b182c3144d8f8df219726c4c5010a4d3616194840c9aff1c2c2c04d79985a11c23c3ce2102c238222bac5750f0e1dd26bac05f0ab535c62698c428c9f19dc3274d6d805235ae25c807c9a9701240a0419783ca039c0cb45818b02352a4c1c0391305359e18980be9acb0f241fe4d6381c2039c7054d5d81fa06e25f5cbeb00c935663ab876c9aab014c8334d51809a00926a5c747201908de17a832f046e0aca15ac2f504560b3415a4d4789c218ec23b4d3f8d7e0cd269dc1f30796100269bc079097d34c633d8d2f87b20aa41e742e785ce34ae06c80968ba7174c34f873c9a53171c04881d89a4b16f43024d238c12189a690c345084134761d7869a9a3704a41c54d1984ce0e2268bc3a7071534562de87389a2716f4299414581e206c209fc145002604fa687c68f0e7d342e22d862e9a1314cc37c862e9a0b0f6420e4d038626100a67fc50d0a6533de3a2873899e71b6c3144cf18cfa1b5a676c35d06f533a62e685f499cb16dc286853484eb09d41c74ce18122133266ec45f19b7142c29b4cd788be14ea669c26f072133462b58714999b1d3c2fd4cc58e961ce265fc073031532ee3a58604996b0d741f3839a9963142c29a4cad88ca18d2654c6690e25329e3a7841c9947159c38a4c9f8c2a18ba64ec45f2001326630b8024992b161c649c073093932463a68353084110061898400991f16e4381842c99171d3439c47eb8c2e1faa644c50d0b55321e0d385ae88570cf42154c858aee17fa641c5650e29320609b838e98ff04540e44c7b84de0e2263bc3ad084131ce0be81d298df164480f4c6984760b0a632c3a109f5318610881c698bb04dc29a4c5b86260f2c88c4c5780aa) (ReplayFast.packedGroup 6 0x2e40fd8356a4df1a0c937538d8e061a0c7e05383a7060dfa9c5c10303a54e262cd871a97f70f441ea831317f54e1e96e8a1ea70b0ca498a5383849a18ca9c0c69326ff0ca4363537d8c2618ca9bdcb4d24e62d929bcc725004a0dc48de537785a60e026d4c2531b514dd6341862ea6e7093416d53718b2214ca0e2c20b03894dbe33f8cf6a6db1c348de502b8a1a40aa9b5c2531b294da6148865aa6cf094c9a6536587ce2bea9b1d2dd14354d8602180d9012529a65348a41247e29c27fcc3d51ff20f429afc7050cfe170c32f523b8b7a48ea9aec6dd26994d6e1ae934d86fe4d3431453598206413a9abc61726ab097c31842638c2e098c31853538a7210ec6ca535180f231829a7c70d0dfd4d3621d81030a714d2e2be8950a693164c29a534781a2453a9a2d04f0e2a040c2b28534a6874b7450552e18cfa4b829a0c74d210946de34091b6a67f11048a3533d8a024cee30591aa99e733cc1bd4fc18e4a3f0299cc6990e794cde87386de86f3148c1bc8d94a66b100c1ab5333849a01d415482eea66306341e9532f85860f3a996c56509354cae37086e50cad4ca637886fb0cad4c9e34586d0a52b0f3c1ae9294a64b216c82753238ece1fa2990c68b06a61b4298fc3e70e2a3ffc20690c1073e15ac1b4919ca63b0d5436b531b8ace29ca64cc6370c6211a464c531986a6106a984c74d26114c5e3d590aaa62b0844208514ba2961b5a8aed15d0dad4c4e37d87baa623093431847bd8b121ef2987c5650f794c362b2900ca6170f643a0530986a647d2983c355017d4c161299222a60715ac4a6530187020df436e85290c461c4a97fc3e714894bf618a83cea5c74b8c8bc4ab186aa2ac297dc70d0906156297cc211041223c297bcca314e14bd696e8a0ea5e7094c5ec52f18a3e0df2977c35d1ffd4bb618f86d0a5d7196c1488496a5d31a2c8bc52e78e8a0ae2972c18d0b5944e689c8714a5c71a2c36652e18e8a1b3296fc68b0cb54b761298ceca5b713fc2935211a4220b0a96cc04501294b5e1ae92c8a5ab084486052d386920baa968c34925614b3e34c9178a59b110495e52cb80ea0bba964c24d06f54b1e15392c598560bc2961c18d0b5d4b063a686d6a57f01d417852bd822a4aee9038528a573110429552b78e2a2ea295ac6fd07a14ace249804109354ac613582eaa55f0f3c0f981b2a55b100c1e752ab811e0bb2954c21104122502953c20b0bf14a962e68740a43348644c852a3823e0092950c0bb0805232e10888caa53f1c545ca529d81e204ea94dc10310354a660c683c4a52f008400b8140a52b0f641cc529386ba0dfa948c51500494a3e0818d28a51b0c7c208528b8e1a156437c91aca5130444891528782060df2942c34905e14a0e22d8ce0a503067c0ea527f8e961b3293ec43b19c149ee3868558a4f3045440d521186124842124c249047618c293bc517004949d62c18558a4e71734894527187b21cfa937c45b21a149b60f8926b81ee06ca934c24d0c69499e126843b0c6949966518a60a4c7116c90e5261831a0f4292fc2110395497630486630c49496e2808528a4b314048d55251a4a22daa92bc70b0b0a156292ac4eb053d494e3848656a4a31a4c5b2524f8d1e1a645b3524d82a6158a925c68f241549260128373248f145c37f5245822a04444605243973a17345c55241969248fe2e69118a47b035482e4cf78e0233da91dc74b0c013fee2808ffaa4730d3436b52378d1e1cf291ac3e1158948ce1a282f0a46315fc24a522f8db60df2916c9c7022a2dba915c6930e7d46de1a691b6a4530454827522788d21332912c24d0701488e08a8380a443084490fc3e1081d48761358636a4371c4c54552198416245290bc4830cb5485610881c4a427085c45f5211862a1b3a907c0730305483607881429b47084458c4cc39b4617ac2f88cc2a4171a6454252098a4e481e36e837ca40b0c543594da3998217bc6d151fd8ace15a447d47f1819e1fc2353c4dd0d4d301e0fc8c06933709b44cd4ab3819e2aca035c0cf00d520660778818a14f031c853510b8cca1c4a72dc0cf2215394e72d8e529a7f035469f43f181960fc26b8c0cf1ae146260199188833b07a40ce4fb3805a3eca8fdc4e11f912a8e0648aa2a3ef1d2c36b51f58cfe1b5a5f7c0c917dd1f1606987c48f7f03443df51f38b7a416a8efc5b723bd46d626891b4a3433cd48d051938062464a670c5c719c1420e0fb9082a3e3198c6914c878b76321a814c5892051305e07b8c1699a70e8466951eb8e4a02d4059840500f547a61b583ce8b5307d42d4512d8af644b23d7c7470f5d19e61d88678984307d461051e7808a09ea5ffc57917fd47962748315017d478e0818380a3bf069c8df51dd8af214ca8ebc70921c947562c3855aa3a71bec32e51d186d60f42480c2cd05011d9618a86b08007000c3b243338fee1afc17d90ab09fa13e410384b512020cca8e7c4e9239b07ec2f351cb8cd2199c5d051c9888236528e3c5bd0a6947164a78925088224ca8e1cb6908822d022d4c0ff0b512b3602c80d7159930ae06b8c2aa38300fc077816d027946fe28685ac828b07d40a251bd8dfe20248ddc61b004946e62b38710a36f1d3436951b5884e12dc2565005848240128d9c03b0c4611228d8c0f721b945ae2e0874b22d546b638686568d5f08e414346ad8d5a))) (q (ReplayFast.packedGroup 6 0x40342b2938b0a4d2e0e59987090c261a0c91393ac965b4b9c9d58b8326f62cb40c693d9221d2e0e3419227277a2b5e3418ad6965b3fec5968b8917062bdc50b84f127012d365a6923f15d5340e1ea8d0307a14bc619486c4a5c3118c319510f86ba33b41be824d02064f9c31843b187622ccc9d193d925ae18c2814d3e30c620d6c9644d058b92446267bd2e716652b5e989846908aa02cc05a840327ad21ee34986c488d31a0c989846926a90ec659993ab034e21ec3a4938d15ae443c3a48cf706ba0ec48148b770d1e3412814c74920523416682873e87630ec41be8111126d40a634592e099ef1d243859029261a4bc256bc74916ae0d748149067128921ee0d38b33275621ec67b8ad7221d4e8e39782b895af2b5c578835d07ce45e4676911921823ffc7f2840d0d3e4c5e0f1934695af1404252937315ad4bc628084a50a4e0444490510fa7de2d1a67bcb0125ce2c0e1f393a290f7069c59987250d06171c67b92f1262e2c0c347887b22f22bc243dc68f16661a0c913850122f221ec1ae93df0e1642bc317910f15fd4eb688790d09607069c5bb8b030a0245e49b9c67523554c5e39285c70d0633dc9138a1f114e2c045cd93df06521a0c264863100ea4dca978d3ab1122489c2e386830346131422a93cb1f312cce03b8b331fc64c5c54692f115154e5e1d6939ea62f4c5c9d5807716663f8c64385c919464e5a9cfc72f084143669c790d8a72f298491b8a62a62f01dc5998fe314ee29d4978c757190d436686c80af2669459e19484f10d1e1b1a599c1a70b762cca7f1c077190e17240d385bb0e820f641e8835b1b674e2c1be4b338cfa4f8c52ac6fd0b61204e2e48c868eaf172491b4503855219ea03bc0770a0629bc53393ab0cdf328c52c450380ee140c5458d0b0c1f129452b45039a1601dc9d593ad24ca140c2b3860f0df617348a3843b228648dc52a460fa756342c03b93e90a071294525449f894a293a21ec67d056f4f8c989837106e6430a117c70d22cd01de685822f056e01dc59742ada5e242ba03bcb7927562d4403b856506ba4bc45c590af0dbe2e1c303870d090619748d690050d161cfc39e83d90b922ccc1e7407791462e2c3818725087a13fc03b86130e1a120c37f939f0cba46b41b990c30632461c31986b304e24ee47f140779716286c21e85050a061b641ae88a327ba2e1c1fa83f30d3234c499c867b06e20dcc24f85c9055a430c03b852106f901de450852b0222045c49f87570b0e45346d98077097d10f61ae88a10c3e149429390af0dbe10ec221843d02162e1c30791870eae2e3440984f10d1e19bc3614b4ba62e19ba308c48309350afe141865c856f184415f82b727c90afe5ce88b91ff617340c693d906ba1d041ec835707a20f4c15f837321864e5a15bcffb094a0ada442c4a5166d18469d593ec845f342c117888519461842595cd3115e9222e6988b2a8c234eac4428b1b1406222c5a681bb06ba3f0c1be837b006e0934127861101ca04643c684a30ea518464468b4d215e1b7c3088b4a910b22645ba93ab168e0d7438a837d06f6147c12690af0dbe2dcc308c6070c2108be685822f110911263a987d9089108be651822e914b120c8d6422f845e140425288a496671bf42ac48a5910e0d7436f90af06f6181c599824d0c2318cc241870d2791128633e916084a3172439e422f8a02187c59a88a5143e0d7438986df06f60df4303822f049a094408586310cfa2e6c33384a10c214fd633e8636a7e3184c8b34885910a4fc49d584a50b9a0d7438a874106fa15942b683e7020624c4575807327e70eb40c54885a7e24eac44253c988c6114432e82831f312c8e10b8410910b221459185cd0e7a4ce43478b21164a461c33e846308a24f248b053f1a7562d5c9f7c4a516390ade5a185cd06ba0adc33a873ca4cf181c93353ed96da4fae2528b26a7d314047fd91470a4e063421d810327b21eec31a93e78e6e074a9f2cb3716f212945ce53e3a7b21eec31853e184e218da9efc6170c2a3e62887c455221d4d569ec86830c5e18c422a8ffd1f31443e88793551f31342e34193df27b2342a9efc683244e4ef69de8d0aa44f171c341808d244d4f765c58fe5170d4dee9bd8b6aa7b70d741cc53bd8346067c0d386170c2a3f8c9de8f98a7b31bec30b8ff8a7af0f441e9837127694f5605a8402a7a72de42808b5aa7a3016402e82a4a79f0eb40a0424984924ed27d7cfa91e5217bc7d753cda74e0f3a125c01b04960afc05f53b5a76a3e629e5c25f19314f2612f8f98a78f217c7cc53c580ea12fa9e1c5cd14d54f06306868d0cf54efe32e8657050a1aca9dec5e722f9295652a8a6d094a2a229ddc05900be125a9dcc47d08714ede23e865aa76b02d416153b3831a1eea9d8c41d052a107a9d7ca67275b293c2528a74a757117c8ee53a9a74e0f427ccd3a7004a3e5e0d18ff89e333e647cb85f11e313e662f685eb1e293e5678b8f950bde3e629d3c37106e600929d2c30905854e8e5cd8a1f1b0a2c029d0c3cf20121bfa9cfc7030e4a0dc430b86fea3bb142c2e291dca73b129488c8ae09a63183434c8d310e7d4cc61549330a737171409585930a754e6609581d8a4c349842d24ad7a2f22b5a9cbd2c90c654c4e31793130c6d4e5615483cf07b2343a9b8c50b26e14e4e0819224a7231a4c33386c2a71f) (q (ReplayFast.packedGroup 6 0x4dc421d8d9504a6127c5334a4f949e3e5e50884a513f1293e7cb8a4f239212941298a66949f4b745274f9796fa296a2d1d1350e4a171c9b784351f2e436421a87250b8e4dbc2d192dd14ed168e86c87250b8e1c2c11984350e02168c5c1860b15b62b9492c8a3e9f2f27ac56d8a209713007c7cb4b83a5ba299a5bed2dd140908ce39281a70b76321c2f185e504652ca63a48b82886b44d421a4adf84a647c250bc18d03a5284e2bd8cb0874b1c2c1d2909c93bb0dcc7fc489f8092277221ac077087a227c21a8887247e284c5be8b2922ce4b9c5bf488796122b642528af2886b10d491f889f110e10d456f84a5142d2b7e9738ade886b10f444392e708692d363859026962b14ac8e48103049a0e3a57bc2172181285e9738b14910f227c21e90d9110e48fc50b4ad58b9a4c2c1e74a17887a227c86c8887169a285a443cad51712173438586b915f2291444382530bee17cc2b28af719ee246257bc16507012b5656a8af7147a27a41298d9523920ae421d8ae30e624dc25c4c9e5094a27c244fc43d00ee1c942e3936f113e2e24585923f16fd2e2644f8077087a2e2491f8adb16f92e265848af915e527ce2e6873c913f1c942e3936f0e1610f48968435113e2e242c49015247e1c949b78a47162a27cc57682530c16495c33b900d05b2365439780750876132a5c4c43d0b8e1c949b7912d086a227c91f891b148e2c544f982531b2a10ec9b8903d15d9227e39285c726de10f489684350b9a446439285c726de1c8421e912d086a1734576836b0752406c9d98388886b28645c4843525ba29b221ac89f0e161c04392836b07520e241c58d3113362e1421a85151012186421c512da25a173488c9144a25b451421e912d142f2b6c50b515f8ad20444904512da1b2451421e8b4d95b64b7453545a38a1615ec9b88cb1024644b409a8453169a4e9c012819f1fb229341e785a30d2945163858d0b087a45144f48af913e1451686c843d228a17348af9313148a40f448c5313887a43648a285cd22be182c3479256a61b161434a52578b9a1d0c7fd867b07b24cc28afd23717862baa8a2c911147a094c5e18ae3221f04441c050d98e1616141d48694a0530aa45a54fe38b121c2c67b4fd786520b6c03a8d950876131a5a6c70b0b8e1c042859371225a04d45a68c7a9a17162467bc3b30d291c6e2c2871a993f10ec3144c998d1e2d2a63dc7251fae3fe2046c127011a075a5c1c3af0e3d2d3622993a69697182c33d4b3382de074a0cdc05f03352cae129837a963704448b64a0ba02a282a581d01511ed2bd64888af18222413a56ec297092d29362ae855f09ca179a453c1d303aa22660218140911b1c949d04887962a13c456e407780ee10f60d383b18b763fd2124d123122501de44683b104921c3c03b8a4d087a221c44c84a5114d29361d882490e1e01dc1b58a4d16ea2ddc56d902f15e129361d893ab04921c3c03b836b149a2d5c56bc7150ad6273c4a24a4d87624eac9f783b104921c3c03b836b139e1c542b584a512410ec61d8888d8b8e1ff21d8c2490e1e01dc9d583b106d6328c8178b4c87634eac124870f00ee0dac13c83b1087a006c00e93b523d20f649528ca311190ec69d582490e1e01dc1d88a4d06d61a3c6518a03163613c49bf902f15c529366518b4e87634eac1d88248939f0e9c68d43b19946173491b82b787622c92124c2b70492273c53a8b9d114e10f489a8a1596062c024e7cd0b0492273c03b88b9087a09244e788b900ee0dac13c93df171617349d58b6d16862ecc2788a15162e2cb44ac85690be528565a18bb309e228b49bf868b0d2622945d749cf856e2b5c9e19135056e221688c8a4484930adc124888514ce2b5c5bc48859a1609244428077165e286c45189cf087a2e324e7c36b0d1e13c49bf902f15f5221615b8ad7149a22149738a6c910b1a3c2789135139e4dfc51e4249856e2bd444292270492285403b42498d064e3422d87490c5e185c30a8249278d221657a8885056e2b5c9d74af595ea2cac03b836b205d2cb61d18d1a965744d457acd0b15ea17349ce4af5856e2b5c57a4af98b9a48da57ac5cd094a446451c4ad786d62bd221ec36b04f24f7c33e843d22862b5c3184af5875231ea56bc1a322892b4e1378632942b22a450a488b91163fea50ac36b0d064f8c0d1827927be18bc31884551f89222e0c683d923a109962e6818d20350926341824906d647a41ea81f3034609944458c9884cb099443c488b803621e601293b5016a100c8f44279826609e41c74469875e324215bc3771fc644d415b43b1894a2d3a15bcb330762069c6438d7508d2436415b43b187622ccc9d58b2d19ee222c31c86130e122e0c387861f142a2b4c347917913d22b5443c923709e21cfc2e885cf0d861b1c1f9832b16952b4e50c910f15f1285656985cd031a129481492371649222e67b8b2d07622ccc56b8a1511161bf437d837106e62bd499c85c924ae0ae402f872f218618ba57acb8515ea2b6e3479178942b1734252933922322b6a445c88b165634c45c2916714292b5e341922715ae067c22d8c9f0c5e092437d93df27aa0f3a887c35d19da45e488c8fff2182093c350869f0ba2457a569cffb0b9a129488c8ad2965b0ec459993ab165a184c8878b4d1ff6120c57b92e92359443e0c6910ea0531404814872f0e6e) (ReplayFast.packedGroup 6 0x1c9462e8249165a0e842e9838890f328142b588da8493317446c82d917121c9412483891a36174e126904b0e0e199443c856b106a174c4a148798e0e22445aa85d3a082287a124c9cf11b20b6462e8b4704920e3c38986650f76067c2b28b892046097413682990ad621e44a1847d093509262b2810302520e1c59482490e2616743058665149e140436f836707ce430420685d32232078c1908327220e4c7a527cb550e1a120c527819f182e456c2ad90f70cad2d1e62e88d905b22d1c0aa8129071e1eec0d390d8968f4cc45a3856b126d408e4488b550e1a287c1458a1498bb1c5446c424984922b92594c8db2246281252ad10b14e5282e2e2856518b9238609b8b2891b30b641198a7905b208cc1328b9d026e0e3c12685c525bd0b6652a88d905b24d542b6856724ca17348118a0b11c1499652a93550ace15b42b282d911b21734811926526ba4054814d23720514d765c487251056235c38285c50a1632c4299813522164db446f52658b9a499480a9353a232279a932c8d71786129446a502384a61d041ec83d106f60634811502998ca2832581cc6514c52256347902885b3295444a93550ada0b64581926485b329549aa856d11b2225416c90151786129447542d994aa4d542b388d9112a173456a900526721cf416c8a5e91b3295421e93530b8a4054285935d26aa15942b6853311b224ec21d936aa6bb225421e9353202a23bc7e18a54a6a74d4c21e8a5526aa15b42b3892918ca32a45a753558e2a295298cc74d26314d4e52a935326624d6c2e2901526aa142c64f535ba5ba328c501535394aa22549988ca314b240549a95331834e4cc464353559f8623628efd1df034e4cc29a9cfc311dd295644a823304ca4d4c9ae850b0b8a17349ad8a55031a4dec12993550b494dee51693738b9a48dc517935f094a28029adc5cd26b5327e1298c9ea6e32a2c2528bc314ad4d76132850b26a6171411988950b9a4d7464f825326df44644fa535da232292264fc38106f6040c36d8c9f0a714d6e5459237094a2a349af8a56a6ab1b649ae535384ca08cc44a843d14de286c5c582530c16142c2e2935aa67b1a645a553318bca340a44ad33104ca328c44a5337a66e09741368878a66f143c6418534a66304dc97ac5c51f314b7e28593529f3315e46584a1f84ba09b40124a158c3211f432e489584ca285459688951f8624c244aca1504ca22547f9824d2095225638387250cca19a47f983a104ba09b4648889516ce41047cc4a15887a099438a856d143e0f9c9528a14a4af09347f9488b88060c6c18b865a9027131c24f426580ee08cc1328b6317522e5421e8b810a02222c540937313e5127e91f8b8085b3120c96f42658466099451182d925ba29e2132c2d90466127c40989db145a182c13286fd21a6496450d4265846610f41328a1a9027127c16c881306b61bf459582331516182c86990ff14dd434e0d385bb0b6131961d68c909027127c16c8233102631941328b8a98cb182c632825306ba4cdc1bf4c65846629bc132c2650b9a295698583d09027069c1e883d910261d02450c60b0dbd17562418492898f16ec1b4c1a714a90b6616c836918ca0dac3dd823311422de45ce88a9094a0e8412e826d166e0e2c7cc85c7039a1134263436984660b645ce860b14460dac24f8b0525ea2de49e98d3107ce44648bc86df0ba6103420785d50d420d9c1b48327220e0e7c6aa815702be149a16cc233093e0b6445090d31116286a869c49f05b2228411990d31716222e2e6888b0e81434e24f82d906d6434c63282650f75434e119849f05b222841b58b2906d6319412687070e4a47245979313171a228c383868f166a198c4cd8b872083145430c934e96530e841c548a186d6495a16cc23325ea0b6450d923f13e90b66119849f06d60b6458b83e716510b6697a81bb266247448f4818d05524cf41f3874120823fec2e885cf049a22848bc82d905aa36548e486a121a54cf67fd8afaa1a7031c01a90d2a6634bd41b583d920821eec0c6819f08060c6c18b8ffb1fca485c5c3504186d60e3c08181292082103c3a082170b9a24fa820c91d20822bea97ac36b0e43069c2dd8d03271e16ba24fc233141e1c8424f823316b64bd45a885cd0e0e2db491b8b6f27d64c4e3a683a4a5eb0dac24f9257834e1eec7f9449f84662d6c24f9167a5ea299224fcaef093e48fc5a8449f86d6069c8e883d9093d211e1cc840d04fa211a8a2d33d142144b689b84f6a1b3273c49b424986d60e3c0818129049140a63348b34a04f01cc24c4f97a5ba2a2a58ac44116292dc61268d94966b412c36282cd16952cc6145865a96532c5c2078217139e2562527c36b0e0e31ec1ea86f9200a197250fc9cf121d285638a856d139e24a2390d2dd14c9168e3459028893f2bbc2078217139e24d221acd950a460e021d5c3550da10e9633f8fc084670eac21a8077093e08cc5948b52846708cc1d5843500ee127c5c88b710a020e94538835d215e475c5c743a5874a127e1d5843500ee127c5988b91087a12945b8449f875610d403b8afd0e4a171c9b78b9315b62e421d5c435093e287c1d592dd14e90eae1d2849f086a0eac4a28b010b462cd421e8b75142a1c845ab4a158a0211048a3852902ca43022d1c49f086a1c942e3936f1429127e86c85a3046610d45278f970b8a)))) (q (q (ReplayFast.packedGroup 6 0x36ce3328669150934be2e08459149e34ba124c715049134be2e086048c1f01dc2e0904b1975092669790912096092403b85c11786142c60b853308763e5c30793631b2a12946d9460f8c1e29ba848c0770b821d1c302904b849215dc03b5029815e02b420150239452094c5434f979f2e28b27ebca4904a627d26d9ca0104a6295a697c24918bb366403b4b2d8742324258ac48324612286186840284931c54124483b943e0e222cfc89515d9165660b807684932cb412442d98b2e32ea124c2490b2a0dac1ad883b05b2167c53493630a02451c22088a1168529a652b8a8b094a29ba16cc0770dfa170416c483b80ee1704697883a8b3f2db45b78b510c161b7c2cf9236907701dc60b836b0b82459c41d93630a02451c21d85270206074c0c685a50b9243a4527c72f098920ee5248a8b151a276c53785011075165603b87470de21652124c07714d2293c60b8c5d162a2e2c2808248962b29a45278c5d00ee305c2bf8b15267e451c21d8d310baa2d0258aca1b165e47241298b1514dd31765348a4f00ee2c9c62e8b6c9a5f1d3c8f74c5d982e12945a84c178bb2321a534ca4f16fa29a25c1ca2f04a62a325bec07716931d3c2e091ee94d301dc2e0933114aa29a45c585010a4e040c2bf81d30a0206342d28b478b9217f2534ca69165b01dc594c5c1160715fc65d4a69a66229a452a4ad78afe175241dc68f10752b56241843b092529a603b85c114ce1404292843b098a1cbc8f74a67a6ca343c5c64a5595de01dc2e08a5514ce32ec5b74a6795b62db252ac57f00ed293e6bf8076941701dc1d487ae9407067c9c748e180e622e62cb849c90773f5c29286231669204e38485808b2b1654806426587ce3612124cb6d21222d0a119c6630d1a2cd203bc8130aca092403b8265172208cc37e835b0de21bec1b58a7106fa040c41d8b531123171429a483b8aca147c8578b8f090619742af827d028e0e72119c813049201dc1328233172a20ec5058a710b8a214628593449077204c124807704ca2e441198b9516a615ac4a089cf14e234c45c7870d09060d741be851f2356181c32e827d200a4a52409c24900ee0994119929e84cb0924119807704ca2ea440985670ada2d7c80a894c902701dc1198249256e099641d86f10dfa09942e288510aca32c4299912b026a113c9d3426580ee204c41d86e904ca092444887150ace2d242e684a5163e48dc9898b60912301dc41d836b06b6099412481a70b7621442b38db314b9217e306867a9077217c03b883b0b8a0994124850b202a21442b6934511e5217e40988e1107710f4132824900ee1c542b38b490b9a34c439e8ad516ba1a2c802921690270994124807710761bf41b584c710261714448483b84ca092403b883b0b8a477c285885f11234d14534485f907604dc2e28cb10aca214638a82649077099412480772662204e38a856724822b9a24fc56d1259099624f8249046601dc132843d170217342528b3d26be172e91b8baa893f09241198077161a204c124823300ee2c3413291df093d0f96697840c84930f94124836b0b964e1c53a45cb87ca09241b983710dfa20ec2e285cb0aca14d429981350876217c9b588511121217e41d82490dfa17142e585650a6a04d429983e506d60dc422793c68b971c5411983e504920dac53c86fd10761714511835b0b9520ee41d83e514aa4b748a28a049077182c1f2824906d60d6c52d8a5521fe299a1f2c24906e60dc437e823307ca217c2e28a030aca14d4299812b026a22e42b6844f10764e9a45cc8b91121280e38a8a0307ca08cc516885f0b8a092437e8c9e94070f94124836b0466236638a8a8a90bf0f94124836b04ca217c2b3866fa68629821f2c24906e60dc437886fd07ca293c46c8a550cde0f9456b856d0ace4b7446b8a030b9a40a246cc24906e60dc437886fd1606236456b4b038cde0f94124836b15ae15b42b389cd11da22545814ad78e2a0f9252ac4c7049119be1f282490cde0dcc1b886f10dfa293e38a88d98b8a159489585350a6604d4448c44f004919be12484c707ca19bc448935b0b9a1c542b39352912319bc124835b165519be12484c706d60f9433787150ace48fc51d43e591b222441f2826504920d6c37e8233149e4dcc50d4a4f8b8a172a46cc24906d608cc4488a6f07ca099446c860e9423121c32b48d9a6be2be4546489184ca17141b482488b97182c9b343e584ca40542e2824906b61bf4119889111b2284412989f510aa286c472821706fa040c80c8411196214e41f283e30aca10ec2fa85f921d6172c06a86c1208528462e2860b26992366124826511220dac119937114dd22462e2836885b3069c2d8424985b209242e2835d0af24a1c65848798e1a1bfc390c6192375186e33f845909890de61ec926085b3092416c938710be0de4132824905b22df421a887918ca32a4510443584a610d21bcc2d904920994390885f0c16186c44885010dbe0de4980489186ee2e0c508461b85b22df412442bf8c360afa42fc71504c9092616c889110be09242e2870511b22e243928c5d0aca142c6588533026a4db452a4891849204dc1c583a111b2092409b838f0f76067c2e28b89266d092616c824914ea2d5c56b88d88ba7069c1e8424985b2092452d88d918ba15942b588f100e61c4c332861114e5092646c82d91712) (q (ReplayFast.packedGroup 6 0x282a691c98f049a4fa44d78d231362475c4db93eb195226d29f5c68112ca4f9664883a125ba25ca691d3e51a4642844db53e5875e442c4db4d238cca348a9f1cfbb0a654d061548a90a583263c960896527c64d044da93e5136e1c4c6d08669136245844d753e5a3ae0ebc84e89b10de21bb47f9863112e626bc12986631e794f8e12693e3136244d44db910b27ca26ba9f4c24d27cb09bc6768972a7c722a48eb89b70e261c542b29341136a19a44d790d108be114412f8271134200942b588c5029a120c38693df8a2e157a960c34527be26bc9f192c1136d4f8e8eb83af0e9226c420d83d924561b5c4da52c18e2619a496053df868a09ac17593dd136e1c4c31886131362199c960d2c113694f768eb83af24a94ed630593b50c4d4f661a6913d8e9a107a7e0c7232279197e340865e86af0f443748fc10d0e0d5a3acc42700761d629ebc1cd03654f562698bbca7a713642148470a79717b40f183f0a56b148c22351bf89e217da785c5b7237d3b0e0ae8ec29aeb3d4c1cb8f7a87bb0f74206487780be017432d4861834e4ad242cc70b2796159443088a91aea159c785885910ee4d648d04f0ba79615946828d9c9aeb21847858d051ae94f2e43087151e16446438a85c90e1635d66ce85791ae93c2e38588829da309341504df99da23c2c6fc534989c208a43f240e98b8a04ac9a440e181d2038429353c9a21620da9d7c6430e794a1e22f914290c31c2c9d7886110da0d742bc9287234121869d7870d10c202dc05985791b3a179c2db86ef2689218645480b70166218c9e4857d1b3a179c67f845f221621829e4cfc310594ebe9d788a927924f2c02d805927a606246518832a7a7328c1d68832a79722a47e193c9a75e1c2c454805b00b2225c9e493cb108215a46e353cb80b601640c153c980b6016400c801102824f1e1d68188a75f1c2c6418d7590da225c2c38af1108122a602f8059093635d464188a8a2fb462c8be85c9275d4f0e0ac81571bc54ef62db85aa9ab3356403353b986ca0f6c1cc53b59696093415482eaa767025417853af80be017432d868b0e794eb633e93a388be434272dc4d31cb534fe17d8d3ea337055c8cd461b8b86186a8c4c685243932b63418cac959b07ec56640c7818e462273ac5b51ce9167e2dd859e84c71a141314cff8b6e33fa199c7cf066534963a78d24a743014c3b447e58c861f9487d4d7982ba396c7f387b7001600046bc539da56e01da9bbd37708214e3e241858709354e2e1a48267054d0cee1a5833b017d4e1e1359160a70318bc9ab90c2a6ff0aec1e9537b8a024dce0878526a6e30cfc20c515da2ba1b329b6c0b901761aca9b5c4890d5246b29b3c3410d561b429aec6ef0de2040296fd3a7004a046c0d1851725bd4d6e06b8096a6ab185422b862ea68716ec9a153538cfa11ac9f0534d8ca21bfa9a1c9d90b62309c0fa80bea67f053c0c45337a25e196499ac6ab05914cc60ec81d501e2352a98fc04b02814c4e92c8024a61f00940d193a8a603145421c52df829a040288ec2ef05e20cf41644e758bb216ba6e2ce751bb644746e250f38a164db2259d0f309654ade3928bcca48f0b342064f5d859a2a4279bc70d248d3cce33e86309cbb1e043684e5983f60f4272ace551eba39741688f369cab395416682d31cb1395672a82cf1e654a7e2e485ae8b3f06942cf4eb786120b12551c035154539de1b5838a9bc307c407b81529ba30abc1e24dc79ba239fc6e3815d1ced37466f08dd102c63ada6f0c15702b237828ddd1bb13b54a560e6818aa4cb0c6c35b51dfa3be27d292cc5bb24b1498628b8100a4b3146c0d285b0834306842d65241805a35c2748c3e71d2148c62179086a3bf2a748568b16a37728dc1578a8aa2cf18c437d86150c2e0e3c8a2c1210049421e1b6836f004914fe2a5853f0dfd3e5e18c8286956705a45594e9187de2a72697d0c7071e0db40124cc5959e1a645654c5d8b8a3eec01281230a692f362e08cc4971302448434b4782520e42533cdf11d22058c7804a2b87de2a3a50cc0f301ea1bfa505c56301f21bfa501c73103a527662dd85aa939f03e42af489587c248aa337c08503a9167e28d85ac8b2b0fbc518449587ee2f32240c5c121e1023603b85c10492159486c808c886b0ebc3d7408d8492159403b85c1197609242b280771a5e282c1248077139e02342ca8435195228aa21ac60b14ce10d42408565168e48da240d259143110d665489d8811b273c505824900ee19bc04692dd110a0da62e48602811b01dc33785650b82180c2e48a0306d2167c21a818d1a064cd40e9808d0dfa1bc405a93a7089a11ec2408494886b225480d843514d919be5c48c5d0cdd2e262b28b890ad6225496e88f8971301dc2fe85c90b3f44642cf4a67995228324e7c0770492282c1b58b890aca17f42e48a030bbe273c0a98a6698bb15ac654895694cf1594533856b1952446448d4a678e2619943348b6709061c348ad93be941709245058a670aca01dc6978f970c1601dc60b916718ba49649b14c5d94922b6c546436980ee17040d38c5d06d2340a62ec077271e17f2533c0770e8e4c3c1244a558e1a1962505cc5d06d609242b28077141617f452a85c91406340c5339119162d299e0c68c172036299a891c47b093543fe2e090d98e9e1812848c55f17c61562825c5c11975) (ReplayFast.packedGroup 6 0xeaca1d53078aca50fc9c79306a87f1b84373805b00be157a983c5650dc21cb439986e72022139c23d943f0aba053c661943b260e1b5a661c6e10aca1b9c2ae814f0206330c3318073093a02fca2087350e02076406e8355138d5106381872d0e021c14399804701b211b436b8087138d330e37085650dce15740a781030e6a1c0c39687010e0a2da44e08523017e21c40ec8081010e2e64661846d1af550fe8088073020650f62a98182a8771c0438287072876198c5b78115151950ee38087050e0e2da408a8a86a873270433189c6a85f1cd40ec942f017d50de39a8cbaa86b1b8439687330dce02c423f8fdf0ab150ce088895aa8631c04383895502222a1aa17c0d7093550b639a872d0c090e4e06a8392a8570fbc39f54299eae3b4c1cb8f7c911b0f34610888ca76b0c7c9da4c018e0a3002a13ca19004950960a285aaa8470af41ea54218086026aa0fc25319915076135941b8d0a18c272cc5c308ca14ca587c29f054201cc1da4a9783ea39624f7c9ef161e0abc54b4eb983ca07740f48eb886c30d841be42218bde0882a0cc051019a0bd43f754178046006c00a93cca33f467c83149b98cd226e2a0ac7050e4616dc39c53e38b8a4f8a9adc03d26b52f9e2858cb10a66012c5f354139e6a16f42bb9411809614caa07c3ef06ca0f02a02c68f0cf54e1e34293869c7f13a489041c1a80a070471f540d8d0618daa05c0f101ea16b2a04c5c50a71501e39a81d2a80b070c71f540385ee500631f89f8a7ff1c3415f8a1500494ff61f78a96a7f7030c0334e4783c2034c3c5458d8e8e16348064e3f9c8e06f471f47e5846213843f241c183823b829fcc3870841448618d86b29d871d843e84deba24205a40ae8ece9b97372c0b48ec29b9737ac0af8dcaa7ef007c09d53eb943204ea8cfd19f065d4fa617c906c9d4707847514be781de2f9a9f2c42909b211da9c1c5bd22494a8e03c88e4a37b07d40d851998fa61efa892c5770c090e4e17d8392846f08ac16682369fe3008c010837510113e560ab8e169e331e0c3bf4e379362232410b89929537034c54d4c579e323e524ffc03f1fe127f601f814093f72e3c5ae8567174927e662b89f788ee00343f049e580a601541ce49cb875a0d1420d872f05d5258634082ea91ab427c8cc48b9875a4c62425c0cd224a019a34bc3190d5d12ae4f28a01109612ac376870d13fa199433389fb13fe19f48a191bd270218c422f89f727d2159c2b589f911aa47dc039814d052a0622255c9e514021a5c4e5884b117227fc334866713f627f4381861309060afc1ae84ab0e5225840818a1921864e0a4b0c4ab0e6e25847cc89f692c3279450088b913fe199c4fe84830cd227ec309865d12c218cc1468c830931258625587370e52279450088b913fe199c4fe84830cd227ec309869713960d7415f87031096430c28b86ff01fa074c82f89608957279450088b913fe199c4fe84830cd227ec309865d0e06212c9c086310a2e0a2c14684ab0dfe03e4641855e91732794500884b1c6e27f433289fb237a4f9423f93eb117227e49518cdd194627da951d3eb27ca11ec4f28a011c6e27f433289fb0cfa4d5c42593f713ee4d4c95153f7909627945008e3713fa19944fd93e508fe4fac45c89f90ace4fa245cc0730cfa4d5c3a591f71172452c1aa90c3017e145c0a685e120d54fae4f28a011c6e27f433293eb13f54fb626884f8a7d723549f693eb13ed4fb64f28a010a16117c8f98fc313f14f964f28a011c6e27f433289fb0cfa46f49ab869710964f9446a93eb13ee142c22f93530abe14dc077880aa7d72794500856b27d14f9603984992186145c9f253e993ca1c5450051bd93ca320c5004e3793ca280442584831c6e1be48de86a90d56320c2ac855f03f24c3605f8071093546f6241865b13ca28043688291265a1c5271bc48313ca280432b868b27d6142c2bc82510ab127966bf89f90e360ecc1d788d515ee279238dc70b26191a5e8de8a0107521a5c4fd8e370e8a27fc331871b13f938de8de8a01075238da34bc3a904de0e2437886fb0d2e1cbc31851bd909646f44fe86650cce27ec4ff826f0cfa3f1c318845f0df627dc38a856b11aa348e1d38d22a37b4fa44fd866913fe46f459689e525d24fb29f7d087004a04741c553ed8da20a2490b51bda37a2cb44f251bd8e1a46f49f5850b2582120c2bc9091024a336a8ded3ed0df21bcc37d86ed237a4fae9f589f6a37b1c1c4258461218e46f29f6d3eb13ee1c34230884b089e421c97486590da20a3c1c453eb8e2a15ac46a938f80e64e3a9f4c84b04de184c319846308a2117c84389f707120e9c66888d4a7cb05342af52c18262164c29b4d238cfa09bc9ab8fc70c620e34219804b023a0092505c399073a07ac0a548db8dfa1bc42ae469b8d36236c2b388d69333283c511856911c91a6e2b6856b140911a64c792c11a46282c9f289b708d226d44d8872f0d264fa418f869b13321a0c4d786630d891a6e25a872f13624fa41a286930d720ebc344909d0d361bc437686330e7e0f641f7898509220f3c27582a2a7d30ebc20d83d924554f9650589b125824f946d089b4a7cb19f488589ae94174b044c78a0b0d0219f44b293e5135d282e4c792c11a4626d48eb89b7141632a44d74a0b8e661ca430988a90c661c3424182bf235a4efc86184e90a2e))) (q (q (ReplayFast.packedGroup 6 0x38741fd90c9211644221fdcc5b1c2637843e387cf0fca384418b828b051e0eb47078e1507f608ac16683b705651f962a98c5b1c2638746f081731b6a055402d87e51c4e2f2c4bf84070826385419a86b9183d1f963f291fb000a30b2a4bd0fb1c39231646188c50ace233aa4ac049027951762b5856d16a53a364ac8feb12153a26340834928b93a0e7418e89059a3a3291ad2351619524e74893fd22162a561f383ef15294ff61f393fc8a7b151c29e86fea3230f9c8c8454d8a9a154412254918d5e0a9aa47cf091bb60584757507d9d223b061f38a2b0ace39ce1f78a9282cf05840b381691ce538be065907c9c5738ac16882cd1c5d38ae71582cf1d8149ae619926b1aad263e2b38115131d27ae5778997022a29224ccd04f13b5258e4f389eb0ace27d234dc69b1331235e46b948f12c604444ae548f821a043c4e648d791ae22f408a88d0834316ec0d0548d8b8e1312a45c4b70976387aa44c4251a8d521e26985f109f952166d88d910c863432a41c54902b2318aa40c043028551fe25b93ed0cee1fd460884aea7db12dc9f6547d860a40ea5f5c0cf17d53406680863d0c7e364a680cd110c7634029d0cd552742002c238547b87aa07cc1e74977919226940888976a8f307d42d381b4a8ef03f40d85475842e487a1c6ca1f071951ce285934ea8e30d4c15342d98b820b62a37c5c703a951b61ed8fe0a8d709bc2504cbb8b1632eaa34c45f21a21cdc5ff4cd78b7a162c66b51c78b16471aa33c45f17fd37a61578b4a9b7b3c040ae8eca9b7736ec6dbcde91b6e0b346de4de9859e0b446f451d3852619726f7c6f123a5379e0df821c9b7736ec6f382d31bdd519628985b2a8c71c2c34a4187823e05342be8186a37b008428c8c51237a16aaa30d461057a4f32a30c025035e4ea2a2fc2ef01b20252a2ec26705d5516e1b1810906f9516639a872d0f2d32fe2c38cbea8af1b046635455929213c4493543fa87e2992a19c7010e0a1c1c546943316dd514e39687330dad511e3328952a88336cc53d866714fd50fe2208a56a79711fc2af40cd819e033469c4c9ba3c2196208bc42f08d90206a1f80811936148c9e581110e261c042b2870312a2045c8658954a797159438187010e0e4f2c540811721962a1a9e5c7070aca1c0c2b593cb11e550fe64d80810e021c14a1f8713126950fe0b28081198d1426284800ea7971c1c38088fb022e442c47a526b8102357a64dc073020615940c180810e6a1b9c66393cb037606f464d81f124d6126c2a985aaa7970554040807317da00ac03487710ec2159408181832796154c24d53cb9b564f2c6634c4f81924f4c25c8c4ea2ef033c8bb54378dc21b9c2ae5435936e04545ad514b8e5a1ccc366914b287e1b843738fdf017e139c2ac4ed989d2195a553c3ef0e8102062b287030e021c1c0408117093e2a9ca1a8ed9286150d638187010e0a50ba553caa70e5a1ccc8a54aa78aca045c24f8aa7288e159498e94350176045c396873322b950d6a1f9435017d2a9e2b2942c893f1594381849f0ad65104a1b8aa712965146333894ea88315ac2b394490cca250224fc5650e061c14a209437289e199424f8b52a89f2d542b6892ea89b056c1ce4ed99db22a043318a8ca89723ec1298950a893159c2b58942a88f1c0c3808705285e1c043838ed923fa29e2a22c9a9022225f2553d4410cd2199455349478ace15ac4a3542f96c64c365b7866316d13b663818701286204444ad866312a12a9e2b58952822f50fc37286e10dce120c32b865d0abe156418c81f909d24c32040c6e50dc2020408b8483050a197208bc1030102159403987010e0e045c5538a8727e62c4c423c35d07ce33b41268846954f159408180730e6a1c0c39687010e0a2a9ca2085671db227ec9f98d05160d3b6608187350e5a19a45cb93f31622341668285fe954f01cc2b2872d0e0a1ccc383943706821b3c18c82a1049a19ce3398ced14bd19ce2b38ced14e5045e0408aa700e6020408b86630e5a1c0439987070ce6452c54646738206159403993f30102045c3318609285e3b645e4863d0ce62fc276cc155005601a43b887630ae6147c76c542f8e5a1c04382873306320c2c3678b6f0a3e46aa76cc35d00e6020476c81168ce71c04383830f25ae2c3a08bc7030e021c143838b631502045c33986930e7e1c0c38083d907ce2c341d693708ce7055438186e90e5a1c043998bab0ce60d043c986cf0eea0c5418d8069079e2f5c1f78ac4954f159403986650cce2a9ca17849a954f1c0c374872d0e0a1ccc383944114ba0d04367831506360c641e782a1154e50ee1268cc8a85f040c2b280730e061cb43998567285e452c5c9542f8e6a1cb40c185530bfd02062b28073010e040c040930709061594039943b010e50fc38180bf285a4c74a208567288a2e4c332942ea88b1c0c38087050cce19a44fd54418e061c14a2094438cce19a45ae54418e061c14a1ecb610cca2d9aa1dc14f03054c763968733263950be2418073010e50fc39a86e10e5a1ccc373943d0aba053c05f8871263a2e5a983c5652021330e4da8567134d021e23f849a810301cc2b2943f02061cd438187010e0a1c1c6618b63150204544de81d90306053ca1780bf08f6021c040846d0939330e039856502064c1c0c18565202211fc23d8483287e053c2a98cc3017e) (ReplayFast.packedGroup 6 0x53043f044778caa38448cf87df1c26133c02a80f71c161ac423b8e2709d247fc71147c1a1924f4a23bc23121f6190c3e09155085211da3efc4cf0d6230b43ef4477899e11da3efc0f71c161ac426786551c2201543f787a70fbe389c85590c901be007c16483b7033a388c2728fc91c391f7e06f801f09d21f7c71147a581ee382c07c80df003e0f644fb949b0f4e1e9427494b71c451e964fb919f01ee382c1ec86551c2203ec07c801f17ee2fd4a6d86390c9238743d281e70d6213648b754db8d6e27daa5bc19d077a1e92a4dd19f01ee382c0f386551c22015435887ef2916388c70f84d30aa63872a45c4d51c3d27de8cf89f68f4b1e9470949f79c4e03dc70581e70caa384402a86b1236242ac864948b1c3a190c4fb548b8aa64d3639d8e22a36303e407b84e309c2388c7fb8e1c8f4b0f44164465581f603e400f8bf717ea0a1c3d28e1d0c9a195437f47a581f603e400f82870d621e948cfd4ad1c3d1f7e0ce83b705911e96a538db517ea2fdc8d88e2709c218e46168fca8d631e943588e2705f6467a358c7a505e6007c14386b109ce387421484e91c461e9405380df0042004c00c8bf717ea18e423b87e320fe1f7c1db93a7033a46c407f8e0a8fbf0bcc00f87e50592384c17f84051c311ac63d282f30032007c3f280bf269a0b2470982f51c2a1ac43ef94c28d630d54358534d85e600643d280210026007c5fb8bf5274e145c9a3c2872363192c9a647a585e6006400f87e51c220c1417b82fd1c4e385470987a5058610ac35947a59c220c0c70c82f30fca10141828e2709ce387421484e91c460bf470983031c32029c06f83b70796382c0ce87a5219252da44ec2f30fca46c486e8e0b01be152470e93d30fc641fc44e819c87f7028c1fd524183c628922e8c63d060a0c743e087850ba145a626b830721551f462f88e25072a135c3e88e26a21352b4a45909989a213da3e8c05f063e1f44a4d90988fa3389402f87d11c3201c45e547d18d8217c4a5684090f7e1f443b091692481426618f8db501ba05a45e5910900d54236065816900c940ee180908c9ac7419430247e58fca384470f8d6309aa536c7114d639c3e52b43f28e1103b6383481d8db5268e38640fb81f31c12358c84c8d55060a1cfa84cd0991c3a057ca6ec48f1c414d1e70f94ad207636d470690991c3a1f94708805503b60c0c3f7876129da38240fc8e230bde53741118549268d537620494aea68f4d1c71051fb82be388281dce0d1c3e52b48fd87e51c22076ca71903b1c460c0c17b85ef1c3253a48c687710ec2103411154ad81a638328fdc6390fca384405d80b91c4a18f435b8e26a133387c26990991c12076c3f28e1100aa383406981f71c320c0c85590c903f2388c05d80b9144a1ae423a91fb0c721ad47135347a9ba4d1c71350999c3e383406984d30fca384402a81db29de42643f28e1105ee385470f8e0d09a6034c6bc94aca9df1f94a5a8e10a9db1f941cb8e10a95b52b46da54eb8c721ad2a74c1f729cf38340ae8e08a9cb3f6416454e38fca3844a6dc1f903f63824a6bc3971c311f9670687e529ad419639b86d68fcb1f940ed815d29b6032c7048e1703ee07e4145828f1c32388c7078e1505f200b42a48e1d09be4192a70c0d11c191f9670b82930fca538483481db03ee07cc7048d63029553863b594e129ad534e17d94d2a9c3208c8cf54df89aa41923f2c7e51c195376a6d8db503b602ec05c8e0d1c2e0a4c14d82991c2238547078055060608a406894bd0fc21f2c31c87bf0d721ac29a3ce0d1c2e05a46da81f91c46076c2718e2505260a6c14c8e111c2a383c31e9346a9b73884a6cc1691c19535ea538db4a33f535470a47e5a9aa02e470a8db51c32102417c80cb0fca383c8cf82cb059a384c12082c2a9ab0a3c70b54d38d7a0cd23cac05f017e359c18b830d1c2638443ca8e148ba30c1426784e51c46387c06785d1293153460679064a99f13c411183e30819533621384aea9970a44a558e14a94f0a4c70b523d81aa1b049f6486f8d7e48f23efc6531c3a015c71280c1016202b405787df1b6a21bc70f8e0d1c2a134c36082f5059a410c19881e30faa388c3c294a7290e38823efc0c1005a019c3b58e1f0fbe134c26b8e1d0ca6389a3efce1f005a18e43ef8d711c391f7e70680c100a2194c71383010fbe1e8470481e3293d5326209897ea98f05540ae81531c11205617a82cd233e20541594a2589aa2892a62c1692319530e70b828b1c1d530631e8e24a97f528c707486f80b221baa5ec1e105f21e82a5dc2ff215535464048d50a94f077ca5354b98a8a3882a5bc477296b18fc71254b3805a52c60678066a6474c8c23b54af9c2a52b614d8e16872b03541ca54ab87d63892a54c2cd06614c8e991866ca94f15147044b3f8c86138486490e1001b11dc00690fa8f2b18f486b87c10f2a19dc59f94a589ae387aa3ec63d28f9528e14c8e16a9433824a4fc5531c4552760f18e0c8ba3174427e549b9c1a03740f08bcb1c315266268903aa483154c7044d3f872e3822616c3fb1c2d0fae61683eb1a7d44262048e1887d71afc17d80d50c76134c02b847521921fdc85584fd07d617443a04c2d8c76134c3e790c908e91f1e3e387e58516385a3e3ce250c76490470743fb9c1a076c0ee81e303c2382c7118e191bc205540b985531b6a)) (q (ReplayFast.packedGroup 6 0x13940cd8e2281ff0acc70c80270006387402f87e501fe38240f68e231796090471340ff9c3e08c40018e1d01f605cc6da85490aa6388471185eb0caa1fdc07f42b3804e000c1598e1c804f08c407d80271c220bdc0b98db529c2014485581731b6a03ec70f908b056a386c0018e1d0916195215ac02f29610ace0f581ef294109063ca8e248463387ca458e23004e38441188d3f1c32000c70e805f09ae2f2c7134231800638742a9948b1c45000e70f80fb004e384417b81731b6a538426994b5000507a62d381b2804f08c418c8e2701f6387c35f84d70622384c18b8e1905e60174a7081731b6a07a47078239295638740138e230906089a013c1731b6a014400681ef29be1e8401387f308ed07a6028802d059a08ac033876b0ee61f0c3e982b5056607a419783df0d221e82118c2311c3d066e0cd8e168463017407d831f0fca389405f8231062a38741f58241050d08c6712823109123872118c63902e636d407d86c107d6389c2748e2322ea43243fb87c51c1907a617a94a883370fec0f68e0881f73854712823701f61f9431e863f1c4e3874187819a81f705cc6da80fb00ba017c8cf8e111c3a385c14a8e0f045200b4033876b20ee420418e80a708e903ee11b86b11c4e05cc6da87e5060a07a464b8e13233e435c840876b01f63874270800281f705cc6da918d00ce055401780fb1c36122c3c341e9860a05cc6da84cf233e000c70e84e51c3e388c35d94990ba207a40f782311c16386470983cb1b5e08a470746b182e636d43f2830f1c3e02fca5684e71c3a45d48aa877502e636d400687e5231a531c7064477804a10bc9f68e1a877b0bec8554173a95e387c1de8e250d8238343588e0908ee1e2c70e81730faa1e143e2949e82e7383400687bf1c32385c0b990dc8f170bdc269863f072a1fdc86490e117711ac617b94e11c4a38340ef86b11c3a134ca0046b18d62537470681df05ee015471286c129c201645128e2300e21e2c26b8e2717961f4470c91990ff11e2e17b80551f991ac670681df294638342f88e210bde388ca708e251c1e08a435885411c391ac6269863f220d193e62d841888ef38342f785f12972388a120ce2709d2388c2148057295a133c1208e1305ea527483a43159c2a1b04a7084e71c4e0a1c11c82411c1e193c7094227a9aa150471084e500ba01443f28e150aa638243c3847721160c5411380be862b52b418b83191c32389c0f59168844f1ac42b2800d0fca385470b83150ed61f0c1138e190516383c3b987d309d6384c4808e0c844f02bc1458e0f01821f9414384eb044e205470946b1a98600b406080668487090c1434655a9c2195218ac15502a61e1a07fc3951c4903ee00687e502a5037e016908e801b0c5470e87a5233e003470883151c3a03ec70486b11c1a077c321400d801a1ac41858e1529c203ec7048053062e38640f590ab213e037c7068d550f6e3e541498db4801b003470580ff01fa007c5fb8bf50f164d1c713478b9c3e1e2c6da83150f8e38723c5c31529963872321d4b513f100363218e19001a00643f280fb031a00840098405274e4982321c79f1c2203ec69f400d801a389c3cf8e1101f6382418d94d6801b467c18a8e1d09c21e7c708864301f638240f280530d62438c3c5905922aa00323cfc01f0f3e1ee4a708e150fbf0c2c14347b98f3e1ee407d8e0903ca0c5470e86b10fbe389c70b82931c4a36d431d8fca8fbf1e7c00f8f968f730c5470e801f09c23e5c713479f862a38743cf87a589a6387a3cfd19f0c7203ec70481e5062a38743588e1705263f2c6da43bda94e384218ace1f01f638241de87a51c46150407d83151b6a1e1ca568e0901be1dba18ac7a51c46150471080fb1c12037c24683151c1a386c0ef85f102961e7c3c291088f4b52b407d8e090d62037c0f684d50f4a36d418a8d548f4b03ec70486b101be355407d94e68c9305747064477a9c246321dec1df1c190c5624791fb1c1908dea6a8e1081f71ac406f80f71c1603ec23b82371c4e0c3c18d83150632385470c8e131c2253841de80550c9238742a98e23033a136c839464981f608dc71383191c220c5470982310d621924a5a831c8c9303ec11b8e270632384402a830f1c2a538423b86b121c20c2626c90aa846f19243dc80fb046e38541858e110612384c118949701f608dc70a80f7061a386407c8ff72699192607b8e0b01f608dc70a830d1c320c2470983bd0616384411886b11fdd08de3248e1d046e36d402894e108ee1ac48d890ab0a9219568458e2129b24632324c6491c2208dc6da805101f60c5c70c94e108ee1ac427090e30fa619542048e0c8cab5384a698e24846f03dc70580fb0c92384418b8e190622384c1de8e191c1a1024a708237051a383a324d4e108ee192471184e30caa36d4a6094e1229e52fa32ac47728fa3892324d1b129c211dc02a86b12156154c59f8e1c88ef03dc3ef8e0a81f703ec71384dd00321f9423b80bf01821e9470c86551c22015407b8e0b01f21ac406f86491c3a3fdc2028e23076e07a4839819c8c9303ec71386551c22190c3f040fb88ee1e9470c80fb01f22fdc5fa92650c72192470e87e180321f9423b80bf0182195470880f71c161ac426c89f90fbf077470644778caa38448cf87df1c2608c426780f71c161ac423b8e1d09ca139c7118e2703d2) (ReplayFast.packedGroup 6 0x144c43d8a8b09da23642b2856714c24bec2db8a8328ce199453e43fb87f6221246cd21b10f70fec522887b0e3521963408c0087f7219453088d90aca142c06f8a751c562a2c4eb8a891786294c27884ed25f62a0c1fd871c9c5723642b28d1c90cb236406f8a750ace15a44324e278d0e0f3495593a6946b1d341a98cf093af0d4c89a8a8b0e9a28d436b48d9a26a236247bc703211121964328a8a90f7037c53a83e7223221ec80c88f690f7037c53a840f0bda0ecc46c486780de021406e44ed8b9213b23e6c4e5202113b606f8a7509da21ec47b87bd15161c542b2856714c21f3438683051506442c53e47cd90f623dc27687bd15161c542b280df14ea159c530850b133e275c80a87cd0a161c144339119148a01cc1a98187054e08fc012847b089e20524ebd119075a29124cfc12f08c214da3dec7450f7921ee43d80df14ea44d47e18a8a90f7037c53a8af7148913b62768a7d1512267c38684830caf184c886887b0cad267e8948a8290f70c646f544ed951244a454184ed0cd22a2c8eb888490cb19e447b44ed951244a4541870d090613b430380df14ea189421d8815223223dc5228fc323ae2a2a276ced9277d037e06f84ec84a3113c29940df84a22a24389886513ae037c1328a4481bf21ec2e4930b194e037c1d688f681bf09443898a8910ca0fec3348a7d24de294c4eb871501be15944cf93a314c1285e0818a1690f7094443d874715162a243a78a451c4e0ca44eb871310cb2a241fd866910c9389e43d874f148a103443d874f25fd3216241870d0a1615624bcc5c10bfd1c7634986c28b3316641d9871c90f7180c43d8a610b7a321243dc8f70afe17ec2e085b512f229ac087887a933f15ac68e8a8a90f736242b582b9151521969c38a7c8c5b16644cf44ed9afe2a2a195c18d1ce909469738a8b190609442fe40df8e2a159439b8e2701bd0c8e12f890081bf23dc6498a350c5a23dc544886500e64e3c54183fb0d5a21ec9c891290d2648ac7a18e0706460cac27681ef01bd389e2b5946714c128d634089d70cfe294c39b8a3514ea1c542b285670ada298447b8bff1962405421d810312f201e469b85f1039528d639b872f04a244e23f7c7050fdd1f364bc87250e461f3451a819114d50946713874b0d9a1a2c1284e278e6e2c0a712c685068a4ac223bc74d08ed388e70984eb079d38867108bb10d322eca710c68f0d262eba6decdbd1be1387e386855e8c8f183434c8646834317940d042db80f20b6a70ec74f200111d634984749c37170c2994d159a2a38ac7164e198abe03bc84846958b121a5270bc3fd1ef5385677b8ec502ba37b2709c317050d38460f984029c1f08248104cbf825232fa364c4f10d9138362f6840e9c17134c27c4e09806a111c78c807c89c3015c2704343868644f26f5c4e90d6536be6d781d503f60c6c6f590f7034e10126f5cdaf063613a458186b29af3134c6bc4db583be08726d7c5bb0b82473a031c15d00c5262e08681111315354622d940c9a7f017c91841b7836206dc0fa85aa9a2b01d47158ebf05a63b2264bc015003e04f2616c13302421c825fcc3871a9525de4bb8bf9021e045447a4bf9925e043452f4bf78e9e43d23c7c16515361e3c4c14bf5a962134c89d4bb983aa010c0e941d7809201140eb4b8998764f4a5b8c2af27812d1e07a9290871b0e9c2de81310a6a1bf4287851107192cfe2059265079d29663409414949f50947fa4a2581e206ca508c043012927e63988737210927de383908700f61bfa1dfc587077d1386a4484e10ed1267e3a2902c92f70e9c5a349018fd618ca44ec4f10d8520562c390268fe319fc3a58fbe8fdf1d2c68a47e58d0209a494247e1a7024d5c3f590c327c11f563a6868124711f46843838e8f8f18cc37d838e8f73119c8d347a58c264b823cfc2a907811e5630c8a108f0f1a1c17846b189061a462bf855a8cab1954087811112f519564d3810d14c51926324899f021a2962324c10f022225c2321ca2f144613c450045d1a892513a2d3c72f083511de1a6841a88eb198c36143fb9506199c54440fb80ba03ea17ec2fd22dd0fae6f5948e87bf142c72c43bd8afa32c213ac36f024209d218ac45f0a6e1be48a14311874e4e2a182c6ed0dde3272159c43b16e109061398139071d08de3988a4e84631c9460042278d0e2e220b9c0590922317207fc0f127ad029e06883bc804f0f9c1f788fc801b034c5fc400380063844a6a80268007385c07f83031c320c1471380031c3e0bdc70a800d1c1205cc6da8e0d02ba029c05180c1044e383c01690630ee21dd43b087852992388c2f787c5299e1fc2113c0ff05ee0a5470a40ff82e603fc06e800281ff03fc0068e09294a387c71384d5044e388c7088e172992535a113c7a51c3a05cc6da84d509ae388c7138653044d066e1b5838e81ff003470481731b6a19240068e09000638340ef80c102e636d4028917081f708e46a8400d82e636d400687e51c1a531c01382370fca00340a980031c1a387c05781731b6a03ec70e85490aa638840c58e2303c60eb4201806b07ce386207dc0fb20ee387c26994b508e903ee01382370ed6000c7068e1f018205cc6da94c51c4215242a28e1d1c46134c0f1918d01f60554181889d1c3103ee00180c10c85009e001817301b9000e07d94e100063874118802701fe)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c20b3c01100323b3c09d81671e6a37220b3c01100323b3c09d805b00b2211464181671b8d213600880191d9e04ec6dd8149068a215c41588bb1b8e15fc2bc88a91946213245dc5650ad6468442648b39b7605241a988bb245622ca740cecf1b7605241a9883d0742017402c8669054609bc41b4e55884a4d226e4c57910b1371e02d80591b8d370613d82a2916309bc0a48353116237048c588b18cca19a44584dc38746329a6e0c14906a609bc4564dbba36236ec436814927a20d741d6884100be016424d857920ce225a6ddc14900ba01641d082a497a319fc5e848698e9e1082431cdc9071d0896434912910c5087e0ae8157176d027e112809f043d059e0b38dc11b8534566dd8e5502c234526efc74b11ed21f62698470829346c489885791d9e44c48be8e931dea210443e805f00ba01640a48e81243605646ef8dd90c7e4f0a77ac58522613a4e2c288b2829344c42c2814922623b3c43e88411d03085c7404149a2620524740c57f1151052689885650bf23b3c43e913100be017402d8059009e16144208e811df23ab46ec84d3019e05248ed83e3081d3a0643e805f00b63a047598397081d3a067678e9300b20064269863f1d022fe413f92311dea378c01694d0a46344c42c28ecf1082016c0a48ebaa437017c02e805b1d5a3acc31f8eba9b931bf429c4c8184ce320205ac0b7016a1aca6e1c05b00b2059c6e4815b1b8545ce8b99128a3ff0f6c9238fb6a3f7044495d48af917622bc8f888b2a317199c455478781221e1a767c587226120e62de858b22a6519c9e488389d271c6c8d891fb1082016c02c8587031120d642088350e2936766ce85c900be016c8ad83770a3a01640c4805f00ba006400881411d263a1c8c593af107135d66ba8ece8ba70dac2e951fb80b6016402e8e1510fa02d405991fb1152085c7578403072e36f28fdc05b00b215fc1f551ef826e50248ebc6fd0715473e02e80590545220e02e805b2851220633e8fc68d871a34361487d910221f42b285850e2a220a43ec05f00b636748ad85c9231644a443e488191024b9c44191b1990644c265dc5bd1975469e1d6902486270c4c427500d849a3542684c45f0b22403439787311a11467e2e2853aa3331bb43778591193945c62c98314a2df44bc17451558e661cb43664f778d761b047bb5149a25e0baa1c9c4d707253eb65c085cd17293cb679685f11f5944de2dd9136a27b01e4001513783a201dc0dc433389ae0cca03fc4d1097213dc89b807ea2771a048fb51398b7a14ea895cfbb0a71447622084be9e5711f49944efd9d9214da774c7230dfe146e28d8ee8877f0efc28a92769dd314640124ee7828e077c75c81ed1dcd3b8e0ef8a9a9dbf135c35f84fc9ce30b3c73844c18982480274dce9b03ba07947564e9b9dbe3a6a3b7c1610edd3a8e0b08f2a9d33058477e41e783ce07940ef81eb1dc5079e74c81dd03ce3ac274ccea31d313aa67748ebd03ba3aa2774c1e503be3ba27edcfdb14a944260f983c928ed2f463828bd0a1e743cc8848f249d8f014c02a8ec6a21317ac7d750fb80b200fca1350f38bda3eba0d5c1ab0bca16ba020c04108d93eae5178f73a45628a27b3c655119a045447c486f89ae21ba737cf671cde0b3c7b94f719f561af47b850e187fa4e9c68150dd945228bc3318a2694c3113453050d79fd2207a866c02b0196058c03250a585ea42aa849c7370e5e1812844c74b0b7e1b5c26480d9210909de342827704c6430a2d4c5a9028a51e429a50858992424c26250818b1647cc29d8c930a2204ea83ac56926f541ce51e896b032228c2063c0c7214a433212cc7530f6609620c9c0c903251e761ed836507320e6c207840d0e26056c8cd80d105ee1e743e983310cce0f02831c1912209411e1a48cf0a05b177c2ff4dc182be370213bc62f0fd609dc31b5021a0421eb2564c3ef1591409e12d826900493b0e068832f1d86088a810d09f103d3d1e11582291e8d19263248929022a23ba0c9c4b9032540762858d12832713440c950018e2a23ea7fbcff7288a043c0868a649fef24d4467811511f53fbe8828a309f9b2afc3338aba95532aac3338aa89f971bec52a4fc987b644427e0c35f20cd3efe5cf856916dd3e5e574869915d52c063a091050b924b0a17fc30305fe3d1242cc85922550fee1fd8b01136608244a24da3973e368c4e34f95837a487a7a1c26b27e93c661f09102909f1bc437486f70dfa53921e0d1110782207c42790d69db31bec37886f70dfa3f6489787790cb106de0db85b09d93047c09780249197077446543bf8e1a0efa75fc0d3290d396638294729c5f077c7174e2d89b245224cfc593133d25e63a789789c571a1c9314a598e9a29626f3c6871f8134961d993888f2b1c343ca49ff82da27fa66ec34d12c1322601493fa942b1c3450a4c018af23372545c5b719112a26285941283e307c4823433381a20cca541c70521e5092e1b8824a94fb144c9a14a758d024472535c58f1a4901ae0b4806a9033004c40c4a618b7213123cbc5bf0f2d294e2df91ee948b1a1496849d7a9220a924cac50b202a4ef40d948d980924072465c0c51bcd221609d813f009633fa0f4c1f31acd073e0fa80f1039e07a243dc4150e7113b62df87fc87f70fec105821713290fee465891881bf21ec545871501be29d41fd85cd14d6) (q (ReplayFast.packedGroup 6 0x15f41ef432ba01628620e4cae7132227b448a8ad90ad6043c03c85270a0207241958af290b7216c09f800311ba33444d18a0700f22c7a46ec8c7124601e446e4efda17a4d6c24e492f8cca25dc89b89a514be282477e892ea26f199438a856b119223d498288dea11319fc8444b3996722e82898c9410ace24b2895c44f106d446e2da8738a1c31a0421586d6a187164c80841a18a260682850c74d0b4e1b3a527c50d0b6e293a46bc85b04a6235a78bc6a91e2d423e804865aa10f1d342da8604a0cf1c1437f872b0a69409e2309027093914ee230849d007e14ea813c03f0a6d219e05f842b10cd3f7e36a84969dd30af417549f395fa27cc579446782723ba2229c5c308ce14d429984531155119e2e1850f064622ac233853a9fb700640ec464d8df219342b14fc5a82214d27ddc74b081a0c7c6b14f818e6e1cc43674539915e14e278bc6ab017d3bf61048c3e9df30d2489d4ef5889e0092779c57f017e11fc808433b8676107a774c12500493b5e207816506f93b3e7e188f29d93040c7cc4dcb99462d8208ec3a11cee0dac7f9825d04da372c383872511063aac43c887b024a04747314eab91064d3a749c7370a653a0628a88789cc70dac7f983a104da39863dd8e771c4f03c409e4e1b887637fe2788d369baf0eb44344dcb86d60e8468c4dc9841243026e3d3591e6937060fd8d029b770fbc9524da98aee40726cec74b0b7e18126b3c18d0b7616ba697c68125a5348e048946e99a70fbc3a085c9222206347854cb3855e326262ec74f083d2c061f78b0098b31a3c0b341f18e8217241cc839b0e7e09f40a3868b1fb506162e081d303e20612629ced71bfe057478b48b987b222e21c6c58f071930fe9bb81ca985b0dcc8484c1d874234825e5c50b10f12216a05888490c714e443185110a1e09cc1308024868f0ce41a380be968f28441744ab18d7e3e42541c5c503b129f66e58a7d1de605847554a7d9b96375a50fca1f097212dc7304a1f9cc612ec7c049f785ea3d124cdc1f70ac525e66f081d2920307cc0e948d9992e0e3a10ac35104290046008912a917700448f248b380223ba228dc0110a3522c60088efc877f00441df48af80222362456c011204d22ae0088ec884ef004413b48a9802243820f4c01103d1228e0088e26912f0044558438d80220e32444c01112011f4600887d0910700445a3472180221c8243cc01110f121ee0088c2c90ef00444fb434380220d0a43ac01128c11fae00887ea90db0044924421580220852430c01127c5216600893fe90af00449e6433b80220cea429c0111a45213600893ee8fc300443f0484980224c4a422c011261d210600892de907b004453e483b80222a0a41cc01122cd12560088494906f004462e48358022421a419c0111a5d20c60088a1e905b00449d3482b80224ea2414c01126f1174e00890c289b300446b3442b802210aa261c0111335105e0088bca878300447ef43af80223f1205fc011017d00960088024864700447dd4303a2d60922112d28f209d087e1a28786836b1a1c04882ee82cf4ed4362414986ca0f6c9dc8715073615ac1e040b786ca1b7a05ac44124b902ce43090d281570dcc1b5813a80c715f4672405f823a0176008883a80b70c7c02cc3ad0831013e0088322803b114c70d401b879606d200cc01102664512008c14900220ebc00890a10291004602f8059265a02d443b801d002208947678019003605040b38dbb00ba016c2e9804e80b705240088ecf044a006400d81410742007402d841700b2329c45480b510ee02dc05985e71bf2173441488a280bb00441128dbb1d9e006c1ec80b510ee007400c814100ba22ca00ec011044a05247678019003605041d091ce803705240b38dbb068a02cc05580190022006c04b8c31226e076200dc01d00364eec0a481671b7647ac2e391a90986461200ec01d277610ec0a48dbb068a0d4c767911b108220f4415882d00c636a441b4063844a3b3c88d88332776059c6dd8149068a02ac008845b012e30c441a401d80364eec112814902ce36ec8f5801d00220e84669911b08da171c8d48417098621ea027c04f00bb22c4388404f90ea0fbc459401b80221c1c6dd8149068a006c381827b00ba016402784130545013e6dd8149068a4eec381870708760d4c7678059009e018c181821f108220f441588371b5220b2181c3971965018e00887071b7605241a2801b0e0609ec0b381bb080e017402c8ca51792333c0168062809f017c02e805b00b2013c6298c1d18da2eec63384d9019600ac0b181e1211e0c0c62c40b59b7605241a980b4844b059c2e28bff029220c41d0857902ce21644bc85c91b760d1400880ab08b2025c2e281d90a5a0d4c22f9153044a20e4422910b193e214a422c8ad22e622aa41ccdbb02920d141a98c3f115d20c622c845f1b7605241a2805d00b2004400d8dc11b7605241a280110156025c0b385c5026e0762414cdbb00ba016c4589428882f3b3c4208e811105059e76791b1108205240b383a11d9e017c02c80190022446c09e85790935059e426801100323b3c09d80ab1b7605241a2809302ce2104424886d021a000c03c888917862bc444b416782ce3b3c20b88391b91105e0b38ecf1b7605241a2882d105221340088019027602ac0498833108a320c65180031b3a22a403c841714a6) (ReplayFast.packedGroup 6 0x199454ccb090d32183499c873f0cf60f6415491e9153226bc5a9922914e12a662b385ed21822b9a4b1c70f0ba227ec039896313ba0e9c54c49638e1e4b744238962972309bc7fc80f103352a661b58e7712be13ec02480b9068209743dd8e23144a06bc15280730279277698d8a5e930f06bc4ee48d98e2a1c3c850818720fa1cfc46c86650d3218f4584867d0fc24f6c1cc80df06ca214c54c890721f2261a584cb911c1a2c2246cc70f20fa1cfc89888d920262d540a48aba90a70dbc429513195fe159c7cb50a1830e1d3438a8353063217443328cf106875174898431980e60eb41a982a7054a1abc18c83172141061e1a181872097171480a8ef49507467c8678a829f7704dc8f7838b1e2f118422788349deb1c3424185790a1638647cc4c8b8cfa1c0c6454d8f8b92363a708c96d04da09744b24d8f8342144c2cf924c8687061c1a18cbf8e2a2b562b2904a946300844f8c515212127461d38cbe92f725ec4d9838f026627264418e1893671bf41b790908687061c03b834313e125b61c48391026620d2202c70d09060afc202865b05161e549948019071d259600c8835071510163ca932900320e2a1a1c18700ee0d0c38a83530e9a159424184051e2e1b42202c41f03f607dc2ad4343815e02b4058840506850c9e226847d092d061e193946b030d2366564840f0e8217b44b289b3215a26120c3c18711b21c542b2908691b3061c46c832712da274465d8a3092db061c46c938f1392334465d896d13cd28c6241857f0c5e17549598d9d052612c442c418791b20c9c0c3836b13a20e9c38a85650c931c3424182bf1ff2378470f8c210ab5061e0c3911f063e0f9c46b418791b20c9c4f8818714621c543a085650c91061e1d381869463009c7e18e7293e31c3c38a856520fa1d0439f84830b921a2c94549d186d613ec73b895f0f7603c43558285276e20c24e4c91911a642b447e497580e604c42c9818a92bf0dac27d895f1c221eea4b6ca8f215a2baa4afc36b09f631a41e748d9965a0c9a45ec36d11b120a638684831b1d0c9e19384a1117a19f4414895f23ee0a5c317495fa75a1c549478cd10ace234245ec32725ae1282414ca35064f0c9c45e895f19761c5441489c91c1a2742414c0df0e2a15944148a3f0c924462414c7151f86159438290ad1c1a28c4474870d0a16120c2af899f102a05342278828830f01cc386850b0906061c4cf8815057e3bd24afc3270e2a15941a993270c921cf245ec96d064e22f41ae895f13221c541be81031e6a38344d7495fa5ba257c38a8e0d0aca25943a585bd1a0922f64b683271976101c23488bd0e2a259e2b6938f118d22f64b683271976101c234835325ba259c305835d0e0a1c5436f856d09fe22f49a2899f0e1a4b14395887e92db0c9c93b897506ba12ac38a837d0aca040c0868ce512da01cc423888689574b7425592dd06ba1c541be856502060dec67286210dbe13fc9a287370e624b8c4f884a513d125d6193835306ba49dc4ae871506fa1594081810d06f6339412692c512db248c4a684a5127125761a9874d06ba0dec31086df09fe41949a246498b923212193c3270c92257451d871507ce15947dd928e92bb1d341a992ab083d235e993873e90871bf42d54649864e19241ae8ced250a4a44944464986a633b4126835d06fa4b1446b432795aa19244ba927712da037c8e4897512da1104421895d0d724b444b583e72182103419083270e820b4c92084bea5a309341a987150ad622fc962c3ad21614b0e38a856b2561192656a87150ace15ac32452b1a71e23ca324c56501be49dc32488d10aca4e3c474908787ce3eea468d38f11e1192677e8c91075a23ac09f88d111e201e484384a50c92000a955c6d107b241ea56acced15aa0d7438a856b25564a1403992b104a6211c4c852b1908e257a955cc65118e4b7445e4ad5822a1c542b28ad5257549de5e19276a513279c1298ae6a4ef4c2493b87150aca3674944928ea52301cc423528f9476383452d5289a51233b293bc70f24ee334438a85651b3a4e3c4625289a71e0d74942c8d706f949de914938f19a21c542b285671b3a23c2931c483092d498638693f0a43b0d7485784ff268939763408349243a09ac72e82f095b32b641754509894a128c284524986ba51b2923cb6719462e5a91cc5c9151548c65278ce49c1b44641f38e0ca43709bc4bd4bcb8e0a2f2a1dec8ab077947ae9b68404a3cb04fc00151dba3d21eec0f9888a836f16d40db51cf8e9647d20f8c35d03e146c61f381f0a3534b1415051a1943204f28c5c5d10cce251a8b3c45f22cd45f613787c684bf281c12f8532a2e7093450351678b1647cc503825f8a1e144412f5153828e0622878c68521e12d3e8a9856b16d6354459284a518162d3a8a9c9571aa2249460584a512792ad64848aab25122ad24a3c94716b215b4499425f84e2097c0125145a2c24d5c13880249d2703d498f4a078c6618dc37c8e928f8f18cc3e386150c2e119a317c57f0c2114e6009846b140e4d54381862f0df21bcc3768538a277048ca044a4d97fe15e42db8a4d0ab944de22f939a9163117c2c988b0949b07ec526510d8b0e4f2a72ed20101b2397271bc48d051a443258fce37041208444a14ad9a5b20bb2458d3550c5e1be430b88b0940f18dc318846b0fd527b630b88aa91bb))) (q (ReplayFast.packedGroup 6 0x61e4238b0a82e705cc3348aed108e298a0b9ca5d108e2b9a07dc18701f605cc0d485c5026e218c230844f04ce20ca0d4c18701f606a40b9861b0de919462bc8cda84a3117c9fa4173835203ec0c386810e1e0d243ea86d70da21adc398826904b60c8c08b83b504a219440108123281205cc34b82a48ca3061c34083490e1e06a43ea86b701f61b5c39888ad0817113c5ff42518f021cc40088bc315b2102c3bc80bb1006008441580f11f3106a607d8bc3030e0d2407d87050d021b440d488df04a2099c74489391db232046154251830e0d240d486810dae1cc43ea80fb0e1e09443fd41a981f6412c0c3834901f61a040d482671d120dac12090c705e20af40128c2b08fa113c24b41a9830e0d2436886810dae1cc43ea80fb0e1e06a4128c26904b60c8c08b8ef480230c8c08b813b004a113c00841178b26045c29a41a9961e4b1c32990c30769045e2c98251115503ee0c381a9044e061c32880fb03521a0477c84c910a6045a328c1870ca203ec0d484c91d124d9c89782c9003e216e24188588fcb068c0124651830e06a407d82671d121324383872506d6066c15e864b90f63aaa0e8c04903a103ee0c381a90d021c3c1a484c90fca192c05780ad0162021498e80710756219c87087d505e20bb41da87270e62100c12d82c9054a1e0442286510ca6008424b81d5079a03ea3f2c3490d024e1c13587d50d6d192e0c381a909923be432581178e2a15944f79011022e324a325c18706921a043ea81a909921c3c32587fb0e2a1594451828d142a11b42ea464b830e0d2436886a926ce1a0436b87310e4e514c3ea81a90992192a218c4312121192e05f819f0c96096c38684830fca07dc0fd89011106158a3f2c3d305c20752325c70f161e1944329864b0e1e2c3c141938f076a0a9c43680210a2a10e424890908d6f2c3c339c4eb05d5132604587e48353061c34081a9015a02c487087310ce602242644673835202c40578187069e1b4435b867300e2216c64188a38936127423e846c90b7020c3f241a98352061c1a48ef90ce61b4435484e70e2a159480889ee8353061c33981a88deb0d2434086f51d1119ce9c38e2b1cb906a60c38ef9035219cc38a856513de17549b3870d0906113422e80bf057e00940a893de8ff745245874673830e3be433989f28deb13ac13391a88ce7061c1a486810e2a159438684830ff62b6433986e70dea1be428a9337256621b2339c4830e1a49ec2af81f911761b420d4c1871df21c3c3ea83490d0201cc188885b03521fec56c82bb271e0a1c587824d0e2a228c332867291471c3c54c89fa835b06b445185af0dfa2a5a451c1ad0b6106a60c3885b06921a04368938f24ca1adc20581a901720f4c1e781b314c2228a49cd1490541237e1a4868105e20bb412d933490b7061c03983111df21f549c7885a8ff7005412d93b283530084009885710560aec0d480be8cdb1d9c33641c98aba122c2b141878392237c0c385398cfa1714943845f0a721be489d87ea830f237c0e4867d030e1fec3a585c124fe457427488708ff7237c0e4867d0ff624e4458c27910a709bc41c47fb91621fec46f8703039219f49ce81870e1e1c5434d85d110a61f849ab8013058e025c51a83fd076a3b0439f8e5f1ebe18f416782d11e963dac1448f389163237c0e4921b116124e637d836d06de24be2e991429163237c38181c90cfa4e740c3892f0e2a3b0403988b0925f061c18c47fb91be072433e85c70ff5237e4978cbb039224bc2e2818700ee1c542b2861b202a214c4fc88df12ba3b2449c49f9826e2a0a49cc93914e2206c55c48df8cca27e446f856d143927e696e8a731f8623d2497c1c9197e24bc0c389f38e2a27be2e88665068524be0e489d1125d263e2c3912292c719fc226948c925f072416c8077030e3194039885b90b61c54458c73f131e258c898485b952a0c5633293fc8393061c18a874b039219f493f915d09d211a62bf85fc83930c5465d87150aca061c18a908908d2216c458892f0cca421c0e4492f8aca421c46c48b18b2e0e9c6499011096210bc4188f2108d9216e18a8cbb08d2061c18a908910a60264458885b0cca1c5449788d995d215ac48b48b1830e0c543a58597202211fc8ae84ab8e6e1812234c3150e961c542b283531ac50c560c384690e1e1c542b284ab0cfa4a1c3f0935708be097c18a88b10df645f49fa8cff01e209347fc82c713f20ed446c8b5319da41cc7f748d987fa4ff47af8f01163e27ba255c715030e11a446c84ab110e2cb43328b0926721a642e49179151627ca596cb91122e15b457f4887874e25d2255c8d9030e11a45e18715110e2cb403984ab17230f9c58f840e910f19945a98b091482221c2db921c965b061c234871511b2258c255c4ab160d258e706884714e512ae0c38bc30956290a46cc1870e2a0c645968469178623643328939135e29c482b8940927315b47678923129a129490e85b71271236618c88d912bb2e3c2b6894a91b32cb446c856d12ba29ca46cc31912ba23d2429c781075511a646c89630cfa1f849ab846906e62e42234c18721421c544b1885311b219f43f0837316a611a46988aea88d3159c2344b5387ce45e44c7c6990c7a4f6c06f4469947e48a423448538cfa1f842e8807310a627741ae884706fa263c57449638e2a428446c818712c6) (q (ReplayFast.packedGroup 6 0x61c32a80fb0a7512c6258859301f613cc6e486579616199458846558b7a3bd22c9c0b7008210c428585790e1a120c4d98e19071e0a6424d44318a1615e4218453b919a3f0c4da44b1808202dc25882d78b160e8479a8a89203a049422782d6896303ec258850990063f0c279d447129d12c602083a1016e1c542b2850b08631c342418e1913660e2a08ec579190902de218804101f60e8438a8565128e1d3c258856b16d62d84332860b16ce04743868483155626cc05b838b09fe3862258c04101f6255c4a7866512a6047448490ad183a238a218c715096210c407d8565008214242b58a0d16d62d848c08665155613cc5b34509808203ec4718957129e4604332890912a613ce1b58648896303ec1eb84310082099c45e87150962269c6e48932896315942b5894f0cca254c0a4870d090624240cd8e19110600fc22dc04b162910c607d891b19a22bb21ebc0fb063b251c38a405f874e017c73b42d7906a0172155c26d1f39010602080fb055603dca20916705ae0c7433388f519a2297a18ec04101f60aac07b944122ce04fc06f8a8514c623e47b3856b0afe1ab434c8e9685af010407d82ab01ee51048b388e108c60b5c1eb8667063a290a1ebc0f7008203ec155944122ce238423182d7150a2d4c52342d78b2e01cc16b42ab81ee0ab4155436988762382156c6130e0618bc2bf870d0906498456b82bf051a174c8b085170e52273c37f42ab808203dc156866925860aac52e42ad81ee0aac156431d86d24462156c04101f6298c9c78cd111f1061e3c186671371010615681870cd2199c02080f70b1616f429d9167210211649a2850d16710ab602080f7055716f49c78ef4830f0aac07b80fb008216f48b38783030e0d741be810d10c50aae07b80410b7a3bd402080f7030f162c2de807321b20d7407d91670b7a4d1427f8ced0dbe18840c3404180820aac33382ad0e2a413c2b2810312ee01cc9f9884715d10ab63338cd1055a48a446442ad8cce03dc2cb807311c20ab4827810327e6211c4c942ad88764af2155c31d01f60aac07d831d00821c542b58953055a255a18ec0fb00820c7491489c3137e0ab61ae82ad0e290c7607b80fb06390b5e1d682d6863b0d742cb807306fa040c9f9884715d90b5e9f986b70285010602080f701f61c542b2862f0e1a120c56b8e3722c21cbc39b86570bf509c613887a480830104334938f2649093e28985d925f5010607d883301ee03ec020824f089a11749c787150aca18bc386848300e20afc012851725f6157c2ef85d90bc249b407c80bf050a196c902912107ae2ad41af905f055724cc32a904e849f2b5c07b4041849e03dc9c784b10c5e15fc386848308620102127c7150aca175207bc2ab049e0b5c22f80f70cce0c745398fc3038223d218ec24f28d20b5e15580f70cd2199c5388a7b1f864ac2155c24f0a120aac12780f70cd2199c43d8715209e15940818ce516710aae155844b049d0aae1278bc301ee19a438a82ab12ce26ba155c0f70cd20aac827810d271e2502155c7150aca093c07b86690ada4e3c49184f10a16321438684830c223bd42af85c9185616dc827926d1c8617da127c0f70cce093c46f80f7049e19a416b926f05550b5e4dd8715049e03dc48f8a5b0ad62342155d2f714b9093e07b86690cce03ec387824f05561c542b2918b13f6116c64942ab849e49bc2c9424f81ee199c07d89bb049e0d7438a904f0aca462c0818c9308760aac5aa89a5164213c469b886714110aae2b3905f1361093e4dd80f70cce4e1c1ae87150aca3bf448f88c516ae223c4d08b1d140a01e4676904f049a00dc1278109021a4df4495843b00e634dc25186c109e61d6c16b8d5920b20aac6df8db7063a0a3c6dc48c58e1e15ac9c7905f1189247e9c385651dfa1c3c2b3856d24c24e3c308869b118a247c1498e78937703dc33486670e1e164c449c9fb0e29164e07b8669077f1c549c7834281ef03dc1df845f112603ec53b8fc30b25224e07b83bf0a13117c4fc444b88961c521dfc0fb14fe14241df87148a1303ec38a8cc301f61c54676835d06fa040c2b28947143a324c92380f720be04240898b2511262dac8578867141a093c284486780e6098c2e986ef829a060a2c9cfb9192623e207bc0fb01ee29dc4338fc3271e23e207bc6ef01ee2f0c2c94803972619945cb45938e1e03ec59d850b0b2619945d693450b6e12945c2459381f6142c3878b3b174e4d142db84a516fd03de3778bc301ed07062c98c9281ef1bbc4dd80fb0e2a15941ae92dd209e33b412686210dbe13fc9a287370e5603dc4da856d271e233207bc10309fe14dc227902701f61c3c086870d0906200c308855f01ee30ac0a681c111c648cc1da49bb81f626ec1ae9053271e253a377c0fb0dde199450e924694ff298c6518a7690674e3c4194a1d81f61c549c789468f0726fc33289ba88971594309850b19390efe676900d077d003e0078783089527e638a835d0aca27ce8b9837a91bf277438a487b8e2a15949ac915090cf36cc53f486386ba255c4a7860b21764d1241dc3451bad0efe07d86ef128e1994923870d077d20ce4d38af1119920562c38de0900720ec01282831bdd0efe2418815057e113422e8025029a0efa3fdca770ace298a377cdcb17251ade0c580ef0311186e37786f9277d06a676581611be1) (ReplayFast.packedGroup 6 0x34c110478d819635e2296c52d1d25006e0f9801a8f0716e48de4313878e0c4a394c3cb11191c3e268947e8ccf1c94436466185f621ba32bc02f1711192606894bc801b078c006459389a62efa110c1e30441159e4c888c7042e26ba29dd21312e5147e0258bc68a2b1a043f74511827a0084078940b1b8221d2284d47b255913ce17882ef06720b22276c04b08d912c638684830a1615e484844a38aca184222dc26d1e41112e10691f288630f9c51543bf94422e6c8568abe875f121c33043a38e46144c43c436788ce20c41c842d78042121c4f842b786da119c3dc8834855b181c37d92570c4d07fe241870d057e07fa12fd1d3092d093e1d3883506cd01761d086fd0a22143c02e420d88c2113c2338323238d05ce241870d0a16386466d4149806e1c4a07dc33f08264cba07bcf771ee103a619180e8816f0a14020d36d1bd6493201bc03701ee40542858041133e4b04098844f106a345a01bc0f7006e01042e280b701f6412c0b94037829203dc05b80370cce19a428585790e2a2574241870d086226cc70c838f053218420a4c0f702920e3480a8040829303ec07b80b70b7a052477a817390a251020a4c03701f603dc05b85bd0cce19a477a8d991296061c16b8dc9160d03de38a80b701ee00dc33483430cce1c3c9c789fa81ef052438a856501ee02dc01b938f0082199c33480fb288201cc87f8847160d052607b80410e2a02dc01b8669169205242b5825f16bd0526106894c81ef02dc01b866901ee0efc07b938f0e2a03dc05b80370cd205240b9930316bd05ce07d8669049e15ac0b9825f8d1e45e4573424f82e6083634791791229052607b80b70e2a00dc334870d090615940a4892d13460afc0ff8dc915cd05262b2870d090626cc38386670cd215ac15f81ff122a052448287250c92099c0cd8e190df2145444190fb08b507fe4d983a11fe60e2c13689c8834b15fc12741738e9e0e8415b8e11194e21a4874847d089a38fc97540f7816e00dc33386690e1e2d744498037016e472c33386690e2a15ac4a5868f1a1e45e41ec8dc3160d02de05b844b02e502de0b9938f0e2a02dc0b99387034a03dc03b870f0d36498413e81ff041a3f0c47f90ad1261083652d892b06ba513482741ff8ace15ac4a290ad120506960b9859304de45841c7872904e2184c381926105063aaa0b9c0b7034a03dc0b9845f0b8a320c12f417382e601cc07d80370cce02dc0d280f70e2a15944ee835d19da413c126810327e607fc57482ad041a2d92156c2cb04c650748c4879d0c2a118c4208aa8841b199c07d80771412492455441ff806e03ec33380b7034a03dc2b3851f15fe1b7c0a486071f9a506c03b417381f602dc0b941a581f602dc0d2853b02e7462c38a40b7855a02dc01b866702e6165c02090ff03fe413c081920f029a424c3f041ff81be2b6c5214173a2ce02dc02080370cce1c545a48172816f07fc05b826f0b260e3c09082791112174c429872f205e06943c185c1006e199c38a85651a0a23620ffc0b70b2640bc13781a50e061c540ff861304e2458439484b083ff00dc333817391b2447c35e9178816f117c66b91f30f8e049428783ae806f083405b901501f602dc0ff8037074601cc25187150ff6413c276856702e513b65cd8b9316b2147c99d44a3816e03ec0ff83a300e61c542b287fb26b24fca1d1c037041a07fc05b80fb074e38441d1847d260e1c521d1c3a71f760e8a01bc0b7271e02dc10687150aca00dc34187e1023607c60a6920e806f03ec0ff81f1016e083489b87150ff60d740dd8155209e33b401b84ed16d62c945b390af01ca04643c690691416128c7e944ed8ace147c5cd90af172d083605b938f008202dc443820d01f607fc1d1c803194650f21cdc587074e01cc6499011131e34fc1b3c84d003e0172106c0b7034a01020ffc0b7041a0d9c0ff938f01f602dc039839b0cad0e7e2ec85fc86cf02dc0ff836700810e6e42387a522f10d9e2cb90110c06424c2a987e10236483a106c0b703fe101402041ff816e27441d180fb016e4e3c0f881870cae0e9c05b80fb00e6165c1f390c1223e45e410681ff22a60e6c1cf90df0d321a7c1b39106874702dc2cb874f1b860e8c210830d00e6469c9e3814f1de510162cb90fe87af2dac50690ad155507c605b81a584de164c1d38388816f0f5c0f880b7034a171407d8ef50a110f5e05b93ab034907c607d81a503e202dc6cc85c51e6a3bd4081904f288107c605b81a50b16171422f825e834b0f5c0d280b701f613b45b0866516ce15fc5a48aed07ce10140f88a62880b1c3424182bf16d610144d9897b0d164db41338b4b1116283415482af079e2aaa276c0b7034a03ec2bf84ed19a213cc47c835d169246c448d44ed81f602dc2bf81a521fe334448d84f325d2101218ec1fb23f10ade2e083a110d2329c708834506a2008400b8689012e387483081d4834b03ec18e80b701f620cc39787e1034a13b443182b716d506960d28e7490c720cc39787e1016e03ec92c8cd1127a255c2528924906702dc07d85c1169215fc4198d0515d920ce05b80fb0b822d242bf8cd11a0a246a3d2d20b01bd1e0e14192608b271bec1b6836f0ba62b4a172c2e51a5502de07d80b7008209bc29d8593169e1c522c9c041016e0f5c29dc45f22f912c645e8eab071d02de05b80fb0962)))) (q (q (ReplayFast.packedGroup 6 0x9bc1d087070b0a268c7108ff513b207342a18419084220241ec872f1f56132c05a897b0a7e2cd205ac0b5168515461eb825d0356006423d80eb0742154420c91570eba47342ad4343835604dc1eb826f055a0d0c38a455187ae09b412e88830356006423d82ad01d60e8420c8e1322ae1d748e685630dda129a29fc663175e130e8568aca894f4c04219c49105490ab61eb81ab0986048412e826d016f11f444188590e1a02dc3ca41ab81d60f5c13381ab055a398a205c95516d215a45cc43bf9f7e256a1a1c343221617421c9c44116dd0ab61eb825d055a1cc49fc41ab87ae09b412e80eb070a09bc13383a108421cc4156813d112606ac447840b123e04f407884210e922574203892300e243bc1df85e7017e156c20c82f3091a260480383931d363ae47738ea91d3e3a9c7198ea51d3a1af433b863d084e1a9a1dfd0ef0172076c6d686b5072722cc76384330d360efc73783931ce23da2219c0f70c5506ae07583a108420f5c137825d0e620ab41c2889304da04f413387070356102ea0585c9261610620d5c88312ba108439787310e9204f40d585650e4e040c2f38433091e158c20c870d130226e4205443392460a943268930835702e487681ab08661abc38684830ac607ec20c44338aca040c152848f092213344d786b508162cec36a80371341102e3158f8915622592156c3a1024a102c1b340eb87ae099c156807701d506e629e868881d70f5c15684c306a20cfc14b847b107a126c1eb826d04ba0ab409082890986220c23d83a1052e0e1438384a703721c6c50a847b0ac200dc71080eb0a7e10cc24b453f8dfe14fc2a188e3170e25544c58b98894f0f5c15684c304da11ec1d08121052e0e1425381b981761d740dc853d05ca10742a5c73103a914f62268496894f15941eb83a10e360a2450a829704de099c3838561094e12cc38b89a31c4223944a88b3512b1129e253856508f6152c40487111c423cbc7cf8e071f4e032c32b44b39bf63c340ae8ed2855b12cc1eb89a7106203c407a83a104ce09bc40c825d04da231c1448351067e0a5c126871b090611fc05f89bb055a15042a881fb0bca0fac43b86070a7a35d44f789b1136a254229ecf8d0c4e0d0c4a842ad87ae269c41880f1067e0d44259847f017e26ec24183a10e36099c137825d04da231c18f82ad28ca14f4459c0371362151e4da89768a7b0efc7c642ad87ae269c41880f1067e0d44259847f017e26ec241825d074209b4463826f0e360c7c1c28267049a1c1c2b285470a7a22cc7de82ad16761b26364894d0e2a289c16d89bc929b198c33489c105b628a2364c715138e0b6c51742ad87ae09bc4df82ad129a1c443648b94937f09bc1568711175526ee1fc91d08a7b159414b824d0a7a26e636a89b50e2a25da4dac6630cd227045c3906315951b5638a89b08a7b1594253853d0c0e189c38889768c571c444d844b387ae0a5c24d856507ae269c41880f101ea0e84133826f1032097413688c705120cfc14b81030b0a26bc2598543136a10ec36a8fbd1cc6093431549b595ba0f5a4d8c9c716de2e344ad9075173d12ce1eb833f05120e84133826f134e20c440c80f5135e097413688c70e0e0a5c259900b234118ae31587150a564c344bb462b8e2214ac3158b62935f1c3432d8deb0ac5269e1eb829704da008409e844f134e11ec24c49a787ae09b40108579027926961428992934302d42528a1b170208cc5c340b596da2ebc05a8ba887af0e841c483d70e0e0e4437b86f10df60db487d806d0dfa11ec3f7849108710f5e1d0947107420f5c153496d954e2b3a1ebc3a1067e0e241b783d712da26844b949a3945e2ecc8568ad093430cfc37886fd08fa264e020932887af0e8419f897307120dbc25884830a3e125a1dfc3bf0d8a1c4c71043bf877e251c1eb856912b525963888e210d8a0f5c6c48b8c84e725b4130827312c9264637d9300931717346fc44b380f612cc14480ec92f73f945d24977937a2e048318ac482e305c42b1497387120a8c1b6828692cf0e84153417182e215624aec75d083125363888b3c928b00bc5fa493381ce1dba498cf371d020092496c5330e6e18d2492c07b20f240cc96c4923854a247e7098418921f271456790631715231e41a88c6920b475c29b48ff9ea6058476248e391c618f431f8f8691c73d3c31d8f5891c33ca4701815d1db50316062906c91bf008400b813c91b32f1c1c8431b863647aa20dc2a51c26106a468c0cb044523263a7902481ef03dc7d88f750d7e3ea2463c467071523161578a0e8ebb02f43ae489387120e2c0248fd4911f120c38689b30abe0e241c5851729291fee71087fa911b3884a15451f8a3e0e42444c5250db218921a7cf191f2a206a04ac34f012a29d2443c3ef245514a636c852890f715f48b24879a70e3972437c12b10de22aa188c073062121be1b882bd10db0f54a3d8a2490cf008c1a488ad0d023ba2431c43b22c5214e15e885690a30aa4a07484fa4b2211e0d388a6908349144c5890e907304d409187ea869f1a04057834f109e0baa419d38704d61a1492a82ea90072b0c65a47fb8d5a3e3a3f7c6f1136611ec41a42798cfa09e441c47b98e0e2f3213ac27504ed14ee97c853a8acf159c954921915f90ade37e82b680bf0dac02f464d8dda19323cec0d51dbd164e06985928443) (q (ReplayFast.packedGroup 6 0x28048c08b42890b28a48568bae88b72db434c8b68873710e41cd81490e360ab221cc02102921c6c74843d796da231455643c3a49e49421cdc0950f290e46331816686cf1c8c88a4327958a06de0db8a26862314ac8738524812b1c6c04a4139861e0d6204ac0210d16052418a405f8e961cfc3a0868b0b923e042ff4041812a04e4020805e825b44645774095827204b468c86f10d2a025212bc68f16dd093ea2f82ea812b04b409c83110272116c0968095049e34641b686fb0dfa099c165802107fa05541bb8073089a05241938e911e5638847a08f931c0200ec12b43278d0e1ab43bc82eb06721acc2428438812b04e409682671a320db4165802107fa116c0aa8377029202547488073064e38843568f411c0200b412bc0690eda1d7c12b8fb304563d6c2758f64864f4e3c09c41ab82923a441fe837707123cfc1ad862100660b4411581ab10aa095c3d986df0a0a1d4a18ace910e7d0836a1e8b6e825b04b4106946284870a9c3ef82a2841b04b42c48138825b04b4136825d0272010442641a9829238848bc8b12825b06a409c8391071204b41b6820d00e6090c15382a306820a1c18a832710990c561c4836d00e60a8c1538341050e1bec7998391025a228a121c13907220c5401083fd02923a4412189a2862b4d84858424387120db4163938f1c421ab47a08f651cd60b447b9417188f605c2106c587027106de8568ba88357129c50741a992ea04e609c81a906d613ec73b8d1904da0c520d4c1ab0f5e00840db8d190dfa0d6c0d480270292242c46790630e8224fc2e483c30b6a4b920d4c1ab02721ebc0db8267216a23640368d1900420ff40a48e910de215fc4d981a90906208405c8243054506de0db8021063906de09c81ab06ce06dc136802107fa15fc344814916063a4439b81a9052e47da0dbc0210e0e0e441c4851f11b2040c37e86f706de010c3f88149036e08321b3c13906ce09bc136802107fa06ac2bf8689111e524c0a486ad07ad06a60d48f7a86cf00841b3802702720e2446c806d072206ac2bf839b23da236a1b3c1390356236403683910afe0e6c1f541ab8e360d9c1368267027206ac1b58e60862b389c3dd41ab86ce099c010831d0a7a0d9c01083fd062a09bc09c81ab0a860a5c46b45439b7a224c1c28a668a7b0d9c1338021063a0d9c010813909061c342a1828d0a79150e241836704ce00841fe813904da17ec1c58dc506b637bc41a8de104fa0c9c0a491d91d2239047ff8996862b0d9c13682670272008418a85470172257a259c20b04122c12205c66312b50c56010836704ce0c741b3802107fa09bc09c826d09660a342a183150d1206ac7be8d752316102c91583be83573a44218856b03550c561fe856503563df47bc83150cae1cfc35d8ad11632368c90f46578cca19a47e18b9683573a440d587108a870d9c13681390a861a24447454386ce0a340108139091e1c3429ecdef0cb61974449868b0df2449c0a485c91d221d0a259c02107fa0d9c13782670cae14f42a184b3035636f2344c7ef1125195e1b380210272120c38685fb071618ae37e836f134a37ba2fdc3fd070a224c23c8dbc86cf04e445e851f06ce236218ac3fd06290d9e03682a705460c2c9318286862b159c78041ab952a0c547484139827215e42fd838b024a09741b3844f035517ee1c28f17120917464a48211123904e61c48579072204e43f74551829225b22a3c36b1cee389c68145439032054a29ec0b903fe275a253cb6d1fc22ab223cc1491d21112e391911a88673a441ebce211efd083650f820d13390e8674688e4873700844498821070a07fc153431d82920aae48583650292009c472890b1fc22562106caa5165e383c57041ff817202b41ac41b38366340a0dccde122ae0f4202ec68f1751008601082ab07350106039898e80430e84020874f119200841a9931923ee1b4439b841710e100861d0804100420e441c5826d016900860ff826f04ce09741d0804111921c1c0108ca710d2170400c829707ae12545fb84790371008602081ff074200843a78297084100860ff804104ba01741338e6300820e8443481ff04da010412e805d027a09bc10680210e9e0c749d8402180421d3c24e85fb0b7e11b2106c57f008101762de820d00ba416a0ffc04107421c1c7f984fb0dfa1bdc37886fb06da112c1eb91a100da259c3838ff30df6010437e836d074213ec22586f10dee0f5c8d0806d067e0e842bf81ff12e50f5e3a78ca710d217048fc81fb0c0102d62bf87ee80830e8464883a1016a0e2c1eb826d106a1bc437e8e770fde11ec020853f068647e4219899086871bc437e81fb133501061d083d704ce09bc13680b5071639dc41a836f0fde010420c82970686076439893b0868711ec29e82e480831bc484e847b0df61bf41a1804107b214fc6f78037055b388439f4041a13a159423d824d26e2010401b91ad1346151c3c18b3b055a1b221a1c6f1213a159423d86fb0dfa0d0c29f8def0e22268c71086c5063e129a29fd083062e1d521a1d09d0aca11ec9b88041235a1c444d18e210d8a0ab618f8418835711ec24940b58742324405a40eb855e1a6433d40b587ae099c0d5807707ae09740d5801908f6048415680eb0aa206840a98343016a34742ad85c9026f388439e40b58b761c8c136826704ba220c09b8019070a) (ReplayFast.packedGroup 6 0x9bc13c412180320174383872500ee008402083a900da061456a830280bb01b402083a7004201741b58b3f017a02ec0d584e90242007c0d988bc80bb0064036836b00820e9c1d4802100ba32ec0a48137025a34c41fd90c0830b05245d48ba5259e2c3202ec041003201740cd82950da10176036836b003201041d38021070e325c71181ab00b904e648e84b3132d01b61b5872500321c1c036813904ce13240c2864b033504e6036801900420dac383843300ee4e743a581390d561aa4365850921d231a415082c320122a5c038824a80db00640108041074e06a413383490d023a2477c818503360bc402186d106d604a439287070e1a24c424188830c32158c2338a97117601b42888fec835300641b5872500820e9c010843302721aac354850918d2402472c805c827300841b58433242d01760cd836b117a3fe402e8e27112e149202ec0b9058651ea00cc0410752008400c814900ba2ecc58c813904da2b449c390ad145d04e609c8041075200840a4805d04da2c6202ec02100820ea402e81a90032008402083a9029201747489387016e1cfc3478d85145906a60a48e91035101760a48041075206e402e825d04db38848bc425d803209bc13a84a6839f0aa49e0405d803209bc02e845f0f8d017602e801904de066c1b58041074e0ea401088bd04ba388c23181ce830b0af40c2412d825a255212ece2707a20f640d4d22b0351073e02083a7003209bc45e819b06d600843838ad31f8e1be43768685071631ea0dcc021029201041d48b1702722c4c306868f06d61cfc1ec83cf0552501209cc01904de4e1c21b405d8042010400c938706d610cc137937d03360e9c22f84508033008402083a9003205247108315003200840a480410752388402e8185055204e45d98b4b175504e601080410752006402e818505520dac0a48e21027206e48bd8b4b175d06e656d8ba8830b099c0cd836b004214241ea80af06720ee417481cd142104e60a48137962e34c4589405d8292388402e91791631017602e8149026e45ec58b823313e904de5898bb104ca28a2099c47b0d2104b66e489c0825337845fd4125888214a484a406d952e073c681401980da099c3868483057e04a41c78019024904a6241870d00820e9c315412580da099c09281290afe15e42418041074e237c096828f052644bc8b783b9008611b424b412d80820ea401087510e1a0afc13383a70cba196c37c936d183e1de44109127135e43dc19c8de7168d04a6241870d057e01041d3842f14620eac1c7849908ce4702092c4830e1a0afc03682670042052402083a9074e1c1c1b5819b020606e400c842f0aca15e42bf8751024a04a409b864d0b922a5c6818a25026604b46f392b9064d04de392870d114a3cdc09b86fe826706e409281490c9a172454b845b1a06222c713804b026612cc7788f1b0c463c42099c959246e256a094c1490ace430458641258e1a197432d86f9030a26ba05bc14923bd01b602080b700da0a2c010814900820ea4748848320f6196a05bc04100da0e0c145826d04ba008405b412198d2142205bc7250e0e120c498908f23b501b6036812505060a1402083a70e1a120c00c838f0dfa0dbc4c9401980820e9c0998121016e0062092c06d027212141c7406d804201041d48437074e0494036857904fa15940a48e91063a0e6c0949373138a25a44cb9181131104a636e839880db04e41c78125004201041d48437074e04a4036829b21de123c32d868b26da20842bc805d027a03d40a48e9107fa1c342b185c90aa22d2c729936e825300841508129242d049602083a70756049209cc0211f9637bc60f847d027220d4292c06d0541049602083a7071e0494141829309331c342418e190932012c4414125871e01041d385250a7a0494258453da38210ba292c38f004201041d382a103fe20842174437894e10da02ec14900ba147e8bc8b0c894f00841b5843303361216090813310b5116e4e29237138d10de010836b086601041d3819b08a215e421b4451992e3fe41c5ce2700da0a849d2838b079d06ce54581b2887310e40b4815f1b9d10e66ee81611d6110de02083a706d6066c0dc842e88670a148028508885f120c826855b22b646b4274861a8847262448590f915390eae378848313650e6e4d48aef1b9224d21c5d029086d0c9e1f38ae085a32c341948a26858f0d1c15041ab817a06ac997405d80ba2eaa09bc51326da06ca05ac9590d1e256a04ac5d1119d010604a80b51652010205ac2c7008202543d780b506d639dc68d81b91c2215fc23d855b0b92052409b42c7812a1ebc05a86ad004205241fe8432830b02f489092fc8253307c09c40b580821c1c05a872506d613ec73b8e1104da048474040b5808202d41c48d1b071609741368121016e384205ac0950082302c09480411c22025400b80b4825304a42c18184812b02541b580411a3201da0d5c0bd254102560208e110736025413383491d1244bc14f4095873606ac38d809483571144440409580420ff404a839b00460b1c21c879502920eac19381ab087610bc22690cf0e7e331424286090c4a18a431d8f631cd219dc1688a2c835701040108095073605247dd843900460b1c3ca83ab0846005c4b183fd064e025c39f8cc508b6121430484a7088218947b086291cce09340d544a795c2))) (q (q (ReplayFast.packedGroup 6 0x35b471e40a98dda02a402881e5032e31541db8301058a3bfc6b68e44861307ac0f383ed06a2085420b84cf09ca0d141d680610302049c1a88097082a05548c687750f0a1dac3cc9077067e3c1478784b508524f94257868d0cee13e477f87970d4d07ae0aa918d0ee21d841d681bb080e086c71781dd1d4205548c687710ec206ec2038e2f03ce1db486d876b20ee0eb4030818107da0d440e68215082e13940f58e3b1c6a10a46a38e3883d700a403e84b91d99079e0aa918d0ee21d843b690db0ed641dc1d6806103020fb40dd8351067e101c05f84e509d20c240f381cd03d638bc0f08e311ada3b520f5c6ed0a9607ac34eceb51ada38a22a5cf130852351c78d4309875a0cfc1f68351017e13a427284cf02aa46343b887610eda436c3b5879920ee01840c080510376101c10d8309039a1bb42a58f131e2a392462a842927ca12e434e84ae8ddb39440148d6b1e4d152e028830718a90c260aa918d0ee21d840dd840704360eb419f83ed06a2107405f84e909ca133c3ba8785211601840c0812700a20d142a58097096a1bb41848eb522d23af2376cf151e3a3c6c35d84f887db01841d681550376101c05d81db03f607d40fc81890a821b748c687710ec2086c7808407231a1dc43b0821b0ed641dc8458051067e0d4c1848eb51d6645a49f294eb1d790c26203918d0ee21d8410d876b0152422c7828ee106120fb40cb46dd8196033c78346d58196033c75a46cb83f61362364c0cf01963c52184c05706111ad60778809115d1abe0ec81d501e227f2355c55f0ab6144c7f646a780ee0b120b0c15f02c2378a2d1d1c9049a46dc2d18cdc8d2b1bcca0e43918d1a0e42348d2991fe90b5698882d48d132394157890a8caf120c3868e188c9b17642da8ccc8c97134425b87d686eb0f241ba462b81aa410c82e82cb096a4d6a310c3c91ab90196017806522ee032c77d44398872314a30dcd1523211866a2588e48c031cc4210427b803e004c13d44df9e9e137c7aa45ffa8aa256a2fdc8ad05d1119e2338ce08ba3163c1ef45c3971a2d142528bb28acf159c47245898e9e1cf42e486008acf249c09f8ff7013244f446745638cfa4a1c8b8935513d915462e685f28a8f290410b88f2885b171c2164543938a04545b6453d96d204544e04529941e04544b4432392d2043447241358af20c8c09a8461281114961a280968a232a343318a868a1f10ec1268120899b1cc420e44c99fb2093a259c5c3098912a6024827a88f711ec2af44a7a496037a191d12b10c10a76175912f0539045e19181168933350c8c644678122171c694846703a9125e0d183d4890b068c08d81d288fb37842ae446d868a31da233c0f1263d116e98f84cc88a303bc453444b8aca43fa21bc81b142e440a219cef511e910be08a837e8847094c16a43fb89fe2a820c7c799031d0f6e21d825c84df09bc27943ab875a0d1485843a9875a0d4c85843a78b6e40da027c015009d0076287801c87434664684439b8a1629321c9c019161d0e3e00c887e8717034c9204389884e1c3a1c1c407163d0dbe2e490f286cb16dc4428ce4864f16ec42740dd80de0372190c74f20910c761a4893880ff032403f426f808609ba18ac5c50e9e4492181c6f9107250220c5c14303150bf634c901e85cb17149cc42ab868a20ca04ec34501390a1622f858b140d09e60a793c684eb0be42048ec284df093c50880af059109b63a5844a84cf2a942528ab684c324fc252892684bb15f466d424b9856060a120cb3d170212945d441b995c22c5c2528afa836f08fc6014045808a0b920d9c2410712098446341ab972a26f41088b0c83531fac497419b863e4afa0c2c45f140d04e61c98b44825b10ec32841218c5236543048bae81d72d8c2b48b94816f0f6c485405d804a220c077855c80831a4c9784021884a251200cc121004201041d4805d003202dc13781491d223ccc37d86070cfa51ac1d388b1025a0e8409c818521f2271407589c0830b43e44b44139998a45e2096c14913ea2c4c58b80eb1539048600c8ef9025902de010804100ba02dc1d48478816f04b400c8ef9003201041d48149027202dc35c8185036e103c101821306ca103439f874105f6138c9dc89e5281e0bf40909042830b0064020802100ba0ff40968185033619fc1d48149027202dc2f48acf13c62a942078203042612944398acf081a1cfc3a083210d3e460a0cdc74b0f7212a414d86d6830b04e405b8041075201740a48021074e108c87c89c51fd625a209cc041074e0ea40a4805d00420aaa05bc05d003201041d4802102922a741b280b70f3e3a2205bc02100820ea402e80b6825b04e40108041075201740a48e91003204b45ce8ac11fd6066c511412d82720064096818503373a241548fb6830b04e40108041075201740a48e91203201041d483a7029204b44ac90ad11c904b609c802100820ea402e81491d220e9c0964139804201041d4805d0292006458b8a9d027227d44288e8882733a447f58a9c826f0f9c73941218c121cfc9dc91ff024104b680c890a824318f4313406d896604e410b89b680bb008402e806d0032099c340834905e2066c1b5812d039a0482096c05d003201b437a8bc300ba099c0cd80190d020d24178804300da0dac02083a70042389c090cd0307a202ec93286d080bb0dac00c805d0242) (ReplayFast.packedGroup 6 0x395c7a884b91ea2134c77b842d1ea6164c3fb87f52192304486d89e10b1f035c72b8ef723263a1c06080ad00fa38b40dd81bf0b3a2894775442d9ea203042168f4f0b1e395c2d080db1e9217447a684bd1eae1b0430d8e0a8d1b43249ea462589ee186e7e793d48ba312442d0c42d1e9e006c77b8ded0b123d422c7cf51003610b47a780d71bda3bdc2c4c5450f1a3b12299d07727a910b62a0801b80363d447aa85ef1ded006e7aa801b1e9e10b42998e568a7b1b047ab45339ea213542998ded01b63d2426187c10fed14ce7a884d5018212bc3fb84aa895f0184056908b17aa0f960aa83e4885b036406b82a480373d542168f5109aa12bc3fb87f52116304486d801b1e92036406d8e571dee37b40148bd5211a14f200dcf5105f20bd47a58f450a66395c00d8f4d1912152e2468dec803746d4551859d0b4206ec00d8eea8a67035c6f68ef7104643340aa8e1522ae3a1a257cf51018213dc25c8e5701b212bc7a4442d9ea23d5426a842d1cae035c06c8f49095e37b477b85331ea114f670a85491ea514ce028800d0fe5130e2578f50885b10b477b44af872a3d5a216cf5503c63d4426a80c1085a1e843f984ab897213da216c05100e237b2211c1c317be466a1f6c5451c290f9677b8ded1c2a058c4108e8687b7312c624873887071c0c21642db8cb21974273920485b30f846874285a45a2a320cdc2110822066c92f4225850a2e641ed8b13044a4b544e04285975e0a1477c8bb107b62b6c5894285844a0a1400c84c3150d0a161ed8b1314520a141948bb1063e0064543822513820b645d282db07ca473c46e8383187d0f965148019150e0f6c589828506522ec416c8ba526a619f49ab82db26aa08944e08b41013601e400188ab039608244aa42db844a2704086856312a90b6600c8a87044a2704811837b07021b6c081810d095e18a2142c019150e28a41ed8b13044a270416c8b4105b609348118ba5082208441428b9885b30f6c589822513820b644aa820908210b661ed8b13044a270416c931517310b661ed8b1309562b2c2c785d108a62e941b883e5084506d696b81b4844b2ebc1128b4109562b2c252843d170d08962558acb05b201dc11283ec85b30fb416c83db07ce2c4a16cc37705b214f45d2853317623be4811837b0db618a465d91c28a7b17042558acb0e4a377c5d885339a1e2eba16cc3db16260b645d88d851452103418f8d2927261e1a16cc3770b8212ac56587251df21d2c47b83a517a22e945b482d9204650c41c0452f999209342068a91063e0aa44b04511a53634a2255c3ed19920f6c58983e115220934297831f05520b3451484ab05d206d44b0807505d62d045d88baf0d0a2e9428891c30c162da488e86c10c4914be1ed913f162514461ed8b1307c212ac2e28436895727041ed834f16250f6e25583da880b0aec17643db80322a1c20289c120ae25541d683db099e10621edc34507b51016267840515960f6c0598baf170e12941138b40899f0f641564405880a2ec4255c7d507b5101635c888c87b70fb41ed84051382415c18c895487b7133c20289c109562e645148bb10a222d0403c84f100322a1c1ae853312aa14bc5d2902306fe040c1ed84be8a67043410581ca8a5f10142558b99099e2ec42888b4109e20064543835d145227045a08079097e10ec82b89550a1615f412e8533020604bc08f873706fe1fac9344511899e10144e08019150e116482b887b12a9133e1f68405098714f482744ab803212ac5d29023150e0d7420289c10986133c0868a6b12a9133e00c8a8706ba12ac5d2902306fd130e29e837e89571d3c26785830956130c5c38511159610143818019150e2fdc2de8b690a7a14041ae91ab06fe499c92d4511880a418c4e044cf880a270400c8a8720ae2552261c5b50e461d3c47b8e210b11101620283ec813f027c8744405898610146e38b68880b130c2028af112a9130e5148baf00ee130a257c43b04ba2552210c2db063e108220ad22f0cf50fb600c8a86861305247fb430189ce124a162c01901bd05ee0bd821b8a5e4c7a0f5c8f308ea23e20f3ca410cc6291a0f2c61b0871065e2888a80815300549fb40a1819645048c7409f813e02841d680731bb5027e05083ad013e01cc0548df283032b346d7409f81420eb419f8353085237ac04f812788de049c148829711c63cf47ab93491f21049e6fe863b1bf5027e1a9833f075a37ac05081550376101c9f287e70fd21d8482c809f024e41542f881df00e637342a28df6824f37d47c58291052e3d4487e8f3a81530eb4272821503f215040c440a182aa0eb436e918d0ee21d8420381bb0152027c10d81dd0eda436c3b5907701424f4c1d685450aa63e1403081bb1ada17c473692951dd902a61f680a9024e13a410a4127875a3c3a054c3ad07da1b740548f0509ca0852054c155231a1dac83b83ad0852351c78640a187da01841d681bb068a0d440c081270152028406580c3019e1b5472681cd012e085477284b509ca13a47918f27085207943f1907f1822065c25783b70cee3adc77f41e59a8e3c92054c3ad00c206041f6815503760d448c6876b0eda41dc86d81e703d602a40e68215082e1bb427281e51ada3c1a0f2ce4b0852351c72740a983d6079c0aa918d0eda436c3b581bb068a0cfc1848daf03ca02a434e41e59dca)) (q (ReplayFast.packedGroup 6 0x3c7a684b71242039e2f88ef681bb0374a28895081bb199420540d7806e0892007c00f1ded031601b8670815b03bc10d4021928e0efa007c155004237b40568ec502be055c7a98e87091e124401f8f4f1e9a3d44212801901a63d5c0608eeb001e395c0df84bd154603743bf8f490f0a48f2007c0ad1d8a05540ab8e87004237b401f815f1ea612447a68f51091e3d3c212801901a6030477580e709a6077c029800f01ba031406b880c81bb02b476280211bda057c7a984911e9a3d442478f4f084a3d5c14b8f31236614cc3ec400f9eae000425a80970596035c14b82df001e3cc47a28441088608ac12c40d79eae3d2414f86c10c560b844fb400f852e0b7c7988f450076188c115800e818b3d5c7a4829f0d8218ac27c82f905ea1fd47a58f4520fe08ec170889b200d0306078813b028206ec0e6851d1cae02c625e8e08815b05546f080211bda02b474381651ea612447a68eeb1d0e15147aa848f1ea23d5c7a784df00ae17bc06981bd03ba4f543f187e7219241fc3b087f721560eec110839507b902b60aa80ef17c605540108ded000200fc00c80ef13fa04ec05685c51eaa02c424884590a5a3d442fe85ef0ab2455c3788f4b07a204dc20c852503a902c60778155004237b401f8019027647744fe40ad891a4772010c06102d238547a98549004101be00c813e804301840b48f5307da137c7a781631d0e385407780cb02aa006410d8f4d005e30ec5de401b80320502000c0ad0ba2395c06b83e50ba2395c06b8ded00a203647a480011eaa3bdc0f18f510bde008426a801b018202b40558f4500de0b2c8c782750ed61dc43ba8f4b0ec21e1431082230f8a3bac1928804815701440f184d5214a422c8c7406f8ba2395c06b8ded00a203647a480011eaa3bdc0f18f510bde135400d80c1015e091c16083c71e9610249f440218b3a00840378eeb0156395c0df8ef68157000400d86fd0b3a01bc2d685b90e6e3c2c775802103763bdc0de8e8701e65084a40838506d60db4137406f804206ec7a880011eaa135400d80ad01fa44240d88f4b079a07bc7a2806f1cae035c06c8ded1e923bdca0c85ef08121d841f288d080df006c01081bb22123d2c07e80ad03620f347a280011eaa07bc7a884d5018201bc7a480db1bda014425794ba80df006c01081bb01fa02b40d883cd22123d2c17f80011eaa07bc7a880c100de37b477b85ef016210240e182231d0e055401f80aa80df3d440008f5509aa00a4a6840219dee008472b8f5100023d5426a801b018202b42f781e300de3b140628f4d0bae201c3c4909f0f62466c10e8e871c2a057c06e8f52818b12f48968aa2816300047aa8f510f621e143e2873b0d72307c7ac40219ea200047aa84d5003603040568ef70bde0084037c0f903c6054c2eb81550f121ec410e40219ea200047aa8ef70bde035c0608ec51c2a36d43d6908b009500067a880011e9a00840378ded22ee1dac3ba90770f0a4f547a785411ea6164c77b406f804200047a6801b1ea2030405680db01ae01bc7a48e571dee3d3c25e85410aa63d4c76285f100a6077c21186611d0e3d6401f80b10ef61df484f87a30ec2207c2b88db51dd614740dd8c1b241902c600d86f11ea233e4551881d037606fc16582cf1dd63d1439481448043008477b806f1e9e15042a98f5302be3b12037c0011e9a035c72b80351ea212f49ea87e31822436c2c7402180023d347a88ded00de00847a7406f8a82154c47f40019ea21344000404ba31e37b2000cf51018a00047a985410a8a3b140258ded031e3bda025c04b1e9e006c06080b1015a02bc06d8f491dee077c9d082fb05ea3d647a28247078e0b0420087d50d65012e00d83ed02f63bda000c04b1bda00040b48ef68097159400d86f10dfa012c246855e8097006c37886fd01f2154c03790908003031400d8f511bda3bdc2f880011d8a03e42a98c071e9e012c72d87610ec615c428e814303ba3bac1e4903082872a6c0dd80658032050a000cef700023f9c3b8918e80033bdc0ef801b1ea203043db881f00023bac6b2840700c9031677b8f4b003603040f083e31bda036c7a4841905f203147a985410a8a3d3c76293a102f7055c74380dd803203cc0bd40c587c637b406d8f4908120be40f0842d1cae3d4405685f1018a05540b2815f1d0e208476240c5818a037441743e383c210b472b8f5101820144014818f1ea60194846876b07c61e82216cf5101ae03646f68f491dee10240f0818f00d63d4a0c7c5410b123d3a032c5f102d240e4846401b9ea213442e88e57085a3d4c0c78ded1dee05a47a885f101b23d2400d853d17d5006e0328f4d1dee063c6f6801b1ea233e467d8001005600b47438f3109863d3c3c68ec50aaa153c35a44c39dee063c6f6842d1ea6006c06085531d8a077c3b74065885a3d4c0c78ded0ba2395c77b81691ea217c406c8f4900ca1dc43ba87610f0a130c05288d1080e10248148f4a8ba33bdc0c78ded005210b47a98f510be242343ba878509723d4406090988b2717c4325418f885a3d4c7a880c1015a035c72b8ef70be217447a684bd0b2606ec0e181bf1d0e3bac512859d09a2063c8da459381ae395c7a885d11e9a12f42c98f4f085a3d4c77b85f100360304551877d0efe1d843c284f7014a2a6c0af861b8aa63b122e8c5930b4312347a7459381ae) (ReplayFast.packedGroup 6 0x7840328f53001e3d442f8878f029616847a640579eaa015c7a780530c35012e7aa80071eb213a40188f4b03c201947a9801d1d0e000487187d30016395c01e804b037606f40498eeb059607d405f830f05023d22025c1e10f421ea40078a9b1ea1001e0038068808f0144023400780623d2c18381e100ca3d4c00e8e87000e37b4028802b0196011e81f908c800f001c7a680311e960c1c0328f53091a3d3c02b8f5103c2003c00080d30be2391c4ef8785001306ec0f49200800f01947a9801d1d0e148c0048053000e3b1402384b71ea1011e213801d1d0e00e400784470fb21f743cc81fd095a04642ce81bb037a49b4775400980ca3d4c0188f4b001201160698f508013078418380451bda109c00e8e870a4600e400790ab229a31543c887db116a1ea422384b50976395c01e8c2b26b606ec165804b13063d2400482df20763d12022c051019640fc07f403180ca3d4c7aa801d1d0e003c0008f510016034c2f88e57082e3d640188ded005600bc8468beb1e9a1dac3ba86bf008e1f0c3c28f4903d2025c16f804505963d14798822b207500c67aa8f5101a601947a980311e9e10a40308001082e3d6405281271eae4f9435d90c90fee3afa052c00b1cae3d547a880d300623d3c02b803d0002105c7ac8f490f820cca018c001082e3d640fd84e5017e13641868f451e921afc1c4803080df1efc32487ca80cb3d542a08f4f003a3a1c2a293d300ca3b12034c00b1cad01967f4919a806312347a6400b803a3a1c0e1800b001e007474380311ea212e40df8ded189e1682005cf511e9a003c5f78ded003a3a1c0058f5300ca123c7a7406595461a343bd400b95461dec3c880c90a46260c00580b0809703443cd403f803a3a1c00781f903ea3b1477b8eeb037a36d2017d1771a86192a00ec0ad0096030c7a680e71e9e00747628f511b5247046f680a509aa04aa00ec0c31e9a003c00e80f11dd600fc6f6802f153e01a201fc01d015a01bc06180f51a2605ea00ec1470186012c05680651dd6007401f8dec803b3bdc0618f4d00de3d4c02580ad0bd2003c000806101fe06243b887611196395c0219035142204f409d801d056e06ca032c1451eaa01bc7a980c31e9a012c056800f1dee00fc6f6802f0292050a01fc03f1b5201920a2c147018601bc02580ad18420514689818f031200fc032418f827e04f402484fa81ff00bc84640e7815a039c0618da881cf012c0d88e5701fe039c76240ff80de051c0d88e5708de030c7a680ad001e156c2ec85e101fe3bac0c78f5083633d440618f4d009602b42f484d30362032431240c3818601bc24d80c303de05ee025817a83df14747a7806f1ea602b42f4800f0ae21ffc83b93d28187152c7a881ef1cae12e40078bd50eea1e1406180ad0bd242620f7c00f1ea212346f680cf0932012c7a88001142202b42f480cf03d10776007848d1bda033c10d406f815a162c025859700dd029602580ad0bd2003c0d891771a861f5a025c0ad014a395c007804b1e9a3d4477b81cd1dd607742f481bb01a608743d8878509a212dc27b404b814a395c77b81cd1dd607740dd80ad0bd2003c7a880d3043a1eb4845804b1ea207bc7a784d3014a395c77b81cd1dd6077405685e9001e06ec069821d0f5a1e8c2488f5302963b1400d851d0ae107be2a580a51cae3bdc0e68eeb03ba02b42f4800f03763d440698aae83d312d484c40a5837602946f68ef703de3d42052cef71ea202b40528f4d03d2124403a85c1037617a400785fd03aa07d42468f4f09a6052c5fe8ec48297077c6da814b0f51029605281e981923d42052c43b015a088476280a503d209646f641e99dd602b42f4800f17aa1dc43b088cb1ded02961108ec5037602947a78425044607a212ccda9003507a601a800f037e38246f6851d0035029677b8035037602b42f4800f0002088c03e87770efa1e643b0821d014a078c0f08f551e9613940f4841721725332111c4bd1ea108860dd82210efa2a8c7a84221837602b42f4800f0ec236d477b41bf97aa030c5bd417b80e601ba095c5531ea9039e0778019290101a66f6800f00d102b67a880ad1ea6039c0958ef7037e006c0bd8ec4829741dc83484710016052a0dfcf511dee034c0078ded037e088472b8bd50eea1e1426884aa8443034c00780011422086e25a84d1158d06fe6f68f511dee06ec0f781bf1cad07be069800f17aa1db486d8d6c837f06ec6f680ad1ea63d440e68eeb03ba2aca00dc0ef007e05b400d417b80e6077c0568f531ea204ac0078019027e27f40dd80f11536408477540ad8b0e02b2060cded001e203a056cf510256003c77b80d3015a3d340bd8ded091e00fc7a78019084a27f406080ef1dd63b140c7d0d727a905ee0c7817a8363000425a84bd1422395a0c7c00f015a3d348bb87710ec23bdc06981bb17de395c0e68eeb03ba08742f7818f1ea902b677b81b11d8a006405641b189163d3c248878d1bd905ee095806e828717b42ba908c825715e47a98f510a3a003c000814302562f0ca318a111cae40440d887630ee22f546f6848d1dee17c40bd41b1801e05242b9417b9856287c0b2c149166d050e2bc94631786050c22f8f571ea63d4400781650c223bdc2f88941128619944a441658af22f0c0a18f531ea214742468f4f001e4f4c3f3876301ce15c20a1cf531ea2))))) (q (q (q (ReplayFast.packedGroup 6 0x142c382904d030644342af855d048a12342f082c6830705243858e911df20ab20a6c44f077a113c2bc853103e20bd2080c73709e60b2405784c08027001c227845f0876142c4cf90150af22f0c382824d029a20ac43a926d02024134009870b029208945ec8240829b03b4227850b133e15e4382830d047e0094455814d012a060a186d0150af20c340a6811f26ba16a48ea848d03050c3622788ac860f2e545c083019b762b1211dc025105a508a080c23b0049001e8618007091a113c12d850b133e15e445586ef0049001e5e1901508fe0c04183844f0a16267c416830d022e22ac0128737029a0404003824e861b11fc285899f089e20b424680ed0e0a007c15e83d5132a15341634307a06247e490084d905d10c06246844f0af207ec0fb8a8b030621bc13c83fc81db2f0c392872b17fe113c03d83fd060240541de83ab124a08e407643018af21c9403d83fd0eba1bac28586f70de6419c32b926501390bfe3a6886485eb1944230802485db0bb413741b78c3a06dc176c01509910b7e1be8a68856f07cc6648046812b123424893de80db01b404a416191c2058415b42d78dfa30b2167cc33186a1ce2160c70d05ad08f60a48998847708f411d92af1ff90aee6108fc5253a14d215bcdd302d23aea14fc047103607ca140c0f91e6d09d618087648027007c009900b0ccd099e21d81032271098600c81dc841b4bb4208418781ba006401f8111041a0434081826125ea061a130d2f504b350e44de420d841a510ca1740dd81ba254c4a582378cd20892115c50b1c31007600e8eac844737947518ebc809b01341c74097834e025a110c21b1f19087633e8703273907ce0fe81f303fa1c2c872890715b623f210dc019076907f648580370e26242a0f9d2e7121107be23284b283d71034664831f049a4d04175417b87ce447c207832d02f507a650987310e3d049e3a3812681fb03f41ba41e38c26506a0f0c01f10cd013e00f804e83bb052454641c383e618820dfcda9073503aea2e80ea82e715e40b941b3821a07120d8c6410731066e50987311699065e126819a831f1f947fc4189822a488c95d824d087650320bdc35d22f244646768fff09c6078c8a7414b868a389413593dc828b052c51f8145028e29da0a5c149226a29e20a3cadb01bd05160a492e714f104d6285813482870cf4202413d803228cc09e802f028e050c0a287151582166c1d981371c2d05160a49135158104f609e8ab902920e84560413d803228cc0a4813c82872af42b28149158234740a58abf0d1e04dc39f413d9582050c09e814b028a2afa0a5c14925ce2b020a3caf11205050e55d857b0286006468e81470cc64b9c55f414787fa04dc549890314660d7476b8f9a82870ecc2cd88011a3a2afc09b8142828b19e42cd83b327123f4455d812702870ff43318f7c827b240c82b904b130904ae3a29046824f1d2409b41199036011a07fc8e513b6044450740f5908225aa073c24d04a635445c040e394de415c4d640d38e121632023c0e3008e039c47c83a10b2223cc68e88e907ce35fc47880d311d640ac95288ee808f038c3858581008d039e97380e3829223ea023c8f10e164394474804707ce404c45f87410b92173464388ee81a7052447d88f109e2034c6bf88f081a7034c477850b0af6173489488f501c6224409184b081c7034c47785cd0af61c2c071900f11d1038e2f4853b0bed034e30f86b90b6e07ac21940cb84c22562064c4690e9633c42ef85e1112d030e34c80de8183099c56740b1924e4a8c467408f87f2107a044c089046e023a044c45d0b72023c044874b00ee02c4396867f232a421406c86d10f0203041b883a281830224058844d004902c600f8986815b08ec90840a58e721ba41e7408f8cfe16e439187390cfe465437390d3011216e433f8c472109022604485b9014a06b4058842b0772023c05681af0cfe298445640b18b72309a044c5b9014a06b404482bb184e02fa056cc510dfa508c28d40a58cfe465204bc4c707a9024e241870d096215e49ef40698bc6321a032cff723c9015e38190f080970aec1fb83d28087010c07881cd0275011e47488e711da23c402392e711f2012c8bd8fb727722b6c3da404b84ca23e2023d1fd200101162e3809103aa0eb41a2864f218900fea2081968063022c176402f806200bc00c8a5b06ba00c4022803f16aa0f9c692840f100624aa022c2b9006100fe018874522f62d62018c14916b500be89a8ae4803b3a646ec400f86de3cb47d7400b9d223c02004c0af061e326a003c3cb2165000677b80071ea217bc06984db003a3a1c00780091e9e00047a68039084e12dc01784f71bda1fdc24787db256a3d4a000c0091e9e002c72b80071ea217bc0f1801d1d0e0004245848d1ea637b401881dd240500260058e57000e3d442f780d303c6003c0008429008a3d3401f8f5310fa1f9c86487610fee002454d40458852001c7a885ef01a6136c25b84f70fee432443e403f8016395c0038f510bde034c0f1800f0002124406087ad0fee002410e40318056423484b83f0800f001c2688f50800f001c7ac80311e9607840328f531eaa00747438001008a37b401580cb211a011c3b882ff0ec222ec01f85f11ea1011600e8e871eaa001c7ac800100623d2c022805700960bfc45d81f51dd606f407181f91d8a) (q (ReplayFast.packedGroup 6 0x544715892682a302c449f84a512b102de05880cb12b22394060895b0032011c33f815112a21c0c0a9939d03e60d7c05b8fe082a7006402380c112b605444a8867f119e06240f7893482a325644728019008e182c1298151011a233c98283810c5224d4081886282a3239400c8047029b507c0f9414386b61b6c09bd395280904c691c873c816302c44ad80c195b62562058c13103fa00642038089124e04dc06489490182239410e88cf016201b49a881cb031a0e9c7fb40c1826207f409b80c1011221e209bc13103fa022449387230032011c4a8813711ca050c46792cd126a1454090414381121c8c00c80470b76069c92c81210a2a229a09bc95100324b7402341318032011c098834f119d04c61f081310b6e006421b80468263006402381310b7610da098c9350032011c1af905f119d04b648e806d081d0486493895112b204b449a92cd0882048446792bb0bfe040c88e80cb00ea4402096c95112b20ddc30580070c320e043148123820604b2090c95106ee472412686190d020d2417582a902334c9c5a5410f94ae25f403c89da81f3088c0af81691ba903b609f870527d5030692c8276812704440174043821e011a01acc41185e1afc626401380260e02012ca8114ca50fc18840139992242c0888aac801f26745708211166d002e337804b1079001e00580071dea1cc415c84b1012603e401a846102a2378432a904b089e003c10d814900da0462007c0351786002c825811d000e19542bc850b0cae33947f692010962024c0a890f71dea1cc439b848324662cc4690400b80863e6400c8007006a1184009813b01e2003c00580250292113c22f843b17861c14060865f099e20aa060c0a902060894090824d04de1a04865925d007e206c568404380861cdc0058013006a11845e1824f09d60d148d44043806a003c01281490a1d004e076800b05fe00d400c800f004a0524112850b0af22244081843b2196198c0094025806a117c00785791786010c67280248087002c1a280c1001e00d422f8bc3004a048c0058019006a11842278007074e212402180f30e5e107c62d85fa81e7456417840c1806a003c22f8bc300321184003813b01e20e9c012407f82920892012c1490481002e007803508be15e45e1800b004a05241cf8240804b03b40058515001e001c10d80350af214742f481490ff6388435682250ade1ffc3d190770fee4f4c7c3848d1f223e2c6fe8663019e134427e400b806a00640128681001e001c230844f0af22f0c285814900fe002c44881350246040c060882d057a08ec28480430285030616f8a6906be0302005c00f029201fc01a800704361184227857900da3c2407985311cf6002c036882d043604a4757815b123a38344a440f3800e086c00c8149006a11842278bc31f3204ec078800b1056205c0dc400b87fa002a03fc149006a0064003821b08c2113c2bc85b719ca01fc1b2813b00da0aec2f280f3023322a4681800a80ff15e4672810302920064003821b024606840a983a7034e0ff47488f011d963dec0af811903f900960a48025001e006401a845f0876001c112807f219604060c3904e80ff49740ee4025801e001c01a845f003215e42858025150225441ae837d0206043444889bc804b00945c98da1171d009638a856d01ba1c4a007c019006a1184227845f000e03b42bc850b0e0a34743858d7f18de0ae439787311f32040c70c848d004a007c054825b1fb20bbc17581cd063e08ec14f807f17c60ff4007904f028a0f9c62b400fa09e051452181e7001d01fe1fe816108722a549fe81370cc62c8c8278a46804b00d422784610af20ae43988f990e16142c397845f01da2f0c3828837004a03cc0db8a18803b18f400e4035a31204040038bff0e620ae410d91dd02621cdc0b9857917860b2c0a68c2b0dae287c59d8e651e1a08847c18f89006a17c403f414d8af21272080c579020204c45ff860105321272098c34523ba19442bc8cff000e040438c82dd10da0a5c024824d17fe1cc428582b90436006440580ef07d60ada080cbff0e620ae4003817323ba04046d48131029201b410d8eef23120d2410d806d1e063c3406e862304b2006482b8a8082630d14080cbff0e6e47745e1857905e230ac24e4013a09e0772003c1c108be142c4cf901501da15e45e18007002605240988d1d029a48c4080801f03061cdc2de824f048e2f2c9ec816c8307001c098818306421d3c2f085df0675060e09883ad030505b6154816c83072f0c80a850b133e004c0a6845f000e052409885791a3a48c4080801f01da11dc4e582a9048e2f2c0b6c307121e38845a54101822e1cdc080824e829b15e409890151786004c003844f0a16267c415885710ea49b415e886f022e092c39b92328263004c003844f0a16267c0a6813110a605b2098c1310fa105b65e190150af248c4009814908be10ec285818302da41340f8870b044a0c1c92e80730b861a0418e41f18af2142c0b6904d202a48c45e1814d002605244cf80ed0e0a15747ec85c9049e1cbc3408b4d044a44a42e1416da02a15e45e1814d0026142c4cf80ed0e0a07c47ec8245049e1cdc7cc8be702da0a8a0f8c5572021060e0a681f1055a1c340c142ad9e6a40542bc8bc30026142c0b6814f0b7a03b438282ed048a1cbc81682c683e315e40a6801301da) (ReplayFast.packedGroup 6 0x1ba4371872d0e021ccc37381491d220f4405282dd19b2021c0478d5f0c46353445284831bd6126c40a81c8811f1b94370829105b5021e381870107ce2c32004c0bd001101b603687070e061c04047803f010e0854080408f810e052439a872d0e021c1439987071abe104c6b78cc7051e0a6c1d68d0d17da004c1cb816318f20f6c0778de10171021e0a4806d010e1c043568e211b61021e11a87010292089403686e10dd21b9c047828f052a0a6c4128587010e158405d8347029e41ac54b85e5239a3a4467e863d1ae502ee38082250e061c1c01f90dd017618f43498ccf04a62eaa05dccef04a6076a047c701044a1ba405d88a11a923a4404780010c7a18fc6b08d4f09ce158205dc701017608b211ad4590afe052403686e10e021b9c10d926b1c3211fc116c5611c42358210ac58700e609e4043821482b31a640ac41a197421a3c5d141598d262e9a036c06d053606840ac422186120b3a0d0cd5f00e6127c38a415982b201b414d83530e02089435c80011abe015431f863d1a9e35846a9827f0342318c1cb8d4912fe356c1c58cae83431c1400d854924d501b60ac870103420d4c116822500da08841a48235104a1cd4381872d0e0a1ccc38382a317a6000413d863f1a96353c9359483059d08b61168037046b33ac14a8d5e845b0d4c0d081590443093441282a283430d4c1aa85870342452a0edc7030e02147a0d0c14f03b64554399872d0dc21ba438086e70b0e41ac4bf81a1152e11e46468bd71ad2319c364893282b30a441108587051e0d4c148830b0e6a1ba439687010e0a1ccc3838bd3050e005400f8141059e0c241168c6302b2023c1fe80271a9108b639a897884430c2c147828704424cfc04388968443007c00a87050e0e0504935421f8b761a1c048844d099508761f092a4832f0f840f54157832e0e02072c609235645e482783e7196a103c88f80e50d4a1a8c0ab919c8083198c02041fd821a0e020bdd17b02f507d61af837d1ba23324081818d049a2dc411293e722c107c69c38e25039e08920f7c9c503cf415c00941cd99922b3a0e0d1e70952000a0c5c6b7031506e6352919c836f1beca0e412b8faa4e1c0958a45069209ac2758392834307d41e04189a2f2446427183e706ba10342078ced262e3ffa094c12903124e1ca0e8ae91f2e1bec575942b1a622a3a0c4c01914760d740a48aef13ce2bac0c48d7f00ee0df47f18840831328ec1ae8a8f08623f82094cae702522bbc0c48ca915d904a60d08ae9102600bc38480191476161467b8483036e04a45478dbb10361d045718d8f108104a638482d70252387c8ad855b0a26494c54b90f6836f1c241ec843105ae04a41e883cf22b6156c35581f51176494a0d0c18915da2b9c2c2925d08760684237849283430624576869315ce198c304864483134b9c0a48aee830735fc017417399da29ba0b6c5bf0d2a015a026c705047e0134254853682d3006496b8a6482b7332409e4153875a004a0a8c301172904860038120829b001c5a8412da4522d42090d05f16a1032e06584e309aa3e8a065cfa109ae3e92063c72d083e209205cc8a7027d02de5fc8387113d02d631c80c4815f05dc6f0402181ba00844f780eb0cc6089204dc09b1ede1b047c5409b8d761af47b6408f861613ac284407981720fe40cf808f03a607541ab8f1f07a5004e4ac806d12b6004c03c8757151501e603c80ca80db01e4065809b12a2004c036891d0032011c2db850d14b2327c472409b80f219f4036891d0e9a004ca0a80ca80f32f0c009c09b00f2006402380131fee0e0412680b68137006402380131fee489403c868700da24744ac809b12a20d1417582a916961a2c8db80b4813701e425a801900263fdc4678935008e20fc30f92bb0702417c213803b045a0d8c22440798032011c0098ff7244a006402380131fee24d495d807911ca249c49a843b0882444c4a84079924e0064009813f1fee233c16580790ace019405780d9217a476404d801505863a0c25b8e851d1e0b347454013926a2564036891d0032031c090895b0026249c06587230b76322c4a886192391004e2e3812112b6006402380b1018e01dc0f9835f12b22394036891d1fc20f6403d8c8b0c32004a090c0b112b2031c472807703e604842e387fd19662542090c019008e02c44ac80c700ee07cc34483c5031a0ec406540c780da247400c80c72506032c2dd92591c4a0aa4096884703f9031e11380b1018e256c4a882cb00da24d44ac8019008e249c2ff80cb088216ec090812d087a07f2096c0190d22011a090c60b03760aa433b809703e60ac431484bf04aa429c36340c792a201b448e834d126a25642d189270b8e02443c382b3184502de6a886188163256405b8927016201b448e857f0c9902de05b806d123a006402380c7043e23940908951011a0532090c06d123a02dc063874f0e060e0c34183670de624fc6568635126a10ec2259146818f006402380c7209d030621d8234816f006496b804680db02dc0368151044e249a058c4a5127d01b60a98951016e006402388cf00da249c9668007126901b6060895b00da1d2c058893f003236742b280c7053e36243928bd11269031e00c81031e6a3fda036c0b7000e101c00c804702a6233c096806d08220be409084b51292030449a8ff72446031c92f4153816e))) (q (ReplayFast.packedGroup 6 0x14006c00928a50016004800505420524014806f00d60284002800d075a51643808025049a00b41928033001203340aa918d0ed601443818067172a00ac0d582070f4213bc4c78c41023622b2033c6e50e02019a016c7010e0e05249498a48804b01ac00683ad28b2055403780330052001401681490142093400480cd00fa0b2c0438ced02061c1438187010e0e0514040821100da0092050d4571979021e8c687730fa61c04382870702522924197811501460bdc0508ca480fb093438086e50056019e8f8822f044900ae381870105a10036037800900660334014800500fa00ac033876b00a2021c36086bf198e343417b800d0e79021e38186e50e02366c117818680fb01ac03780090066033401480050e061c14383802d00fa32f46208d9b252e04fc6a580b701de119c6388fdf02ba021a03ec7350e061cb438287330e0e1b0435f8cc707b634346d8813f1a9602dc99880ef05c2021463c8d27072e05740558d6f082e36aa037c009000a3b44380870719da0772035c009000a0a92019cbd300d601f45db803302fa1272035c03317b62f840358bf109ae12dc05a406b806601ac05d849c80d72f840028bc900aa00a417b803300d602bc5f48bd30dca1b845ee825f09a62ed45eb806f178102ee5f080051792015401482f700d602bc2a08be8816b2f4c0358029000a2f2417b8be101aa13e43fc87d3066a101c41240af87162f0203ec06b0176159403e8715286501f60198bdb17c212dc0358be1000a2f2402a802905ee2f041c58be900660024152849d075a05dc5dd81df0cc22fc44bf839717ad01ae014806b17c101e611480550e0a1c1c03c8a4b008e2944083907107ea48aa03cc70100f21c4c009407982220414801406b8d822fb2019c02d049a10ec5f080290e061c045f686c1006e2ecc6ca8baa805b001406c4029801234e45e780cd005a1dc43b08005005200cc03581bb1a5a01e438080090e061b946a0822f01b901e6004817d02de34f462f8ee3195501ae0198009179e001467a87050e0e04fc0048d391a5a05f40b78d3d18be32ac1cb81df081a01aa019c009185e34e45e780cd0066002469c8bcf019a00b43b59069010200246968d3d02ee01e2019c009185e1c04382870706120024617802d0ed641a4019807998be466c6554033801234b46179407015e020469e4029805a1db486d8009005230bc0b18caa8053055400487030e0a1c1c94b813f037600cc6028029154601f469984b509d900ce0aa87050e0e002444c80ef1956057462f402d80121c0c3828707056a34cc4138c8900ce463466a8c05005605546178d2d016e4a5c09f809109d900160028009005a34e41108033059a13ac68f4033801200140168d9b00f20a2c3998673018900b60028033005a13ac38187010e0e02d401f8ced006e1c1c3818701007e00241298bab0d821aec3568d44816b00246a08ceb059a349a016c00509d60024002873300660bac062802d016903163818701006e4372016c0091a8233ac01686ad1b6101e60198009054d00ce1458239000a0024374872d0e021a5c7098e230836052403c8032816b02d41458bd2816b00145f680370e021c0c0048bcf17c21b045d587070e662f143398b82800b00145f680b5000a18e46cd80cf1b62194c6c88d5f05160312067c02d19d60a2c6af402d805a1c0438386bf03ba0bec3818705109630dc129877517562d843c291b90f390316675802d186e304c8ba40b5800a00246a04005816a0024002828b1a5902d605a8009000a2f3c69c863919aa52cc3b98767018902d60048005179e34e406786390d7635143298d35029e0a2c05a8cd4829f002469680058c72053c00286bd0d82367c3298d870012033411080b5805a310a002c14f0c72070417d80b50516031400480cd0c7220443c990770eea019c4138005044233bc239865319bd02d60e082fb0c72053c6a980b51ac220443c9865320ee1dd46a794b1000a11ca0e0c639029e1c04141870703ba00240668703042a088410d82a7016a1eac3c987cf0eea0cc4a588c89059600ac0e0421b8012033438080c50f561e4c3e78775066a208c203815504350886671828b1aa508560168c3710961dcc129866c829f18e4251871517ca2f8436087030e0219c45d5881120ee2f4c145814f09164f945ee41db8cc608da0e4c6231941053e5e2862317b5040612b8b6c81b700246998d3519aa395467a40d980120a8205ecd01290902ee0408be4817318fc11240a5987a18fc614408f90362b12043c7030e02120c06e40798e023882036cd2912f900ce7488d72801301b4241808f00120d44147806d010e2f4c1448cd9005a02948f087350dc21cb43738215006601e429f841c814b18e42448d4f1ae2354a047c6e5045e01b2043c06d0dca0a4411740338e6a1cb438087050e661c1c09f8220801301b437280a5029201b4004834906aa0d04372936b006633646af86b90c720c7c38187010e0e023c540866b010e20446a4906917e6318c657919b209d023e3808707223e3f5a019c06d0dca0a241174009811e07fc03686390dca00241ac80db01b2120c117828f0512354c5e98c0919b2353c0198d7080131b943708008811f01b404780b903ee07ec24191a281730ce4201408f811e01b437280a5851e08ba047c06d0672352439a86e50dc2) (q (ReplayFast.packedGroup 6 0x286c0128ab719662e2a012c01b011a001200dc01914de00140da82a919322e2a006c01914dd00160a4801b005200345c6817b0009003600c8025001a05242cc8a6e805300940a4800d003218b4537800d004a18b400280290c720622014c005001a03240a48b8101ca0892002c005004a00340a4859915f500960128149001a35fc05840258292006c00c80e2803735fc006c00d25ce006a010c0e50311007e00c8a3d15ea04a200dc0050036007c0a48b78803f05244d6800526ca404a00dc14915f5003600f800d0032051400d90571fc624da00fc01b001a001400c801f25aa28f200fc00506ba4b54827905f020604340948911076607a2006c0050032006c0a48a6f171a00341ae81211435006e00c8971000a26340bd89aa801b2bec9c28b7880130064a0f8a6e800b006489a814914de00145c09363000e052489a8019001229ba002c019226a052400280e30025001689a8149000a2cbc0068a1b003229bc1ae89ad01ce23742178b50800b052489a800d143626b400c8a6f000a006c5bc905700260eb482b801309e20d7469b843b003e2d442bc89f2803f04541bf824d00e64df40278242803744d40a489ad003229bc1ae80e300260eb45358b51022a0dfc126859700e60a9c0c582a3067e00541388286801b44d40a4801901c6004c1d682aa800b44d400281491719002609689ac800b05240048005226a2e043ea913526c50026002913502922e3489a89ad00122d4408a905700260d741bf824d0751002682b85630025001600c9135029229ba001c3030c2a185c235818e8003000437288a5000a0004004872d0e661b4c039800d00061c0c380801b1a8a360c6cf8db11ac21b0424f82991756188c677401b80061c1400280730002002439687330da61c0471083c3093e15ac6a090a91b3500360028001091a4cac00185650e6a1b8439687010e0a1ccc37380730abe020400d8c4d187a0f6c24f800c80070004004872d0e661b3c0018001000a1c0c37286e10e021c1400f8da500e6006c6ab8c45052619640c3401f800a008414c801e80430004002848f265605d439a87030e5a1c0438287331abe061c00d82ce803f001424784910002008400f8db080430004002848f265612440ba80090e061c0438281870526006c05e8035184a0ffc61c401f800a36446c08ceb0526395468640038006330400080031b4e002469e8da50d7a31d402982fb000a077c00f848d1afa365c26b8661097a18ac60a401f9b4a00046d387011b164cac31d80d6800715fc001400d8c760892001c003000a0034248800126560024399872d0d9e001439a87030e021c14383801f030e00940108d7b187234cc6358cb71aee1afc269813f05f6014c0ef862b0d5d00960008005001235146cf8c7d1ac2332c6c980d509a6077c14994031a2100860028009004234b4149829901b50086380870301ba061c17d86bd004a03440108c6d0c7613841028b96804b001465e8cb9195e134c212863b05320724991402180a61af417d80050e6a1c1438380d103be13846c38c3d09ae18ac010401f800200246d88c791a82366c6c88d81198e0bec26b805301aa4f540ef8768800715040019437000200240028491091e35dc6c88d351b2631b46c68d8701961af417d805303da035482e84bd0c56303a001c46f2345000600280010532001400f80090e5a1ccc36b8491091e00040bf800302921cd438186e50dc21c04382870704be061c6a08ceb004a03fc16984c526b63062012c005003e002439687330dae000c3818701000205fc37284910dc2123c12f81871a820a4c68682f71b2236042128039029250cc6cd84d301aa33ac38287071fee338425b8078803f000c0408da502920004002801f00520a4c01240298102000a00fc00302920014246808100121cb439986d70e061c0469e802919cd000e0a48001000a0024381872d0e021ccc0018293003e34f46738da5004a123436b80299b2e35f43608623175500966838da50dca1b843808d8b0cba02e200fc0010006007c002848f004a1c1c382813f003600a48d14025800a000414981490e6a1b94370872d0e021ccc1ed8c45091e124412f80a50449007e002817f0049000e006801f0006001439a87070e0a0086357813e80071ccc004801f05e200340a48001000a1cd438186e50e5a1c0438283db00061a6c14991f7045e437200fc701029200340098001000a002438186e50e0a1ccc1498021005600b400f8c250c4603ac8fb822f0d59007e002803d0aca1b843828707252e04fc4fe801f00520172016c0050e6a1cb4382873307b6006c663815f18f1008600287350dc21cb438287330e0e00841ed89fd00360252015c0050e0a30e400d8cb702be31aa010c00500020a4c2b280090e6a1c0c37286e10e5a1c043828733091a1b5c32e86050041000e0048c25185e0b4c0014029800200140048181018d00960bc8c448003001400487030e0a34b40008d5f004a123c24894531aa6353c6a680d50d82134c03993d50fd243243e987f71c1613f425a84bd238a30249ad82cb06620cdc17c9018804b00140398d571abe001400487030e021c1438386e724d627f4077904d28a60082006c073000900066af80091a5a354c00685e9000a1c0c38086c1285a123c2488d4f1a9a1e2c000828d19b2188c01b8baa800b) (ReplayFast.packedGroup 6 0x1d425f911d0876462400540b1a5360762043c14919a62b3a004c1490032037c51680870016094c00481cc810f05240048acf0032037c05880c91766021c1af8399245650ac13e82250d16184c52a40b1829202c40048acf010e05243a091050b92359c92140b18292002400c80df016203162a1881b159d02c60628563029203144e28009159e28b45d98a6b173a033452780b0818b05244e28009159e006406f835f0189002600c8149018e2e7406789c501be00240098af1209e46945b640098e9e405463b8009014a49c2046c149011a4e3400540cf8292031c5ce80df0292033c82b801314d602946eb40cf82921cfc1ec90570012004a063c2c5029217a403b89c5018e032e9148b6c818f05241ae85e900ee2714516850b018e414c009857d01962ecc0668103023e04bc1bf824d04a6002c1ef87eb1686386c49640cd829215f412e9151087637fc5a140cb82921d3451a935f00162d0c1298420818f05241ae85e900ee27141d680c5a0a6004a05bc00716d902d69bf80be816305245ce8dbb000902be0a48a2f0d1e28b2052c14900320d4c0128101209e040c088809f0025009601281dc8147167c00240a182b2068204fc0730b0e4fca04ec0730b2e4fca035c06b228900ce2dd80350d0e0244063821f0066032a047c5c70346116a031c5ab000900d61a287270e4a107c04e87d50635002e00580a5018a26f405180a10146023c00580a514d62c32005c00b014a2c3401a80a300c6023e057801280c7002c0478151000a26f456280a3019a4a6c031408f801602945868035811e0c1a005c00b0032027a005c03500260064540800b015f415c4de403580320294586800b137a02bc0028b95016a3eb40588b628017029458680b700ee033c3a680350015033e7d685cb175102de05280c4815f1d3c2c18605150216f405040aba35e1cf2052c0a3015602947d69118814b02ac00280af137a029412040af816e2ca405740cd8032028454040bba6ee497a04fc09f137a2a040f3809f137a2a04050815526962a049ac8ce4815702ec00c8a81209e027c05540bb87ce027c5ca90131379027e2dd808f00322a0404f8ac5246a10da04fc08f161a305c05b401f8cfe1d3400f408f813e023c5ca80bb00ee2b12047c019011d032e0798fda818f087c139408f9502023c28980c721a62b12063c5bb068a0eb420c83d9220606342d8408f80262a040038b6302220c9c04740798e9a01e2062c09f1619002e12085bb034e002a04fc0190e9e031404f8dd6818b2a044a8874f15e24e0c5b140bd9eba332205dc3ef0bd20edc88283070e8206342dd929e816f00641f38b95254a0f9c2038005223216ec28985c9016e16b205cd117000902de5ca8b0d150206349528005034e3c6456240b597860902058c5011752406c0c692a50e7a0f6433a91d123562a02052c4070b3a06ec0528ac50e4a0144057c17b175502ae4de8103021a04544a890bf16c5029600289bd161a0f840c89103014501e634080788147006454040a1a4522d8a043c3ef159d0006000832a81030004140407d800209b203cc00106cd01be000893080db0004820406b80023cda033c00109010176000916a80a300043f8404f80023fc201ec001273900e600092b6806f00045e6403580020e92019c001230900b600090f480530004122401f80021ce200dc5b9000900261d68ca6800b00142c28d1d0012006c00381290e16006467b8af51479006e00285851a3a00244f480050012161468e801b15e6006496e8a3c803700142c28d1d00120e847f1801e8013006400d8009028e29b2012c68f01bd002600d8025005200b400d83e7003221742078741223e1cfc109820305f60022016c025006500a600c8046804b1ef4002401b803600b457b80250052371c0028b7325ce45ec5bb4029804a001401492e716ee2b6c5ba402981a60012012c025005100ce57b802d927600149738adb127900ae1f0852e80530d741f3802915ee24a465a8fff081a103c88c82f70b9e17b4070919c805300bc5788936804b35fc002401b9fc60012004c4e3230500160a4801b000a2e341a487d50da24ba457d4005803229bc002817b15f5001601280051702093400d83450012188c96280130036006453791fb0299002600d8009165e00145c0802908820532014c005170243ac5c5401b803229bc0048b2f000a2e0450d825306f60e0436d81030c5210ec220865116a100361298cf2800b0064002812b17162e340f88afb000a04ac5c6817b14dd0016002801914de286c00d8ab7001a2e340fa8b8a803700345c6801b1a1e2e2a00dc00500ee0f649b28ca700361bec1b5837114de00a45a88af102a500a63a793b10c6611ac22b8844803700141ec936500ee329c62e80fb002a0c54000800518ba0024392848105ce30c41e881a3194e00649e7400d8002001433e939d00550026002801b156e00245c0928324de2e2c50d82fd0449002600d8ab7000a002450d85110019002600d8009156d006e002801b171a00a45c0808d00320d243c3824d02e500a6000867f25064e7200dc00500362e049418683244e00a422a802b105a4d5c0c7402b9716286c55b801914de0d7c851402997161a3c002801b1702489c9418a1b0052181c37d86150c2e063c80b8ab68053006c9ba8b80804b33b4006401b8036)))) (q (q (ReplayFast.packedGroup 6 0x5bc35c8025034a05142788b4b23924ccc25f4057a70e015c004807f036e34c202bc0dd0e4603ac07d80c90b6a015c07281dc81f703ac0a280fb004604340ee9387110e01fa086c7d5244203ca07dc0dd0b762c0407540e7843a051206ec0dd0236038400240e581e622540c540e1894a002206ec0dd004a03840b680e3a2f203ca070c0dd03ba0024070818101e5038606e81dd028a00dc0028695080e1d4464740dda506008c3ea80c9001e03cc0a280d1a44203aa067c3290cf6181c16a40b3801242b4075408989e2046a01bcaf90011003e00487250faa03cc0078005094a046c02880ce801f1f5401b812b0016002400782a916961a2c01180f30d0201f40a282110419003e3ea800b0046182c079868100620f4c1e7818d06b60f9c88c86df0b9202cc0028a8b011201f40078145049a4b2c63040b38e4a4a9428081450a2a03a201bc031016600143ea80f30e4a1a0401b80cfa47e0512065d04f0235030600c811a817b0fbc05840338236094c0904031800e00cc34092d307b200c404bc07f1fca0022018c7d507b23be405e824d001204ac0078033012e00cc3ea83d91df202f412680090256003c05d8681000a032c0e180c100620c7c252840d022d032e3ea83d91df202f412680090256003c01983d50196022c0e840bb86e6125a007c00b001e472405d40cb8faa20b4243834311150306392872103c201ba05ec0090256002c30580bd049a0d248fa8731018218a205ec03306920ee2019c349006502ee01781292026005a007c00f081e045a02fc6a90d9900ce15480090256046400540098012001c0194009819e0024073805f01c60ca4206800907ce039a02fc00901ce02f407d80cf0176159402f92d501c102ee05e80fb0012039c06780330196017c07082110032037c05d85f5020633940a8405f80660324005805f0589032e05e80fb0012039c067803301960384108801901be02ec086857d0025032e2bb8032817b033c05e80330a72002c06780770c1e159402f8d9901bd017e129838104ce33ca019c0e50066063c07d403380be033c01980bd817a032a019c05f00ee002407383e700be00cc16240bd8012039c1f0840d003202f406f405f8596002407380dd0032037c1f3805f01c2103420787410e7e05ec0c480d1040e173c352904280bf00240c980050032037c39180e700ba05ec07140338012039c067840d1b0a0c7c07180c90016094c6648033019609242b2805e83230f9c0c8419381ca140400480e707ce006406f8191a35606241ae81b10e7d063e91482c483174e1c03f4149829250d2080c1490201002e0a4800a82d305240b44187829207d20c0c14903e1043e0a4810e80270524009400f8292003a032c14900c905fe0a4828482fb05248dd417982922e0a0bbc149064505d60a4852882e70524916416f829250fa09cc1490271058e0a483d682bf052471041598292190a0a9c14913d505460a49242829f0524435414d82922a720a3c149160904be0a48b18825b052459341218292280208dc14914ad045e0a48ae0822705245a2410982922672083c149136d04160a489c681ff05244b440fb82922712079c149149103ae0a48a3681d3052453240e782922c5a072c14916d9038e0a48bb281c305245ce40dd829222da06dc149141d03660a48a2e81af052451140d3829227d2067c149145903360a48b9e8197052456740c782922a92062c14913c502de0a48ad0816305245564087829221ca041c149132d01e60a4898880d305244ed4023829225f200bc149135100560a48b6e8013052400b800500122b3c00a9063138900560a48017000a2d245ce80091b762b3a004c149002e0014004806916922e7400c80df002a004c81e80b6802b0024236814900d2005c0048b49248600143988485002a008c0c6901b16da0b9404580e88047008c1ec806900f21cc41e881d303aa2ee41e986fd0de220b478f8419166631cc23d4023829201a45a4801724861d0200ac149002e0014004806916922e7400a8023047606347fd80b680f3002411380698292006406f89c50012415c009806910762e72034c1490032037c4e280170012415c0098069031a00142e692a50e7a0f6434583d106e201e42a181bd0bea159422991b7168646fc5d940698032037c1ae806906f901e600c904f01bd01a60a489c50032037c004810d002620ec0a4801901be271400b8009021a04240898005059622dc5ce924300d2071c95285f707ea0fcc0c9406982920d7400288b7173a490c100820f254a1cf41f98ced0b4a141c26e90711aaa08a41ce405986f21d0200bc2c5029201a40f780090756005c00480590b6e01e412d811680f3052403489c50032037c12681fd00250166034824d058a00ce0a48b6d2446271200bc059029201a44e2801901be302c5ce8033031a06cc0098017002a16dc1de4059829201a44e280190196037a019c2c5029201a400480790066020c1a589c520ae004c1349397246500ce0a48033001201a44e2849523a2037c82b8013068a016203cc5130bc616ca034c033001216ec0d3804b0cde01e4045928100d202fa03cc0330012025c86982bd0a3500ce0a480870066006406280de80670524567800900f200cc004851101bd01e60a4800900f22ecc0438b49173a16ec5b68acf168613c400c80df0162) (q (ReplayFast.packedGroup 6 0x157403d818d015203b40b080f9087229f405093fd0cc6094c3d240ed808e07cc01391028153464421c804703e63c64469401d8af6347400c870b04560ae43988bff28c612342858fc50742001c393804d08fe195c5e192e7020603b409d8be7284202a437d80f1025e07fc14788a10ac2340c14f816101f210e409393fd1592082c00e412f854213ac7098e230325048e1298381024633ca070c009034e074a067d41f001502ee0a7807e816701a41db80b281132b6c0044085831a04347e480ea80db01e408a80b080d703fc91480da8097039c070804a80cf02240a2404b8b8e006408d87370006031c08b8cc906be1cdc7da913f032e0b3409040038096000c04287250012140401c80cf00fe184c033806d00d5019e01c804b0006021401e80090e4a00b403b80670a0202ec067807f0e1a04bc91b85c90dfa0dac1b980f315e2004c8a2848724e9033e698835b215d02ee01c803d001203ec0af868f019e0aa405d87e082bf45e434c818904c1053e004815f10bd000e01c814f049a00b431886fb0005053e00c8725029e019c01b414f846200e429c875101f63cd40818381029d05966328012811302240ee4039807200da0a0c14523fa03a201cc039011a05020a7c14f03b905461f380f280730064005803901f6054496e826503b905463928067001603ec96e80f2829f099407941418096038406080fb005a002c12480e10b82094c2b2838119e6040c2918cb1025904ce00c80f281f700b400c806901f6034c01b8133001603240bd80d8826700b400c806901f60084069408d8e5e00b404640fb969200da05ac44119e5021601680db003203a404292dd00150216042807f003203a496b9160810b00f400a8725010a019c8bd8128807b00b401e4085805e49cc025405d831a3fec086404b806e04c40de4037805a01da018c0cd01ae2b7c0a2402d801200c40168b49006e34ec086819f0e4a017445090c5094a012a01bc007006e0f3c154818b00161c94016805d0062043400484a51696089c0d14037806204340168b490e4a01741b5800f006e1404094817b0029012e0d19179022d00de0c5836b001e002c99d8008806300b4392805d0316002c018803707a60aa4004860b1a46012a01bcd23005a00dc042818b00160024305872500ba00c405a80bb0552012a042c1fb1692170404581d7010a340a05ac725005a01745a4803703f638fc1ec823b1a06100c37886fb062e0ebc0af873e806f001c01b4085878e2284174404b8cf612940d14037805a17040e98bb9009600dc5a48d0311521bc41b5837302e20502025c02d0b82062c00581f71772012c41683d500120aa499e86b100fd012e099802c806f00b42e086fd07aa0af401b89011772220a01bc6fd005a2d246814031805a17040ea802d0b82022c042803702ce00c40a880b4806300b42e0808b006e021401840378146001407d823a806300b40b386cb02c900b601b80e7021a00b4018814f07a100b601b80e7021a012c01b80e70ea200b401b80e7021a059417181d482cb039c08683d5029f1bf40b6403782ca053c0c5800b001200dc3ea803123a2003c2528021022d00de0048165006e12940894165829e348a01bc14f1a46002401b84a502c9053e0c6822701c205942e68007203604b2025c04b0cde038c05f80048297006400740bf8296053c05f418b83164624095863902be002430682630ba6140c05d41bd821a039c0b7417d8042051a0b1c17d035a058c1578111027a15a490441b7824245b408d41b581b245b40ee406580ca11a20d8c019086a06ac007406580ca17243a7874107b2107a04cc0250e79019600c84350e9e0d141a881b103562d2404c810f270601920d9c24d00324aec21d937d0016110401941b18e9e294a0d7c0b300d106b606d80691f8203120d5c09d209d069e252810c813b00645a491a5020610d404e8308834b332405841a38d1e044a076c19b169a1c9c076419383ca0a7a0bbc06902ee08f20aecd95001103e607c82231dba0574702418fa182063c01182090c06011a0c7c023028a08440c78193242a040c0d185cd19d23fec2d2856507f603a20d1c01b0343038c031419380460514007806926a2046a0c7c145031a48fc0718168830316742f340058b5a00120b7c5af000905b62d8800482d316cc00241678bb600120a8c5dd0009053e2f180048297179400241318bb2001208cc1af000904360d3800481f7146400240e78b760012072c5b70009038e28980048137052c0c0407da5ce05a203dcff50bcd015e9c7807e801f015c0ee800f00a3015c0ee80eb0d020024028800500fa015c0ee87d501361a8434f80f307c20b2c0a78145243e103410c82072085014602b81dd0faa03cc073805703ba1f5403d805101bb129408d407ba0a201ea04dc05703ba1f54071405780ae002c35c809b0012009406e807f03b64974072813102dd037635c802500ae002c004860b013648dca1585c901d6037409b85b91085039634381668137002402b80fb01ca0514002800b094a046c343839118b201fc241862f0cb64da4149809a81f71a2c39e85c901ca11a40a240e5806e0012027c04f1159037600386b9004a046c02b800b01d205bc00480dd0e6e015c0058b4b23920aa41268c0b035a309c0a2834709e24f1417440dd823603a400480570016) (ReplayFast.packedGroup 6 0x63a034c00f003d018e02880c90042002a028c0630192002c00c80f300a20534019847915220aa40ae80c9001609341298d2f01a5018e028814d028e0fbc6dd9111154e038c0c685c902d1014601f801e8067006401980f300a2034c01f814d00c600cc02880d3025249f4050811680a300cc00c80f308760144025803d029a01b46644051803200cc07982cb0252020c93c801f029900ce21d80190066012c01e8051016203a401580db0162033c33e807d0c6d0146019804b007a006421d807b01d60f84028844100d1014600c804b007a03ac1f0805100d3002c8c3809680a30064025803d00a201a407583e1192a004ca3a840d028a0c7c054407b8066012c01e807b0d0249f404e80a1887611047a1800a813b065c063407b80660274025803d00f6028405680c902b502b6005815b06d22c6c00940a98e961b448fa80090d1637a406340a181f63324062407b8066027421d824d27ea002c2208253024201ec06b409d8bd200dc04e80c5103614840c8409d887633b4036c24d04a64fd4005403380da0274019843b00320284054915f192a004a054c023031e08442e485f50aca324c8fe4033813a0324005844100da00641b48013061202a4064800b24120e042b28d9d006502a63a5811b004647d4104928c814300640a281491036007c09e409d80da006400b80e9069e007c058406d807e00640078681013a0284036815700f1028600c802b001d027601f8019001e1a040cb8ef9027902662e4816e807b1c9401e80390e5e23da040cfe1001101ee2bf8d9c80d70934664806d0701019e93c810480cb13c45a5889d0d8e0ac431187ed097d018e0a9881a80bf027440d405780f248a4058404d82fe4a4a00ec019007e00741a2803f06e21bf4026872f0e6e05b407e841e809b1bf41758313079a107c398816c803b0064026802d007e1f54003817f00390136004804d03c6002c3058136809b002401f8407005a0b2c03f804d00161a146a8911308c6073c127404d80fe183434781db1a1e191c36186c522fe015417b80d509a60fd4822403f803200fc0058009005a003c003804d0c16481c8d5404d8042054a01fc12b006300640188009000e005456d8128806300b4007922900ae0412014c1b1003f007c5be801f00ee000c39b8031005200e400180090d061294060403181c604c408680048053007c01c80030cfa0d7434187370e5e01dc014811706fa040c07040298012001c014801315b62bc400a40298b06341200fc03f003e03240058031000e00a41ae802106ee034c0a9909a805300fc00f80310192001c035835d0016094c04e837e803f00fc018800700be007c51a800b009a00a400b80db04a6415c6798013087641bc18c4029816a093412983a9005101361bb804d0195007e0188007007e017c392801f0036413c1bb83090292173445c874080bf00fc0188377000e0d7402f817502a60f9c595800b25ae128404b405fa09e00c201fc03f000e00c40b9904e807f00c401f8377000e05ec02dc153209d015e0bd808280930eb4032403f809200fc004404980920022026c12d022a0422024c031000e02740a48377061205d402b860d046646ac00584ff225234c42e485cd06e6018c39b87e0807f050c1be8031803200c403d9321006201ec938874d06a6107a018c03103ba01ec0118049028a00fc105801303ba17bc012873f0d8e0f6402d404980920772018c1dd0062012623485c9007f48dc0044031800e008c03d81450062038c04c85c9007e004c1848141038a4a9c0c680670036001201fc14501321724071803f0bf2019c00d8062807f172407181dd0aca17ac97d807f0d261cfc38e86c707b200fc18f83ad0b4e06543f08119000900c60a2800703ba03a467485cd23fa44a402b4029803205da00ed04f001d00469c382a90175001e00e80070af20044018801908be3004a33928704a219f49d681030e620c1430386150c2e093402480ad00fe01340df8857252600a2026c0ef035100c600885790a1600c4826811d03f2013479a8cb10e6e1cc4072805f0301013600c80310a1615e4826904b13fe1842018c01d00fe00c4026801d0102172405040818022007400c800b00f648ec0be808101ca1734050d3390011020600e800700162ffc7cc843b02064bcc11e407b81e605448f6818e809b00740188007003200445e18579063201943a68353002605dc02681450046043c10581cb02064194658404d803a048c0054031803a001c00c800b00fe18242bc850b00722244081904f0053002403480eb0186405a008c007003a00c46d491670876002c008807f00320132008c50b0af200a432b811f209600c41c68a8909061c342de82bf002100c601485790a1600c49c78656806315e45e1801d003200c4a33818501ca093400480dd23c600a2018c019003a001c005807f0052040c5e18031036a01fc00581db036e1a4c44e4029803a001c2bc8c0119b6002c21d8019005201fc026c6090c5249740bc40298af232c4072850b1e6a413408e81f900521f340c040298a1615e4826801d000e006465880e51802002c3958cdb08762f0c25880810c0e002431484a5006500760cd870b1a164b9c003801907421c2c2bd8d1d0a160ae41158d7f0cae1c9c398847f009a2ffc246801d026a3f7401482a103fe22842b08821282e))) (q (q (ReplayFast.packedGroup 6 0x6e10b820b0091001602a873e800700c400c800700e6413c0aa801b000a01344e6832900062c8c0a24003800e273402680410005006e01789d30652006c8bd8002803700bc0a2805f0821001682780050cc6000c0a2806702aa05142b4803300521cc400d820b00924b6c029c0570cae25e4826401b80ae33a473f80e30cad000e001807100650016009904f028a15a40aa88891b12149c092843b088a10fc27f86d90a0a189c57b804b00ae014c00d800480e70064018904f002605140398067800e085c0aa9197139a44642b4806680e7001c0aa80290e5e413c0098145009a15a42958d89087601ac86885c9094e1cf2038d11f065245ec4ea406d802601da018c0190026413c0a28af70061019e67485c900d50186014873101c604340b640538b92015c2f985f509ea13bc10285d5093a0184033801d00e205ac07b80bf00a609d41798f4720e101ae071805700521cc40024069821a039c0ea400580a211f40024015800e005202ac01900d201543498059006101a602a8019002e011c0098af70289015602a8693000e013402c801715e200e202ac3e7081a1a8c9778055196a0d7482783e7081e077c56188d5014d0076149801c80cf0a6c00e4065851e007202dc40f0099010e3988451140500461f3805b0022010c0264063842e15a40264011802203d202fc0110a8d016e0088840804f004401340039026000a02cd2e70005015e2c2800280a31c2c001404f8e12000a026c0110251012e0088a38809300444b5404580220ff201fc011121900f600889148077004446040398022246a01bc011122500d600889188067004452140318022291a017c011148100b600889168057004446940298572000a00ac0151185009600883e70b29008e00883e70251007e00a896e803b1c6c00140179fc6000a00ac0030306004496a8128802735fc0014011a26a000a007c0930289002e08683d08013000c2c288288007001c00c80030012007c0d740098296000e00780170022004c0628015000602c400483450136002c0118c99049a0aa417483b900ea031c014911c80270054009801d005e48a4083401d804a007c001800902864b2400e402580122be400140178596007c008801300ad00560d5800e8023004c1bb80110612206a008c01506be0edc00880db017a0202008c013002a49e41db80110011005600983b700d60eac00740138006003c00a8b49005a009409e80b100264a0c1358029002e15442f985c9014609da00bc569002d004e00a802d004a003c5a4813d068a000c01a8377001600ac014847500fe00c400983ad0c021c34019856500e60eac83786b7009d00ce2f985c90b9a0682018c00b002a00b401280b10056031c220800f169204f42b491328057005401680250162003c1a28787049a01148878012804b0054288943b002a003c5a4802d004a0d140dd802b075a01cc9cf829c8057002400580030d72003c20380131f823324017810100ca04b2012c00f0006026c0044015801e2d2401b837700061ae400a8025049a3544004802b002606b40b18187017602c408881b280570054012824d0012354400186b9006e003c1d68073054e0c7c1a880a50d8e0564014835f1ba23f840c683d9099a4352014c13d09e2031a012c0370045005601c80150047008c009910f0349008e007835d216e027a00ac0390016094c06280030d7202bca154003801e000c3ea8025002a00dc011802901b602c46648253146a002a014c0230056000c007811102c9005600c800f002a00a4015c019001e000c3ea801f209e06ba014c3ad0611009600a8049001d008e00780030faa007c00c80eb0006003c3ea80b2802b000c648800e802303fc85680788007005401180cd004a000c2e6850100b20d6c05580088007009400f8011000600741268019009a0772012c261016e005403380b7002200942888260804b009400580b7003207740bc8cc8804b004405b801903ba40346644023801e00a405b801900be0772008c113002a0024008800b2392008c00c8178804700640898009002a004400591c9049a04e400781dd23f6005e1d580128023002400780170022389200bc0d9215a0092007c00f002e09840158023001e005c0b9881b006202da015c00f0046005c13081731036009600f80b6802f008c00b801900b603ca00bc00f0046005c01e803300560064012402b8056008c1f087430b9200640c74033801200cc347811507021cfc1f083e9010e4af4a2d8361082a00ec21387590eb61e9c3e48c0d18fe067439e403380120b6403c4017801e00cc05880190252008c00b834f01d100f600780338062007a001c08d0005008e011802d003d008e23c80330046012c21b40338046003c05b817b029900ae00c80ea804704cc007801901120772007c01900a2018c0158145001e012c01e80eb1b7644640428098801f05140078023003e0342015c033199200cc1db84790056014403191031522206c207840d059a035c6dd8199196900ce0288063006600fc025803d016204f48fd806c807f00ac00f803300f602c2015c05100c600cc01f802b23f601a4036813c80f74af403c406d88f244648bc904f196a062488f840f0b9e042c0dc406980a200fc340847903d500ae01f8051005602c2031c0510032018c03480eb07c21d2c3a085c921d2) (ReplayFast.packedGroup 4 0xd4856806d03e500260008019008e002c01e800925ba00aa004c001001a002400c8047001e14440f9400f801200342e380190122075400386870122171c04781d88017002c001c0010005003600c8001008e0024005817b000e011c026803d007e1104009803709e211d4016800f001a00aa007c04f09060afc02b82c100521cc4393872f00a61be437e8517045e01bc456806501160bc2005c0010032011c4a7802100710026000801900120054914804680130004466803b000700640bd804680030064003800900060004088804d002640640074009800e000c00081110045000e0038003003a00940aa80010022004c0a2810300521cc402e81d28007004c0a281550e8217242e6806a8003004c003904f00320514000801d0ad2000c005801b02aa04fc004400b8032051400e8569004a0f6406f800b003d007600380228017001c0a28155042e007405c806900160dcc44c401d894a089c0254001a09e00640a28001008a00749528060803f33a4030401d800e05548278019028a04fc00f85690036002602b8e7e8003015c00c8031209e00bc0018007003205540148727000237840214001800e014400c8155087200744fe8009000202548c44031a09e00640a2803100ae3a52018c0070ad2018c02d402f800e05140aa813f1cfa)) (q (ReplayFast.packedGroup 1 0xc002c0070012000400c8047009a002c002835d20be00d401d9283007e12940304005804e4e1c002802c8017000400c8047000e00ac02692290076) (ReplayFast.packedGroup 0 0x16400b80010006001400c804707ce255c7f281888007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43392 : (runProg 6 (evenMask 217) (s43392,get4 s43392 0) p43392).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4657 := (m.poolC true [47, 52] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h37 h46 h54 h58 h61 h63 h64 h69 h80 h84 h91 h94 h100 h104 h107 h116 h117 h127
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u37 := posOk (f:=f) (i:=37) ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mpr h37)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u101 := (R u37 Z1871 37)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u27 Z3031 27) 57) 63)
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
  have u5 := (R u37 (R u7 (R u1 Z207 1) 7) 37)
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
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s43392 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3727,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z762,Z5266,Z762,Z762⟩,⟨(R Z1603 u127 127),Z6052,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R Z2504 u80 80) u104 104),Z6855,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩⟩,⟨⟨Z284,Z4458,Z284,Z284⟩,⟨(R Z940 u20 20),Z5406,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u100 Z1797 100),(R Z6236 u80 80),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u126 Z2813 126),(R (R Z7080 u80 80) u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z436,Z4818,Z436,Z436⟩,⟨(R u7 Z1145 7),(R Z5634 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z6422,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z7444 u28 28) u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z593 u80 80),Z4968,(R Z593 u80 80),(R Z593 u80 80)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5826,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2274 107),(R Z6622 u116 116),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3382,(R (R Z7743 u28 28) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z782,Z5295,Z782,Z782⟩,⟨(R (R Z1658 u80 80) u94 94),Z6108,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨Z2564,Z6897,Z2564,Z2564⟩⟩,⟨⟨(R u7 Z306 7),Z4641,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5537,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u37 Z1876 37),(R Z6294 u80 80),(R u37 Z1876 37),(R u37 Z1876 37)⟩,⟨(R u63 Z2840 63),(R Z7178 u28 28),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z472,Z4852,Z472,Z472⟩,⟨Z1184,Z5712,Z1184,Z1184⟩,⟨Z2145,(R Z6476 u104 104),Z2145,Z2145⟩,⟨(R Z3123 u116 116),(R Z7465 u80 80),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z629,Z5014,Z629,Z629⟩,⟨(R u84 Z1431 84),(R Z5853 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u37 Z2310 37),(R Z6688 u104 104),(R u37 Z2310 37),(R u37 Z2310 37)⟩,⟨Z3441,(R Z7824 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4042,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z849 65),Z5346,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,(R Z6150 u104 104),Z1729,Z1729⟩,⟨Z2626,Z6923,Z2626,Z2626⟩⟩,⟨⟨Z334,Z4738,Z334,Z334⟩,⟨(R Z1070 u69 69),Z5570,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1968,(R Z6334 u80 80),Z1968,Z1968⟩,⟨Z2897,Z7204,Z2897,Z2897⟩⟩,⟨⟨Z490,Z4883,Z490,Z490⟩,⟨(R u84 Z1215 84),Z5745,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u107 Z2220 107),(R Z6526 u116 116),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z7538,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z657,Z5049,Z657,Z657⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5970 u80 80),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2390 126),Z6731,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3506⟩⟩,⟨⟨⟨Z141,Z4290,Z141,Z141⟩,⟨Z895,(R Z5378 u117 117),Z895,Z895⟩,⟨(R u100 Z1753 100),Z6192,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2665,(R Z6993 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z389 1),(R Z4780 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1108,Z5606,Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z6376,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2949 121),(R (R Z7297 u28 28) u80 80),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z555,Z4926,Z555,Z555⟩,⟨(R u57 Z1244 57),Z5776,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2240 107),(R Z6566 u28 28),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3324,Z7652,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z713 7),(R Z5231 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u63 Z1557 63),(R Z6010 u104 104),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u107 Z2434 107),(R Z6789 u80 80),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z770,Z5272,Z770,Z770⟩,⟨Z1614,(R Z6062 u28 28),Z1614,Z1614⟩,⟨(R u57 Z2509 57),Z6884,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z289,Z4546,Z289,Z289⟩,⟨(R u84 Z997 84),(R Z5412 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u107 Z1808 107),Z6252,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R Z2821 u117 117),Z7110,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z446,Z4823,Z446,Z446⟩,⟨(R u71 Z1158 71),(R Z5639 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2105 u43 43),Z6436,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u121 Z3046 121),(R (R Z7449 u28 28) u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z597 u80 80),Z4977,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨(R Z1336 u94 94),(R Z5832 u117 117),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u107 Z2278 107),(R Z6636 u104 104),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3388,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3974,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z814 1),Z5305,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6118,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6902 u80 80),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z4666,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1023,Z5546,Z1023,Z1023⟩,⟨(R u37 Z1885 37),(R Z6304 u80 80),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2857,Z7187,Z2857,Z2857⟩⟩,⟨⟨Z478,Z4860,Z478,Z478⟩,⟨Z1197,Z5726,Z1197,Z1197⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6488 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3197 126),(R (R Z7484 u80 80) u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z637,Z5019,Z637,Z637⟩,⟨(R u84 Z1435 84),(R Z5858 u117 117),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2334,Z6700,Z2334,Z2334⟩,⟨Z3469,(R (R Z7844 u104 104) u116 116),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4114,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z856 65),Z5350,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1735 u36 36),(R Z6162 u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2651,(R Z6937 u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z338 7),Z4746,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5578,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R (R Z1974 u101 101) u104 104),(R (R Z6344 u80 80) u116 116),(R (R Z1974 u101 101) u104 104),(R (R Z1974 u101 101) u104 104)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7227,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u27 Z499 27),Z4887,(R u27 Z499 27),(R u27 Z499 27)⟩,⟨(R u84 Z1221 84),Z5762,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2224 107),(R Z6534 u28 28),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨(R u126 Z3303 126),(R Z7578 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5195,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1485,Z5978,Z1485,Z1485⟩,⟨Z2401,(R Z6749 u80 80),Z2401,Z2401⟩,Z3524⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4302,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u84 Z902 84),Z5391,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1757,Z6200,Z1757,Z1757⟩,⟨Z2677,Z7002,Z2677,Z2677⟩⟩,⟨⟨(R u1 Z402 1),Z4786,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1123 u94 94),Z5612,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2023 71),Z6392,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2953 121),(R Z7306 u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z564,Z4935,Z564,Z564⟩,⟨(R u57 (R u27 Z1251 27) 57),Z5781,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2255,Z6586,Z2255,Z2255⟩,⟨Z3328,(R Z7687 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z720 7),Z5239,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u63 Z1562 63),Z6018,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2454,Z6795,Z2454,Z2454⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3793,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z774,Z5285,Z774,Z774⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6076,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2530,Z6888,Z2530,Z2530⟩⟩,⟨⟨Z293,Z4562,Z293,Z293⟩,⟨(R u84 Z1002 84),Z5513,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u100 Z1859 100),Z6264,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2828,(R Z7128 u28 28),Z2828,Z2828⟩⟩,⟨⟨Z456,Z4830,Z456,Z456⟩,⟨(R u71 Z1167 71),Z5644,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2119 121),Z6446,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R Z7453 u80 80),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨Z609,Z4985,Z609,Z609⟩,⟨(R Z1340 u94 94),(R Z5839 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u100 Z2282 100),(R Z6646 u116 116),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨Z3415,(R (R Z7768 u28 28) u116 116),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4006,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z823 1),Z5327,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z6128,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2608 u116 116),Z6908,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 Z322 71),Z4698,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1038,Z5561,Z1038,Z1038⟩,⟨(R u37 (R Z1895 u5 5) 37),(R (R Z6312 u28 28) u80 80),(R u37 (R Z1895 u5 5) 37),(R u37 (R Z1895 u5 5) 37)⟩,⟨(R Z2874 u117 117),(R Z7193 u80 80),(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z482,(R Z4864 u117 117),Z482,Z482⟩,⟨(R Z1205 u20 20),Z5732,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2180,Z6500,Z2180,Z2180⟩,⟨(R u126 Z3202 126),(R Z7491 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z646 u69 69),Z5037,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1439,Z5866,Z1439,Z1439⟩,⟨(R Z2346 u101 101),(R Z6710 u116 116),(R Z2346 u101 101),(R Z2346 u101 101)⟩,⟨Z3475,(R Z7851 u116 116),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4226,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z881,Z5368,Z881,Z881⟩,⟨(R u100 Z1741 100),Z6172,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2657,(R Z6945 u80 80),Z2657,Z2657⟩⟩,⟨⟨(R u7 Z342 7),Z4768,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1082,Z5584,Z1082,Z1082⟩,⟨(R u37 (R u7 Z1981 7) 37),Z6352,(R u37 (R u7 Z1981 7) 37),(R u37 (R u7 Z1981 7) 37)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7254 u28 28),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u107 Z532 107),Z4892,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨(R u84 Z1225 84),Z5766,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u107 Z2232 107),(R Z6544 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3315 u127 127),(R (R Z7592 u28 28) u104 104),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5201,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1496 u94 94),Z5988,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u63 Z2411 63),Z6760,(R u63 Z2411 63),(R u63 Z2411 63)⟩,Z3548⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),(R Z4405 u117 117),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z906 84),Z5397,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1787 u36 36) u43 43),(R Z6214 u104 104),(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R (R Z2691 u20 20) u36 36),(R Z7036 u116 116),(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z418 65),Z4792,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1128 u94 94),Z5625,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2044,Z6400,Z2044,Z2044⟩,⟨(R u121 Z2957 121),(R Z7402 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z576,Z4944,Z576,Z576⟩,⟨(R u121 Z1279 121),Z5817,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2264 u36 36) u43 43),(R Z6596 u116 116),(R (R Z2264 u36 36) u43 43),(R (R Z2264 u36 36) u43 43)⟩,⟨Z3355,(R Z7723 u104 104),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z742 71),(R Z5243 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u63 Z1569 63),Z6026,(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2472,(R Z6839 u28 28),Z2472,Z2472⟩,Z3668⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z778,Z5289,Z778,Z778⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z6094 u116 116),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u121 Z2547 121),Z6892,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R Z297 u69 69),Z4622,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1010 84),(R Z5517 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6284,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,⟨(R u63 Z2836 63),(R Z7173 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z462,(R Z4834 u117 117),Z462,Z462⟩,⟨(R u71 Z1174 71),Z5650,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),Z6460,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3118 u116 116),(R Z7458 u80 80),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z621 u5 5),Z5005,(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),Z5845,(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1363 27) u28 28) u59 59) u155 155)⟩,⟨Z2287,(R Z6680 u104 104),Z2287,Z2287⟩,⟨Z3425,Z7791,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4030,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z840 65),Z5341,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1706 u101 101),Z6138,(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨Z2613,(R Z6915 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z330 71),(R Z4714 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1049 u5 5),Z5566,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u37 Z1928 37),(R Z6322 u80 80),(R u37 Z1928 37),(R u37 Z1928 37)⟩,⟨Z2878,(R Z7199 u80 80),Z2878,Z2878⟩⟩,⟨⟨Z486,Z4877,Z486,Z486⟩,⟨(R u84 Z1209 84),Z5738,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2187,(R Z6514 u104 104),Z2187,Z2187⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z7522 u28 28),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R Z651 u69 69),Z5042,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1458,Z5960,Z1458,Z1458⟩,⟨(R u126 Z2382 126),Z6718,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3500⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4262,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z887 u20 20),Z5374,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u100 Z1749 100),Z6182,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2661 u116 116),Z6978,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4776,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5602,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u37 (R u7 Z1990 7) 37),(R Z6362 u28 28),(R u37 (R u7 Z1990 7) 37),(R u37 (R u7 Z1990 7) 37)⟩,⟨(R u57 Z2945 57),(R Z7267 u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z548,(R Z4899 u117 117),Z548,Z548⟩,⟨Z1232,Z5771,Z1232,Z1232⟩,⟨(R u107 Z2236 107),(R Z6556 u28 28),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3320,(R Z7596 u28 28),Z3320,Z3320⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5205,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1553,Z5996,Z1553,Z1553⟩,⟨(R u107 Z2428 107),(R Z6780 u80 80),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3632⟩⟩,⟨⟨⟨Z267,Z4437,Z267,Z267⟩,⟨Z910,Z5401,Z910,Z910⟩,⟨(R u100 Z1792 100),(R Z6226 u116 116),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u37 Z2738 37),Z7059,(R u37 Z2738 37),(R u37 Z2738 37)⟩⟩,⟨⟨(R u65 Z427 65),Z4796,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1137 7),Z5629,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2053 u36 36),(R Z6410 u28 28),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u121 Z2961 121),(R Z7416 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z586,(R Z4948 u117 117),Z586,Z586⟩,⟨Z1296,Z5821,Z1296,Z1296⟩,⟨(R u107 (R u100 Z2270 100) 107),Z6604,(R u107 (R u100 Z2270 100) 107),(R u107 (R u100 Z2270 100) 107)⟩,⟨Z3373,(R (R Z7736 u28 28) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z749 71),Z5261,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1582,Z6036,Z1582,Z1582⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z6845 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3729,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z764,Z5269,Z764,Z764⟩,⟨(R (R Z1604 u91 91) u127 127),Z6056,(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R (R Z2505 u80 80) u104 104),(R Z6879 u116 116),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩⟩,⟨⟨Z285,Z4462,Z285,Z285⟩,⟨(R u84 Z947 84),(R Z5408 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u107 (R u100 Z1799 100) 107),Z6240,(R u107 (R u100 Z1799 100) 107),(R u107 (R u100 Z1799 100) 107)⟩,⟨(R u126 Z2815 126),Z7087,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z440,Z4819,Z440,Z440⟩,⟨(R u7 Z1146 7),Z5635,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2091 57),Z6424,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7445 u28 28) u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z594 u80 80),Z4971,(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1316,(R Z5828 u117 117),Z1316,Z1316⟩,⟨(R u107 Z2275 107),Z6626,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3384,(R (R Z7746 u28 28) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3854,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z783,Z5296,Z783,Z783⟩,⟨Z1659,(R Z6112 u80 80),Z1659,Z1659⟩,⟨Z2576,Z6898,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z314 7),Z4642,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5538 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u37 Z1877 37),(R Z6296 u80 80),(R u37 Z1877 37),(R u37 Z1877 37)⟩,⟨(R u63 Z2842 63),Z7179,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨Z473,Z4853,Z473,Z473⟩,⟨Z1186,(R Z5713 u117 117),Z1186,Z1186⟩,⟨Z2151,Z6480,Z2151,Z2151⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7469 u80 80) u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z631,Z5015,Z631,Z631⟩,⟨Z1432,Z5854,Z1432,Z1432⟩,⟨(R u37 Z2313 37),Z6690,(R u37 Z2313 37),(R u37 Z2313 37)⟩,⟨Z3443,(R Z7826 u104 104),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4057,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u65 Z851 65),Z5347,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1730,(R Z6152 u104 104),Z1730,Z1730⟩,⟨Z2632,(R Z6927 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z335 7),Z4741,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5573 u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨Z1969,(R Z6338 u80 80),Z1969,Z1969⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7211,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z491,Z4884,Z491,Z491⟩,⟨Z1217,(R Z5748 u117 117),Z1217,Z1217⟩,⟨(R u107 Z2221 107),(R Z6528 u116 116),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R Z7566 u116 116),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z663,(R Z5051 u117 117),Z663,Z663⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5972 u80 80),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2391 126),(R Z6733 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3517⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4294,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z897,Z5379,Z897,Z897⟩,⟨(R u100 Z1754 100),(R Z6194 u28 28),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2667,(R (R Z6996 u28 28) u104 104),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z392 1),Z4781,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1112,Z5609,Z1112,Z1112⟩,⟨(R u7 Z1997 7),(R Z6382 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2950 121),(R Z7298 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z557,Z4927,Z557,Z557⟩,⟨(R u57 Z1245 57),Z5777,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2241 107),(R Z6568 u28 28),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3325,Z7653,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z714 7),Z5233,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u27 Z1558 27),(R Z6012 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u107 Z2438 107),(R (R Z6791 u80 80) u116 116),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z771,(R Z5273 u117 117),Z771,Z771⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z6068,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R u57 Z2512 57),Z6885,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z290,Z4557,Z290,Z290⟩,⟨(R u84 Z998 84),(R Z5413 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u100 Z1846 100),(R Z6256 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2825,(R Z7113 u104 104),Z2825,Z2825⟩⟩,⟨⟨Z450,Z4824,Z450,Z450⟩,⟨(R u71 Z1161 71),Z5640,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6440,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7450 u28 28) u80 80),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z598 u80 80),Z4981,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨(R Z1337 u94 94),(R Z5833 u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u100 Z2279 100),Z6638,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3390,(R (R Z7762 u28 28) u104 104),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3982,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u1 Z817 1),(R Z5307 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6120,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6903,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z319 71),Z4674,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1027,Z5548,Z1027,Z1027⟩,⟨(R u37 Z1888 37),(R Z6306 u80 80),(R u37 Z1888 37),(R u37 Z1888 37)⟩,⟨Z2858,(R Z7188 u80 80),Z2858,Z2858⟩⟩,⟨⟨Z479,Z4861,Z479,Z479⟩,⟨Z1198,Z5727,Z1198,Z1198⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6492,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3198 126),(R Z7485 u80 80),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z638,Z5033,Z638,Z638⟩,⟨Z1436,Z5860,Z1436,Z1436⟩,⟨(R Z2342 u101 101),(R Z6702 u116 116),(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3470,(R Z7845 u104 104),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4210,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z859,Z5363,Z859,Z859⟩,⟨(R Z1736 u36 36),(R Z6164 u116 116),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2652,(R Z6939 u80 80),Z2652,Z2652⟩⟩,⟨⟨(R u7 Z339 7),(R Z4747 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1076,Z5579,Z1076,Z1076⟩,⟨(R Z1975 u101 101),(R Z6346 u80 80),(R Z1975 u101 101),(R Z1975 u101 101)⟩,⟨Z2908,(R Z7248 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R Z515 u43 43),Z4889,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1222,Z5763,Z1222,Z1222⟩,⟨(R u107 Z2225 107),(R Z6536 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨(R u126 Z3304 126),(R Z7588 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5197,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1487,Z5980,Z1487,Z1487⟩,⟨Z2403,Z6750,Z2403,Z2403⟩,Z3545⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4305,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u84 Z903 84),(R Z5393 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1758,Z6202,Z1758,Z1758⟩,⟨(R Z2688 u20 20),Z7008,(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u1 Z404 1),Z4788,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R Z1124 u94 94),(R Z5613 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2024 u101 101) u104 104),(R Z6394 u116 116),(R (R Z2024 u101 101) u104 104),(R (R Z2024 u101 101) u104 104)⟩,⟨(R u121 Z2954 121),(R Z7322 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R (R Z570 u28 28) u140 140),Z4939,(R (R Z570 u28 28) u140 140),(R (R Z570 u28 28) u140 140)⟩,⟨(R u121 Z1268 121),(R Z5783 u117 117),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2258,Z6588,Z2258,Z2258⟩,⟨Z3351,(R Z7688 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z722 7),Z5240,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u63 Z1563 63),Z6020,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨Z2459,Z6802,Z2459,Z2459⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3794,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z775,Z5286,Z775,Z775⟩,⟨Z1637,(R Z6084 u104 104),Z1637,Z1637⟩,⟨(R u121 Z2535 121),Z6889,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z294 u69 69),Z4577,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z1004 84),Z5514,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z6268,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,⟨(R u63 Z2830 63),(R Z7130 u28 28),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z457,Z4831,Z457,Z457⟩,⟨(R u71 Z1169 71),Z5645,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6448,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R Z7454 u80 80),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨Z615,Z4986,Z615,Z615⟩,⟨(R u27 Z1352 27),Z5840,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R u100 Z2283 100),Z6650,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨Z3417,Z7775,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4010,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z825 1),Z5333,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1695 65),(R Z6130 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2610 u116 116),Z6909,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u71 Z327 71),Z4702,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1044 u5 5),(R Z5562 u117 117),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u37 (R Z1897 u5 5) 37),(R Z6314 u80 80),(R u37 (R Z1897 u5 5) 37),(R u37 (R Z1897 u5 5) 37)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7195 u80 80),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z483,Z4865,Z483,Z483⟩,⟨Z1206,Z5733,Z1206,Z1206⟩,⟨Z2183,Z6502,Z2183,Z2183⟩,⟨(R u126 Z3204 126),Z7508,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z647 u69 69),(R Z5038 u117 117),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u84 Z1440 84),(R Z5869 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R Z2347 u101 101),(R Z6712 u116 116),(R Z2347 u101 101),(R Z2347 u101 101)⟩,Z3488⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4234,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z882,(R Z5369 u117 117),Z882,Z882⟩,⟨Z1743,(R Z6174 u80 80),Z1743,Z1743⟩,⟨Z2658,Z6950,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z343 7),Z4771,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1088,Z5598,Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z6356,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2928 u104 104),(R (R Z7255 u28 28) u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R Z540 u91 91),Z4895,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u84 Z1226 84),Z5768,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u107 Z2233 107),(R (R Z6550 u28 28) u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3317,(R Z7593 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5202,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1497 u94 94),(R Z5990 u28 28),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u63 Z2415 63),(R Z6762 u116 116),(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3550⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z4413,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨Z907,Z5398,Z907,Z907⟩,⟨(R Z1788 u36 36),(R Z6216 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7038 u80 80),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z421 65),Z4793,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1129,Z5626,Z1129,Z1129⟩,⟨Z2046,Z6404,Z2046,Z2046⟩,⟨(R u121 Z2958 121),(R Z7407 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z580,Z4945,Z580,Z580⟩,⟨(R u121 Z1280 121),Z5818,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2266 u36 36) u43 43),Z6598,(R (R Z2266 u36 36) u43 43),(R (R Z2266 u36 36) u43 43)⟩,⟨Z3357,(R (R Z7725 u104 104) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z745 71),Z5244,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u63 (R u27 Z1571 27) 63),Z6028,(R u63 (R u27 Z1571 27) 63),(R u63 (R u27 Z1571 27) 63)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R Z6841 u28 28),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3821,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z779,Z5290,Z779,Z779⟩,⟨(R Z1654 u94 94),Z6100,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2548 121),Z6893,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z298 u69 69),Z4630,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 Z1013 84),Z5518,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),(R Z6286 u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,⟨Z2837,Z7175,Z2837,Z2837⟩⟩,⟨⟨Z467,Z4835,Z467,Z467⟩,⟨(R u71 Z1175 71),Z5709,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),Z6464,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R Z3119 u116 116),(R (R Z7459 u80 80) u116 116),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z623 u5 5),Z5007,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R Z5847 u117 117),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1364 27) u28 28) u59 59) u155 155)⟩,⟨(R u100 Z2288 100),(R (R Z6682 u104 104) u116 116),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3427,(R Z7792 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4034 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z843 65),Z5342,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1712,Z6140,Z1712,Z1712⟩,⟨Z2619,Z6916,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z331 71),Z4722,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1051,Z5567,Z1051,Z1051⟩,⟨(R u37 Z1931 37),(R Z6324 u80 80),(R u37 Z1931 37),(R u37 Z1931 37)⟩,⟨Z2884,(R (R Z7200 u80 80) u116 116),Z2884,Z2884⟩⟩,⟨⟨Z487,(R Z4879 u117 117),Z487,Z487⟩,⟨Z1210,Z5740,Z1210,Z1210⟩,⟨Z2188,(R Z6516 u104 104),Z2188,Z2188⟩,⟨(R u63 Z3231 63),(R (R Z7526 u28 28) u104 104),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z652,Z5044,Z652,Z652⟩,⟨Z1459,Z5962,Z1459,Z1459⟩,⟨(R u126 Z2384 126),Z6719,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3501⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4274,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z891 84),Z5375,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1750 100),Z6184,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2662 u116 116),Z6983,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u71 Z366 71),Z4777,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5603,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u37 (R u7 Z1992 7) 37),(R Z6364 u28 28),(R u37 (R u7 Z1992 7) 37),(R u37 (R u7 Z1992 7) 37)⟩,⟨(R u57 Z2946 57),(R Z7288 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z550,Z4901,Z550,Z550⟩,⟨Z1235,Z5772,Z1235,Z1235⟩,⟨(R u107 Z2237 107),(R Z6558 u28 28),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3321,Z7604,Z3321,Z3321⟩⟩,⟨⟨Z705,Z5206,Z705,Z705⟩,⟨(R u27 Z1554 27),Z5998,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2429,(R (R Z6783 u28 28) u80 80),Z2429,Z2429⟩,Z3635⟩⟩,⟨⟨⟨(R Z268 u5 5),Z4442,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z915,Z5403,Z915,Z915⟩,⟨(R u107 (R u100 Z1793 100) 107),(R Z6228 u116 116),(R u107 (R u100 Z1793 100) 107),(R u107 (R u100 Z1793 100) 107)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7072 u28 28) u80 80),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z428 65),Z4797,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1139 7),Z5630,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2054,(R Z6412 u28 28),Z2054,Z2054⟩,⟨(R u121 Z2962 121),(R (R Z7418 u80 80) u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z587,Z4949,Z587,Z587⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5823,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2271 107),(R Z6610 u104 104),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3375,(R Z7737 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z751 71),Z5262,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1600 u91 91),Z6040,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2501 u104 104),(R (R Z6846 u28 28) u116 116),(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3732,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z765,Z5270,Z765,Z765⟩,⟨(R (R Z1605 u91 91) u127 127),Z6058,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2506 u80 80) u104 104),Z6880,(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩⟩,⟨⟨Z287,Z4514,Z287,Z287⟩,⟨(R u84 Z950 84),Z5409,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1803,Z6244,Z1803,Z1803⟩,⟨(R u126 Z2816 126),(R Z7090 u104 104),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z443,Z4820,Z443,Z443⟩,⟨(R u7 Z1148 7),Z5636,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2093 57),(R Z6432 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7446 u28 28) u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z595 u80 80),Z4972,(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1322,Z5829,Z1322,Z1322⟩,⟨(R u107 (R u100 Z2276 100) 107),Z6628,(R u107 (R u100 Z2276 100) 107),(R u107 (R u100 Z2276 100) 107)⟩,⟨Z3385,(R (R Z7749 u28 28) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3866,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z784,(R Z5299 u117 117),Z784,Z784⟩,⟨(R u1 Z1663 1),Z6114,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6899 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4657 u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5540,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u37 Z1879 37),(R Z6298 u80 80),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u63 Z2843 63),Z7180,(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨Z476,Z4856,Z476,Z476⟩,⟨Z1191,Z5714,Z1191,Z1191⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6484,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R (R (R Z7481 u80 80) u104 104) u116 116),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z632,Z5016,Z632,Z632⟩,⟨Z1433,Z5855,Z1433,Z1433⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6694 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3445,Z7831,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4058,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z853 65),(R Z5348 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1732,Z6154,Z1732,Z1732⟩,⟨(R (R Z2634 u59 59) u179 179),(R Z6934 u80 80),(R (R Z2634 u59 59) u179 179),(R (R Z2634 u59 59) u179 179)⟩⟩,⟨⟨(R u7 Z336 7),Z4744,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5575,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R (R Z1971 u101 101) u104 104),(R Z6340 u80 80),(R (R Z1971 u101 101) u104 104),(R (R Z1971 u101 101) u104 104)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7217 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z492,(R Z4885 u117 117),Z492,Z492⟩,⟨(R u84 Z1219 84),Z5750,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2222 107),Z6530,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3301 126),(R Z7568 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5052 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5974,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u126 Z2393 126),(R Z6738 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3519⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4297 u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z899,Z5380,Z899,Z899⟩,⟨Z1755,(R Z6196 u28 28),Z1755,Z1755⟩,⟨Z2668,(R (R Z6999 u28 28) u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z396 1),Z4782,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1114,Z5610,Z1114,Z1114⟩,⟨(R u71 Z2021 71),(R Z6384 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2951 121),(R (R Z7302 u80 80) u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z559,Z4930,Z559,Z559⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5779 u117 117),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2242,Z6576,Z2242,Z2242⟩,⟨Z3326,Z7659,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z716 7),Z5236,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u27 Z1559 27),Z6014,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u107 Z2440 107),(R Z6792 u80 80),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z772,Z5274,Z772,Z772⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6072,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2518 57),(R Z6886 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z291,Z4558,Z291,Z291⟩,⟨(R u84 Z999 84),Z5415,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u100 Z1848 100),Z6258,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2826,Z7120,Z2826,Z2826⟩⟩,⟨⟨Z452,Z4827,Z452,Z452⟩,⟨(R u71 Z1163 71),Z5641,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2115 121),(R Z6442 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z599,Z4983,Z599,Z599⟩,⟨Z1338,Z5835,Z1338,Z1338⟩,⟨Z2280,Z6642,Z2280,Z2280⟩,⟨Z3412,(R (R Z7764 u28 28) u116 116),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3986,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u1 Z819 1),(R Z5308 u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6124,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2605,Z6905,Z2605,Z2605⟩⟩,⟨⟨(R u71 Z320 71),Z4682,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1030,Z5549,Z1030,Z1030⟩,⟨(R u37 (R Z1893 u5 5) 37),(R Z6308 u80 80),(R u37 (R Z1893 u5 5) 37),(R u37 (R Z1893 u5 5) 37)⟩,⟨(R (R Z2872 u117 117) u127 127),(R Z7189 u80 80),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z480,Z4862,Z480,Z480⟩,⟨Z1202,(R Z5728 u117 117),Z1202,Z1202⟩,⟨Z2171,(R Z6494 u28 28),Z2171,Z2171⟩,⟨(R u126 Z3200 126),(R (R Z7486 u80 80) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z641,Z5034,Z641,Z641⟩,⟨(R u84 Z1437 84),(R Z5863 u117 117),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2344,(R Z6704 u116 116),Z2344,Z2344⟩,⟨Z3471,(R (R Z7846 u104 104) u116 116),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4214,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z864,Z5365,Z864,Z864⟩,⟨(R u100 Z1739 100),Z6166,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2655,(R (R Z6941 u80 80) u104 104),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z340 7),Z4748,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1077,(R Z5581 u117 117),Z1077,Z1077⟩,⟨(R Z1976 u104 104),(R Z6348 u80 80),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R Z2925 u104 104) u116 116),(R (R Z7252 u28 28) u104 104),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4890 u117 117),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1223,(R Z5764 u117 117),Z1223,Z1223⟩,⟨(R u107 Z2226 107),(R Z6538 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3305 126),(R Z7589 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z683,Z5198,Z683,Z683⟩,⟨Z1490,Z5984,Z1490,Z1490⟩,⟨(R u63 Z2404 63),(R Z6754 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3546⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z4306,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R u84 Z904 84),Z5394,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1763,Z6206,Z1763,Z1763⟩,⟨(R (R Z2689 u20 20) u36 36),Z7018,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u1 Z405 1),Z4789,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1126 u94 94),Z5614,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2033,(R Z6396 u116 116),Z2033,Z2033⟩,⟨(R u121 Z2955 121),Z7379,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z574,Z4941,Z574,Z574⟩,⟨(R u121 Z1270 121),(R Z5784 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2261,Z6592,Z2261,Z2261⟩,⟨Z3352,(R (R Z7692 u28 28) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z723 7),Z5241,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u27 Z1564 27),(R Z6022 u116 116),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2461,(R Z6808 u28 28),Z2461,Z2461⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3795,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z776,Z5287,Z776,Z776⟩,⟨Z1641,Z6086,Z1641,Z1641⟩,⟨(R u121 Z2541 121),Z6890,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z295 u69 69),Z4578,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z1007 84),Z5515,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z6276 u104 104),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2831,Z7141,Z2831,Z2831⟩⟩,⟨⟨Z459,Z4832,Z459,Z459⟩,⟨(R u71 Z1171 71),(R Z5647 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6452,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R Z7456 u80 80) u104 104),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188)⟩⟩,⟨⟨Z618,(R Z4987 u117 117),Z618,Z618⟩,⟨(R u27 Z1353 27),Z5841,(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨(R u100 Z2285 100),Z6652,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3422,(R Z7787 u104 104),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4022,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z828 1),(R Z5336 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1700 65),(R Z6132 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2611,Z6910,Z2611,Z2611⟩⟩,⟨⟨(R u71 Z328 71),(R Z4709 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1046 u5 5),Z5563,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨Z1924,(R Z6316 u80 80),Z1924,Z1924⟩,⟨(R Z2876 u127 127),(R (R Z7197 u80 80) u104 104),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z484,Z4866,Z484,Z484⟩,⟨(R Z1207 u20 20),(R Z5734 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2185,Z6506,Z2185,Z2185⟩,⟨(R u126 Z3205 126),Z7513,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R Z649 u69 69),Z5039,(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1443 u91 91),Z5956,(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R u126 Z2377 126),Z6713,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3489⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4245,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z884,Z5370,Z884,Z884⟩,⟨Z1744,(R Z6176 u80 80),Z1744,Z1744⟩,⟨Z2659,Z6955,Z2659,Z2659⟩⟩,⟨⟨(R u7 Z344 7),Z4773,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5600,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1986 7),Z6358,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7260 u104 104),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨Z546,Z4896,Z546,Z546⟩,⟨(R u84 Z1227 84),Z5769,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u107 Z2234 107),(R (R Z6552 u28 28) u104 104),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3318,(R Z7594 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5203,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1498 u94 94),(R Z5992 u28 28),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u63 Z2417 63),Z6763,(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3551⟩⟩,⟨⟨⟨Z247,Z4414,Z247,Z247⟩,⟨Z908,(R Z5399 u117 117),Z908,Z908⟩,⟨(R (R Z1790 u36 36) u43 43),Z6218,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R u37 Z2731 37),(R Z7043 u28 28),(R u37 Z2731 37),(R u37 Z2731 37)⟩⟩,⟨⟨(R u65 Z422 65),Z4794,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1132 7),Z5627,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2050,Z6406,Z2050,Z2050⟩,⟨(R u121 Z2959 121),(R (R Z7409 u80 80) u116 116),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z581,Z4946,Z581,Z581⟩,⟨(R Z1282 u91 91),(R Z5819 u117 117),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2267 u36 36) u43 43),Z6600,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨Z3359,(R Z7728 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z746 71),Z5245,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u63 (R u27 Z1572 27) 63),Z6030,(R u63 (R u27 Z1572 27) 63),(R u63 (R u27 Z1572 27) 63)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z6843 u28 28) u104 104),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z780,Z5293,Z780,Z780⟩,⟨(R (R Z1655 u80 80) u94 94),Z6102,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R Z2556 u117 117),Z6894,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4633 u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u84 Z1017 84),Z5519,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z6288 u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,⟨Z2838,Z7176,Z2838,Z2838⟩⟩,⟨⟨Z469,Z4836,Z469,Z469⟩,⟨Z1177,Z5710,Z1177,Z1177⟩,⟨Z2136,Z6468,Z2136,Z2136⟩,⟨Z3120,(R Z7460 u80 80),Z3120,Z3120⟩⟩,⟨⟨(R Z625 u5 5),Z5010,(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R Z5848 u117 117),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1365 27) u28 28) u59 59) u155 155)⟩,⟨Z2295,(R (R Z6684 u104 104) u116 116),Z2295,Z2295⟩,⟨Z3428,Z7812,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4038,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z845 65),Z5344,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1717,Z6142,Z1717,Z1717⟩,⟨Z2620,(R Z6917 u80 80),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z332 71),Z4734,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1054,(R Z5568 u117 117),Z1054,Z1054⟩,⟨Z1937,(R (R Z6330 u80 80) u104 104),Z1937,Z1937⟩,⟨Z2885,(R Z7201 u80 80),Z2885,Z2885⟩⟩,⟨⟨Z488,Z4880,Z488,Z488⟩,⟨Z1212,Z5741,Z1212,Z1212⟩,⟨(R u107 Z2217 107),Z6518,(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R Z7529 u28 28) u116 116),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z653,Z5045,Z653,Z653⟩,⟨Z1461,Z5964,Z1461,Z1461⟩,⟨(R u126 Z2386 126),Z6720,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3503⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4281,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z892 84),Z5376,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1751 100),Z6188,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2663 u116 116),Z6988,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4778,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1103,(R Z5604 u117 117),Z1103,Z1103⟩,⟨(R u37 (R u7 Z1993 7) 37),Z6368,(R u37 (R u7 Z1993 7) 37),(R u37 (R u7 Z1993 7) 37)⟩,⟨(R u57 Z2947 57),Z7289,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z551,Z4921,Z551,Z551⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5774,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u107 Z2238 107),(R Z6560 u28 28),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3322,Z7639,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z707 7),Z5222,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1555,Z6002,Z1555,Z1555⟩,⟨Z2431,(R Z6784 u80 80),Z2431,Z2431⟩,Z3637⟩⟩,⟨⟨⟨(R Z269 u5 5),Z4450,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z917,(R Z5404 u117 117),Z917,Z917⟩,⟨(R u100 Z1794 100),Z6230,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u126 Z2809 126),(R Z7073 u80 80),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4813,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1141 7),Z5632,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2055 u36 36),Z6414,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u121 Z2963 121),(R Z7419 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z588,Z4950,Z588,Z588⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5824 u117 117),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2272 107),Z6614,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3376,(R (R Z7739 u28 28) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z754 u80 80),Z5263,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R (R Z1601 u91 91) u127 127),(R Z6044 u80 80),(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z6847 u28 28),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3753,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z768,Z5271,Z768,Z768⟩,⟨Z1606,Z6060,Z1606,Z1606⟩,⟨Z2507,(R Z6883 u116 116),Z2507,Z2507⟩⟩,⟨⟨Z288,Z4526,Z288,Z288⟩,⟨(R Z969 u91 91),Z5410,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u107 Z1805 107),Z6248,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u126 Z2818 126),(R Z7097 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z444,(R Z4822 u117 117),Z444,Z444⟩,⟨(R u7 Z1149 7),Z5638,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2100 57),Z6434,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R (R Z7448 u28 28) u80 80) u104 104),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z596,(R Z4975 u117 117),Z596,Z596⟩,⟨Z1328,Z5830,Z1328,Z1328⟩,⟨(R u107 (R u100 Z2277 100) 107),(R Z6634 u104 104),(R u107 (R u100 Z2277 100) 107),(R u107 (R u100 Z2277 100) 107)⟩,⟨Z3386,(R Z7753 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨Z811,Z5301,Z811,Z811⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6116,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6900,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4658 u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5545,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u37 Z1883 37),(R Z6300 u80 80),(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2848,(R Z7186 u116 116),Z2848,Z2848⟩⟩,⟨⟨Z477,Z4857,Z477,Z477⟩,⟨Z1196,Z5715,Z1196,Z1196⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6486 u116 116),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨(R u126 Z3195 126),(R (R Z7482 u80 80) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z635,Z5018,Z635,Z635⟩,⟨(R u84 Z1434 84),(R Z5857 u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2325,Z6698,Z2325,Z2325⟩,⟨Z3446,(R Z7832 u116 116),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4082,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z854 65),Z5349,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1734 u36 36),Z6160,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2635 u59 59) u179 179),(R (R Z6936 u28 28) u80 80),(R (R Z2635 u59 59) u179 179),(R (R Z2635 u59 59) u179 179)⟩⟩,⟨⟨(R u7 Z337 7),Z4745,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z5577 u117 117),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R Z1972 u101 101) u104 104),(R (R Z6342 u80 80) u116 116),(R (R Z1972 u101 101) u104 104),(R (R Z1972 u101 101) u104 104)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7225 u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z493,Z4886,Z493,Z493⟩,⟨(R u84 Z1220 84),Z5761,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2223 107),Z6532,(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 Z3302 126),Z7574,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5054,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1484,Z5976,Z1484,Z1484⟩,⟨(R u126 Z2394 126),Z6744,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3521⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4298 u117 117),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z901 84),Z5390,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1756,Z6198,Z1756,Z1756⟩,⟨Z2671,Z7001,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z398 1),Z4785,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1118,Z5611,Z1118,Z1118⟩,⟨(R u71 Z2022 71),Z6386,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2952 121),(R Z7304 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z561,(R Z4933 u117 117),Z561,Z561⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5780,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2254,(R Z6584 u104 104),Z2254,Z2254⟩,⟨Z3327,(R (R Z7680 u104 104) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z719 7),Z5237,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u63 (R u27 Z1560 27) 63),Z6016,(R u63 (R u27 Z1560 27) 63),(R u63 (R u27 Z1560 27) 63)⟩,⟨(R Z2451 u127 127),Z6794,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3773,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z773,Z5275,Z773,Z773⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6074,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2525 57),Z6887,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨Z292,Z4561,Z292,Z292⟩,⟨(R u84 Z1001 84),Z5511,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u100 Z1853 100),Z6260,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u63 Z2827 63),(R Z7123 u104 104),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z453,Z4828,Z453,Z453⟩,⟨(R u71 Z1165 71),(R Z5643 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2117 121),(R Z6444 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,(R (R Z7452 u28 28) u80 80),Z3071,Z3071⟩⟩,⟨⟨Z606,Z4984,Z606,Z606⟩,⟨(R Z1339 u94 94),Z5838,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2281,Z6644,Z2281,Z2281⟩,⟨Z3413,(R Z7765 u28 28),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3997,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z821 1),Z5310,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1689 65),Z6126,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2607 u116 116),Z6906,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4686,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1032,Z5559,Z1032,Z1032⟩,⟨(R u37 (R Z1894 u5 5) 37),(R (R Z6310 u28 28) u80 80),(R u37 (R Z1894 u5 5) 37),(R u37 (R Z1894 u5 5) 37)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7192 u28 28) u80 80),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z481,Z4863,Z481,Z481⟩,⟨(R Z1203 u20 20),Z5730,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2177,(R Z6496 u28 28),Z2177,Z2177⟩,⟨(R u126 Z3201 126),(R (R Z7488 u80 80) u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z644,Z5036,Z644,Z644⟩,⟨(R u84 Z1438 84),(R Z5864 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2345 u101 101),Z6708,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3472,(R Z7849 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z88,Z4221,Z88,Z88⟩,⟨Z869,Z5366,Z869,Z869⟩,⟨(R u100 Z1740 100),Z6168,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2656,(R (R Z6944 u80 80) u116 116),Z2656,Z2656⟩⟩,⟨⟨(R u7 Z341 7),Z4749,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1079,(R Z5582 u117 117),Z1079,Z1079⟩,⟨Z1977,Z6350,Z1977,Z1977⟩,⟨(R Z2926 u116 116),(R Z7253 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u107 Z526 107),Z4891,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1224,Z5765,Z1224,Z1224⟩,⟨(R u107 Z2228 107),(R Z6542 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3306 126),(R Z7590 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z685,Z5200,Z685,Z685⟩,⟨(R Z1495 u94 94),Z5986,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 Z2409 63),Z6755,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3547⟩⟩,⟨⟨⟨(R u100 Z185 100),Z4390,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u84 Z905 84),Z5395,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1765,Z6208,Z1765,Z1765⟩,⟨(R (R Z2690 u20 20) u36 36),(R (R Z7029 u104 104) u116 116),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z415 65),Z4791,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1127 u94 94),Z5615,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2038,Z6398,Z2038,Z2038⟩,⟨(R u121 Z2956 121),(R (R Z7401 u28 28) u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z575,Z4942,Z575,Z575⟩,⟨(R u121 Z1271 121),Z5786,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2263 u36 36) u43 43),(R Z6594 u116 116),(R (R Z2263 u36 36) u43 43),(R (R Z2263 u36 36) u43 43)⟩,⟨Z3353,(R Z7696 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z725 7),Z5242,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u63 (R u27 Z1566 27) 63),(R Z6024 u116 116),(R u63 (R u27 Z1566 27) 63),(R u63 (R u27 Z1566 27) 63)⟩,⟨Z2463,Z6818,Z2463,Z2463⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3799,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z777,(R Z5288 u117 117),Z777,Z777⟩,⟨Z1650,Z6092,Z1650,Z1650⟩,⟨(R u121 Z2542 121),(R Z6891 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R Z296 u69 69),Z4582,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1008 84),Z5516,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z6280,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u63 Z2833 63),Z7169,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨Z460,Z4833,Z460,Z460⟩,⟨(R u71 Z1172 71),(R Z5648 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6456 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7457 u80 80),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z620 u5 5),Z4989,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u27 Z1358 27),Z5844,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R u100 Z2286 100),(R Z6674 u104 104),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨Z3424,(R Z7788 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4026,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z830 1),Z5338,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1701 65),Z6136,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2612 u116 116),(R Z6912 u104 104),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4713 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1047 u5 5),Z5564,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R u37 Z1925 37),(R Z6318 u80 80),(R u37 Z1925 37),(R u37 Z1925 37)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7198 u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z485,Z4876,Z485,Z485⟩,⟨(R Z1208 u20 20),Z5736,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2186,Z6508,Z2186,Z2186⟩,⟨(R u126 Z3207 126),Z7518,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z650 u69 69),Z5040,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1447,Z5958,Z1447,Z1447⟩,⟨(R u126 Z2380 126),Z6717,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3498⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4246,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z885 u20 20),Z5371,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1746,Z6180,Z1746,Z1746⟩,⟨(R Z2660 u116 116),(R Z6961 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4774,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5601,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1987 7),Z6360,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2930 u104 104) u116 116),Z7261,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨Z547,(R Z4898 u117 117),Z547,Z547⟩,⟨Z1228,(R Z5770 u117 117),Z1228,Z1228⟩,⟨(R u107 Z2235 107),(R Z6554 u28 28),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3319,(R (R Z7595 u28 28) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R Z703 u94 94),(R Z5204 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1499,Z5994,Z1499,Z1499⟩,⟨(R Z2423 u43 43),(R Z6779 u80 80),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3613⟩⟩,⟨⟨⟨Z263,Z4430,Z263,Z263⟩,⟨Z909,Z5400,Z909,Z909⟩,⟨(R Z1791 u43 43),Z6224,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u37 Z2735 37),Z7049,(R u37 Z2735 37),(R u37 Z2735 37)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4795 u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1135 7),(R Z5628 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2052 u36 36),Z6408,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u121 Z2960 121),(R (R Z7413 u28 28) u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z582,Z4947,Z582,Z582⟩,⟨Z1288,Z5820,Z1288,Z1288⟩,⟨(R u107 Z2269 107),Z6602,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3372,Z7729,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z748 71),Z5258,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1581,Z6032,Z1581,Z1581⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z6844 u28 28),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3824,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z781,(R Z5294 u117 117),Z781,Z781⟩,⟨(R (R Z1656 u80 80) u94 94),Z6104,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2560,(R Z6896 u104 104),Z2560,Z2560⟩⟩,⟨⟨(R u7 Z304 7),Z4638,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5534,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u37 Z1874 37),Z6292,(R u37 Z1874 37),(R u37 Z1874 37)⟩,⟨(R u63 Z2839 63),Z7177,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z470,Z4849,Z470,Z470⟩,⟨Z1182,Z5711,Z1182,Z1182⟩,⟨Z2140,(R Z6474 u104 104),Z2140,Z2140⟩,⟨(R Z3121 u116 116),(R Z7464 u80 80),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z628,Z5013,Z628,Z628⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),Z5850,(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155),(R (R (R (R u27 Z1366 27) u28 28) u59 59) u155 155)⟩,⟨(R u37 Z2306 37),(R Z6686 u104 104),(R u37 Z2306 37),(R u37 Z2306 37)⟩,⟨Z3430,(R Z7817 u116 116),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4041,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z847 65),Z5345,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1720,Z6144,Z1720,Z1720⟩,⟨Z2623,(R Z6922 u28 28),Z2623,Z2623⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4735,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1060,Z5569,Z1060,Z1060⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R Z6332 u80 80) u104 104),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨Z2888,Z7203,Z2888,Z2888⟩⟩,⟨⟨Z489,Z4881,Z489,Z489⟩,⟨(R u84 Z1213 84),Z5744,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u107 Z2219 107),Z6524,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z7531,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z654,Z5048,Z654,Z654⟩,⟨Z1464,Z5968,Z1464,Z1464⟩,⟨(R u126 Z2388 126),(R Z6721 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3505⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4286,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z894 84),Z5377,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 Z1752 100),Z6190,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2664 u116 116),(R Z6992 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z387,Z4779,Z387,Z387⟩,⟨Z1105,Z5605,Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z6374,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R Z7294 u80 80),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨Z553,Z4924,Z553,Z553⟩,⟨(R u57 Z1242 57),(R Z5775 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u107 Z2239 107),(R (R Z6562 u28 28) u116 116),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3323,(R Z7643 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z710 7),Z5227,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1556,Z6004,Z1556,Z1556⟩,⟨(R u107 Z2432 107),(R Z6786 u80 80),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3641⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4453 u117 117),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨(R u27 Z935 27),Z5405,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u107 (R u100 Z1796 100) 107),Z6232,(R u107 (R u100 Z1796 100) 107),(R u107 (R u100 Z1796 100) 107)⟩,⟨(R u126 Z2812 126),(R Z7078 u80 80),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4816,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1143 7),Z5633,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,Z6416,Z2083,Z2083⟩,⟨(R u121 Z2964 121),(R (R Z7429 u80 80) u104 104),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z592,Z4966,Z592,Z592⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5825,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u107 (R u100 Z2273 100) 107),Z6620,(R u107 (R u100 Z2273 100) 107),(R u107 (R u100 Z2273 100) 107)⟩,⟨Z3380,(R Z7740 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z761,Z5265,Z761,Z761⟩,⟨(R (R Z1602 u91 91) u127 127),Z6048,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨(R Z2503 u80 80),Z6852,(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3725⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43392 ok43392)
