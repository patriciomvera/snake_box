import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s32183 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8486313014205142695976) (lf 155653) (lf 155653)) (node (lf 55528894341157) (lf 1035953265735155812) (lf 55528894341157) (lf 55528894341157)) (node (lf 42336164282380) (lf 7969885249331675054128) (lf 42336164282380) (lf 42336164282380)) (lf 140753663541424)) (node (node (lf 42334217707533) (lf 954857686116761644) (lf 42334217707533) (lf 42334217707533)) (node (lf 58827026571307) (lf 1130525562327777302) (lf 58827026571307) (lf 58827026571307)) (lf 9003002018649834291348) (lf 17249018081)) (node (node (lf 117108525670547) (lf 1035926877456089140) (lf 117108525670547) (lf 117108525670547)) (node (lf 16376045732) (lf 1130534360165761072) (lf 16376045732) (lf 16376045732)) (lf 6376087639) (lf 3293511)) (node (node (lf 15944663597068) (lf 9150548947436481200212) (lf 15944663597068) (lf 15944663597068)) (node (lf 11953940561512599404548) (lf 720657311219318804) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 131407143297191) (lf 1035951068658057312))) (node (node (node (lf 1597603) (lf 8486457129393218813992) (lf 1597603) (lf 1597603)) (node (lf 125906229502117) (lf 1130507969201946632) (lf 125906229502117) (lf 125906229502117)) (node (lf 5302214727) (lf 972886377069412422) (lf 5302214727) (lf 5302214727)) (lf 1126035163149254866)) (node (node (lf 647185) (lf 9150666019036560490540) (lf 647185) (lf 647185)) (node (lf 26391299309604) (lf 1130534358689366042) (lf 26391299309604) (lf 26391299309604)) (lf 9076798002144061571222) (lf 3326217)) (node (node (lf 1252047976952643590) (lf 8265105217603160948794) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 171531867422760) (lf 1130534361642156102) (lf 171531867422760) (lf 171531867422760)) (lf 53332622901328) (lf 3285391)) (node (node (lf 6375612447) (lf 8855473099850629562452) (lf 6375612447) (lf 6375612447)) (node (lf 125908377182341) (lf 792716003158392854) (lf 125908377182341) (lf 125908377182341)) (lf 66527500738601) (lf 8855193845887406506012))) (node (node (node (lf 13221568645) (lf 8486511172588747358248) (lf 13221568645) (lf 13221568645)) (node (lf 15503532199) (lf 1130507969470382092) (lf 15503532199) (lf 15503532199)) (lf 62127843418129) (lf 2023655)) (node (node (lf 3288473609) (lf 8855355988668131672116) (lf 3288473609) (lf 3288473609)) (node (lf 3154468903) (lf 1130512369127571492) (lf 3154468903) (lf 3154468903)) (lf 16711885015) (lf 3277079)) (node (node (lf 10805747849) (lf 9150611983537613340730) (lf 10805747849) (lf 10805747849)) (node (lf 4228341791) (lf 6124949611188743929864) (lf 4228341791) (lf 4228341791)) (lf 7181459491) (lf 98965107064884)) (node (node (lf 14966841503) (lf 8855464093750886432854) (lf 14966841503) (lf 14966841503)) (node (lf 14564253893) (lf 972862187813601306) (lf 14564253893) (lf 14564253893)) (lf 15906676909) (lf 9150539909450900865052))) (node (node (node (lf 1122313) (lf 810742496966901804) (lf 1122313) (lf 1122313)) (node (lf 3288670217) (lf 137998642053140) (lf 3288670217) (lf 3288670217)) (lf 14430134467) (lf 2105589)) (node (node (lf 1812127763) (lf 9150548929844295155764) (lf 1812127763) (lf 1812127763)) (node (lf 132503030833297) (lf 1130507971483648042) (lf 132503030833297) (lf 132503030833297)) (lf 51683154083866) (lf 3195179)) (node (node (lf 85231410240267290920763402) (lf 112157300310092) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 5570650179) (lf 720652913172807692) (lf 5570650179) (lf 5570650179)) (lf 130307497435301) (lf 1117009263874179079)) (node (node (lf 3422855203) (lf 126450951569498) (lf 3422855203) (lf 3422855203)) (node (lf 99740291233317385855918090) (lf 8781650066171335786528) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 131957436235982) (lf 8855473069064303984668)))) (node (node (node (node (lf 286739) (lf 837761895707918376) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 1117018059967381604) (lf 99517145063587) (lf 99517145063587)) (node (lf 121509793849485) (lf 8191327243009885143088) (lf 121509793849485) (lf 121509793849485)) (lf 974899)) (node (node (lf 81000834017446539126980612) (lf 8486466138791496826924) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 1130493676758532122) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 48934106488855) (lf 3187075)) (node (node (lf 14295474325) (lf 1116991671688314932) (lf 14295474325) (lf 14295474325)) (node (lf 16577454247) (lf 138001460625470) (lf 16577454247) (lf 16577454247)) (lf 123710025162911) (lf 3260747)) (node (node (lf 86322065875085) (lf 116555346821204) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289283) (lf 8191093040436098662420) (lf 117111747289283) (lf 117111747289283)) (lf 1071983720075411622) (lf 1117015861950873696))) (node (node (node (lf 1409359877) (lf 8265105207707556298792) (lf 1409359877) (lf 1409359877)) (node (lf 8412526040113757855906) (lf 1130522262853320712) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 7449731143) (lf 972888576092667978) (lf 7449731143) (lf 7449731143)) (lf 2007221)) (node (node (lf 1302673) (lf 8412553066105004310580) (lf 1302673) (lf 1302673)) (node (lf 97318390292645) (lf 1130500274231050272) (lf 97318390292645) (lf 97318390292645)) (lf 1777753) (lf 3326221)) (node (node (lf 14429642899) (lf 9150548933142830039098) (lf 14429642899) (lf 14429642899)) (node (lf 34638576050203) (lf 138002266128458) (lf 34638576050203) (lf 34638576050203)) (lf 123710025179297) (lf 3219847)) (node (node (lf 4228112407) (lf 9150666041026793046100) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106338197510) (lf 855766399552307222) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 13282196226605860044840) (lf 7896017197248293535772))) (node (node (node (lf 11074183301) (lf 8486529186987256873000) (lf 11074183301) (lf 11074183301)) (node (lf 2751782949) (lf 1130522263121756172) (lf 2751782949) (lf 2751782949)) (lf 101553901350691461298487312) (lf 8121147481)) (node (node (lf 5436219409) (lf 8265096207105371308084) (lf 5436219409) (lf 5436219409)) (node (lf 7449468967) (lf 137999715991588) (lf 7449468967) (lf 7449468967)) (lf 136904298930389) (lf 3195163)) (node (node (lf 972865490509791368) (lf 1080966172667363386) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 12819325087) (lf 8191147077034557440008) (lf 12819325087) (lf 12819325087)) (lf 15504007363) (lf 1116991671687872519)) (node (node (lf 10625756950164884652048) (lf 9150621006130030886998) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14497136836) (lf 7969849211738563002400) (lf 14497136836) (lf 14497136836)) (lf 62129856929895) (lf 963856089278496796))) (node (node (node (lf 1188972292932182022) (lf 810742498040643628) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 97318121824421) (lf 1130488178931875862) (lf 97318121824421) (lf 97318121824421)) (lf 46734814781461) (lf 2007261)) (node (node (lf 10403094675) (lf 98963160776756) (lf 10403094675) (lf 10403094675)) (node (lf 131953275011216) (lf 138000118448170) (lf 131953275011216) (lf 131953275011216)) (lf 15101305037) (lf 3178801)) (node (node (lf 102814874558611) (lf 9150593979034708475980) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161584323) (lf 792710507210866700) (lf 14161584323) (lf 14161584323)) (lf 9003074083391570215076) (lf 1008923970718318603)) (node (node (lf 11208532131) (lf 136347495776346) (lf 11208532131) (lf 11208532131)) (node (lf 113263389532354) (lf 792723701350400036) (lf 113263389532354) (lf 113263389532354)) (lf 62129856913457) (lf 7895981175048344272936)))) (node (node (node (node (lf 1204357) (lf 837761896781660200) (lf 1204357) (lf 1204357)) (node (lf 125906229436579) (lf 1117024657037197418) (lf 125906229436579) (lf 125906229436579)) (node (lf 1062970472097464460) (lf 8781650074967428808752) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 64877763379250)) (node (node (lf 112710479093893) (lf 94565114265644) (lf 112710479093893) (lf 112710479093893)) (node (lf 11544125602) (lf 1130507970409906202) (lf 11544125602) (lf 11544125602)) (lf 4353827965996922093590) (lf 3260675)) (node (node (lf 99516339626117) (lf 918836585679126586) (lf 99516339626117) (lf 99516339626117)) (node (lf 16510337190) (lf 1130534361105285182) (lf 16510337190) (lf 16510337190)) (lf 123160269275294) (lf 3342673)) (node (node (lf 990879889489084564) (lf 1008922871877861460) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 15369609413) (lf 999880487445594132) (lf 15369609413) (lf 15369609413)) (lf 62129454243941) (lf 126450951569419))) (node (node (node (lf 2483134469) (lf 8855401018067335692328) (lf 2483134469) (lf 2483134469)) (node (lf 8412526040113757855876) (lf 1130484879725854732) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 16040714443) (lf 999917870841004112) (lf 16040714443) (lf 16040714443)) (lf 8121147479)) (node (node (lf 1695903) (lf 9150422829054728552500) (lf 1695903) (lf 1695903)) (node (lf 1062946280693907620) (lf 137999447359520) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 66526963769429) (lf 3260687)) (node (node (lf 14429642899) (lf 102261695660090) (lf 14429642899) (lf 14429642899)) (node (lf 34088820228122) (lf 16442523728) (lf 34088820228122) (lf 34088820228122)) (lf 9445746397716005191840) (lf 1116985075625295912)) (node (node (lf 10805829783) (lf 1117010363385856086) (lf 10805829783) (lf 10805829783)) (node (lf 14430036163) (lf 909809595080851478) (lf 14430036163) (lf 14430036163)) (lf 60480320979018) (lf 8486313007608072929308))) (node (node (node (lf 73735) (lf 8855473075661373751336) (lf 73735) (lf 73735)) (node (lf 2751782921) (lf 1130488178797658132) (lf 2751782921) (lf 2751782921)) (lf 6107603027) (lf 140754200477940)) (node (node (lf 10805715081) (lf 8855392017465150701620) (lf 10805715081) (lf 10805715081)) (node (lf 3288703017) (lf 1130507971215212582) (lf 3288703017) (lf 3288703017)) (lf 16711885013) (lf 3178785)) (node (node (lf 118757994430600) (lf 8486457149184428113996) (lf 118757994430600) (lf 118757994430600)) (node (lf 4228259873) (lf 7231790286609372577804) (lf 4228259873) (lf 4228259873)) (lf 57731139264581) (lf 1008908577555300359)) (node (node (lf 10805813393) (lf 1035951066443415642) (lf 10805813393) (lf 10805813393)) (node (lf 14497136776) (lf 8191246169420499304480) (lf 14497136776) (lf 14497136776)) (lf 7449960551) (lf 1116978477548650524))) (node (node (node (lf 1187977) (lf 8412553061706957799468) (lf 1187977) (lf 1187977)) (node (lf 792726454291169416) (lf 1130496975025029142) (lf 792726454291169416) (lf 792726454291169416)) (lf 46734747664404) (lf 7986864191)) (node (node (lf 14161240211) (lf 8486511179185817124916) (lf 14161240211) (lf 14161240211)) (node (lf 3557187603) (lf 1130534359763107882) (lf 3557187603) (lf 3557187603)) (lf 14832738461) (lf 3178809)) (node (node (lf 102265185853586) (lf 1117004865827848268) (lf 102265185853586) (lf 102265185853586)) (node (lf 15235342531) (lf 8781623033578455236620) (lf 15235342531) (lf 15235342531)) (lf 57731273252903) (lf 1117010363385823243)) (node (node (lf 15235080355) (lf 8855464099248444571744) (lf 15235080355) (lf 15235080355)) (node (lf 13826089154) (lf 8191264186018032074788) (lf 13826089154) (lf 13826089154)) (lf 62129789796400) (lf 8855211866882985787432)))) (node (node (node (node (lf 1335431) (lf 9150503887250951602216) (lf 1335431) (lf 1335431)) (node (lf 99517145063557) (lf 1130491476527284232) (lf 99517145063557) (lf 99517145063557)) (node (lf 5436465227) (lf 999906875724660804) (lf 5436465227) (lf 5436465227)) (lf 2023635)) (node (node (lf 918820095555379332) (lf 8486529189186280128556) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1417261) (lf 137999044706330) (lf 1417261) (lf 1417261)) (lf 122609976631495) (lf 3178761)) (node (node (lf 7822230220957683957892) (lf 8486457139288823463994) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 434217) (lf 138001997496390) (lf 434217) (lf 434217)) (lf 53332690018385) (lf 3178857)) (node (node (lf 1302559) (lf 1026937270387376212) (lf 1302559) (lf 1302559)) (node (lf 15369543813) (lf 720658409120333846) (lf 15369543813) (lf 15369543813)) (lf 62129454243881) (lf 136348502524010))) (node (node (node (lf 4630814725) (lf 92366091010088) (lf 4630814725) (lf 4630814725)) (node (lf 10847144907794660253702) (lf 1130493675819008012) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 1071978770998051014) (lf 16712130791)) (node (node (lf 2214731789) (lf 8265060178308352278580) (lf 2214731789) (lf 2214731789)) (node (lf 3288719403) (lf 1130494776941264932) (lf 3288719403) (lf 3288719403)) (lf 14564384981) (lf 3195157)) (node (node (lf 14563860629) (lf 9150593969139103825978) (lf 14563860629) (lf 14563860629)) (node (lf 1126004372998013082) (lf 138003608305758) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1859683) (lf 1008905279020367879)) (node (node (lf 12819095707) (lf 8855446079352376918102) (lf 12819095707) (lf 12819095707)) (node (lf 15503909063) (lf 999881587628425238) (lf 15503909063) (lf 15503909063)) (lf 16175177957) (lf 837755299711893532))) (node (node (node (lf 1122439) (lf 9150666016837537234984) (lf 1122439) (lf 1122439)) (node (lf 26940786647049) (lf 1130500273425743892) (lf 26940786647049) (lf 26940786647049)) (lf 6107586579) (lf 2056379)) (node (node (lf 1204243) (lf 8412679166894570913844) (lf 1204243) (lf 1204243)) (node (lf 7583703081) (lf 1130525563401519142) (lf 7583703081) (lf 7583703081)) (lf 2040025) (lf 3162407)) (node (node (lf 50029725442067) (lf 963882477557563468) (lf 50029725442067) (lf 50029725442067)) (node (lf 4765294659) (lf 8781316788803793485836) (lf 4765294659) (lf 4765294659)) (lf 55531914428452) (lf 1035940071326973963)) (node (node (lf 1008894837821505680) (lf 1035953265466703962) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 58829979623499) (lf 87967910199328) (lf 58829979623499) (lf 58829979623499)) (lf 132507192058063) (lf 1026906484061798428))) (node (node (node (lf 221195) (lf 9150503889449974857772) (lf 221195) (lf 221195)) (node (lf 96768366002312) (lf 1130512368188047382) (lf 96768366002312) (lf 96768366002312)) (lf 9003002018649834406084) (lf 7919747134)) (node (node (lf 10182836931262867980292) (lf 8486529193584326639668) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3557187621) (lf 138000521101360) (lf 3557187621) (lf 3557187621)) (lf 6510338139) (lf 3162439)) (node (node (lf 15944730714125) (lf 8412679184486756958292) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412128323) (lf 693635713455046676) (lf 46734412128323) (lf 46734412128323)) (lf 4353927054535982596134) (lf 7114276875)) (node (node (lf 55528894275619) (lf 9150621011627589025888) (lf 55528894275619) (lf 55528894275619)) (node (lf 42336231399437) (lf 999892582073499690) (lf 42336231399437) (lf 42336231399437)) (lf 140753663541484) (lf 7896017203845363302440))))) (node (node (node (node (node (lf 286725) (lf 810740299017388072) (lf 286725) (lf 286725)) (node (lf 55528894275589) (lf 8855473108646722584676) (lf 55528894275589) (lf 55528894275589)) (node (lf 43985633050636) (lf 909823887121399856) (lf 43985633050636) (lf 43985633050636)) (lf 140753663525040)) (node (node (lf 42334217805837) (lf 9150539918246993887276) (lf 42334217805837) (lf 42334217805837)) (node (lf 58827831877675) (lf 137998776467478) (lf 58827831877675) (lf 58827831877675)) (lf 1761367) (lf 17248952545)) (node (node (lf 117110136283283) (lf 8855473082258443518004) (lf 117110136283283) (lf 117110136283283)) (node (lf 16376045716) (lf 1130511271360757822) (lf 16376045716) (lf 16376045716)) (lf 6376054815) (lf 3342663)) (node (node (lf 17594132365324) (lf 1008922871206723668) (lf 17594132365324) (lf 17594132365324)) (node (lf 13758931139) (lf 7231862348601457147924) (lf 13758931139) (lf 13758931139)) (lf 135805189808295) (lf 1035951066443415563))) (node (node (node (lf 873787397950718084) (lf 954855487093506088) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905692565637) (lf 1130512367248523272) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989323) (lf 108858631127110) (lf 6375989323) (lf 6375989323)) (lf 2040053)) (node (node (lf 647215) (lf 7527109350565335220276) (lf 647215) (lf 647215)) (node (lf 26391299309580) (lf 1130493677161185312) (lf 26391299309580) (lf 26391299309580)) (lf 9076770979996205891734) (lf 3178765)) (node (node (lf 1252047977422446598) (lf 8412679170193105797178) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 1531963) (lf 138002265931850) (lf 1531963) (lf 1531963)) (lf 53332622901280) (lf 3309935)) (node (node (lf 2080595991) (lf 9150621005030519259220) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172895966150788) (lf 7969786155846221561878) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 66528037642281) (lf 9150341751067296202780))) (node (node (node (lf 10000375941) (lf 1008898682622050344) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 1130512367516958732) (lf 15503515811) (lf 15503515811)) (lf 62128917192721) (lf 2023639)) (node (node (lf 5435957257) (lf 9150503893848021368884) (lf 5435957257) (lf 5435957257)) (node (lf 4228243499) (lf 1130514568150859812) (lf 4228243499) (lf 4228243499)) (lf 1777879) (lf 3293463)) (node (node (lf 14563942549) (lf 1035930175990972474) (lf 14563942549) (lf 14563942549)) (node (lf 516155) (lf 6272640657369000624136) (lf 516155) (lf 516155)) (lf 15504023779) (lf 98963160465419)) (node (node (lf 8191210140627843104918) (lf 9150611998930776129622) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13356277897) (lf 972862188887408666) (lf 13356277897) (lf 13356277897)) (lf 15906480301) (lf 963856088204754972))) (node (node (node (lf 9740061023700435124228) (lf 8264952087519248678956) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7046832169) (lf 1130525562193559572) (lf 7046832169) (lf 7046832169)) (lf 14430134419) (lf 2105581)) (node (node (lf 3422773267) (lf 1008905279020679220) (lf 3422773267) (lf 3422773267)) (node (lf 132503030800529) (lf 1130511270018580522) (lf 132503030800529) (lf 132503030800529)) (lf 51683154018330) (lf 3244331)) (node (node (lf 85232590831888008332066826) (lf 1117004865827717196) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 6644392003) (lf 7010501415318493364236) (lf 6644392003) (lf 6644392003)) (lf 1099008066820260036) (lf 1117009264881107028)) (node (node (lf 2886000675) (lf 1080990361923141722) (lf 2886000675) (lf 2886000675)) (node (lf 99740291233317385788735498) (lf 1071944679627227168) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16040902862) (lf 9150620974244193681436)))) (node (node (node (node (lf 548883) (lf 8264979106917989695528) (lf 548883) (lf 548883)) (node (lf 125905424130211) (lf 9150666049822886068324) (lf 125905424130211) (lf 125905424130211)) (node (lf 1062970472097464516) (lf 972874283515314224) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 811091)) (node (node (lf 95118293082253) (lf 963864885371519020) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267570048622602) (lf 1130494776270176282) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 52232641372183) (lf 3195139)) (node (node (lf 12147925125) (lf 9150666023434607001652) (lf 12147925125) (lf 12147925125)) (node (lf 16577454231) (lf 1130522266477199422) (lf 16577454231) (lf 16577454231)) (lf 123160269340878) (lf 3178833)) (node (node (lf 88521223348365) (lf 1117009263874228308) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311491) (lf 7969786154746709934100) (lf 125907840311491) (lf 125907840311491)) (lf 1108012517094375590) (lf 1035953265466703879))) (node (node (node (lf 2483101701) (lf 8412679160297501147176) (lf 2483101701) (lf 2483101701)) (node (lf 8412490009117514285188) (lf 1130525561388253192) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7449862223) (lf 111057654382666) (lf 7449862223) (lf 7449862223)) (lf 2023543)) (node (node (lf 1695889) (lf 8486340042399976734772) (lf 1695889) (lf 1695889)) (node (lf 97318390292621) (lf 1130507970812559392) (lf 97318390292621) (lf 97318390292621)) (lf 53332287348821) (lf 3162383)) (node (node (lf 1302679) (lf 1008908577555562554) (lf 1302679) (lf 1302679)) (node (lf 32439015923739) (lf 1130534361910591562) (lf 32439015923739) (lf 32439015923739)) (lf 123709890961569) (lf 1035913683047514123)) (node (node (lf 6375596055) (lf 1026938369496268886) (lf 6375596055) (lf 6375596055)) (node (lf 12027736550504854511622) (lf 891795194960723990) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 61030076801067) (lf 810733700873879580))) (node (node (node (lf 13221666949) (lf 8855464068462118993960) (lf 13221666949) (lf 13221666949)) (node (lf 22542605918217) (lf 1130525561656688652) (lf 22542605918217) (lf 22542605918217)) (lf 12396716473473078771728) (lf 8121032793)) (node (node (lf 9731940489) (lf 8412670159695316156468) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 1130534359360454692) (lf 7449600047) (lf 7449600047)) (lf 15101272277) (lf 3244315)) (node (node (lf 118757994446996) (lf 1116994970223198266) (lf 118757994446996) (lf 118757994446996)) (node (lf 12819316894) (lf 792708308187611144) (lf 12819316894) (lf 12819316894)) (lf 15504007331) (lf 1116991672695062580)) (node (node (lf 10805829789) (lf 1080981565830152278) (lf 10805829789) (lf 10805829789)) (node (lf 118760544960648) (lf 882793493264105504) (lf 118760544960648) (lf 118760544960648)) (lf 7584211051) (lf 9150548916650155622428))) (node (node (node (lf 1122437) (lf 9150395803058917769260) (lf 1122437) (lf 1122437)) (node (lf 92919941079177) (lf 1130491477466808342) (lf 92919941079177) (lf 92919941079177)) (lf 48933972254741) (lf 1941725)) (node (node (lf 14161191059) (lf 1080962874132348980) (lf 14161191059) (lf 14161191059)) (node (lf 131953274978448) (lf 1130522265135022122) (lf 131953274978448) (lf 131953274978448)) (lf 15101304989) (lf 3244337)) (node (node (lf 86871888846994) (lf 9150611993433217990732) (lf 86871888846994) (lf 86871888846994)) (node (lf 15235326147) (lf 8781442889593360089100) (lf 15235326147) (lf 15235326147)) (lf 1099008066820014244) (lf 1026938371845161046)) (node (node (lf 11476967587) (lf 1117024657037197402) (lf 11476967587) (lf 11476967587)) (node (lf 113263389532354) (lf 7305793448880598712356) (lf 113263389532354) (lf 113263389532354)) (lf 62129856716849) (lf 774711500924616744)))) (node (node (node (node (lf 1335429) (lf 8855274917277769089064) (lf 1335429) (lf 1335429)) (node (lf 99517413531813) (lf 1130480481410842632) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707854107422429315212) (lf 1071953475720249392) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2056437)) (node (node (lf 112711552835717) (lf 1116987273641672748) (lf 112711552835717) (lf 112711552835717)) (node (lf 12483657899) (lf 1130511268944838682) (lf 12483657899) (lf 12483657899)) (lf 4353854988144777674774) (lf 3285391)) (node (node (lf 117108525670533) (lf 7896161328929044070458) (lf 117108525670533) (lf 117108525670533)) (node (lf 16510337174) (lf 1130525565414785092) (lf 16510337174) (lf 16510337174)) (lf 1008928926440472734) (lf 3277151)) (node (node (lf 990879889489084556) (lf 8855446078252865290324) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 13758931077) (lf 81370840432660) (lf 13758931077) (lf 13758931077)) (lf 66527500755045) (lf 1117019160485757030))) (node (node (node (lf 4630618117) (lf 9150548923247225389096) (lf 4630618117) (lf 4630618117)) (node (lf 10846892702916925472774) (lf 1130485979237498892) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14966972615) (lf 118754235842640) (lf 14966972615) (lf 14966972615)) (lf 974951)) (node (node (lf 113260302041222) (lf 7822338320538517733428) (lf 113260302041222) (lf 113260302041222)) (node (lf 1062946280693907596) (lf 1130525562998865952) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 123709622509781) (lf 3293455)) (node (node (lf 14429708439) (lf 1080966172667232314) (lf 14429708439) (lf 14429708439)) (node (lf 32438948806682) (lf 16845176912) (lf 32438948806682) (lf 32438948806682)) (lf 1153045214564941984) (lf 94564040146951)) (node (node (lf 12819112095) (lf 8412724221582542372950) (lf 12819112095) (lf 12819112095)) (node (lf 15503777987) (lf 972859988790345750) (lf 15503777987) (lf 15503777987)) (lf 60480320978986) (lf 810733701947621404))) (node (node (node (lf 188423) (lf 9150620980841263448104) (lf 188423) (lf 188423)) (node (lf 7046766631) (lf 1130491477332590612) (lf 7046766631) (lf 7046766631)) (lf 6107619411) (lf 1153058410315284696)) (node (node (lf 11879456905) (lf 9150539922645040398388) (lf 11879456905) (lf 11879456905)) (node (lf 62125695672361) (lf 1130512369261789222) (lf 62125695672361) (lf 62125695672361)) (lf 16711950553) (lf 3211553)) (node (node (lf 1269787) (lf 9150539935839179931724) (lf 1269787) (lf 1269787)) (node (lf 401441) (lf 7305577262904345001996) (lf 401441) (lf 401441)) (lf 57731139018789) (lf 102261695397895)) (node (node (lf 15100813469) (lf 123152416637018) (lf 15100813469) (lf 15100813469)) (node (lf 14497120392) (lf 891800694129475616) (lf 14497120392) (lf 14497120392)) (lf 7449960527) (lf 1008892085552283676))) (node (node (node (lf 11342585993) (lf 837764095804915756) (lf 11342585993) (lf 11342585993)) (node (lf 96768366002340) (lf 1130500273559961622) (lf 96768366002340) (lf 96768366002340)) (lf 48384216432660) (lf 7986733119)) (node (node (lf 945840594210685075) (lf 1008905279691817012) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 3959840787) (lf 1130507971886301232) (lf 3959840787) (lf 3959840787)) (lf 1008927826794610844) (lf 3350935)) (node (node (lf 1286173) (lf 9150666036628746534988) (lf 1286173) (lf 1286173)) (node (lf 14161633475) (lf 1071933684510949388) (lf 14161633475) (lf 14161633475)) (lf 61029808365639) (lf 123154362794074)) (node (node (lf 15235113123) (lf 9150612004428334268512) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 999889283538616356) (lf 1679437) (lf 1679437)) (lf 62129789599792) (lf 9150359772062875484200)))) (node (node (node (node (lf 1597575) (lf 7896161319033439420456) (lf 1597575) (lf 1597575)) (node (lf 125906229469349) (lf 1130493675550572552) (lf 125906229469349) (lf 125906229469349)) (node (lf 5436465223) (lf 8191327254005001420868) (lf 5436465223) (lf 5436465223)) (lf 2056419)) (node (node (lf 918828891648401540) (lf 8855464070661142249516) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 26941055131685) (lf 1130522264061280282) (lf 26941055131685) (lf 26941055131685)) (lf 122609976533143) (lf 3211529)) (node (node (lf 1237015) (lf 954865382698156090) (lf 1237015) (lf 1237015)) (node (lf 991285) (lf 1130522267014070342) (lf 991285) (lf 991285)) (lf 53332690018337) (lf 3211625)) (node (node (lf 2214846491) (lf 8855464092651374805076) (lf 2214846491) (lf 2214846491)) (node (lf 125908377247941) (lf 720658410730946582) (lf 125908377247941) (lf 125908377247941)) (lf 66527500754985) (lf 1117024658043895920))) (node (node (node (lf 9463472261) (lf 1080956277062582312) (lf 9463472261) (lf 9463472261)) (node (lf 10847144907794593103878) (lf 1130494775330652172) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 62127843434573) (lf 16712130775)) (node (node (lf 3288473613) (lf 8412634130898297126964) (lf 3288473613) (lf 3288473613)) (node (lf 3288719399) (lf 1130496975964553252) (lf 3288719399) (lf 3288719399)) (lf 15101272279) (lf 3162391)) (node (node (lf 10805764233) (lf 8486529196882861523002) (lf 10805764233) (lf 10805764233)) (node (lf 137451504222362) (lf 1130534363252768862) (lf 137451504222362) (lf 137451504222362)) (lf 6913040483) (lf 1008905281637974068)) (node (node (lf 14966579355) (lf 9150593984532266614870) (lf 14966579355) (lf 14966579355)) (node (lf 127008023044291) (lf 720660609754202138) (lf 127008023044291) (lf 127008023044291)) (lf 16175177933) (lf 8412670146501176623132))) (node (node (node (lf 1237127) (lf 7527082324569524437036) (lf 1237127) (lf 1237127)) (node (lf 2751766537) (lf 1130507970007253012) (lf 2751766537) (lf 2751766537)) (lf 14430150867) (lf 2105595)) (node (node (lf 1543675923) (lf 8486466143189543338036) (lf 1543675923) (lf 1543675923)) (node (lf 91882494582086001678942224) (lf 137999850209318) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 52232909840411) (lf 3227943)) (node (node (lf 50031738724379) (lf 9150548943038434689100) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 675616915288408076) (lf 5033730115) (lf 5033730115)) (lf 57181383196708) (lf 1008922873824018516)) (node (node (lf 1335331) (lf 125351439925338) (lf 1335331) (lf 1335331)) (node (lf 58829979607107) (lf 972865487422292000) (lf 58829979607107) (lf 58829979607107)) (lf 131957436235982) (lf 8855464061865049227292))) (node (node (node (lf 352267) (lf 7896161321232462676012) (lf 352267) (lf 352267)) (node (lf 96768365985928) (lf 1130514567211335702) (lf 96768365985928) (lf 96768365985928)) (lf 9003002018649834406036) (lf 7919616062)) (node (node (lf 10537312403) (lf 1026919678201331764) (lf 10537312403) (lf 10537312403)) (node (lf 3557187605) (lf 1130525564072607792) (lf 3557187605) (lf 3557187605)) (lf 6510338135) (lf 3211591)) (node (node (lf 18143888187405) (lf 8486466160781729382484) (lf 18143888187405) (lf 18143888187405)) (node (lf 55531042086981) (lf 6125039689778361270292) (lf 55531042086981) (lf 55531042086981)) (lf 131407143526567) (lf 136347495645191)) (node (node (lf 29140078370853) (lf 1080987063388291168) (lf 29140078370853) (lf 29140078370853)) (node (lf 44535388872717) (lf 1071950177185366058) (lf 44535388872717) (lf 44535388872717)) (lf 1153054011731837104) (lf 810740297943646248))))) (node (node (node (node (node (lf 548869) (lf 8855247895680004816936) (lf 548869) (lf 548869)) (node (lf 88255274414891845003001860) (lf 9150621013826612281444) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 121509793849541) (lf 7969903263730184568880) (lf 121509793849541) (lf 121509793849541)) (lf 974947)) (node (node (lf 80999653353768227677749252) (lf 963864884297777196) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831894059) (lf 1130534358420930582) (lf 58827831894059) (lf 58827831894059)) (lf 52232775721031) (lf 141303889133792)) (node (node (lf 10537312389) (lf 9150620987438333214772) (lf 10537312389) (lf 10537312389)) (node (lf 134152566636692) (lf 1130512370872401982) (lf 134152566636692) (lf 134152566636692)) (lf 105784551419033653416149022) (lf 3195211)) (node (node (lf 88521223397525) (lf 1026937269984641108) (lf 88521223397525) (lf 88521223397525)) (node (lf 14295802051) (lf 7305649324896429572116) (lf 14295802051) (lf 14295802051)) (lf 1108016365720846534) (lf 123154362876000))) (node (node (node (lf 1089541) (lf 8855392010868080934952) (lf 1089541) (lf 1089541)) (node (lf 125906229436549) (lf 1130514566271811592) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731147) (lf 972886378143219782) (lf 7449731147) (lf 7449731147)) (lf 2007269)) (node (node (lf 81605370723245044590002182) (lf 7822257255745224917044) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741830492172) (lf 1130494776672829472) (lf 24741830492172) (lf 24741830492172)) (lf 9076798002144061472918) (lf 3195149)) (node (node (lf 10256777031044682629126) (lf 8486466146488078221370) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 34638576115755) (lf 1130522267282505802) (lf 34638576115755) (lf 34638576115755)) (lf 53332622835744) (lf 3252619)) (node (node (lf 4228112411) (lf 1080980466318524500) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 792716004769005590) (lf 1630279) (lf 1630279)) (lf 13282160193960349040680) (lf 7527082315773431414812))) (node (node (node (lf 11074117765) (lf 8855446054063609479208) (lf 11074117765) (lf 11074117765)) (node (lf 1035920284480454790) (lf 1130514566540247052) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 12396644407632502292496) (lf 2039929)) (node (node (lf 3288604689) (lf 7896161325630509187124) (lf 3288604689) (lf 3288604689)) (node (lf 7449468971) (lf 137999715794980) (lf 7449468971) (lf 7449468971)) (lf 16711885015) (lf 3326231)) (node (node (lf 14563844233) (lf 8855473085556978401338) (lf 14563844233) (lf 14563844233)) (node (lf 516143) (lf 6494001586253917896712) (lf 516143) (lf 516143)) (lf 15369789635) (lf 1080962874132037639)) (node (node (lf 1318945) (lf 1035945569153761366) (lf 1318945) (lf 1318945)) (node (lf 14564253833) (lf 7969786161343779700768) (lf 14564253833) (lf 14564253833)) (lf 1080994217999302828) (lf 8412679153700431380508))) (node (node (node (lf 1188959098322862084) (lf 8412526040109193527340) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 7046766601) (lf 137998642249748) (lf 7046766601) (lf 7046766601)) (lf 963886882651390098) (lf 2105565)) (node (node (lf 5570256915) (lf 1026919677798596660) (lf 5570256915) (lf 5570256915)) (node (lf 97318323159184) (lf 1130512369530224682) (lf 97318323159184) (lf 97318323159184)) (lf 50033282596890) (lf 3260715)) (node (node (lf 85232590957989897477251082) (lf 8486511192379956658252) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 13356277955) (lf 8191093036038052151308) (lf 13356277955) (lf 13356277955)) (lf 1099008066820260004) (lf 1117009263874179083)) (node (node (lf 3422904355) (lf 1117019159478976602) (lf 3422904355) (lf 3422904355)) (node (lf 113813212455107) (lf 7231889378995314442276) (lf 113813212455107) (lf 113813212455107)) (lf 1974385) (lf 1116978477548781596)))) (node (node (node (node (lf 548899) (lf 8412553059507934543912) (lf 548899) (lf 548899)) (node (lf 99517413499043) (lf 1117019159479009382) (lf 99517413499043) (lf 99517413499043)) (node (lf 990904631520952460) (lf 8781623053369664536624) (lf 990904631520952460) (lf 990904631520952460)) (lf 811059)) (node (node (lf 112710479126669) (lf 9150548925446248644652) (lf 112710479126669) (lf 112710479126669)) (node (lf 90068884532267569981440010) (lf 1130496975293464602) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 4353854988144777773126) (lf 3219847)) (node (node (lf 14295408773) (lf 918836584605384762) (lf 14295408773) (lf 14295408773)) (node (lf 16577257623) (lf 1130525565012131902) (lf 16577257623) (lf 16577257623)) (lf 1008928926440472734) (lf 3211601)) (node (node (lf 121506840682645) (lf 8412724220483030745172) (lf 121506840682645) (lf 121506840682645)) (node (lf 125908377182403) (lf 891794097059708948) (lf 125908377182403) (lf 125908377182403)) (lf 1108016365720617126) (lf 1035953265466703883))) (node (node (node (lf 4630585349) (lf 8486466136592473571368) (lf 4630585349) (lf 4630585349)) (node (lf 8412526037914533249156) (lf 137997836943368) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893198023) (lf 972888577166475338) (lf 13893198023) (lf 13893198023)) (lf 991351)) (node (node (lf 1302663) (lf 837768493851426868) (lf 1302663) (lf 1302663)) (node (lf 95119232770189) (lf 1130512368859136032) (lf 95119232770189) (lf 95119232770189)) (lf 66526426882133) (lf 3211535)) (node (node (lf 1761431) (lf 1026922976333479994) (lf 1761431) (lf 1761431)) (node (lf 34088820293674) (lf 138003205521488) (lf 34088820293674) (lf 34088820293674)) (lf 1153045214564942040) (lf 963862688294420520)) (node (node (lf 6375858207) (lf 1035945568885227606) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 891795196571336726) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 61030076604459) (lf 8264952078723155656732))) (node (node (node (lf 13221798021) (lf 9150611973642008690728) (lf 13221798021) (lf 13221798021)) (node (lf 3288670247) (lf 1130534357749841932) (lf 3288670247) (lf 3288670247)) (lf 1728595) (lf 66528373178456)) (node (node (lf 10805715085) (lf 8486457135990288580660) (lf 10805715085) (lf 10805715085)) (node (lf 1450033) (lf 1130496976098770982) (lf 1450033) (lf 1450033)) (lf 16711885013) (lf 3277083)) (node (node (lf 118757323341960) (lf 9150666026733141884986) (lf 118757323341960) (lf 118757323341960)) (node (lf 516145) (lf 8781623031379431981064) (lf 516145) (lf 516145)) (lf 1035953273856082082) (lf 1116991671687872523)) (node (node (lf 123705863954589) (lf 1117010363385987158) (lf 123705863954589) (lf 123705863954589)) (node (lf 13289160840) (lf 7969876233336327274528) (lf 13289160840) (lf 13289160840)) (lf 7584211047) (lf 1026906483659063324))) (node (node (node (lf 11342520453) (lf 7822257251347178405932) (lf 11342520453) (lf 11342520453)) (node (lf 97318121824393) (lf 1130493676490096662) (lf 97318121824393) (lf 97318121824393)) (lf 48384216547396) (lf 1153058959936815324)) (node (node (lf 10403111059) (lf 1116991671688183860) (lf 10403111059) (lf 10403111059)) (node (lf 3959857203) (lf 1130525563669954602) (lf 3959857203) (lf 3959857203)) (lf 14832804045) (lf 3326257)) (node (node (lf 102265185861787) (lf 1035940071595622476) (lf 102265185861787) (lf 102265185861787)) (node (lf 13624729795) (lf 891789699013197836) (lf 13624729795) (lf 13624729795)) (lf 1892455) (lf 1035945571099918422)) (node (node (lf 15235063971) (lf 8486529217773582450784) (lf 15235063971) (lf 15235063971)) (node (lf 13826097355) (lf 882795692287361060) (lf 13826097355) (lf 13826097355)) (lf 62129454063665) (lf 8486276985408123666472)))) (node (node (node (node (lf 1597573) (lf 9150422822457658785832) (lf 1597573) (lf 1597573)) (node (lf 95119098552453) (lf 1130485978969063432) (lf 95119098552453) (lf 95119098552453)) (node (lf 1062970472097415308) (lf 891817186803892286) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 2056439)) (node (node (lf 112711552966797) (lf 1008900881645305900) (lf 112711552966797) (lf 112711552966797)) (node (lf 102266125508770) (lf 1130512368456482842) (lf 102266125508770) (lf 102266125508770)) (lf 122610110881991) (lf 3318163)) (node (node (lf 117110136348821) (lf 8265096210403906191418) (lf 117110136348821) (lf 117110136348821)) (node (lf 16510140566) (lf 1130534361507938372) (lf 16510140566) (lf 16510140566)) (lf 122609909481630) (lf 3318163)) (node (node (lf 990878240020267148) (lf 9150593983432754987092) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369674949) (lf 693636811356061718) (lf 15369674949) (lf 15369674949)) (lf 57731273498665) (lf 1117019159478976523))) (node (node (node (lf 2483200005) (lf 1008898681950912552) (lf 2483200005) (lf 2483200005)) (node (lf 88859811084653856798556166) (lf 1130488178260787212) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040714439) (lf 999917871512141912) (lf 16040714439) (lf 16040714439)) (lf 974935)) (node (node (lf 1187857) (lf 7896125296833490157620) (lf 1187857) (lf 1187857)) (node (lf 1062944631225090188) (lf 137999447556128) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14564384981) (lf 3326223)) (node (node (lf 10805764245) (lf 1116994970223067194) (lf 10805764245) (lf 10805764245)) (node (lf 137451705688234) (lf 138004682096720) (lf 137451705688234) (lf 137451705688234)) (lf 1153045214564909216) (lf 1008900883591462956)) (node (node (lf 14966595743) (lf 8486511197877514797142) (lf 14966595743) (lf 14966595743)) (node (lf 14430101703) (lf 82470352060438) (lf 14430101703) (lf 14430101703)) (lf 60480320782378) (lf 8855247889082935050268))) (node (node (node (lf 319495) (lf 1080956277062713384) (lf 319495) (lf 319495)) (node (lf 57727112241161) (lf 1130493676355878932) (lf 57727112241161) (lf 57727112241161)) (lf 5839151171) (lf 136905708437720)) (node (node (lf 11879587985) (lf 963869282344288308) (lf 11879587985) (lf 11879587985)) (node (lf 7583703085) (lf 1130514568285077542) (lf 7583703085) (lf 7583703085)) (lf 1843417) (lf 3244321)) (node (node (lf 32437673631771) (lf 963882476483821644) (lf 32437673631771) (lf 32437673631771)) (node (lf 4161142816) (lf 666609716033650700) (lf 4161142816) (lf 4161142816)) (lf 57181383442500) (lf 102261695397899)) (node (node (lf 123705863938193) (lf 1080987063388209242) (lf 123705863938193) (lf 123705863938193)) (node (lf 1663051) (lf 909815092638990368) (lf 1663051) (lf 1663051)) (lf 7449960495) (lf 9150593952646429409308))) (node (node (node (lf 1384585) (lf 9150422824656682041388) (lf 1384585) (lf 1384585)) (node (lf 792726454291169416) (lf 1130507970141470742) (lf 792726454291169416) (lf 792726454291169416)) (lf 117112149942421) (lf 7449862207)) (node (node (lf 1220629) (lf 8855446060660679245876) (lf 1220629) (lf 1220629)) (node (lf 11289668610479358230546) (lf 1130512369932877872) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 1826911) (lf 3178821)) (node (node (lf 18143888236565) (lf 963886874530332756) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235375299) (lf 675621313334919188) (lf 15235375299) (lf 15235375299)) (lf 61029808136231) (lf 126450683035659)) (node (node (lf 1017906985415508131) (lf 1035951066711900256) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 44535388921925) (lf 1071946878650482724) (lf 44535388921925) (lf 44535388921925)) (lf 62129386946608) (lf 7527082322370501181480)))) (node (node (node (node (lf 1335443) (lf 8265096200508301541416) (lf 1335443) (lf 1335443)) (node (lf 125905424130181) (lf 1130496974085505032) (lf 125905424130181) (lf 125905424130181)) (node (lf 6376005711) (lf 8781623064364780814404) (lf 6376005711) (lf 6376005711)) (lf 2056403)) (node (node (lf 918828892453732493) (lf 9150620983040286703660) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 26941055131661) (lf 1130525562596212762) (lf 26941055131661) (lf 26941055131661)) (lf 9076798002144061571270) (lf 3227913)) (node (node (lf 1252017190627065862) (lf 9150539925943575281722) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 8120606761) (lf 1130525565549002822) (lf 8120606761) (lf 8120606761)) (lf 53332689952801) (lf 3228009)) (node (node (lf 2214846487) (lf 9150611997831264501844) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289221) (lf 765694405394120726) (lf 117111747289221) (lf 117111747289221)) (lf 66528037642341) (lf 8264898035527627112476))) (node (node (node (lf 10000343173) (lf 1116985074618417192) (lf 10000343173) (lf 10000343173)) (node (lf 11342766243) (lf 1130496974353940492) (lf 11342766243) (lf 11342766243)) (lf 62128917192783) (lf 2040055)) (node (node (lf 5435957261) (lf 8486421107193269551156) (lf 5435957261) (lf 5435957261)) (node (lf 4228259887) (lf 1130500274499485732) (lf 4228259887) (lf 4228259887)) (lf 136904298930391) (lf 3211543)) (node (node (lf 14563942551) (lf 1026922976736215098) (lf 14563942551) (lf 14563942551)) (node (lf 1564735) (lf 134706147213416) (lf 1564735) (lf 1564735)) (lf 7181475939) (lf 1035926877187244043)) (node (node (lf 12819095703) (lf 8486529212276024311894) (lf 12819095703) (lf 12819095703)) (node (lf 127008023109831) (lf 7969786158045244817434) (lf 127008023109831) (lf 127008023109831)) (lf 16175177901) (lf 8486457122796149047324))) (node (node (node (lf 1368199) (lf 7822230229749414133804) (lf 1368199) (lf 1368199)) (node (lf 7046766629) (lf 1130512368053829652) (lf 7046766629) (lf 7046766629)) (lf 14295916739) (lf 2056429)) (node (node (lf 1812111379) (lf 963869283418030132) (lf 1812111379) (lf 1812111379)) (node (lf 97318390276241) (lf 1130534359494672422) (lf 97318390276241) (lf 97318390276241)) (lf 50033349713947) (lf 3260711)) (node (node (lf 50031738740763) (lf 1008918473160212556) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033746499) (lf 675616916899020812) (lf 5033746499) (lf 5033746499)) (lf 130307497681093) (lf 1035944469373550603)) (node (node (lf 2617548835) (lf 1080989262411497562) (lf 2617548835) (lf 2617548835)) (node (lf 99739700883462732043010058) (lf 8781623044573571514400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16108085478) (lf 9150611967044938924060))) (node (node (node (lf 614411) (lf 8265096202707324796972) (lf 614411) (lf 614411)) (node (lf 1400875) (lf 137998776270870) (lf 1400875) (lf 1400875)) (lf 9002984002601856041108) (lf 7382745150)) (node (node (lf 12147925139) (lf 8855464075059188760628) (lf 12147925139) (lf 12147925139)) (node (lf 3557072917) (lf 134701986414640) (lf 3557072917) (lf 3557072917)) (lf 6510338127) (lf 3227975)) (node (node (lf 17594132414484) (lf 963886875604074580) (lf 17594132414484) (lf 17594132414484)) (node (lf 55531042021381) (lf 720657309608706068) (lf 55531042021381) (lf 55531042021381)) (lf 127008828350631) (lf 136348502523994)) (node (node (lf 55528357437477) (lf 1117015860944126048) (lf 55528357437477) (lf 55528357437477)) (node (lf 43985633099844) (lf 7969849220534656024624) (lf 43985633099844) (lf 43985633099844)) (lf 132507124990128) (lf 8264952085320225423400))))) (node (node (node (node (node (lf 548871) (lf 9150395800859894513704) (lf 548871) (lf 548871)) (node (lf 95119098552483) (lf 1080989262411546724) (lf 95119098552483) (lf 95119098552483)) (node (lf 112713566560397) (lf 999895880608383024) (lf 112713566560397) (lf 112713566560397)) (lf 974931)) (node (node (lf 81000833945388945089052676) (lf 8265105209906579554348) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 1130491477735243802) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 52232775720983) (lf 3162371)) (node (node (lf 12147990677) (lf 1080962874132480052) (lf 12147990677) (lf 12147990677)) (node (lf 12819161239) (lf 1130514569895690302) (lf 12819161239) (lf 12819161239)) (lf 123710025162959) (lf 3244363)) (node (node (lf 88521223397517) (lf 1035944469373599828) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369543875) (lf 738671708118220820) (lf 15369543875) (lf 15369543875)) (lf 1108016365720846502) (lf 1080987064931844192))) (node (node (node (lf 872488965) (lf 9150539916047970631720) (lf 872488965) (lf 872488965)) (node (lf 6641602578041397330052) (lf 137997836746760) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6375989319) (lf 999907975907491910) (lf 6375989319) (lf 6375989319)) (lf 2007253)) (node (node (lf 1187975) (lf 837768492777685044) (lf 1187975) (lf 1187975)) (node (lf 26391299260428) (lf 1130496975696117792) (lf 26391299260428) (lf 26391299260428)) (lf 9076798001593970114710) (lf 3244301)) (node (node (lf 1237139) (lf 963872581952913466) (lf 1237139) (lf 1237139)) (node (lf 34638576115739) (lf 1130525565817438282) (lf 34638576115739) (lf 34638576115739)) (lf 53332220182560) (lf 3187075)) (node (node (lf 6375596059) (lf 1117009263874359380) (lf 6375596059) (lf 6375596059)) (node (lf 12027664488512300269574) (lf 855766397941694486) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 13282196222757368004648) (lf 7822230220953321111580))) (node (node (node (lf 13221601413) (lf 9150593959243499175976) (lf 13221601413) (lf 13221601413)) (node (lf 1384489) (lf 137998105182220) (lf 1384489) (lf 1384489)) (lf 12396716465226540220432) (lf 8121147497)) (node (node (lf 5436088337) (lf 954862083089530932) (lf 5436088337) (lf 5436088337)) (node (lf 4228243495) (lf 1130525563267301412) (lf 4228243495) (lf 4228243495)) (lf 15101272277) (lf 3162395)) (node (node (lf 87970997764232) (lf 9150620990736868098106) (lf 87970997764232) (lf 87970997764232)) (node (lf 4228341807) (lf 747672311913824264) (lf 4228341807) (lf 4228341807)) (lf 15369789603) (lf 1080962874132037643)) (node (node (lf 6509830173) (lf 8855473100950141190230) (lf 6509830173) (lf 6509830173)) (node (lf 14564237449) (lf 8191147090228696973344) (lf 14564237449) (lf 14564237449)) (lf 1957999) (lf 8486466129995403804700))) (node (node (node (lf 9740061023700435124228) (lf 8486313016404165951532) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3837138962656239321096) (lf 1130534358286712852) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 1744981) (lf 2007277)) (node (node (lf 10134659219) (lf 1035926877187555380) (lf 10134659219) (lf 10134659219)) (node (lf 131953275011240) (lf 1130514568553513002) (lf 131953275011240) (lf 131953275011240)) (lf 15101305045) (lf 3326251)) (node (node (lf 85232590957989897410068490) (lf 1008918473831350348) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624713411) (lf 7969786150348663422988) (lf 13624713411) (lf 13624713411)) (lf 1099004218327990436) (lf 1008923973335646294)) (node (node (lf 6644129827) (lf 131948912394330) (lf 6644129827) (lf 6644129827)) (node (lf 113263389532354) (lf 792723699739787300) (lf 113263389532354) (lf 113263389532354)) (lf 62129856913489) (lf 9150666010240467468316)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486340035802906968104) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125905692565667) (lf 9150666050922397696102) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062962225558880396) (lf 999895881279586352) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 679987)) (node (node (lf 112711552868493) (lf 1035922479141044268) (lf 112711552868493) (lf 112711552868493)) (node (lf 102815948431523) (lf 1130500273828397082) (lf 102815948431523) (lf 102815948431523)) (lf 4353854988144777773078) (lf 3252619)) (node (node (lf 14295670933) (lf 8486421110491804434490) (lf 14295670933) (lf 14295670933)) (node (lf 12752044182) (lf 138001460822078) (lf 12752044182) (lf 12752044182)) (lf 123160269340830) (lf 3244369)) (node (node (lf 720662262378037388) (lf 8486511196778003169364) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14295867589) (lf 909808495569223700) (lf 14295867589) (lf 14295867589)) (lf 9076870067985174806694) (lf 1117018060974129252))) (node (node (node (lf 1409392645) (lf 963862686348263464) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113556504708) (lf 1130534357481406472) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14966972619) (lf 8781623067663315697738) (lf 14966972619) (lf 14966972619)) (lf 8121147495)) (node (node (lf 1695879) (lf 8855274923874838855732) (lf 1695879) (lf 1695879)) (node (lf 97318390243469) (lf 1130514567882424352) (lf 97318390243469) (lf 97318390243469)) (lf 66526963769431) (lf 3244303)) (node (node (lf 10671546515) (lf 1035930175722438714) (lf 10671546515) (lf 10671546515)) (node (lf 34088820293658) (lf 138003608223824) (lf 34088820293658) (lf 34088820293658)) (lf 1013431976714764448) (lf 1035920280117379083)) (node (node (lf 10805829787) (lf 117654858448982) (lf 10805829787) (lf 10805829787)) (node (lf 13893165251) (lf 909809593470238742) (lf 13893165251) (lf 13893165251)) (lf 58830516477995) (lf 8412526031313100505116))) (node (node (node (lf 7231862348606289805445) (lf 1035920280386322472) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786663433) (lf 1130485979774369812) (lf 26940786663433) (lf 26940786663433)) (lf 5839167571) (lf 1153058410315284696)) (node (node (lf 11879456909) (lf 954862084163272756) (lf 11879456909) (lf 11879456909)) (node (lf 62125695688749) (lf 1130500274633703462) (lf 62125695688749) (lf 62125695688749)) (lf 1777877) (lf 3326235)) (node (node (lf 118757994446984) (lf 8265096220299510841420) (lf 118757994446984) (lf 118757994446984)) (node (lf 516129) (lf 1071931485487693832) (lf 516129) (lf 516129)) (lf 1876069) (lf 102263641817146)) (node (node (lf 15100813471) (lf 9150666042126304673878) (lf 15100813471) (lf 15100813471)) (node (lf 118760544960648) (lf 8191237162221244547104) (lf 118760544960648) (lf 118760544960648)) (lf 7584210991) (lf 85769021243420))) (node (node (node (lf 11342585993) (lf 837764094731173932) (lf 11342585993) (lf 11342585993)) (node (lf 97318121808009) (lf 1130494776001740822) (lf 97318121808009) (lf 97318121808009)) (lf 48384216547348) (lf 7986864223)) (node (node (lf 14161207443) (lf 8412724202890844700724) (lf 14161207443) (lf 14161207443)) (node (lf 3557187619) (lf 138000118644778) (lf 3557187619) (lf 3557187619)) (lf 14832803997) (lf 3277107)) (node (node (lf 102265051635858) (lf 9150621000632472748108) (lf 102265051635858) (lf 102265051635858)) (node (lf 14161600707) (lf 909804097522712588) (lf 14161600707) (lf 14161600707)) (lf 61029942616135) (lf 1117010364392734806)) (node (node (lf 11476983971) (lf 1026943867457142880) (lf 11476983971) (lf 11476983971)) (node (lf 13691871426) (lf 8781532974780047196196) (lf 13691871426) (lf 13691871426)) (lf 62129789796432) (lf 774711501998358568)))) (node (node (node (node (lf 1204359) (lf 8412634124301227360296) (lf 1204359) (lf 1204359)) (node (lf 125905692598437) (lf 1130488177992351752) (lf 125905692598437) (lf 125905692598437)) (node (lf 1695823) (lf 104460584615998) (lf 1695823) (lf 1695823)) (lf 2023651)) (node (node (lf 774704907479523460) (lf 9150593961442522431532) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12483649698) (lf 1130514567479771162) (lf 12483649698) (lf 12483649698)) (lf 122610110881943) (lf 3350935)) (node (node (lf 117110136283269) (lf 8412670162993851039802) (lf 117110136283269) (lf 117110136283269)) (node (lf 135252682260630) (lf 1130514570432561222) (lf 135252682260630) (lf 135252682260630)) (lf 1843297) (lf 3342687)) (node (node (lf 990879889489035404) (lf 8486529211176512684116) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14295801989) (lf 693636812966674454) (lf 14295801989) (lf 14295801989)) (lf 66528037642343) (lf 136347495776263))) (node (node (node (lf 4630683653) (lf 1026913080728829992) (lf 4630683653) (lf 4630683653)) (node (lf 10847144904496058220550) (lf 1130491476795719692) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 16040845519) (lf 1071975465952804952) (lf 16040845519) (lf 16040845519)) (lf 7986798679)) (node (node (lf 1140957193) (lf 918833286070501428) (lf 1140957193) (lf 1140957193)) (node (lf 1062946280693858444) (lf 1130534359092019232) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 136903762043093) (lf 3178773)) (node (node (lf 10134659209) (lf 1008908578226700346) (lf 10134659209) (lf 10134659209)) (node (lf 137451705688218) (lf 138003205652568) (lf 137451705688218) (lf 137451705688218)) (lf 1153045214430691488) (lf 963869285364187188)) (node (node (lf 10671579287) (lf 1008923971389489238) (lf 10671579287) (lf 10671579287)) (node (lf 15503843527) (lf 972859989864153110) (lf 15503843527) (lf 15503843527)) (lf 58830449360938) (lf 9150395794262824747036))) (node (node (node (lf 581639) (lf 1116985074618548264) (lf 581639) (lf 581639)) (node (lf 3288670245) (lf 1130496974890811412) (lf 3288670245) (lf 3288670245)) (lf 5839151123) (lf 140754200461528)) (node (node (lf 792721505079361672) (lf 8265105214304626065460) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 62125695672337) (lf 137999850012710) (lf 62125695672337) (lf 62125695672337)) (lf 16711950553) (lf 3309861)) (node (node (lf 32437539397651) (lf 8265105227498765598796) (lf 32437539397651) (lf 32437539397651)) (node (lf 1597507) (lf 8191020978444014092300) (lf 1597507) (lf 1597507)) (lf 57181383442468) (lf 1008918475777507404)) (node (node (lf 15100813457) (lf 1117015860944044122) (lf 15100813457) (lf 15100813457)) (node (lf 50032947060803) (lf 999887084515360800) (lf 50032947060803) (lf 50032947060803)) (lf 110620845065368920025317422) (lf 8486529180390187106332))) (node (node (node (lf 106507) (lf 7896125292435443646508) (lf 106507) (lf 106507)) (node (lf 92919873962120) (lf 1130511268676403222) (lf 92919873962120) (lf 92919873962120)) (lf 119311307415701) (lf 7919747166)) (node (node (lf 46732801187861) (lf 9150593965840568942644) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 1130514568956166192) (lf 1482805) (lf 1482805)) (lf 53332690034775) (lf 3195205)) (node (node (lf 18143888236557) (lf 8265105231896812109908) (lf 18143888236557) (lf 18143888236557)) (node (lf 1613893) (lf 675621314945531924) (lf 1613893) (lf 1613893)) (lf 4353927054535982596166) (lf 9060565082)) (node (node (lf 1351717) (lf 8855473106447699329120) (lf 1351717) (lf 1351717)) (node (lf 44535388921869) (lf 792724800862027814) (lf 44535388921869) (lf 44535388921869)) (lf 141303419363505) (lf 7822230227550390878248)))) (node (node (node (node (lf 1597587) (lf 8412670153098246389800) (lf 1597587) (lf 1597587)) (node (lf 99517413499013) (lf 1130500272620437512) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449747535) (lf 909835983359918150) (lf 7449747535) (lf 7449747535)) (lf 1859795)) (node (node (lf 918828892453707908) (lf 1116987273641803820) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 24741897609229) (lf 137999044902938) (lf 24741897609229) (lf 24741897609229)) (lf 8191327264458147414166) (lf 3293449)) (node (node (lf 10256777031044682629126) (lf 963872580879171642) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 991273) (lf 138001997692998) (lf 991273) (lf 991273)) (lf 53332287299617) (lf 3342697)) (node (node (lf 4228128799) (lf 1035944469642133588) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311429) (lf 765694407004733462) (lf 125907840311429) (lf 125907840311429)) (lf 62129454227497) (lf 8412471988117571960860))) (node (node (node (lf 11074084997) (lf 8412724196293774934056) (lf 11074084997) (lf 11074084997)) (node (lf 127004935774371) (lf 1130500272888872972) (lf 127004935774371) (lf 127004935774371)) (lf 62128917192781) (lf 16577781975)) (node (node (lf 2214731785) (lf 918833287144243252) (lf 2214731785) (lf 2214731785)) (node (lf 7449485359) (lf 1130507971080994852) (lf 7449485359) (lf 7449485359)) (lf 15101272279) (lf 3227927)) (node (node (lf 14563860617) (lf 8855464078357723643962) (lf 14563860617) (lf 14563860617)) (node (lf 4228341807) (lf 138004682096744) (lf 4228341807) (lf 4228341807)) (lf 7181492323) (lf 98963160465415)) (node (node (lf 14966579351) (lf 1026938369899003990) (lf 14966579351) (lf 14966579351)) (node (lf 8486466157489704943750) (lf 891797395594592282) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 15906676941) (lf 954848890023739420))) (node (node (node (lf 1630343) (lf 7896017206044386557996) (lf 1630343) (lf 1630343)) (node (lf 57727112224777) (lf 1130514567077117972) (lf 57727112224777) (lf 57727112224777)) (lf 14295916691) (lf 2056413)) (node (node (lf 3422724115) (lf 8855401024664405458996) (lf 3422724115) (lf 3422724115)) (node (lf 132503030833321) (lf 1130500274902138922) (lf 132503030833321) (lf 132503030833321)) (lf 51683154083914) (lf 3309863)) (node (node (lf 50031738707987) (lf 1035940071327088716) (lf 50031738707987) (lf 50031738707987)) (node (lf 5570617411) (lf 6493974566855176880140) (lf 5570617411) (lf 5570617411)) (lf 125909316706469) (lf 116555346771979)) (node (node (lf 2885984291) (lf 1117018059967332442) (lf 2885984291) (lf 2885984291)) (node (lf 99740291179273090748661770) (lf 999887085186564128) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 16108085454) (lf 1035913683316555804))) (node (node (node (lf 1155085) (lf 8486457131592242069548) (lf 1155085) (lf 1155085)) (node (lf 32438747504683) (lf 1130522263792844822) (lf 32438747504683) (lf 32438747504683)) (lf 9003002017000365523092) (lf 17249018097)) (node (node (lf 14295408787) (lf 9150611980239078457396) (lf 14295408787) (lf 14295408787)) (node (lf 29140413874196) (lf 138000521297968) (lf 29140413874196) (lf 29140413874196)) (lf 6510338079) (lf 3260743)) (node (node (lf 17594132414476) (lf 8855401042256591503444) (lf 17594132414476) (lf 17594132414476)) (node (lf 11953868503918561476612) (lf 8191075026037589147668) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 135805726941351) (lf 136347495645195)) (node (node (lf 55528894308389) (lf 9150666047623862812768) (lf 55528894308389) (lf 55528894308389)) (node (lf 43985633099788) (lf 891809488611885104) (lf 43985633099788) (lf 43985633099788)) (lf 1153054011731837104) (lf 8412526037910170271784))))))
set_option maxRecDepth 524288 in
private def p32183 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x68c0d38a809a1300141d44cf38b5a29ea66fc07900f62a32664c0c90182289a003c6590696001c32e880b05620174363865f0c3618540548199038206f40dc81b319be01ec1628d0919e6091c1228cc90076025c0c880fb00460ecc2c24d09957a29b45448aa3158e03142158ce11a0f05cc0ba809700862952679c6c71016337c162807b036606e40de81c1033202a432e82b119e62aa45478a7315f610ac6818a1f0076025c0b98ce11a0b031c57c4ce180a63382681c053005602fc67ec063014a3316662869899e71b1c4058cdf03be06cc0dc81bd0382066432e82b1053633cc06280c9156133ce162807b06a62a1c5358ab301c2014c215868d014a2abc3578c7b0d1e2ab435f8ced8916049266fc1b3037206f40e0819915be2a345388aed154e0afc03c8cd381c2014c21580c5195b0294407c6af0d1e1fb635f811c800f197440582b10d8e004c00e802119ba1fb466680a9016206640e081b30136025c1f883f302e6001c0de880e800f007466e807b058a32b40038257151e2bec57b80e10856136c2d683e119be058a346c2c500f610942d6889105121b8434686ad014a031454384db1565001e55e8a8915462b1c56180e1018a001a664c25704b6287a656c30714e6095c53647ed847a1fb2407ccc914e11fb6009865d10160ac43638659060e090c3f68cd3101e29c4676809b07e632b401083f1003a33744058a8d0346004c02e8097016605cc0e081b31991334e32e865b109e17342ff8854901f196414185d1101d1fb63f785d10fd933265538adf151a2bb457380c5057e01e407080078856136c003480b8cb22cfa363c65d0cb21b1c6698cfb10160ac459fc1ef052d202e59f8cfb0e662adc6648cd315960c1c542805319fa047435d86890d32202c1368a2f005602fc031480b966a33ec1838a8500a61ccc55b8cc919fa047435f868f0d5e2cfc3638cf305562bc403d865f0cb61964063834b03822cec2998cbf0a3a029442182851015340632c8cff83720d2a67ec0d901c233745504b3f99a62b2c12e8b3e99f733340de8cb099a733340d98cd3156d33e60d1811c99ef061c6724cd399e61b1c1578cd299eb1c9c36c4cf3949a1ccc55b80b900ee33340e081bd03722cec5428aa102ee03840298cc9023a1aec35e86890d1a1b4436481c909f2058a678c7290d9133be32e8659056633a415b4ced8cb233ae054834a99d307ac14b4ce788322cd262bc3f318f6101c5908b15166a015c20d83590e122cec21785110a2a145c2418c5699871c9c37c47098836015c0d380a50d561abc344868f0e161bf422284f7074d1b3636486938e521ab2003c1630d921b3434686930d5a1c24052800707b91b1e363873383663332363c73304622bc455b8cc9199a02a40e081bd03722cec5428aa1197e299c66186c699bf1b3439087088d8f0384029807b0cb2337c052827f0502058449886c709f21a2436881c899bf03840298cde99b7336c3594ce58cb205b2671c6890d32018a670c0e1014a337e35586ad0d5e1a24346868f0da21b2435f81c902c613dc08f4cdd837232d266bc68f199f1a740344885823a018c437c6bb0e4e1a62399cccd19ae1ccc667823115e2187430a80a9038206f40dc81b316762a1455080e110de2cac63d8b21094e122c4424cdb84661a5436f4cd98a7a16c266bc65f0cb6187430a81c1037a06e40d98b3b1542140427c84db165631ec2538533110d335636f80a50d2a1aca669c3531601334632c8cc68463196414942298452004c1184ccf8332333632c834a9993066432c819b033a3322665c1e3046533265428aa1198f03b40b846e9814a1ba4662c7270d5521be5508ab714ce32fc03c865909b62244437828502c61b2434686ad014a330e0638b3494cf05cc0ba817714ce2934660c043012d32fe2138423197b2c8463d8b2a997701740f48244997318b433c4cb78722102a65ac65902e132ce21985149963185418a4caf8cb2178c656c0b1069532ae321812d062532a6313838f09da11e20f8c1f10c41329e03a8278994b04b418a4ca3811a1052650c15b02f9327e316867a993b041c64dc6290605195631184c10ca93266311867f0c9d219618d8864992f188c32a4c9583da008a649c6350cf5324608386230605323e0848190991b189c22d84b909de042423d4c8b8c4e043c1814c898c4618e43284c8781aa0b92642c6230c9d0cde32c83368a9b007400f854c86ff0dfc00786f50e4e1a1a641c6250ac619ac23c4c8183d60cea63fc33b18fb07ac14844a586da129263dc42d06da0fc232bc6810cad0cee32c833a8a1b10cc0df849b0a1931e637f8c778e421b0263ac1b50a2131ce057802283db07b43104c71885e0fc2637c5f918db10dc0594c6b81d61192634c4e90821319e30b861f0941319631c865498c710642244c6186d20dac3104c5f89f2149262ec4e90829029e05380ad03b1316e311865698b303541744c57874e111462ac6f918a71c9c3854c5181fa083401144a5885a0fa224fc4a50c32127a627c65b0cbe14da626ca2509b628aa287c629043615aa285c50f0162142a625c2250422008a624c4f10cd9311e1ec84de988b13a43364c4387b21392620c0f102d525fe4bf8993095a26e24bfc4af096225fa61fc45d08be008a61ec2170442201261dc4f708a6137a61cc2d50541) (ReplayFast.packedGroup 6 0x4f424e4cc5814a33140324811890e146c4db46dd86ba0e9a01acd790236185418986590dba00d40d7834a806b00d432c881106861b7468c8a908d671acc0524d8b95221b6453a4d798dba196401a88111af20d0c3998a749af31b6436e80350cbe184c30a865b0c3a04f409a8653153611ec42b8823095a04b441746dd8cb200d44088343006a20e432f865b0dba215c64f84f509f21404421882f097e14c236ec6130c2a196c32984c509ae20bc35c8842865f0bb419740358dba350401a4d019a022aaa6bac3f1160d34061a98af290e70a5c5704035806a2a3c36e834d15211b7601a8d011af22a3a01ac0350cb21b7467f80350dba185432c834b037a0c5432c834b03822a740de8a6903321ccc543826904da35d44058a89142e1b1c5468cdf08560b1468146dd9a822a441a1865910e60b7c36e8d8a927b161c2c58755886a177a36ec65912920d2c05881bd0bbe1b1c65885cd0482250a01ac6591b1a33fc14c82310dba196401a87550ea62a3449e8a8b0582078c14686e30e4a1b6c665493d8c26186c32e865904d22a241808565127a22b26c6c6dd006a362e30986150cb6196418882690602194445687f18636252a36ec6dd1a821fc249ec2011279350636c8cd18c2a0c4a3f8c6dd01f22a4236ecd290c2a19641a58d75037a0c5235cc6350d6f13ec33d42f3960e1094588427f83b60a5201ac343006903e61a68a8e806b0cbc19882f305da09fc35c80351a02285c3998a87199a06640de8a6900a6047436087210dba332c1a98a8b04da2a3a01ac299152228843f88a410db229d40658d41030e2aac0ce8d1714b6014c08e86bb0d821c9c39086b70dba03e4665803515a209ac55f47f1853e0a7455f826f15e51ae63f88a9119a22aac0d78cf7148202dc35c4cd1817e1ae236cc1b719a11ae66c480510532018c34c869b0e4e1ca436c86b919962b4407c8a41053e0a7455f826915e503e632c8d1714b603e40b9816d02de02a400880969a2f196468b4d898cb2009c0148a4114b6345e074818902dd1fc6028807b0cb234041a58199037a07040d98a69153a2a1c05f811d0d821c8435880a50fdf109c211841d1aae2a5a3f4c2cd1af21fa43638d170fde172c68a87f09b0b2a342d68a969a2f0b343f48007049a098c56d47e98cb21fa41a54c4d989a285a3f5c65b0cba10dc6b647e99af2185430e80b1037a07040d985e3196216042538d171b0a1fac28087e89b0f03846ac4d8584c60d4c55a4d799af233ea6c1c3151b0306f41a54d7f8c3618546bec58b0bc535ee21b85109af30b346ba8d289aef0d740074d75848232ba6adc4270846356a6b9c0cb1a8135c60748cdc9adf02a46604d6d8c06177a699cd3314d2066c5354d6b83322a9c0cd819d151a33445384d699aae2c8a6b3cae718f62b926b2c1e30aea08ea6b1c055199608e42ba8ae49ac31c9436d4d5f823a29c26aec7250d39354e02a824f1aa5356e56a8c7b15a535660298125814a344c0924d5798f62c626aac0c501822862699c19d03462a1a694cd331a51354e01480629aa32b542ba8b169a9f1ca435246e98dd20b6a6a6ca8b152e15d463d8a949a972c646a38b2e9a93011404b4d119a221b6a6a3c4331a1d351635587270d45350e023809a9a8300ec04b4d3f8cb2172c4a14d098cb2278c4a2815b0fc11a260138d0900ce08d434c800d0d121be41d44d3d884a10a458b46959a7a34b436f8d090d2a28943808d2a9a7b19645458ad50b5a0d744a189e10752057434bc703014a1a5c35a4d098db21b7c34486950d321c04684468f8d1e34ee35780a49993332415f865919be2a345728ae9143a10a42f589e3128a057469cc0a50d561abc344868f0d321bf4684cd0900cd34de05283a90d5e34d639286fc9a6706f46664d31855a0a4a697c1db052d34b60f182349a570d741d44d29800e32c2693c35d09160eb2692c5750751348e00e82969a4333dc5544d0f89361452669c42508522bdc63d8af48bf716b41ae84db07c50f1663d8b1c800f001c67782310d8e19642fd8a3d1a320f12346c0d901c2337454643c595be02ec03b82bf0cb22a9c1a58307033207040dc8a7115da0f1454645fb8d8e001c677865900f60b142fd873306960c1c0cc81c10372334c68b842b01760a746878053058a01ec05286af0d1e1afc08e868d01c22a72346c053023a048c00480e109161a3454a8c7b152d334e51b8a331496334c51a4d1f81c232b268ec063000204722fdc6c7000e196451f85fb1a3306cc1a545fb858a01ec32c8aa9069602e41838199038206e45398afb151e0f16215817719c1001e003880b0d8e33340cc81c1037a06e40d983c504d617ec535835314e517ee2fd842b19be014c68c8aa9151e2b7c50f80e1058a02fc6564d1b9a26029268cccdf057e0d4c0298a87143203840608cac9a0b1c9435f45fb9a2e2bea1e2c3c5101607a402e82450bf6341268bc353156517ee32d865d0c3618542fd858518f60d4c5538ab5155e17a42d688549a2b197432d85fa9a271afc688c7250d5d0f1640581e9008a01741238245078a3412687c35314d50f16123861b0c2a16141e2826104c628b21e2c65d0c36184c1d983c50786008c0a5856301fa08b2682ccdf15522a3c56f8a7315f60b1402980e10856047435f868f0d5e34140524d0d9a162a740d58a689a17)) (q (ReplayFast.packedGroup 6 0x1e40cc8051197e029435687290dc21b2405880a90652078c143829914ce05840b2800b09b62cac63d83ed16420fcc3848b3494ab37d465881bd1aaa0a0452a8ad9161a2a7455e8aed065234942128429078b0f145934d25957a2bb40f18281153a01e40cc80b100a2029435686af0e521c9437086fd051a16b45938c7b07e22c741ab8d24957b0a0454e8079033202c40288659052e00840f583f1158e2c9c125802b084a33f252acdf5196206c40de8a551bf6364c55e8aa51ba62b4255ece011bfa093c1258abc9c0306f40d8865903b607744398297157a37fe1a88aa69bfb10ac0cc805100f2336e66d80a49b2732c40de81b10502364a6fdccb1037a06c452a82811bf6364e5488a8706a22a3a52ac42b1bea0a040cc80b100a2295401a8a8b1bfa337c5468d85014a16b463d83f10d5e35346c98a949bfb0a040cc80511b66369c51a8a8900ee009c1258cfc99c7338c3554a55996206c40de8a550cea2aaa52ac42b1bea06640288079014a37ec35587270d4632c40de867500f2196457082931b660a6452a8a409bf737d40588cb1037a06c4215819900a201e405286ad0e521c146fd83f106ae31ec35787250dfa37f45528d25155937f665880b1037a10ac0cc805100f2029435687290e0a37ec1f683f30d561c9c3858675161214742224dfb80f210ac32c8675160e136c2d6893107c637e61958df18cde37c26f9c6591be62aaa6fbc5ad126137d665881b11bc137ce55783290b5a136c4984cd599aa08d26f8c36106c618426c9c3571b2535566f181bf038229d40da8d549bdf10942148dc09bdb0a5c5534deb836a07045554de984aa2ce26f3c299050d378e08d8cb09bbb0a646b74dd180a2092c01580629b8b038403c86cb02c11a1e1408a9101c201e40e2811b038602fc0cc80b100a2197c32d80650d321c9c34386bb001e047c1ab848307e2142c583853706b60d7458183c1160921ce32c81db03c621ca365c6cb0d921c9439486bf0da6047c6c6c1c91a37120c28b850a9a2f00ac12d806294ab009c0bb808494a72bc46d38aca910b178c58047ed9b1a2a3a3b4c05100c90a0630a86d903720c5c6e281af03761b64058880b1bba1da46e882808ed3197c30a865b0c3a01ec03e8aa715ce359c63d848b094e14cc574851d0ed10a066ee880b1b8a06bc0dd81b90db20664028828115c22a9c05f8a53014a1abc442872500021fb2529c80b154e02c432f86150cb6196430e82cb15e2178c2c0853315d2129c572851d09160d1c49048859b8a06bc4058aa7017e06e45708ddd033202a402886590d561abc39387250d461a6435f8063023a091c06c835102de2b7c0b982e514a60a6404242819bc637140dc819900a20a040008d89023a0b0c68d42819bc637746e281b9033202c405680510cb20a040b7801d003e03641f8811d0d761b0439387210d321ac437f8063014a091c16182c5048a2c1c588856d0b02349c5824281835e0184140888503720a046f281731bba37140d7819900a2029435586af14a61c9c3928a550da21afc14e81231a2e2aa26f2c2c305722bca140c1731bba37140a98035035e06ec0dc86d9033202c4028865f0c2a196c32c861d0502378c52980a505860b141428aab1622178c2c085331612129c582851d09162482529cdc5035e066402886ab0d5e1c9c39286d10d7e047409180db14a6345e27d81c894a728dc68b8a529bc706bc6f0c0bf1bbf030c558428182e6054c01a81af0332014405b8a5505320a0405286ab0e4e1a640318247102137760d781bb03722c346edc34f156537660588421084a2c7459d8dd78b02178a6eac5ad164d374e1a88ace9ba310ac20e8427197e373e2f18581163137361658af09b97177c32d865d0c0537260588051158631ec1f88ac106ae122c1d34dc78b022b0412f8b1e9b8b1b640dc8a75035e35561a78a6a9a5f15b41224d1d8a3a112a442c0bf1aaa2aa234fc0510d3e1c5436f82330012000c44246c39a5e2bb234fc0510d3e1b0c68e4dc3885632fa11ccd11047137065578c7b155936fe12a8b0e9b7b0a641724dbb884602926dcc423083a109c6ab8b0699d3366c68286ca8d27003c05286930d152af632c8abd19d22b7a6dbcdb71541369e0f58da69b6f0ca45784db587e22bda381c6f30e0536ce32c82ab052536c66a280a49b5f07ac11346cd86520294366816098a702942258c530d5536b60cc8ce51a6536ae56f832915e536a61c38c4a9b4f196415482949b4b01246d1c1e9044d367e30d861512792966194816094ab014405b8d9e9463009c0148a551462131452c4da181520b926cfc08500ca36766ae86a69b37038408e4d9986520a1a6cbc45309ee138267fc5d914a3196c32e85f89023197c32c82e50152033c0b68cb501d2065a181c297056900d601a86d90c2a196467f8312806b0c0c5288615006a051409b8811062500d601a8a169b2b1b0439086ff0755364e39286fd0751364630a83108d531c4437986a890232a6c32f86150cb6196430e8733150e0d2c0de81c114d22a742508531102100d601a8a9e9b1f009c0158a351b1b2a246a4c0cf055e0b9201ac26500690c0e01a83190605131606782af1a910c0e07a8613060600d4262831f1211194e26a84c30a15131647486130c2a196c32984c509ae23742858501153935e630a861d094e) (ReplayFast.packedGroup 6 0x912683c2810d86202c66f8cd30332014426e8d93014a1ab439486c90d561c9c34c836101520b94123826900ce0004013802b02c22a8c6838a38804b014400980251ab9374e361880b0502373601a8d8515410f8e2d683e29b8319d45954dbf9b2a36e614086c310162a340cc8051037e36d66cd8a709b2b19d45764d93858637326bac6af0e4a1bf435587270d320d5c0108051005a019c1d48d2f848e34ba6aec067048e0912669c4dd18a710a420d8b3489bb0e94058806109ba108420d8b230cdf0fc41b383cc89bb02c42ef85e50bc615b436182811016337c0cc805109ba19bc5778b330586029454786af088e1c941f986fd07da0ea41ae8b288cdf137405885e30ada0a04361880b00a2314c3378cd307560ea4245835706ba0fc453d81b1155d334e66f81990dfa1bfc39287210d5e1b0405282c3154e2a340d88a7101c233b2337c05101620664361880b0502337c2f1856d09ba2a3c2ef85e519a606d4576866f165d334e629805101620664361880b0502337c2f1856d09ba2a3c2ef85e5154e2ac4337c2c30896029428b86b50e0619ba629c05101620664361880b0502337c2f1856d09ba2a3c2ef85e518a6334c22585170cde1bf437f87250e421abc36080a505862a3457681bf0a1629c46adc4831aab038408f466f80a20eac1d4848306ba142c3374cd398a613741b080b10bc615b414086c31016337c0cc8051165e2ba454c81bf06520b0c53e8d3904be3714562817302ee13145234c5380a202c40cc86c310160a0466f85e30ada137454785df0bca347457482c304ca34e2547c70f0e221c9437986fd0d6a0ea4052835706ba0b0c437c3f115cd1a1e66f8a8d15320b0c338c51d18a5137605885e30ada1b0c1d282811016337c0cc865f0c2a196c32c861d09ba00d45488a8d153e2a640d981bd03822a1c29984a714d22a74132851d091634e4142892089bb02c42f1856d033219c458781bd03822a0c26e8b388ce302c42f1856d03320144343888510de2aac0d88a7501c219c2437c19900a206cc0de8a6b04ca0384245806910de047a442cdeb161a06cc55946878162177c2f285e30ada0664028888509ea070452a8b0901c21a1c1d486f90dfe1c9c390870b0d82112c68d811e8d0f00140068686910b02c42f1856d00a2221413280690d321c9c37c83a906ba19ba442c0b10bbe17942f1856d0332014454781bd110a137607084dc951f02c4584851d08961c3c39286fd07520d5c1ae8d74910b02c42ef85e500a229f428e8265089601a46ae870e89bb014433843618d860a040cc80b100a20d8454784dd15e606f40e0800714e62bec2f18dd701c215b457a84270ce3122c6ca811e89bb0d84058865b0cba13746698d6d16011376361880b06c22b7c1618281151e0ca466f81990162014432c80a50d5a1ca4370888515ea31ec57b8dd7160216b449881e7851a19c426e81e703ca184269ec2c30652002c006816707b60a32442c2810d86202c66f836115be0b0c0cc8051014a1abc39286fd01622bfc44283a906ae0d746da4885816215b42b7888486c302c432d865d1ada0d8269cc0511a7110ae212842a86c3014414086c306a6001c405879d069a0d82337c0b100a22c9c63d83f1163a0d5c1d4442b9bde10ac21481b507890d8e63d8b2686c3202c66f81991bd62aac5488b1115c22c340d88db914ea029407086ad0e521b243828d250b5a136c1f1836102ce0d8c337832b0c2134960cc8db9160e31ec5828cb189163562144c6c310162b841408cdf0162014401581df001e0a241ab85ad1ae92b2669e8b2108422caa52acb0d037e29d2439c6ab01491fbe02880688f3b379415e8ae08d8732c40d886c3154a02fc1408a8b00f21e740cc80511aaa2b646ad80a50d561c9c38580b114aa177c2f28d1d15ad1b0e3ce80b114aa178c2b68cb10362355414080510fde2a745598079017e21cc36180b10bc6186c30a858b165e31ec20c8b2690e71fbc6aa8de88d87066405286af0e4a1b6c32c8cd51a5a1b0a3f7c79d016229542f1856d196206c4140819900a219644398ac9150e02fc3f78cbf052e00840ed83f119aa01f454b4cbf99be2a340f18cd4959321cc3ce80b114aa178c2b68cb1036206640288079159232fc6ef8cd50846109c6e04cbf8cb2076c0f18dec959301e4439879d016229542f1856d0332014430d86150cb202fc2c583a518f62b240ed81e3052e359c211823984720292564ccd5083a108c591487390e6295465881b11aaa0a04127824b04aa2ad454f8aff0162178c32f861b0c2a196c32c858b159214cc5998c7b1b4e14745948aef09b62b6e194892a90e71e740588a550bc615b465881b1037a35546f1819900a2362c5558873161a01e405f8db91b7e33523cec0b114aa177c65881b1037a35546f182810cbe196c32c8adb058e0aec1608d8b15562c345708af3052636cc16f8b0f032629042998b0904aa1e7256dc0b114aa177c65881b1037a3554140865f0cb619645458aa515a22b6416182bd159a2b3c1498db31b4e0b7c56d819314762ae42998ad704be1e760bb851d0f39295665881bd14aa2af655e82c905962b4255ecadd058e2c4252acdf5196206c40de8d5505020664028865914aa2b745508ab716222cec65f8079014a1aac3938699157a2bc414b81eb1ba22b2a55ec2811542))) (q (q (ReplayFast.packedGroup 6 0x56c0b983610502337c028817502ee298c20f84251aae297c52284c51ade2b0c14c802b03be0a1c37187250d3a0192531cce7197929766b3842515e117560b980ad06c20a04361880b19be02c402885e31bae2ab457281771462290c37184c50e4a371c66743df838606fc0e086c3101617541ef8a4f9b2636321efc1c3038206fc2ea815b02e602b41b082810d86202c66f81990152014405286ad0d5e1ca439286c90dc21c1435f85fb146231ec5278ab71bd62abc69e85ad07be0a2c1f980830532027451b4a4f82b605cc0df836105021b0c4058cdf033201440ba81771b36293c51984c51bd928c60b98aad02ea05dc52e8a43098a35bc6f38ac08bf70a04361880b19be066402880a50d5e1c9435f8db48bab05cc056836105021b0c4058cdf033202c42f18dd7155a29e45728b0502ee0b0c52184c51b8e340c56041c3815a0a04361880b19be0664028815706c617540e184dd0d8e0b1405286af0e4a1afc2fd892f9b362a022fdc5fb0d86202c0568157050217540e184dd0d8e0b141b18cdf0332136c4978c7b155e338453d492f815a0a04361880b19be06645568ce114f117ee14086c31016337c0568363033201440ab85d50386137436382c5014a1ab439486e102e6056c49785fb163924be0ad817305021b0c4058cdf06c202b41b1819900a2055c2ea81c309ba1b1c16280a50d5e1c9435f86fd0d5a1ca437084db125e31ec5578a7b02ea05dc52f8a45098a35bc14c8dbe925f05640cc8a790a0237a226ec6c3015a0d8c05880511bae137458f870f04ca335a2eac6c3015a0d8c40581570502337c0cc8051037a0a2419482c3014a175435687290d921b840b0800100120a1c14c82810d86202c66f819900a2029435587270d320d840548ddf05c90d8e05888851b862c746ec8362910b375c58e841d163117560b986c3101602b40ab81bd05120b0c194828119be066402880a50d561ab439387290e161b8426e85d5163a2cec2fdcab318f605d40bb8b2714c6292c2d68d6f05320a2a2eac28909b632f41a78aad18f637ca26ec0ad0d8602c42ef8dd70bca2c745568d1d16310a265828b0d18f6136c58341579ace136c57640ad85021b0c4058cdf0332014426e8cd3015a2a845468d07058a0292056ca3109ba1b0c40586590baa055c0568931051207045708b111b9216b458342898baa055c32c80ad126217ec26e83a50502186c30a81c30d8e17442c2892e815b17540ab85fb146206640288289015a07046f58dc514e902b62ea85fb19a6137414086c31016337c0cc805103861b1c05680a5058a35d40708a70851317542fd8cd309ba056414481c11aea2afa2eac5fb146213741d286c31016185430e81c5036606d44428ae11622372453a84a709162c1c2d684db135d055e0ab85fb1462334c26e82810d86202c66f819900a229dc6fa80a51bc60e9430a861d094e070c2ea86c69beb0a04361880b19be066402886ab0d5a1c9c39486990d92058c6f7c00100c929de0ab85fb1462334c26e82810d86202c66f819900a2057c53b80a51aea378e0e08d8d95c20b145884d758d86202c1408199016201440e186c7058a29c4576848b09b637a457386c107e21c841ab86ff074d29de51881990d561abc39387250da21afc05684f5038237ac52aca551b1a37a2056c6af0e4a1afc0cc80511b3617ec66986c3016202b454084db14f60fc46ba836714ed17ee5188cd309ba0a04361880b19be0664028811b037a29545708b11058a029435687290e0a37242fd8b069b930a04361880b19be334c0cc8051146213745888ae1058a029405880ad1a4b0fc46ba83671605055e51884dd074a0a04361880b19be185430e815b02ae37240e281b1036606d44428a75094e2b84588848b058a26bc2d68d249b930a240e084dd05121b1c0de83a50d86202c30a861d094e2afc2eac2c514e22bb424585d5135d2afe14481bd06c21b0c0b98a3119a60a044058cdf0332014405286ab0d5e1c9c39286990d7e2afc0bb8a6d1bd2122c52584c5158e345e12d8d0294db014451984c51a2e29b255fc19900a222146768a6a851305cc5188cd309ba0d8414086c31016337c0cc805115c22c4455582c502ea05dc0528a5b14821ab42628d6f0e522afc14c868b0dc20a226dfc2810d86202c66f82870516077c5658ac70b5a3722518c6c309ba0cf4140880b19be334c0cc80511b2602946838a3119a306c46684d959b2a2bc2683ccd309ba1b0c14080b1015a374c1f88d7506ce2a4a518c2810d86202c66f8cd30332014426e8d93014a1abc39286bf146236fc5784a3194620a04361880b19be334c0cc805109ba364c05286ad0e521b8436483291a0e05826eec3f307d935760238096946328c414086c31016337c669819900a213746c980a50d5a1ca437086c91aba0ca40b38d0780120a1c14c8d069abb05cc14086c31016337c669819900a213746c980a50d561c9c34c8361154e05dc51e84c51a2e2aea518c17305021b0c4058cdf19a6066402884dd1b26029435687290dc20d84166815b1aba378c6f78003005628c455d8a391bba0a1a6f7c2810d86202c66f8cd30332014426e8d93198937b65388a3314da35bc6f3c1df1bcd37a6028811e9bc705dc5538aa303be0a7c1434d5d8d860e94056861b0c2a07a41348d5c9bbf091c0334d5d8b0a) (ReplayFast.packedGroup 6 0x107405286ab0d5a1abc39387290e4a1a6438586c90dc21bf436d816114c62c8c20e80c3015e02ac21a8b1710de1a3414342bd89b6069c03c815f057a10c400d83f094db0d445574a3180b6055c051865f0cb6197415e82c3146210c41f683f10166177c1b385d58baa1052518c4db034e01e40288b230186107405286ab0d5e1c9c392870b0dfa1b6c5188a638bbe178c2f2856d14b22c5c6eb8ad51652297612a8d2c94b310740618051089613dc1d54a3180f2136c59180c3034e014420e80a50d5e1c9437e86ad0e521b8436486ab0e4e1c2c34c805b015610d458b886f050e1a346f7816090df01440ed800d0006078c1d480671a5e2b52346c1730cbe197414c868d012e0274023840a8d1b2c8c20e8a45010613e422242bd89b6069c03c815f09ba0af46b3415f96461074144415782ba057c0ab80a30cb21a342fdc34b1619055e32e815708620fb432f83f106ce105400d85fa82af055c384c4db0da3028c365c6590d870d2c583415789b6196419481570032006c057829710dd1a3603c865906522bb440584dd052e2b6459381db03d60b1c563824b00562cbc02880c308323354052856d0d5a178c39484350d1635dc58e43df964610741ef45fb8146196c2ef80b30bab033c30143df80a22c1c59180c3060e2b54160836183c6094466d415789b6057403c865906520d840ab880b052e076c0f583df09bb19641f0c297004210c41f843df80a22c5c5918ad5158610d4061841d058e092c2f1856d19a90d86194815d057b0af421384db00f2028c32f865d051210c41f683f106ce1054179c0cd01650a26028865915ce2c8c40580c305110af621384db00f2028c32f865d0cb20bcc21883ed07e20fcc010835706ce105415e836106c70a5c574436180f2030c38442bd8cb20af40598297019e2b7a179c0510cb22abc57380bf10160a2614b8ad503d60b1c140cac304b70294125802b19c5058e6e78b348147028c0d98cd0815b2cd433a8b2e814737843618281016202b40518a9518f6375c6e940a3815a0a04361880b19be066405880510146058c0d881b3036a29541b180a50d5a1ca436486e10e0a0bcc6eb82f318f60a2412d85d501c2059c194832b161a2c1c6f883e284b72a1412d8b1085e729e45728b0504b703840bac32902cd058e05180ad05021b0c4058cdf033202c4028865902ea07040df8a5504b60d841ef8c7b07c2058c36487290d5a029453182f3065224c436585d3156d058e0b1816501c20ca453a43e181621b0c05681c114aa0a044058cdf0332014452e8a5901490d8612d8175037e070405180ad05021b0c4058cdf033201441f0836109ba31ec53182f301c20ca4674816689bb2c84564842b883e355a1b0c3e104b602c436180ad02ea070452a81bf01460d84140880b19be06640548051014a1aac35687270e521a6436486e10e0a10ac26e8c7b0baa03840b38329160e299c1f145d594ea29ec69e83e289bb2c141948a3087c3096c05886c3015a05d40e08a55037e202c52e85fa84b702c436180ad02ea070452a880b1bae2b941ef8b05065217520bac0a3015a0a04361880b19be0664058805109ba05d452a81bd0d8e0b14538868d04b633a40b1425b8d86202c0ba84dd016202b452a86c7058a2a9c0de8a7106c20664028817302ee28f42628abb0056096c03186990e4e1aec6cd417589ba1b0c1b080ad06c6028c140880b19be066402880a50d5a1ca4364870502ea06f436383e102c6002c0708a7914e231ec1f18a7a87c31b4463d836107c20a04361880b19be066402880a50d5a1ca438286ab0e4e1a640518a6d155e2afc1f14a6d98f605cc14086c31016337c0cc8051014a1ab439487050d561c9c34c80a306c205dc5368abf07c629142628d1715852afe0288a67800a0192368c173015a0d8414086c31016337c0cc8aad14f205dc52184c51a2e2b021f0c17305021b0c4058cdf03322a9c5388177147a131468b8aba82eb1ab439487050dc21b2466f819902ea05940b1800b05120ca45828b1118f60f8c5834175833202a40b9828908561b445828aab18f605d40bb8b0714b629042d6804307c20fcc04c46d18cb20ca4518893118f619d46ea442b956e2c4453383290532059c00482868513365457041c38cea2bc2051c0ad05021b0c4058cdf033202c402880a3036606d41448a5502ae0d8c05286ad0e521b840e1842b18f61b4453b8675164d29de19481e78b5a079a52fca8109b629ea368cb3b09b632f2215cb210cea2c720e1c2810d86202c66f80b1015a028c0d98a55033201440da8363014a1aac393870b0bbe375c2f28b1d1632136c2238ddd162d028e05686c3033202c40e181c1037e028c52a86d114be0f7c63d8dd705e60ca453186cb0855298e542842514f51b2e0288dc487bf06fc0e080ad05021b0c4058cdf033201445568a7907be03843654a5f90162b946eb8a5c94ab295416182c5160a375c5884a5590162b845728dd71b251b4605181c3037e070405682810d86202c66f81990162014405286ad0e521b2437083df18f6375c52c86d102c20024070828d19e62a12368c1c30146296435787250d7e1aac39386d1038213d40cc815f065229545554a598d5e1c9435f8db887bf29e45728b0501c22962051c15b07be028c2ea8a5f085710ac55b4a5f8d86202c0568a5d0146)) (q (ReplayFast.packedGroup 6 0x19646d38db305260a5c14c801903b60a0412d82bd162d096e32f865b0866145412d85108d47035429b42bd8d5a1ca434586ab0e4e1a8c03c80511582290c01582bc850301e402880a50d5a1ca434586ab0e4e1a8c51c802b15862b5451d835d05012b0e02885750496335251cc6ad0e521a2c35587270d4601e40288ac314720d7401382818502021253bc2cb00f2069402880a50d5e1c9437e80a315ce2b345298ae51a8e10cc53b8a7094a715d455d8ae886c3055c1b0833d01461854578880b14a62b24565cd47062d294e578880b15ba0cf455e81a500f2014405286ab0e4e1a642fd8b01049e294a53bc51501c2120c6ac4a5380a219640338027005629346988aca8bf71aac393869915e2202c56e8dd114a50d860d28079014610dc288851706c2202c6eb85df15ca29dc2f285fb0df21c9c385844b15d129de4978b171463106458c492f8842106c591436181460d843f546dd80a219645698ae515ea0a5c12781db046917ee05184370a2a120c02886dd05110d8621b82958a2a144432f861b0c2a196c2f1858b00be096e24a853703870354059415782ae070c14a8c7b163a096c2fd800d161a0d840cd873315650d8659d82c5085201e402880a50d5e1c9435f836115b20c1c4974361858a10a41b0400d8bf601e40d2832900191c2632d865d0cb217ac2ff85d11291003663d8b3b163a10a41628051014a1aac39386af0e4a1bf435687290dc21c2c597800d14c615bc59c400d858a0d5c00683ef051a0fcc2e5844684b7055c0e18b3b052a31ec58e842900f22bb451883d7161a069412d429583860a542fdc0c3165d17a62c7857512850a560e18b27052a0f5c586436180f201443998ab303360d821ebc0a319990a560ab81c31676109403c8051034a0b2c05286ad0e521b8414a880b14ee2bb214ac15703862cec2128079034a014416580a50d5a1ca43708ad9052a2bb42d6832903c60a3214ac1c315b2055c59d842500f2069402882cb014a0f5c57d824f052a17a459c42958596029435787250db619643748299052a076c11943d78d5a1ca434586ab0e4e1a8c0e1807900a219646d98293052e292c14c81db004e0af6384808507ae0a060ac800e8387055c14081c30bf6334c0ab8dc300f2069c0e18281162217ec34782c500a2029435787250d7e1bf435587270e160af458483071b3629f266bc56f16652c4e33a8b3496232c445898cd3817e030c668cb0916531ccc5584b1382ae370c03c81a703862c4434782c500a2029435787250db61bf435587270e160a0463d8b29057b31ec0518659057a2c4a594cb291631333e051865918af0d2c5684b29858a01446b28ad696270d2c5824b1182ae0a040e185fb834e01e433a85fa8d1b0d9c06784148bf717ec0618b348bf70b0c6e18051014a1aac35787270e4a1c2c37e8c7b1642370c59a82bd80a2140427c83a7088a0d5c1f983ee8387028c32c81c3057a1126405868c857b0af40ab81c30d1e0a040518659146211241a58abc8893196414b802107de0fcc0f582930532185463d861b0b1e370c0d3807900a2196c32e80a50d561c9c351870b0e1217ec6d980950bfe13e45888d0908922b5c2ba8b189623172c2e68d3f02b61f7a347c6c716210af61408c7b02ae370c0d3807900a22bc456682c914621a3c36d82c904a2358a0e1c15714620af440581c2948b15bc5774a31818202dc0618ae915f236cc52342bd82ae0cf455e82811b86069c03c8051014a1aac39386a30cea0af2384c027011117ee51d8a43147215d41258d38857b01e4051865915e20a4c14b8299004207ac1f78acb07e6315c015808914990a060ab84db16560a0457382c51b86069c03c8051057a029405f8aaf0e6617ea15ec15709b62cac1408ae7058a069c02886af0e4a1afc36d8dc1160e0af43848ad490df15bc594428182ae136c5958dc3034e01e414080c1016e2bdc6d98a448bf719d4583428180a21964405829715aa07ac1648280857b01441288cca82af0af40ab8c7b08620fb41f88b1d07e60d5c597841b0186177c2f185e50ada111c62a8a6282af0af459780a30cb2055c5188aed10de06942fd486f8bc615b415e8b270832030c03c805114ba2c344378abb163a375c56c8b390582078c563c25519a92aee20c80511a5529762f1856d0832030c03c80510586029435686af0e521c9436486e10dfa1b6c69e8a63163a375c56c8a5d1671298e02883a89463177c051865b0cba19641498297003202cc170860282af0af45938b2f014619640ab85fa90df2c9c20c80c300f2014437e86ff0e4a1c8435786c1014a0b0456c8709860e366c52f4157857a10d458e835d01561064061815700f201440d2825b15da0b0c05286ab0d5a1abc39387290e4a1c2c37086fd075215b42ee85e5088e0fcc1ec83f507ee0a2c5898a4b0532350a12dc0510cb2202c14b8ad903d60b1c12d8ac68da3030405b8a3e8bab1c2c22343df849e335215ec0a30cbe196c32e83df0bbe0af41f685d507e10af615e870887bf055c15e86d109b6069c03c865f0c2a196c32c861d086a10c458b8b0707be129c52f848b09f2248439985328da3136c05186590da21374346c34b15c10af6051865f0cb6197415e843107da0fc42ef85d580360d9c2ea80b2857b0af41618a3109b6069c0ab807900a2297c59180e10186) (q (ReplayFast.packedGroup 6 0x9458487331562066c21b868f085e105c03c805115ae0b242ba8251050233540f18ae884b300940ab84370d1e0964162842f082e01e40a9805106c211245838733060e34cc68f8a7a889311240128157086e1a3c12c84330cb6197432c85ad0bd2250c2e685f9129117a630d86150b0911260ab842f004a028c32c86c3082e01e40128157086e1a3c12c82c500a2057405286af0e4a1bf435587270e160d7455d83a70906142c28b85cd08950d860128157086e1a3c12c82c5085e10cc20b807902a60144030861b0c2a163c1b0844915aa354412886948893055c21b86150866186c2c780250d1e028c32c85ad128615d462b4361804a055c21b868f04b20b1420b807900a2057405286af0e4a1b6c6b28cce84b3055c21b802506c20964405800715c109660ab84370cb619741b085ff004a1a3c2178433082e054c30d86150cb2163c2248293053209640ae85290aea1c2456745298cb234fc4a242598a5201e4028825915ee2b5412785eb0dd114a615f82c9159d1126028806115be2b34127857519910d8601280a30cb211240128157086e1a3c2178433082e01e405180510c3618542c785290d9617a41b08db315c22b3439982c914a635ac34b4361804a29041b08733033628da2f4c65f0cba01fc1fb84110cb224442e8890e8a5300940ab841700f2028c0ae815b0a5202841b08db3199a2b821b0c02502ae10dc347842f082e28f41b08a3a8a5300940ab84370d1e10bc20b8ae715aa0d8616482808143009c1ae83f7010e1a9c35287250e521bf43868360804b055c0518025016a030c05081630ba60cf455c416388662c62050c157004a02fc05b80c3148e030457c82bd065202d40518061074a028428885d302c60fb455884070a520f2a2e9c05d016502860ab842f0141058e1d28d7f16462cd42d68162857b291c6d98ae88143009406180b7018202840ab805108562c8c57c8a4706ba36cc57481e70e521bec66b83a883cf1b840f34163874a186c30a86590bd22b5a012c157014600941ea8c7b085e14440b182bd051a2c6432d865d083e35b465e42bd82c6055c0518025085e144432d865d0852106c59a8d6d051b0fc41b3801b07da197405980cf18b9058e0128157085e0fc4051851107da0fcc1ab851509060af41618079034a014405286ab0e4e1c2c35787250dfa29dc28b84451aad009615e8329034a055c03c80a300a2009420b8515090624bc0b18b1700be351c53d80e1023e1b0439086e5051a375c595841f16450a3653d84170586028c56a81e3051a1a7c2e9824f1656176c57b416382ae00944978417084a10640b1833d01462ae630a8acb1631176e30d86150bc6096c2c54025857a0b0c0d2815700f2028c02880a50d5a1abc39487250dc21afc01285db03ce2c5c6a38433157229ea2edc025057a0b0c03c81a500a2029435787250d7e1aac393870b02ae028c26e851509062b0456185db157e2c5c6a38a7a9587028c288851710dd2b0605184dd0a2a120c0288d55158521be6e785df0bca112a2edc1570146137428885170a2a120c15e82c300f2069402880a50d5e1c9435f86ad0e521b8435587270e160ca427a8ac103c60a341ec8abf158621bc56385db0bca318c6a58a7c958f01442b68cd5049e095457f4ac39642351c5424abf834a01e46c3486f89ba014405286ab0e4e1c2c051886f157e2c8402f825a957f01442f1856d158e2cca437c0a309ba144428b844489bb10cc21b8b20804b0af41618079034a014405286ad0e521b8401281e700f2069402880a50d5e1c9437e86ab0e4e1a6455f886f14c5079e19482c300f2079a1efc045013d009615e82c300f2069402880a50d561c9c3858157014613740128b2b086e177c28885e51646145c225402580ba0af41618079034a014405286af0e4a1bf435687290dc21b2435587270e161a641948157014634f41ef8abb06c20e9c2b683f307b20fdc24180250516145414c80ab086e026c52644dd874a055c30d861509ba2cac21b8d7c89bb0af41618079034a014405286af0e4a1bf435687290dc21b2435587270e160ca40ab8d3d07be028c0288361074e0f64241828d0a2a078c21b8adc87bf028c02883df085710dc59a436180a20e9c68d8444857b055c15e83d506c22b0c26e8c53085632f2561c3d51ace106c5744361885e0fc40108659052e0d8253bc051074d0d86051842f0a22145c1f8835707da0fcc1ea8d67148a1be4393870b088a2ba215ec361057a107c2128b22857b0d8416581a502ae01e40518051014a1abc39286fd0d7e0af44058ae714722b946a38433157229c2522c0a300a20f7a51cc80b15d2291455d42bd86c20b2c0d2815714ee0a0415e8157034a0b2c03c8051014a1abc39286bf14722b06051805115a6351c2198a6f1573356c28a4a398596014451c80a494e701440918a729473028c32f865b0cba196414982970032076c0f582b7147210cc28a851101661254066853694731abc39286db0596014457a8233849e08ca15ec2cb00f2069402880a50d5e1c9436d86ab0e4e1a641d2825915aa354457b824f046a000c031425980f2014405282bd04b22b3a1efc51509060e9a12cc6ab0e4e1a640288659052e07ac55c802b04b2019a15ec051014a1abc39286fd0cb215d455d829715f2076c1ef428180f2014405281570146) (ReplayFast.packedGroup 6 0x202c02e802500f201440928a4f014a1ab4394870505122b84347818b1a4a2c1a144c0a10dca017405181c309ea19d4144412581421b94405805d004a01e405180510bbe179409283dd03862aaa1eec4f5050a19c2092c6e50142178c2b685df0bca202c02e80a303860e9403c805100c20f7448780a50cde04921eeca8f1a3902860518659069602820c5c35d07c5055632c892b09f6247a050c0a102aa06940ae84331609055605086e510161b3c527802500f2014432c80a50d5a1ca4382815515c22c143478c7b08662c1c58680e58b5a03941ee41558dca202c3678a4f00f2014405280a1004a196c32e8659092a19d40aa83291262172c2fc893282ab2bb42198ae481431b3c372880b004a01e402886590d860694351815d15c21a3c2178b0706ba16b41ee89310e0e055439280a10f9e1a74520818b14b600a403246c38dca202c3678a4f004a01e402880a50d861ab4394870512222c34347842f160e0d741ee49118dca202c3678a4f00f2014405286ad0e521b8436486ab0e4e1a6436180ab004a1c241948167000200240338287048e36f2384c80b15da10bc2fdc6af0e4a1bf440585fb14722b9a361c6cf00f21b0c34787090ade2c3a384c051014a1abc39286fd0d561c9c34c8a6714c51b0e03c8051014a1ab439486c90d561c9c34c80250d8619d42fd46cf8dca202c012807900a2196421b8431086a057409e8b0515ca2c7458b815f86520b0c49880a50b5e19cc356872901c71b24071816682bb06940d38b0c827b10dc372880b00f201440ae80a50e1201e4028815d014a10c421b86e510160094142890f02be0b0c583835d161e099436787270df20e9c245848514ea04f458546cf80a224420afc6e5101601e4028815d014a009421b8285121e10c4570815f06ba24bc2ee85e515de0994367851915d61fbc34c87270df20e9c245813d14e11b3e03c805108961c3c38887250de61a74367806700020d1c0b342858cbe196c0e2851d0a660a12497c80b00a215b455d8aef0df2099439389118d3201a20aec431086e1b94405802500f2014435586ad024a1c9c394856d0d321c2c36485dd0bca112c0ae8b0d15da2ce4194826502ce0004033415d88621abc39286fd00a20574583835d09f60e9a0aec4fb02b9243e55582c3154d1c2658682c315d90a1632c892b13a60a141a38ae0824b1abc39286fd0d5a1ca43648abb14c6049458346e5814633346c840e59bf224c2071c0e501c61842365c5711665096602882588d870ca46f78166878b107420c83c48d83094402880a50d561c9c34c80670006335235ac65905261a5617080b287bb0f8c1ee8ae107ee36cc52044958d5a1ca437086c9034a01e465e85fb1a7a125224bcad90cea2b7224ac6ad0e521c1436481a5082e02ac0128079197a17ec1ee832907e60fd41fb8165162a29340b98295808e0262144c65b0cbe14cc012865916762adc2fd851d15b509661d283a707560d5c1ae83f11aa22caa0aec0510d5a1abc39487250d921bf409283a682af055c2b88ad9091629ba0abcb3909162a0a092c1a5004a01e4005835d02ce0ca41444025804a334c1eb80251612009412c815701461454288815d052a125c347841f1016120c03c865f0cb6049439983070d4614dc24a8ae514f20b146c34125804a09640ab80a30a2a14440ae8295092e1a3c20f8a550249125e30a861d1bae2c1418382c98976128a14ac1570146096401282950d1e107c1648abd02490b2628885150cbe185432d87330a6e125c18a412582ba055c05182590a2a120c012807900a22c146a38a7501c2068c092429584b2055c32d865d1ada028c14a415d84b2009434a815d0592372c0038b0887cf0d5c1ae83f11645057634a81570146096428885170a2a120c012807900a2106c1f3880b08921a3c0038ae115e60b142f5844b0e1e1c4439286f30dfa1ad41d580a502ba1c22351c153033634cc1838aaa8d3f202c574469584b2055c05185150a220b2432f865b0ba612ec35145e9819e174a224c41b0bbe178c2f284458ada1112164c3a504b200940ab807900a235fc347842907ce0b2422486fd0e4a1abc052819b19a114a63998b08889310a41d280a30a2a120c028844906ae0d741f88d5107550b261648ad6889310a452243e7804a0e9412c8d7f0d1e10a40ab80a30a22145c28a848300f2014429483e7089215d434a8ad1058a1ccc052819b15491126028825902ae028c28a84830a22145c01283a51afe1a3c29483e70852185430d858f00f211242f44695874a19646a8857507e22b3401082968bd310a469f84458756315422543e788520e9435586af0e4e1c9438586fd088a0e9c1d583f306ae0f9c6a84529804a0e9412c8d7f0d1e10a430a861b0b1e055c05185110a2e1454241807900a20d741d386f90dfa1c9c392870b0d5e112c140844982ba02941648cce850317942e6852884b300940ab8433086e096458282811a510d8642885d110a90a0601281570866096458284370d1e105c03c80510e662ab40cd828110160c1c572844914f10a060ab843304b200945828733155a066c21b868f085e105c03c805115a60b241288281014a34446b14259804a055c21b8259161234a4012815704b22c2421b868f082e01e402887331562066c1b0880b060e2ba453e8449858a347a1b0c25902ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4194816702ca002406e8173050e0a6414e829b14c2291c5628dcb009202ac04b40e3834a2c22034c00100162be2000c00b0cb619740008603083e106c20c8cbd082e177a000c00b01c634a4005865b0cba038c2ff8069004a01e405180510cb204f40b1815f1016293c19581a5014a1abc39286bf000217ac33a893302ea0ca414485148003038c0af880b149e01e4028802500d2002c32d865d0bfe04f419581a5014a1ab439486e10d921aac393869902a600020afc163027a002c32d865d01c617fc03480250146062c0af81a5034609640ae415f81c62af409e800b0cb619742ff8069004a01e4028865904661a3c568832b0bd6057c127856d0dd2335414c827e8467038c09e800b0cb619742ff80250cb208cc2f58343126508ce0718abd00f2014405286ab0e4e1a6409e8add049e019c001823282c704f4005865b0cba038c2ff8069004a058c4058a4f06560694146432b8d1e2c1457085eb18f60caa146c07900a2029435687290dc21b2435587270d32202c005865b0cba038c2ff8069004a054c146843302ea19d4000caf11b6e0002146c65916422b942f583291265058e09e800b0cb6197407185ff00d200940c5843302ba009403480e30016196c32e85ff027a062c63d8abd00f2014432c81630d1e2b4458385eb049e279c37485ad05320a4c5704163804a01a4071800b0cb619742ff818b086619640b1829703b6125c119c07900a2029435787250db608ca0b1c07900a2029435687290dc21b2435587270d32038c034802502a605d433a8af11b6e058a0c5c61b0c2a2c842c7815e827b002c071806900f201445798af51602069416580a50d5e1c9435f813d07ce028c28a849b090629ca09ec00b08660f9a071c3d700d2002c012807900a2196409e818b1016372c3ce8437086210d40ae8b17163a2c1457280a506521ab449887290b5e19cc07142599a1e29d20c5c00b00d204f46e5800b00f2014432c8437086a05745698b05058e093c05286af0e4a1b6c0c5856d0bba179437482990526332c572418b95a6014469686dc827b002c57a84351b9501a6005835f1a52002c32d865d06be17fc09e802501460144034880b051a062c0d2815d0d1e145428885eb02be120c28b844483170d7c034880b149e0094005865b0cba17fc146813d00f2014405286ab0d5a1c9c394870b0e0a09643478ae10bd6062c2238ddd160d09661af80691016293c03c8051014a1ab439486e10d921aac393870b0d320094005865b0cba17fc146813d01460964194800084b32bc42f5844b0cea145c2888aec80d3002c32d865d06be17fc09e83a5004a01e4028861b0c2a2af42c78069014a0694347815f15e501a61d286150c36163c32d865d0bfe028c35586af0e4e1c9434c86fd04b2120c28a844900d2057e2f5815e80d301440348adc88932bcc58083e78cea2bea1afc00b027a372a034c24f00d1058e005865b0cba180c000413d8016009432d865d0dca202c09e80070bfe0a340b181a502ba1a3c570842f0bd60cae58385ad13cd058e012800b0dca202c09e80070cb619742ff828d149e01e402880a50d561ab435787270e521c9434c86c90dc21bf40b1800106520cac34785eb13ce16ac2e88a63075618d41af86108003009403c80510cb2059c49980010012019c1698286851b19646d58b011262070e2e5893282c7196c32e85ff15c22b7c57885eb13ce19d42e88aed157610bc573413d8dca10dc09e815d060e342a09ec0a30cb20d2c09e415f93ce17444f14125805633f2050c6030bb9002e05186e500ba202c0058417001a02846e78dc3024a1a3c2128060824b370c01280a302ea096c58c40a1801a105c210842700c32cbc591828d0a21003620b841b083e10641e28cbd0a22375c1468b1680171b94030800b034a14a4351400b814619641a5800b00c21b94405802500f201440068dcf14aa029435787250d7e2c245898448801b058c00680a1161219d40ba40a1966a003621a8b1880170f5c03086e5101601e4028800d0142293c0528b09001601e4372880b00c2003458980a180a2178c574856d16120f9c1618d36801b0184372880b00f2014405080e5149e029458486ad0e521c1403080e50dca202c01280790e120034217842b03162c8a072c437165d028603086e51016009402880a11612018458940a180f219642188b231612057c57440618dca017405180a100c206940e186a280c30f5c05086e500ba01e4051805100c2295405286ab0d5e1c9c392870b0d7e03940928449161a096c58244499016017401280a30cb205d428a851115820a341448329126216b412d8b168513120c0288ae50936355453841758cb22c745768b3b18f60ca46fb8b26824b375c5618b1c81cb01e402880a10dca018452a80a50d5a1ca438286ab0e4e1c2c40580250cb204941448ae10d1e2c1463d80e5160d049605086e500ba028c6eb886f0a3a070c556406181421b94405802500f2028c028812500c2293c05286ad0e521c140058ae10d1e2c340c58511051a2c1a005c6af0e4a1bf435687290e0a1b24372880b004a01e40518051001a14542888483051a0e9c2fd800b02e90036012807916762bb4006818b164d01861d286e510160f8c0308b0c87c7028c02885150a22120c28b844880c301845768a5d0cde2c9a092c0a10dca) (ReplayFast.packedGroup 6 0x28c0288659001a005c5488d8b0d1e05c46c4801f004a01ec16285ad160e0fc420b842f02c62c340d58cc4804b05d400bc00d0146197c32e8029002e202c032802b07da0fc434685d2802f009400680290146019400080a3152a2a8402f825b002d00960068abd0052000405180510cb2009428a848300ce0f541f683f107e6008400f835706ce32d45498aa1151635340168429075a1be438087270e2a1bd436f8381052e000401a853d00a22a3469682550496155a033c0290146009428a84830a220e940068abd0c2a187403386d90591019e1d28ac9000201445508a8b152e00ac2ba835d1b4e0eb4544870103ba092c38a86df04690096006802901460094032c65f0cb206a2015c0011b9900a6014802b000200d40518659085610bc54c8b2302e216b400e8362805700340568029801a0004014806700d201944058d931a8200aa061c3b708710196000802900ce01a40068abd00c9019e0578001006a028c26e825b085e05942d68b1680cb030c20b80a300a2196401586d902e2007406c829700ca0f5463d8d6714f201ec6564065882e000401a805100ce01ec05286af0e4a1afc03285ad023a29ea032c05100c9019e20b805102be01f40528d131abd00ae0618417000200d40288659152a2a8463d8d85152e369c6d9829300fa2a2451a8299014a00ac1fb8d45011100a60068d410051019608e8a8480c313ec4d64029800200d4550802910160182014c00115420b2c0618417006a2a2c2ba802900c336142178016805300040288da71b662a2451a824b0d1100960008aa1002f19d454e400d8002028c32f865902c600345488ce502e2005c074813d0002362c5488d8900a2105c2188437086a2c1c5868b0506ba0192006c0010146197c32c800d03860034051802500c235fc014805f04b60f12030c5df0002028c6eb85d3152a035417182e1102100a600685df0bc615b40b180010146014430a8d7f00be096c35a8069062e1b645458a9f058e095465f40258bbe058c1d2841b1afe0f8c0008069101617940b180a300a2174c06a82e305c2204454e8687150d003600681630002028c30a86590c3a105c2188437086a01a401480251532039459186d902e201f453e84a701b2122c48f83471ab100a6000843700d210d420b81630146014432c8165152a01ec16186d902e2029453c80d9101d0096000843700d210c420b816301461964012815f152e2c9c03d82c3005100966a0807d01c6202c000843700d2105c0558163059a014454682c300c2009405283f307ea0fdc2b686ab152628d42ee8727008e026c34c82df153e363c3f6825f00cd038e000843700d210c420b8163014619640718ad502be2a5c59382c700f600a2071c001086e01a420b80a30cb2038c36c8171003a0a5c0ab82c3058e2b320abc35d00fa058c0288025014a1abc39286fd02ae0e9a071c001086e01a420b816315160b1c0128571153d00360b180010146197c32c800d152233940b8801701d204f40008d8b1522362401a8051082e10c421b8435160e2c340c58b04801b058c00080a30cbe1964071800d03872a640d4cce502e2005c074813d835202ca006c16301c60004051865f0cb204f40068dd7152a33940b885d301d206a2006c16301c635fc63d805f027a177c2f1856d001a0b0c03d8001014601442ed8069078a029435587270e16070c3608ad4838717940b18001006a0f64223413d82c6038c2ef85e50bc615b400682c300f60004028841b07c601a4052813d0d561abc39387250e161bf452c84471bba2c9a0b1c001014602fc05b80c31562291c67b8a9881c7000421b8069086a10c420b800d058601ec05180510cb2029435787250d7e070c0b18a9901ca1b640b880e314f9070e00080a300a2196454a86d902e229e406c811c82c7000405180510cb204f454b8b270db205c453d80e381b233b2014c6d902e229ec06c8cb0801b0004051865f0cb2038c0b1880b15d22a340068ce502e203a401485d30353033c06a81968053000454686d914e21964051817101d2295c014803500a210c421b843502be2bb40b2818b87b601962458065074e330c34c41758002028c32c8a9102aa2b820b1c0e30002028c0b18d7f0bc6177c02f83a50ada1ad46b38ae9159a01f420c82c704b601a4360416381c600042188437086a058c0b2815f00d20b1c03e84170002014405286af0e4a1bf409e8a9901ca1b2c36c8d2714f9059600080a30cb22a540aa8ae482c70004051865915160554566415f8002028c32c8a9715ce05566918170827b000401a83d900c101a60d481ad15021b6454e406180fa014401280a50ada1aac2ee87270bca1752012c05100fa1a5c55d4001804a000406180bf1651009605180250002030405b80c300d20182071c0b701860af2030c65915f22c2459a82bd065219d44988b2f0b5a2c8c217806081bb33c437d40698002030c05b80c1016a0094051865915f22c2415e83290e9e02cc21b843501ca000406180bf1562009432f865b1af20554005c4d50a590006000800b00d2105c6e5400180d2000459a8429084a35a2034c3d700022c2403480dd0002002c01283290cb224c432d865d0bfe070c59a406980d23644405834d15c1037600080e300f20144034800b1b22202c3ce80a50d5a1ca437086c90d3e2c24000800b004a)) (q (ReplayFast.packedGroup 6 0x18942b2424580ba0912140c62708f509fe312856284bf18942b5425b8c4a159a12cc6250ad109563138480849f189c23e424b8c4e11e211ac62708fd08ce314830483cf188c32841df8cb20ce20eec659066901961ea80648387106c1e241b18c7232620d4c629060100060008a2e82eb00045154165800228a20b1c001144d057e0008a2482bb000451141578002287a09ec001143903e60008a1481c7000450940bf800228b2052c6850cd90286260863b0c9d01a62e1840a80cf017c1df406599f6000e6a08003152e36444058dcd02ca2a541ae842115222a341618001142e337c54c806700ca2a1a033c057033e031c05286ab0d5e1c9c392870b0dfa0ea42b685dd0bc6179421b8d1d15390026430831b1125000e004800300020194510400980061854004806700020d3450f40678006364430a80a100d20024194805d0002186c30a865b0cba19645128a2f017e16b40da825b0bf2161403340a18006000430a80a100122892050cd91000618540348009014102b60d880b2814700841d140a1865205940ae80d50002184c30a865b1446028c1ae80ad04d2194418080a10cb224d418d88a6815b05940008a23145a015c19482c301aa202c66f86130c36197432c82e51a920a6450d856503be366437187250dfa0ea42b685e3086e313440485951259028e0008a2701aa197c32e8659142610441fb890d014331340da84370ba501a66c880030002202c50e80658c2a002609d8312800700240018d008013000c004815e8057049c079401783d208aa004cd910006196c4058009002e197c30a802b0ca614dc28683128057202c32d80170cbe185430e86530a6e142c012c12d0945005e07c806502ae2bea004cd9102ca000c32d81a51016009466f865d1b9610dc07c817502c604f435686af0e521c9436486e10dfa34f4050880b02ca05d40d2856d02ba0ea458e8b19155a2c7c26d80c90bda0f72001c0091b22000c0008017144100260048001144a364400180168013000c6c8880b19be005c00440298772128a00bc65b0cba17e4069826d05d500260d2880b149e000432c8a2f143a10942d6832912621d4c0f387290d5a005c052400381463644000843702ca177c2f185e50ada000c5108b07155601a45848029160a015c1ae83a90df21c9c385844b088e147c1fa8b0b078e2c0a001cd91014610dc2f1856d0bbe17940b2880b19be06940018ae7164600ac58b82c300ae106c05286ab0d5e1c9c392870b0dfa112c68d83aa800706946c880a3086e178c2b685df0bca05944058cdf01c609b4069815d05ca0a640d482c30386000c0048ab1155a02f41ae8a370752352437d8aa30e52077c3708d9880130b0c14c816502ba178c2b680c70172373c0ee835d03be366437387030751000e19482c3053205740d285e5014a1aac35687270e521c2c36486e105163664004800303be059c1ec80ad088e077656282af148d070e0b2843700a6015c53c81bf0ba506a60ae880b154e2ba457280c700ae0d741d486f90e4e1c2c22584470a3e0fd457583c715c5062e0c58ab1017a28da0c5c0c70172291a0aec4211461038e0008a1d002e289c51182c30832015c1ae8d36814736444058cdf02ba038c5838ae1161a136c0518b0d084600045108aab101605945848029160a0a1428e8057014a1ac439087130a0a122c2428a75027e2c2a071c0e3069e2aba071c0e31bb619d41a78ab681c705746c8880b19be184c30a865b0cb2038c069816502ea062c0d4826d05ca0bac14c85e50ca207740e180c7154e2acc19484db126a0c7c40441dd869e2ac20e1c0a50d5a1ca437086c90d561c9c3858ddb09b6070c68e8aa683870ca46cc800902cd06a6161890f15da2ba426d82848317105c210888482eb196c32f85330cb2015c5728b1d16322ab4194851d0ea1059621a8dd681c7000450e832901c502fe00080be82c7197c32d865915522bec26d853315f214741a1892a82bf29b457b415786a22aca09ec13d15f22ac459780c51b7504f620c80a50192031c55440f99bfe2b7a032c4db0cea0192072c4d50a6d038e32d865f0a66000432c8c4d1456289c50c851d125503062298c46817f19d451540ad9b620222051c68f0b5a2c34555865f0cb614cc584851d13a5019659d865f0cb614cc0328b3480cf0a044a440658cb20ca433a892b0a3a2ada01ac0d3016500ae59180c7155d00a658480c71555005e0008a19018e289a006cd9f0bb9000632c80a30696000405180510cb2003400b8a9115e6362c36c81710052007400f80d9006a2c1c63d83f107de2c1420b8431085e0fcc0ba8297149e1a3c586807b035600ac05240358002005c6c58a910cb2028c0b880d9001a00a401a807d00ca2b444058ae1004a16b4347806900ce06ac3f58b0c80cf014403380a480d3105c2108dd71609019e028880e80cb01f400080171b162a4432c80a302e203a452d8ce502e600340148d8915e6354c34d87290d4a01940ce8aab161233dc52083f7010d0196006801715e600046c58a910cb2028c0b880e914b600a46a986990e4e1aec35582bb00fa036402880a5023e105c21184830a2a2c32015c0510d561abc39387250e161afc0158a7d19da2cba015c5eb088d00a605180bf018234843684017801a350400b40259bca1e7456f4017800203e2006c001006a) (ReplayFast.packedGroup 6 0x6ec6204a578a7e16da52ac2010549294e26c8c5a8e3b07fc38e4a4f8c6a19da526c4f50a59291e25a824a948b130c24f4a41803a00441164a3d807e368a51dc4370477070428841e383c608ea51cc049023124ee2ce8597127528062ce8597140128d61bd86e2892312b422784909463139c1404a2f81aa11224b6c5fb0aae14f44b640c18a020302516c0cf055e0ba2515c6411453150c2c24a2784de289606982ea94470cec1548c7e902f0c7c40b449b8c86126c18a4a2193460dec4b74499893232ca50fc51f089511fe065847e943b18846308a1b8a96008a163c4b10c9907be0f7829080ab0b1c02a4a19885e144250bc2e50b7a0baa34bc07900ae12140d3869707b528560c380989427114423643d7805e0f5a282c643062d0f5e0bd83d68597141416586c4929317342bb494580be016c30f8617094d057e057805d00b2006c1f8806580ca057a4a1c543050924d630f86170945163629d85548b13163430b8588926718b433b46b58b861ad234dc343193d0e062dc827e85270e04149869a925f113c236492d80be01641e8492b80ba016c31e8314923f0aa4172491180ba016c18a490f80be0174486c5430b15229e30f81f4910b0cdc14b4873802a006c0108c3f049d180605585e285830d9c1f4416789b6059a11dc2c1047517f62fe86630c0107360e6879c90df0c6c46f48118c5e1932407c45b1013190c31047ed899a32a23f5c53d0aa91e7627585328f2b1dd430585b08f2318b432644698c1611a42ac478d8a8609fa201c08308051e0e321849c8eeb13e426f45c98b9214fc2d847698b860254159475d870e0e640114759808e027a3a9c07504f51d4629d86108e9f10fc29044bd897a1b0239ec07502991cbe27884108e57133c14047298b8e19e2393c07509860ee41e7472580ea053a391c0f503291c8627384b30d211c7e29e85568e3b167c2ab4717850616ca38ac45109f2311a389c4f909c11c46228846e8e1707bc122470984d20b92383c1e904d20912382c5d10ddd1bf6141832c8df307cc31046f78cc2196c31081f306751bd608582328a3b147428c851f179d147660d851d17991bce06782ab01351bbe31986788dd30354373c1b30165098606a8251836a02ca126c24d169609445fb424d84c609341308b468dcb0ec401146e38a7a1562370c3f7010d1b7e02680228dbb152436dc6410c411b6604782b28daf10a42b783348da716cc19e86d184fa0772367c6050ced1b3636686cf100e167c47f46cf8b4616743ff46cd921620142d088fc89af0fd4290428989ae0a222fdc53b0aad158e22784ab08dd13262e6867883ab1684326418189ce092a0bfc63d0cfe079a03dc5cb0cf101de03d879500ee1a042fd878280ef0604395807900ee05fc0e284c90bf61e0c2b18536830317ec3c184eb09921dd403c807d00ee13743ae81d51952092c0c087588d970ddc23645fb80fa01e42ed87748a6b187c13f44c98eea01ec3ca807900fa17ec3c184c90a691b2633f866c8d8716e430146c18c76321203dc07b0f211afe27d86b90d770d3c291418186ee100203dc18100f51ad604a84148d6304b4357c643094d1ab632183128d4b0e5422d824e8303060418f831b0e5e1a9439e46ab872a0952352c21b04651a8e06a852d036a31ba34fc6830cd91a7634185368d3313d433b469188b60a02346c4f5193d1a2e263824a8d130e6c12c4575844206a20c0c77501ea01e403e807709ba06042ba875c8d0f12a42964675895a11ba2dac5cb0b690cc61a183308ce30cf419b466f8986195e03a83d28ca7190c096865189861282327c643025a12e42504613872a320a2bac5750e5517ee03c807d0bb713e427141d580f201f422681d48baf18b42eac34f0cf516be1c884148aeb04542ba45ad822608d22d5c5470a8a008a2bac31b0e7907562728774839b07540e680b28ae30424140456b81ee06022b4c21b0351159e2ce864c8acb131c296456380f201f427387750a6b13743ae452f85da0cca03dc78d00fa01ec2864529838e05fa286c53d0b6d137622884e4892f0044113449587da0fc41b38c5c80a7014c245833918f2047a240c17b010911fe01d809888fb170c209447b8bce15bc2eb447989aa112629a86650a5d07b631081ed004615141174445897614b221cc37106de1882161c07b05861b32215c43300cd06f602d81bd0165009e01383fb0ed2367404340ad80b602b2212c53b0ab10ca6276866c82c30ca40d2816088470cec1a543e7993608b21f1c1c118d90f7625a845b19510f6e1ac832a87af07240438d4f0da50f1621b85e086170c2c31043bf85da0cb21d6c3fb010d0eae28f81c886cb0d9403343a9872209fa1d3c01d193608ba1b1c36b004508e633f8c5a80ab015411c435f821631421a3c41d1a390ce62118d2680c70354175405180a2018a0b0c07902c1022603b808882cf01e40b3433580ae0ea2042c07701090cae02b83a6860b015c1d5423780aa08da11dc0550475047e029811e8243014c090412380a6048a08ec0530239021e03b80868143188c05043018e4a1c7217ac72710e50b86379871e85971bcc38b42c98de61c4215ec7150e450aee38a86d6851b1c84146428b8e520a2a149c7290ded0a3637782f4801f1a44007428b8d16003a070c0e100a633e2144c6230cad0a1e3118c64850b))) (q (q (ReplayFast.packedGroup 6 0x1fc25bec67f07c217e25a5cb3f12621f3c4c489db01ee0bb417f81f703fe20e416f8272866714741998b3b958e0a5a597c3f115970dd41b3827e958f07cc565433384fa0f541998a629563190418843339562143419988a911ca056c3d74ab1915a23a43d98a6782b613724a4c4310bf1159e14b802107e1147628e8a6704fa0f544a4856715620c6c2da89a69453118c0114567929214745338567063628a2408c597102128a63e6828f04fa0f5451485b5158e27a2584c63f0b092b1e5638ac914192b1e31985cd09ba054c442833d0cf128a663d83d51422295c5158a0e92930f5413e851d14ce159c4a48a290b6a2b1a564c3910f192b1e18f8c3d0722097a514c3d504fa25243e689071452185c18f8803042e0a12514c28f18f62b1c19e8ac914522402564c5cd19712b1e4428313157706dc076816a8acf299c28e8c7b04fa0f542b38ac714ed159e2b38abb150e0c6c4f487e508a203dc237847109be12a41bb8501139a2b0e24f844902760f2a55dca63121218b45648abb09522b0a562c4bb09391f3621885de8f2b12a424e45679612159c5398aa1165e2b143ca850d0f992b1607b8ac50b6e12c4305846e8acf159c4d28991134e26244cc859d0f2212a4257877512fa2ca622687828acf159c4fe89ef13f616743c884a9095a26dc561c12d093d159e5958ac30fca159c3ec4ac381ee2c4c25887111586276a589caf913d12c265848b291626231a594cb290b6a23d2594cb290a1a1e544724b2995f223aa584c90911f6241c47988cf0acf18b4258856695ff182c2db4a678a3a31ec58480af015602c41f284311652299c1c88afe960f054c19b4b058a862c1a533c68103b219941478c7b04fa0f54582841500fe0aac04980231676299c5a589a5132226243df84f9038e14945f085eb178d2d2e5a589d308a2137c2808aed136d2d2e57c87cf01ee2d1e0e38182960b1a0463d83d5080e2c1459dcaa114e616d4597c50d15f22772582cb05134a26444c487bf09f2071c5f08bd70bce2f7a582cb2f07262c1459cc2410b112cbe1bb8b2f13ea27bc4fd8b358a7616442aa4b2f96562be43e789db13c2071c2e6859117c52c161758b0496572be44f34b298c46196463d866d080a2bfa593c21704bd2c76228847094cf299c58e8a62964323cc4678b1d95f223a258ac6330b9a19da589c8d10f2a2322580cb0113492c4631d84c109392c361b38afe96170d241894b0987e20d9c63d8afe960f18e42c24b05845a0ada581c6230cb218f43104b018b9a267a57fc4d907912bae2e585d1134125d627c84fb12e929be2e585d11205147628e843114de2afe33285f8952f118c3104a6f88620f940578a6f15231a0c2fc4a6f8bfa0aac20a86590d9231ec13e83d515222bac57f839106ee14345448a9714de0cdc19e8aed157d29be0a980ed14de12a425584b1093e270a537ca6f09ba1f3257fc2df0cb21b245704aeb8556105413e839114c62bec5768aea95f723a44798af988a21dd2548c2ab082a0a3c5484af78a0226d257ac7fd063e23da576c46302621aba574c31b13d114761f8801b0a3a2ba4576869495d32bd41568ae895eb0fc400d851d056e023c0598aed86922bb2579c4f915e3071c2914aed851e2212570c3190636215a53ac31f0ffd14761f8836706ea196413e83d502a62b8415582a905be125412c8af115da096413e8af514ea2bd413e850d0a3a20fc18e89f28a3b2bcc28e4af5950e146c54f8af381ee29b2576c36706ea0dcc1ea84150cd2188457688cf09ba23a2578c3f106ea0dcc311867f0c4218e4577c5e30bf12ba61f8836715d12bb63218aeb8a1a23944778c3b11b11b2631186c895d31054332860295cf232461d88c495c30fc41b9865915c12b9618d89de95c71a0c2994ae1947a19842fe86dd0bc52b7e228871294bb2974484432d86860cb256ec34312812b6e2e3867695b307ac12c4ad791522b5646c8ad386861ae2568c31b12810efe1a183be959f03dc2b14acd877e1ee2565c1eb05092b26483856711f52b1e18d8ac58a1a16d45054ac38b3a1e42560c50d0b6a270255fc31b0d72270a55ec6b913992aee48388dd11f618b425685669573088c12c4ab787220f32559c6b911b92ac618d89a895570c6c5054aa98fce03dc4d44aa7863e2012552c5cd0ddd2a8e1cf8414954314342da89f0953f0c6c4fe4a998a1a2a5e18d89f2952714344f84a918726008a547c5cd12652a362548c969517071c2934a8986362672543c31b134d2a160a98a6c94ef14342da88fc94eb143440f831d133929ce28685b5133529c60a583c7028d29be07b847294db071c0be4a6791de14344794a6391961434467451d86361f7228dc31b0fc90b0e25482c30a32147c28e846b16fd0b0e1618c190a362f2a199c5b70c1a14f419988a886630cc44564a61896212ac4704a5d863e200a4a4c90b0b6a2422161c46b1722146c5be41a5834a0b0a1d3c0e7074d1a5e213869687af02e41eb447b8c662522029c1ab00a510a6214847a892318c424847958b961e520b3c1a702cd203e313880e875b02f41d64481805e120252dc6830c0528f62dd8602804f02f40134347818e0d1a19cc05706711a2e273868a943309ac51e41bb8376286235ac4f10d6905be2c885fa82db19640b7801f02da02c41f881b9000512f634084bc94b3) (ReplayFast.packedGroup 6 0xe4420a827f04be187c30b804503d9337e47b86b911c1336e17185fc99af033c2fe4cd584fa1432046c08d03a2064a669c17f14113346321812d0941333e2e8890499970b8c0594cc98c7e0ee424e4cc583de0c42294c1c70a520a741aa4cc3825a09043218314997f12a41e44cbd9906233265ac37b0a1a100414f8a349967320c44e4cb182a60cea656c6410b09326625684b113653216325846e990714fc2e885b098df19fc2fc4c6d8e5217e2632c4310165318e33f894898af21a447d88bf18a30dec041840095eb314417f45af95ea0c6c2d74c5595a21eda629c2df042e0ac2628c60f08e1313619e82cd06a9306e66c8c198b8e17e25fbc4fb193d2f8e32084a7060e16225ebc5930f212f3e2e88cd8979b1d7413f825f06ea088c0114bcb863220625e3c543050a09fc111836718e60faa3fac31f0fe92e4621885fe96ff1d7413f4a5791f6295c47c4b7d93da12ac4de4b4b889e11c259dc44f08dd2cbe0e384ab0a5d2c86227837b08d92bce25887908f73196436e46d9838e14be27d852280830f2402083d0881310c42f14405881214bc20286d901621ee236cc0af0a5e199400d86d90bf114be204852f01622cba36cc4310db116be18c88468a5f02bc19d840902d6007c1f884310b5e101c2fe84c504bd1026057852f08120acc15a82df1482077457380b103720fc4640867295cf05ac19d452f8a5e1a0c0054ae582a6138a297c52f015e22160ee81b9067514be057852f06751eae3168633140914be32c86c9015e31ec1ea81530a5e05ac0ee833d15da1eac5728ae713062654442897695cf0c6c4c5898109f2324a572cae7118d1eae00f83f10862007405787ab15ca17f416f822d056a01fc18d856b0fa92b96057801f07e210c43d5801d0bfa0b7c11682b500fe14a418d8ad186321e8a3d5c7ab11ee238c46b88858c5a22123d5c01d14c217f416f822d056a01fc561862d0a521eac566c4f90cf52b0e3db8af311d91de60ee875f837205aa36cc6950db202ca03cc0790ef213743af4ac192920fc2550c6590cd92a4e31f858e87c31f7c1f084ed071e105415585fc950f30fc125828106ce0404011447786ce11dc0118169032929de2db8a738a7209fa531c50109bd246e31a88858a0219ea3efc28f00360cc63ec8c3f06611f66276839d012610522d6c7e513d22bcc4fe456789f626aa297c011002a14760b580b107e10efe276839d0b590cce1c786b48663133c6544155873a1052057cc7b04fa0f5419984f1012a02bc0aa851d1a4605c40ca819303a6050c09a849f06620efc59d8a72877f0f544c88989187625f2198cc7b012a13c428e8d2302e206540c981350286127c0e98331077e09f41ea8b3b0b6a14345508ac115a624fa28ec0b10acd0efe13e851d077d146e18c8858866309f41ea851b06621f7c53b4331812a13c419881530fb1146e59d827d07aa29dc5904155815e055428d831b167609f41ea8b7d1586269a28dc27d07aa2cec531439f863e1fda0aac333015e146c18d8b3b07aa09f41cf81550a5e14345be8af913e514be59d827d07aa2df4493451b873e055413e83d50a362be42868b3b11dd146e13e83d51676146a1cfc4f103a62b8a0aac15506360e7c1ea8b7d0a5d19ce00a822c8a5f2be44fe439f96fa27a20aac09509e20f5459084950fb202c40aa40af866614bc48d831b073e09f41ea8673015e29ca339c0af073e1964278827d07aa19cc2da8885150e2be454948858a1a282a3bbc60f09c90e7e1cf831b0a5d0e7e3bb80af851e0e7a00dc01b015d1dde297828f0cb213c41ea87770a3a269c543899109f21dd42ed860702a6221419e867a950f188c340866c8a3b114404a84f107aa147241cc46100451dde2788c7b1312276c4f486230cda1a044e98777063220e449b837700ea13641e7493788e611b417e84688eef1ddc63d84ab135e2914588812908c2008c1c986b492370ccc297828f04fa0e7c48d8937063613c432c86c907aa2a1c561c50d13392a1e3df865907aa143427886c907aa2be454889f294cf04b45224937851e0e7c13e831b09e2196436483d5124f14344ef491b866613c432c86c90a5e246c54387bf1522249a498c15309b9249e18d845109e2196436483d50eea27f248dc4f10cb21b24574852e8fbf16dc29f85b51592240a3ecc1d303251f260e580b28f7f10c41f883670d6914be29783910d690e7e04a86b507160e7c057c0af07e11ee613f837507e10e7e278838b073e008c0b480fb032914be13e83d514c60f5413e851b08a20254278851d89ba054c0ca80f508e20ddc35a451b91d2143447243338a3a09f41ea83330a3614bc3dc8b3b0a1a16d44cd87db14ce24fa3dcc27d07aa2cec339c50d0b6a27722bcc31b131514be28e833307c22cfc63d827d07aa15e429787bf08a22cec3dc82ed0fb22b3426f85010ce61f2430886430a7214ec2c787de8a5f31ec13e83d50a5d1fc631d849c8a5f14bc48d845101ee11bc2388af909be12a41bb89370a022b0c49345798a3a0ccc13e83bf877e24c228dc27d07aa2cec28d850d0af21fc448b852f0f751fc659d851b07aa09f4286857907c22cfc63d87f114ae16243eb47f187aa09f42868a6716fa2b422bccb7d15c9092612485788a372cec13e8b4b0a36246c3df852f82b614ba28dcb3b16962df428d83d514ce)) (q (ReplayFast.packedGroup 6 0x147622f851d0ebe0cea56cc60f0ce12b2e27685bb0c4e1a0c5504a878486163a23bc477150d2b066798ae683bf0cf40ef4a99871e13b42dd8415046a010c66b80968a3b117422f851d03bd159627385649483182c62344078b760d9c20383f105660ad405882df14822b9a50ec4ed0b760e6c565841507e202ac0588405012e0044573467185fe19c42ac49498a8e082c14248c78b721e32107c547041e0a122b2c6830ac919c61bb80f5046912963208a1c815f054c3384079918e16ec2528079015e25244d34a898b722b2a4a4c0af00f20c6c46748c780f202bc1f7837506e6233c18d8b03134d02be46380af0b76129663184a507e1231e05783ef094b0dcc1ba8b02880b2b6414841cd87f62d92057c079015e073420283d5094a0c6c64189a2894b16e463d8543145609fc218838b07e110162dc8acb07dd07360e684050d0601e44a488c707aa0fb42188cd90ba2268c25285f892930c6c05748c78b760f5460d440580f202bc0e6853d18f60f5418d898b132a320c2db8cd9134609f42e38c3b0bb61dd44c08153089a2f8c0ef41cd80f22a24057c8c70d0601e40578405119502be03c88d3118e1a0c54c85bb09d22b8c4a480af039925262dd8948953301e463d83d507da0fbc2188375179e32b446648c780f231ec1ea88c70b722b2c1f88431145632f2463c0791192231c27c88d30c5a0f54465867b0a1a0cf413e8ae503bd02be03c85bd015e0b7c1cf47cf93fa273461d89e88e0313ac57346c188a210a622789b0880b16e454c42c589e2328a03cc0790b7a16ec1f683ef00420a44335840515c602c400f81d315cd0af61008bef17d62fb45f2855b058a1b5c21482bd0e01188e4ed8af913dd101603c85bb07de31ec58680790b760fbc1b385b90b7a31ec1ea84050516114457c896713de0dec65f846c880b01e42dd83ef0cce0dcc3dc86c080f301e45748659158101e62028ae90cfe188c03c83d515f61f4c57c87ce95f71efc5c84ae980f21014574868315f61e743f24afb8d060c6c3d9879d83a61e7256cc54715b1154660c86768517224447489db13d2274c100862d09620a2c57d82fb126e11a42a8861095f727a457989d294bb2b8452e4ae9880a0f5457d8ae915f22a7a5e8c31b11f51016202867f0bf210c467647bf8cb23122222c4f917e5101620284450d061efc2748ae3039a10c454841cd80360fc424a8015019a073404b47bf97a21112202c4450d062f4420287bf0bf12f463418b9192920fb25c2c1c5089111162228c7b15960fc42188a2b0d830f545c286c09713320c4fc4b87990627925c2c3d50636340a5c1c15304fa0cea5becc8311e124c664188e68adf174431986768a530904558444598f60f5422285290add16b617d86108a530c6c2948d0a8adf31ec1ea831b1a1633641ed85c70ba22ce44f24445888a2be447785298a7a16dc13e8930888b239447188ed09621e4466c85930b42171c4738b390ff502be20280af0ed10f6e18c883c85e301d41e842ef863e1fea161c07f04fa0ad203cc6590a520b0c03c8acb07de0fc42188c6f18f628ac05880ab02e60f544a486650d060764177831b13d227f461d89cd15da338a177c8e911e624040e384f917a22f7c2b78be0851713cc10082ff0c1a183c642855680f305cc29483d500f20b0c32c84450b5a318c1f88021003e0054117811918c60fc41b3837306ae191407b8c7b07aa2b046698b7d04022e1c5c28b831712107402b837d05fe183c17882ef08de0a2c24286fb07b52df6448889518762c444454ac198c62df41f645ad81ee0f5418d889f141227a46288451162625c44fe846f0d0613a434344f391222be444a444587aa23a462b845115f2137c47985010d0613a422288dc858705cc00d840507de008400f8bcd02e610141f7801f07da02c4294801502320d9c1ba8373015619641ea8ac11a0e0b0c3418b9105be2c0c57042c389e6076436485ad058627f2683c3d50a5205cc202831b158323a445f88fb08a20dec23884dd02f2100254ccacb15811c460a981de8a5331ec1ea8d070a522b2c1f8843118c6252451586830d83320c4fc8af913c914a66838a990a5203dc32c83d50d821a0c274852d09522df460d871113bd2df627486c88d8303dc1ea8d0f18360f546858c830bf2171c2d8860b08de12a436081b116f9343e07b867f1a16143413e833b02a613740be81c713ad342e4f98af913bd3426100871e9a0f0c6c29447798ef20cea54cc3ed07de008400f8a99052202c40b98ae695330fbc00f802107da10c4058852902e6006c573827d063617e41ea86830cfe2f34286896b13be1c5454c4ac589d214b2498c931067514a60b983d5158a341c202850d19b2171c2fc86831a1209f419d81dd02a60cf426e852911c534264308af910c5341e0b98d0187aa0fb41f780b1003e143413e8ae6958b31ec1ea8ac51a022b2c1f88431129228ac3418d039906239c57c88f09a0323942288af909be23bc28084e90d06111446c4ac598f60f541f783731596239445d8451188e2be4641850111de23e446c863f158933f62e385fc99f713ec33b44a58c8216ec25285bd0b0a16241ba824107d602ac17285fc99f30b8c3014cf7896223c2679c27d0b6d33b664485e299d30c0469d4ce786ee195a672c6410629338e1c884151ae62adc02f8ce18c4a) (q (ReplayFast.packedGroup 6 0x5bc14389f486630cc41b3839107dd11de0ee81ef0c7a0c4222cc4151ae60f32222c5cd07db0b542f9433182aa0cc40408c7b088a0fb41f780ab0862007c00a80970232116418d847688b326444e989fb112a1f4c4b3845101ee020c5a8856b16aa2d5c5ac8b530882173c34b846e888b16fc22c8c7b07aa0ccc18d851d088a2c4a28ec9a7088b1e34222445998f60f544c889d30fa6114407b83e1136e11bc254831b13fa18ec29a849c866305540408331063611641f6843108ef31ec1ea833308ee2c4c582844488ef269c58281a488b30cc431286590b7e13c43368c7b07aa1a143c68333088b069457c89e1162a13ec4d784c1079106964c481a5133d0cce59589a4866331ec1ea899113a60f844db84dd02a60cc418d8b1113f90cc630f837318fe0fbc2df8258839b08042ad408182aa0f5463d831b010211641f683ef015610c4010801506ae0dcc1b3822f0522026c22281cd06620ccc4f3889113b625844d78201087e13ec5f943338a3a1dd422989bf11160ccc4ac444593a611144fe4459871e13b40aa831b010211dc22c82350ce21fb44f4467181ea0f543f6889f1412080457282fe88b305541ea845d08b60fc405584310eee279c44889af09f6116223bc31b18f60f544e989fd088a05544e9845d08b60fc44db80ab0862140444a89fb08b30ba416a8c11180e179c607408181020e6c15ec36707dd020663d83d508ee0af41f683ef082e10c401083730102279c4f48b05066227844d783ff8c66173467d40818522147461d8081160a0cc44e281a589f22c52040c89f0f2e25c421f84f90eea176c1ff8bf90c0e11640408083034a19ea28eca1106621dd422989ca896f116c198447798f60f544e989fd057a0fbc1b98445866226dc1f0c45314c50af62df8535057a09fa199c201087e111215ec4ed073608d42df801b0a8e0dd457483f101d202c457d816a82ab01e42b282bd02aa0f841f788f306ea01e41ea88e91876143446e42bd87c20fb4218815500f20af42de831b18de0fbc1ba83d50a1a1f3a15ec3e107de0054010815500f22a24117831b07da0fbc1b9837508ee008414880ab002a026c1b38357086231ec0e68c630cd60cca0e6c9e9113e28244b88201057a13e40e68bf288ef2c0c4fe43e182aa01e41ea83e111d223cc61d83dd11b90f8603c84ed0b7619c43ec84770a3a0f8452b44778ce202542dd80790fb2055425b84ed00361ad423b828f056a081c570467182aa01e425b867118f60f5418d89e90fca27f427c81c70a4612a43e7845b0f0519c62dd86270f7e12dc1ea8671063627a44fe8b0d0f9e176c32181530ded19c625b83d508b60c6c3e745f78212095228ec01b0a3a0a3c61f45678b72097a286c659101d133627c8566896f16ec2768c6307e20dcc1b3833389a2092a0aac07902aa19fc2668c5a866312dc3f8415580f215940aa83ef06ce0dcc03c8a9902aa0fb41f7801f01620cc41ea8ae704fa0ccc286892712d627cc56084f914810cce0aa833307de007c2de802100362f32203c60d05fd0cce0aa807906660fbc1b9836715310cce0aa83ef00420fb4148801f12610556198815511ee01e427685bb003631ec31383d506661f6455087df080e02543b486b5056a17dc23b81e919061624482440789da23b427c87b70a3a101c0e3824b0952148a199c33102aa23dc476807907aa320c48283330ce21dde22687748ce3189c32c840516190cce47684f918f60f5456184a91876137c59488e08313071c1aa415580f21e54199879500f216ec198801b0312055461f877708ba0fc4218844d18f60f5454386711706143253bccc503b91dde03c845d07e210c422f8c7b150e01e419884ed0b76006c32c83d519c229da338c4e5170d062627686270cb20f545868189080a29dc29e850d04fa32cc19d820102a619c43bb8b8694ef320c50244058c82152c310418989da16ec1cd8405046a10540c4833a8f2b01e427685bb06621e5453b87df0a3a295e2038a5694ef0f54286827d0a3a0f54286827d19b2171c63d8a7706ee1b8c10081ff19662ce43f9479580f216ec3ca87df0a3a101c53bc4ed14af1de411a4a1d8a0213e44dd44078736101a3cac079066231ec1ea8a1d13be27cc3ee84f9038e148c2548775187611343c189c2866301e42b2833107de0d9c1b980790f2a2a64680479586620fbc1b3837300f22a6418d833107da0fbc00f8acb01622b9c2de83ef06ce007c0108c7b07aa295c5e3879494af09f41ea8a5704fa16f41ea8a7695970cc41f7836706e6007c01083ed00f20a444988a9989de042411a493181622b9a198c0790662007401083f1016224c4147833315cd24c6198807906362b2c2dd8a9916ca0e3c1ea802107e210c42768c7b082a2e442268a8716fa1dd44984b9187aa08d40c48cd506752d961ea862d16ca239447784f90cf60cf458385da96cb007427685bb003619646704a878c3e1864543433180f2006c2dd833116c91fe618f87f88ef31de4074833a96cb01e45868a9882ab13b40aa4b0d89da16ec00d8ae902d22bec61f81558122055257dc4ed077e008c1b38415031208d2574c29106752a661ea807906362b2c63d8a1d0f2a143413e8cd91532117c3bc4a998b8e2a623cac8e50f5e23bc27c87751876071c22688d90c861e542914ae58c1e1dd23afc0750799) (ReplayFast.packedGroup 6 0x44608887f10b7206841c0828502d236a232ac7770ca91cd623086208c7316fc445816902221fc413f82850716312a2a8c4510962077a279c5d50a45077e0ef846e85ef16fc3f6833b02d206a44958c4a82230444112823283bf03d464d406185ee01820d2c63509f61542023c945008e0652030c44509e6069403080790c721f4c32a815303be257c2fb89e3018a223a0efc1df09f22b7c1ec856f12a118e604885bf0e6a01e2279c17f00f106960308079034a111603c8639121e150c3e98b030caa05a427941a582fe1f4c3ab865502a6069456f896113ce2784448843f08891d5e2df80910e6b0e44369c27f12561fc2364c2d50be1018603080790fa6195631e8ae9111600843698663014118ee1ec8c828b9317342f8406182d2054c03c87d30cb201842e4863b0c7a1b243b985f713a22204279c4f30f1a19541c384648d9318f42288c4309c21d5c28085f712ae259427986558a861e34142875d077207a42c5463b9306253c621837308a6264c1d489768b9326444e9845109c2274c28089b709cb18ec32a43a98cfe0282030c07900c216fc048865909e21b24272876902a60ea426e83d50b9218f439a87f104fe0ddc5468a128b9313c42fb82d50b92150c3c087f08ed3054c4ea845109c214044dc87870fe22c0c2fb846113ee1da412187de89cb196427885bf0d9202440a989d3112a1e144fd84510fe20b5427283d50b9316fc208828500fe07dc153406180c217221d4c0910ee61fc42df83a88b9313c427ec5bf196d031616a843f0b9617ca03cc0c500f223b4471841391d217dc18f88e70ff619041208311194a0cf43cb8c9e80f31f4c06284fd11a601e446188f708a224241ec886b188e13dc26e88e102a6104c0d0890b087e172416a89050be60ee42e38b0889fb01e406287d309fa1aec38a84b10fa601e4062897d0e291dde0a98ade8e2b1e5445946bb919e1f3425885a78d76327a27ec7d303db232422888f311721ddc1b9815311ea06862dc888a818b01e418d81ed12c6275c3e9898b018a12a425589b113d204b432185f713ca150c1dc8a2b0b16127c0f78a3b03b9031644989e90efe1dec2a786590bee2794440844d08da0ddc46389eb087e172c29385210be617bc0d084fd018a0b4c1678ce90b4d135e1dc83d083db24c426b897108a207b42558adf02a61c544ad85f7134a25ba0f6c7d312d207b41ec8c4702a62e244d28a1c92e327f425589cd15be054c4b3c643067607bc65244d79262114423780f514260ddc26b897115be054c4b3497192d20f641b98b89118e27fa26bca1313fa25c458984f909ad24c63e9893092bf17dc4af49af8a86096a4d2c413077218fc2c581ef06750ff632083fc931316e44a1440189ea24ca1fec3b90b150a7e1ec83fd0802146414f8aff09bd25f62288adf142611bc0a9837701ea259e2098c7f15d20964009866b1289256622884e083db25a40f689d7188627f24a2c191032a033404d4931931626544d3879512a5249e303846c9117104c63f8284910318942a186da901f087412f47f18a8e15143b447df8c7e162c2c383bd0bbd024627885bf01222a8a0ddc2d3054106960d289a480c306ec030449d877a2a4a03cc7df06621a141c880788827151c57441ed93ae11444ca40798b7e127427885bf0fa601e40dd840a80f305a427885bf0c4a196403c8413012209fc12f861f0c2e25140f647df87221f7a3f6cac705211b4e00e84650da5006600c80b28fbf0cc427885bf0fa6142c34287d980f2102a3e9c3950b691f3e39d87688f9b13e447447bf91c6235c45c80c111e5173e27785ce822b045464d479789f613e446a479587b2077a3bbc8e31172310c479476980461c8e0b48ae88e23224c6cb888c8def16fc13f46d38c4a19642a386208d2f116c2778a468ce3116c523466d991a26c2311c4fb149d17de29f85d10da61c122edc27d0e21173e25485f6815f365c05786b88b6b13bc08484cf04a915e632082410a86161a279c66303cd13462808a4e896f18f42688c96893b31fc12f437387b216d413e849d03b90cce226824a814b17342cb85ee81030e544634061810201840aa80a506e60f540ef815518f6173c199898686e705540408061014a0f540ef837288ef16fc564437380c215e2198c6250b7e1efa052c9930662029463d83330b9e263a199c3d519050cc62e5898307aa253c2d883310c160cf45838c42814b189432c85bf09e20292030c3330102055403041df89f2176c3ba81530c16181c2db867b04fa077a030cc7b07aa018425b8477067a1f345828c830d720cc44e3406189de189432c83d50d0a19b42df83ef00420dcc1ba82910f72188428681dd0c560cf4641867b09f20182199c08102aa0cca1f0c5010ced0cce1ea833309de13cc1f045cf8f9a2c12279c3d508ee127619e833087c3189432c83d50d0a19b42df83ef06e60c6c3dc8b88866718944ea8c8313ee150c32c86410a1a18844dc844d14c50cc62e585b10c0a19e2152c33d0a510a2e17f82a500fe1c8a040c3d502aa020419883e1093a0ccc2798623040205bc57c89e1051614d626c8286893b05544d28881133208041ea8c7b131213e40d284df18761134305860712fa155c33b863f093a179c25485208a3b0cf435c43e182aa0cc44f7831b13fa225410089fb07aa274c1f089b70982)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10a612284dc8037006c214898a913f238444ac31910650e7e18d839e91270d0c48e489186861c12447c1c10695222e09381488cfb19dc33e86330686251a3fcc31b0ff121ee27d89b08fb325d43ec4879868619ea0c3c18701da051a430c643152d1a7e2778c3f00460404140451189d61a7a282ca3b0a22142c0df85048e5f025439747f1825a0c3a3f6c1d308911f7e1a6834f17891f664bb850113051f3e413831911a5094e09986ae849b0934132826304a62d123e4c0eb0c411efe0e887c888fb13c423e479986862a923cac90b05b2201a3c3c33d00f5125621983d087cb31a424a83e518e11e161d883d08f030c3c19e8c9e8eff164c2ce89028b6f09f42db477d82820f2a3bdc633139116de1ea85b68e57227410089048e4708040ff87f28e37074c29b471187b2256a043c68309d6021a369c62d18d91b3e1208ca48d7719042c3466d8636234232ac2f70351173e26a869c8b532284100890a89b3186418a44cd80ea127626a83d2866302ac28a4115851a003a043c1d301c9006e228845313010066043801b00320a2c3b989f28033006c1458087003228245e8811500360a2c0438019141226644ed855117a100662668c8d099a0064043801b193a190c24e84b1130a18b427c812d0cf6136419e8330893b0c6c24e88e4899b0064043801b099a101618d8405095e2362266c1150032021c00d83bf099a169a202c8d909f6169a1dfcc99017712bc4bc4019810e0a2c00d80190c4e1e3c32c86cf13be13e43ca85a912d6270c2fb845b077e2812057c1090e55021e04380af05162a7c05d8405191a173a31cc63f0c4218ae2a48a1a8c1316ec1c7840a8b9f0a2c057840513ae26ec2298a1d188e04444b445a988a6246c19e8483960e138211fc54b047e162a202c01901770c6c043c0bb015e021c64681110f7d0efe1df87b9034b101401140bb822a021e0578087193a23ca043c0af193a218c46481a50906238c2288639017622e447a84f1010e0ddc32587ea8907327405788631192069447184510c72284c05d88b906ee23d42788086866708f41de429f86ee0cca0d2c0af051623dc08a8018815f0694057429b991a233a05dc5cb053502be0578c9d0b5212bc258829f01761aec64688dc853f217c646885c817702bc2d480bb193a120c646853d095e173c0888377116a0a7c2ac4483815e16a425880bb193a0a2c241862d09f213640f7856f0cee1b4c46645a9817602bc24ec4f90b4d120e2578a611189104e25784b110f50ef603a8276817702ec0d2c31b015d02ee0578c9d082502be00c8c8d01760064277828b193a02bc27c84d904fa06940a9871109c20804226860b15b1069619b833d123619ec4468609034902be05788e08177006414580bb090619b205dc28b136213ec31a89e90cf615bc19e80bb13c90df625a8690866307bc18b42f78412086401141a18c8209042a483b30b15021e2dd87d9081613d41ea84de8033006c145801913e6267450485f7140a12744ef40198516006444b8c9d11ee08044fe81a102e6275c391871f146a13c42fb86e306ee0df4043827d0676054c17b40bb8c8229da046c5bb0bf100660d0828b0176227c4498795066202bc43c85c70ba222342788adf113a18fc0a9833706762ba41a481ef03e602342c783bd003102ee14581a1017627a456f8153066e259c19e8abc81770a2c0d08c9d0bee18ac05d896312de12761988adf09b219042e3815303de161c0f98ae881770a2c0d08c9d0c5617dc0b9849d02a62b7c47689e504023424371837706fa021c13e81dd067a1ae44d884c307720f22043c2010caa295461c82a10b5202ec0438d4f0e3512761458c9d06762ba40f7849c8c571e5451a820111d9127629e833b04fa16cc2e38337067a1ae40f985f709e202341a48019093a13e433d862b0c12069466f877b199d12764f2849d13611dee1de858e89bb190c65242f789ba0f5417b89ff0b76102a3bbc4610db906861458995134e262c057898109b217dc13e81ef13460684369c5c70da51dce64e8769863623ba3abc31b11950a6e2ce871f0be20a6c0d0472393fa275c44b863912d11c5619e891a8da70ee42c446cf803a1c8a32ac20105a20a8231cc3d91969176e33f8c8889b313e40ee833b067a054c33d860709c111161dc8b3886e710fc293433189f21b3c27c867d15be16cc19e85da85ef0f5416a82a700fe1b8c1bb840c851718f426c8c9683db172c0d041a584020a2a0d0c53d0b6504461c785b4818b054c6cb40a183ee06a2048c4a1094610cc288407986ee0e02030c4611895006e00d86450ca9006e030801b00f223cc64889fc80f3006c0508391012216fc36980790f3218e2050c01b0caa0184062867f0b7202844958111034a2372062c061192222fc483843f00c2241c43483ed0b9a1114480401b80c2006c06288e31922275a062c01b018a0e4404885bf0da601e43be8638818b006c0d0807912c6224c3be80c5022227aa0d0c061192222dc0d088eb0cfe16e405081a511a906862e5843f07da218200dc0610036068404881ed00f21e2431c41ed8b7e0e4413f85470a8a0bdc3e741a18036068403c89690f1204441b989fe83431f4c0308c9103d9006e0d084f107220cc404885bf0da601e4342840b003604420d0c1a10cab327403c41a180c21f4c64886550e29) (ReplayFast.packedGroup 6 0x32aa4a7c3190fe51e0e0968c0f129d1b9664d81a90216005a36bc6d70f0604c4372409d819a0272137c2a9007e09bc64d8dae98af09b41224c5186f611c241cc0eb10711b76283844883e3139c087828108ba117c17b8232834b1b740d2416b8762190c22d8627072e0f0c05f812909ba07c4011409981d205aa021c043013100a6261802898930074008822a988b16ac12d43ef887e17ba1bac37507dd26c62dd86831889203e4d889490b561d744074b0b82562c2a61dc37b0aa930e6303846e983704b425f84dd0482090c0d48c1908c20eec2514c19981e2ff260ac54907761612607c049007e05325fec02301fa0f9a5fccceb03792fce0eb847897df01746324251885e09424e8c9ad09f627425f6c6190625138e1ec84e28d8f0fe43634beb9202165c4834be580ba2f1a520c38f14812f8e30b86190c252f862d08828964312b45904bdf8b860062397c5c30e5d2f4643d8676979f185c1884bcd8b82085c4a142f5883a06b417a4bcb8c820c4a0f1cd6103c52f260f88244978f07a436f45838afa160c3104bc598f2048a5ddc48b06092ee62c08b91886a019a164c0c716a2287c16486c4815b03540564b8980ba188463080ef187e11921aec35d066900d602c80348dbf318436f4b87819217b42254b8384d6005a5bec5e5144d2d96045819696b301b41e9472589861c9248bc343122d1b5e32184a08d53164c32640bd89e2102a042c0bd07ee1064354808486b30d6436b49bf886a26fa5abc6250c5207a411649bf937e1604010806696ab28845024b5389561f3a5a8c19d0912048a50fc41b143d2cae22784ad08d92ca618d87fe962701341d14b1180960462586c31b10012c26093814c960f27242d0882c8d531aa42234b05839e1122581c1c719410d6e1c8835a85f7113c17d4aff872a26ba34ec4c70d392bee1ca867095f3139c26386aa95cf0d0c33c4339848209e20e4c5fd142e17e20b3c1770391037619c80dd02cd04a607f81290972053255cc28f03b90fa621883e8874317041d08ab895cb0ad4067809895c3165c2f84ad98a5a19ac2fc4acb86f61faa560cac111a52b260fb827a958f1894314877f11f2165c47e4ac3867a0d5244ac31b11292b061bd88c2957b0ed425140db81b60482551c58d12092a7e16f8a3c95330c6c46b4a97935216444d14a9389520f42330c6610cce33e2546c7e30b221f9a351c3b707a119a633486610cce1a8a0d3c1a70bf11a8e52d86a30d392a2618c88fe950f1f240114a77842e29ce2e08284873713b41cd824a9307218401141a7886e09820d1c1a3034e2ee2012c45b0c86009201dc03b1305295e1f883670005193e22d864e94ab1c8427384b3148f012c12543f9886e177a1adc5bf04bd0a4e2778234847f186418840b7869e3052028c63f047e27ec011402d805a0d6c1fc8293016e0142139c24104e52906276825490a32124428417b82f605e45dd48519482213442c859110a5212652388511096165c42448518b2616744284a478b3616842d18a02948329045058599140929062ca859f141d10b601f822d044e170413f43ab818e0eaa155c4c5055607d21b6c42d06da019a518c12d029d2876087823294370edc0de40a3809a028c1174a1393de008a4fdc5490776162a33ac44f0ce925164a2842893df03f464d49eb8c9a18142ab450f821e133c127436b8b72086c4a4850f050a08cc1b5804b01fa008a36ec6290db927a6276841493cf13543f648e7809a239a4f2c5210bce19da007c35b0072003a376c0c905b6111c16486ec865710841ae832a92230e542e0878c8e6f244439b805d00b6029c35c8781867a0c3a39bc7370c7a190c3b7473786361e04053864309f61cda3c0c05d00b61e024f0c0db08ae123a2b8c4ef0ae11e260ad8d96815f13bc0574767889e12323adc3950701029e05387670e77190c488410780ba016c30b8314814f24ac3c4873b020e1d6c0a180a68eb7041c254805b00b2051c07a810f16761d6a053c05b00b2051c64e80a6820f016c02c814f029a278408380a693c324ac3c4873b86361cea4edc641062d2756320891093a70ddc1e649cb872a1e324dfc581048911f604a847c8c1313b430446898b822c9a240c5bf0d11103e05c8480841f1704107440d881e19ac20649b9807e3252288c511003126de1dc84c307a126c613f89490eb926962658a3093330b541aa4213842606a24c9c075025a130c0a642fb88de11b417d837714e618424c8c641048204c418a4985824e0c524c1c0cb01350e362a2838d04fd1f7e3ef8bfd06a62f220c9c0a903a2064a4bec643094525de399800292eb0c3c134828512e3185c189477b8c5a1dea4b3c6410b1525960d7817090f7287443d89d692c7151c49847358c861cd24b0c169005703ec015495f89f6148237ec6fd1399255e5e588c292a30f6c476494f844e25160f484dc827b0a0c15040e382ae04f407145118cb21442498c5b90509243e30085fc832705c40c9480995120faa3f4cceb05c90eb630082e4846302ac172413d84621fa414e813c806700cc1d641b9837205c224bc01d092d1c464d887111399057e0af8193032e20240748d710096000c473c3670045047e06d811e9013008400e817119ba02c41f8c3f10005018631288090c4a2184030433181520cc246ac853063224123bdc6350ef5)) (q (ReplayFast.packedGroup 6 0x22b611e827690d3133c52047cd898604b451887cd00ea0074231802908511c96096872490070ee401247b38f6609fa3fac01f002a04623e6c12d029628c401e81188f6716ac111825e8f3b083c5bf4743840e0854011474188b6060239fc31b14e91b3e28d890a8d572a2442646a586361fd2348c8ef038e1eba340c31b117519fe55588fc865f0d0c19744a581fe0434011419b824e129205cc19b017100a631f8028884f109c5dd467d818e287a0afc65902bd130626784c08ce318fc60a4667807e2e0a071ccef01c5009625c80248b8b18fc4fd4521896a1a920dbc1b7198d141602c89b889fb24cc33e43a9886e14120c3c0e9030d0e9e00883a681cb13a407242cb8b82314a08fc2cb023d03360668a1482cf012464a40b98172059a1a8c30d08710a6e2ec83b7145506c608981010c5506b627484fc824b1a0c562400b801623cc3e68351121206b432581250a4106b61a88909001623cc0d688dd095e0ea20d6c3a906a224240d8800b11e612c432788ce824b0d44484829b035a04943c841ad8b8a0d44484800b11e606b446e4125824a23ec1a889090b2624040d883b914cd175e49382c68b8b0d44484800b11e6071c3d98c8d11ba13ec2eb42cf899e1aaa0d6c4fb035901e6226861f00f211b2092c29b001623cc1a88125120229741a78cc315650a6e00588f3038e1ecc1a88909095e12c414d88dc824b0ea41a88909024a241c2dc800b11e6071c3d981c50e82166c4018075101e03ec0938146824b171448082cf06a2242400588f3024a233c2588a5d0c82193431886cf11b917161a88909059e002c4798125119e0d8e31782c6859f002c47985e506a224241b188bf087e167447d85a310060b3c4348beb07da171c2bc41258bca0d44484800b11e618b433385c517d60b3c2ce88fb13962bec092879713c9199e00588f309de13b43d988bf11d2071c21f8c5e8b8b0d4448481b1001623cc1d484a9095e237422d8cd087530d443c8890886a30ea4529867f06a115762778c8e86c70d8c5f54525848a1c1c2a382848753139446e41ad919e2374227800b11e6327c0d688e902a61c4a045c0710116035a0d8c4f50c5a06c211cc3d306ca0f420d8c00b11e606c41d48525095212bc11c89088a4b19ec1a785218016148c47943a9920e14941a889090752148445f435186a2241a292c907001623cc257835112110d8e1b189068a432044326836312010ea6483800b0e9e23ca1a8c00b11e60ffc29a8900836323740d883a906a22422260c10d072e093a1a8c8dd18b6327a0d8c8dd036223ec2728909120e157431f83b905af150c1fc85848363241c46e81b10b3a139448441b191ba241c58a890103620b5c467800b11e60f7445f843f0a4a17d41a8867a85af2b6c48382d7048e1484260864d121113061dc84c1186e0f442f58a2518151486005852111e50b5e00588f305ae1486258853512110b5e005852111e506c64838b151202237440183b90cee171c59c400b80160a2448441ad867a0d0c16b400b8362241c322800b09ea06b446e8a5d198617120d6c64514ba06c4483800b09ea293c64985cd0359171658a89008abb2a3c480452b870a092a279c10902a1134e26a8150893f0c4c55d83368807056c27042cf920e168c16788028017002c1a68402859f241c5f5859d059d100e0d8890700160b64401840304820b346534403920e2a94480400b80161a044848a5d0362241c201833d0a5224045f585c8880713545c2835488030d342f843e1842e0d6a1b1c59d08ee23ea005c1b1120e1e743d98479038a073c005852b11d20d8c46e83e1115a100419e8cd118820cda200c355154a0b644808cc310050f861a1835519420b6407a899310050d8e26a852d09ce233c47485011236256419e834302a60b5e19b88ac859f2f3447d41d5897e127a0d8c289121207543168683036217e425d85c711ba0f8447441b185121a0c0d8844914b617e406a8741160a02cc21a83d100ea2972092c90710d219ac16788bf024a100447942cf895219ac16788f3096212bc46788dd071e19c2167c66b0cc6039418f81c5100614b427a8999162a06b619e85291201049643483f303aa17141b184a9063e200c3a0812511ba12b4467839515f21a2c08680ff187e082c62241258cae075448386670cba1d042ae8561024a200c16985a30b9204b4321831510c22404121875c824b241c39f8743048e01d4661890117d617742e480a5162a17345528bf5169e0b3c16b843b035a04921b1c1d5120e1e442d18beb100613542bc866b0cc6171c526893283ab16f443485bb117e16e447d866b0c5a0d8c479840103aa2f5c401890109e613ec66188dc880312a425884af119e23743388691191a0ddc07a87b30106100c28f818286c719ac331800b03631a0c1b185f90b8e06c420089088363134c0d883630d0617e421b8aee86c716f433584f518de23a41b18c9f097a24221b1c6430e820cf41a188ad03ba0cdc0f78153062e25640768363119d31be46e84f511d2114c48d833d0686120c456484390860c7c4fe4c6d98da283c2e88a1098db172c2e68a0c98d318fc2514c659426042c64d4a5581060a9a37cc3910701069e0d386028a1b13b412543638c4e1964321845b0966143452a824b0df20d8a631c49714710bb617682fe97932f2418a4c5b867a) (ReplayFast.packedGroup 6 0xcf41f186e70366118c20b829b01920acc14b8323000a02242f6826310b20c6c61e40898112074c2d780cb117e192c21f895681972e8c5de8c01180a0374604408998aa192c3fc8ba31802122c604400582e6076428b80050bda2e1c387830104c61692002c0050c96022436740c994463462044c5c7056609f452e85b30c0a01ea002cbbd171605e45b34003807e09ac0f48059078e005c02b86410786021402183870eba3194113829907220fa42bd85c705162d5c0fb811f031e03b4001871b14e1000e2f2856d0c3a19640018c4f1b5a062c3638c6901e60cf407a8005087e233c2d18835123620a2002c1c300060cf4090812301921af436280cb1a9e1c0c00280891486109c525412394be29a208fc19d0cbe057c0b640ed80b200fc0f4826b07860214021838707220fa43ae86410ada015c03883c70626052c1f189071a1a070c0c580ed023e0fdc223870f1a6a34141ae80c914f104864aa86b912b9047e5578a7b164a0b2458b40ed946628dc52482c91485038625684b1105100be02b802f16e9036e0d981d88087016401f826b0786005c042857b051619042b6805700e20f1c5ab81e9045a0f9c64e8c1902821884189835707060d9c1b4816d1b5a0f8c0218c69018e070c06580c914d229fc5408a6b14f228cc52f848502ee1f0a065c6c51a0a1c0c36a8335155a2c6c5218a9502ee0eaa064c0e102462a6c2438a9c818f2c645968a7d164612243258710810b19040f48a2b0b0a08b42a48c6480af09ac0f4803f00b204dc1f381270eb900be07a802f00ae021409d8ba1069a2e9a02bc017078e0f0c135803f03d20164183824501922ecc5d0828707ce28ac131864b018e20f440c885707b22eba017c0f500ae0f0c13581e9007e0164069870704de1c24017856d07ce28ac14c838707221d741f4833b01b2049c5d78b9517562e745ad842102f20d7437d8cf11a9e05842078ba71a322e62064c39107062ff4116408597420d4c5cc405783d20164135803f193608b41c885610abe021402b83c707862d5c038814b019a02e462b870b056502e60d78a2b033a2fbc4bb40b790b20b543f9408583d201643338a19007e0e1c509405784d607a401f80590109005e065801700ae2ed2042c0ed0eba0f9a02bc13b17b20c1c1a78c16805f0abc38440178172240400b81e904d609142bd856d0afe021406d83c30172032c05b841b007e2d5c02c839100ae202c3ae8861033a2e245bb8bb1174a2e5c1ae80c90df6353c0178b5d055a00ea017c02f02f21b8202bc01703d209ac122857b010a036c1e180cb016e00fc5ab80590eba015c18380ef00061b6a02bc75d048a15ec2b6841b00ae2a0c5d88ba5173e21840ce807d06ba032415c8b971a6a34ec0cc81a3086e145206dc0b9018e005e13581e9002e0912063c43107222402042c0b904d607a401f870707ce005c1c3839107d200fc13580cb018e02e40f483e701a61c2414c8707002e15ec1578b5716fa016406d813b12ee2ddc5ae8bb1033a00bc5cb81790109036e55a8b8116c22f540ce802f02f60212063c26b017200fc0f483e707220e1c069870905321c1c00b856d055e0f0c1e380cb016e106c0638a270bca17641f580db0cfa112c1a38bb7186a145c096812b0a25036e387870d1a6a353c1ae8b8f081e2dba05bcbad02760c1c05b8bd2819702e41e383c304d600fc0f480cb172630cc611848901b60f9c36283910e060cac615843114560912065c26b03d2091406583c700b215b408f841b03721b143818121084e0c142448bdb186a034412841b9802e15ec05c83c704d600fc5ab81e900b203841f381b901b6122459b819d178506e6532819d16f1047e00b857b019602e41e383c304d600fc5ab81e900b22f4c6128b8d01a2047c1f3419d8eba03c436d411f87220e1c58f864102360fa43ae86db183e0c4c078841907c62efc0d18c27090e136c28c811e8243106c4cc40178c8202e41e383c304d600fc51588fb0b0a005c33585c30c3e152414083a281970f1c05c81c50236052a05cc26b03d200fc0dc80b91666241c12240b9837203a406c801f02420c340ce83c7078609ac0f4803f00b2047468286d50dfe30945df851f075602e40b98b6d1ae6032c021835f072208b237fc0d9033a0474362870304d600fc0f4841b048a15b41828489166e241a0dcc30d02420f1c1e1826b03d2016447389090cb22ccc58f80030372106c122856d0dfd242602c81e904d600fc5ab89090dbd1bfe4cc86ff18ee2d440708bc293330c141ae84891859242613581e90c820912186c121069e09ac01f8b5703d201641868a831752091418486df120f03ac07e888104590c36135803f16ae016418380e7061a2c3c5e34121878e09ac0a08bdb07862f4c09b8b9b09122f6420d803f16ae07a402c8245156a15b432083050dfe31dc09080d90dbd23ee47d890184d607a401f83e691f728ac2a183c304fd23ce0758a3891d314dc0da852c8d8f1b1c00148dd88ea31aa408c4ad1021233e47b82ed1271035e0eb80d6917f25fc4ff89cf095626a245dc31b11e116c628088d687eb0fd42d843298c4e0ca238dc059007a2a1a0c7c0fb031d18863108c9b01d61b7a301c66b0cc61c6a208c68309d2180c20880cf09011ece2e087b3041e1d72240c4111aba102a218c43105810e6e1cd861f0901))) (q (q (ReplayFast.packedGroup 6 0xa8e018859d048201d43208985034209dc1a3801900ea090413b8641130a06840dc831b11ea22bc56988de8063191401882a308462144218c4bb00ea28c40eb81cf097602cc216c3b505e1109e25d807503a628c2211c0310546106e1dc8a670a12141c0598071136d0aee03a83e3078e0aec2118022852f01d44c28277052e008c21c83ce85470a8c018841b0c8a21444e0831b11fa07c40b9899a884703f439e41038206008a20dc2a30062103c20d42a38b2e0a8c4de864b0c8a21440188597063623e40f889970827113c0ef407380e60ce2151c5a300620a8c207882a85470a8c20985a3106e1c5441b850117962aec649833706862032210c50106220cf464944138062103e0d082410c8201d44c2833904ee0d1c1f3c2e907570cc45f942a385460eac64e83fc8757165c64e836a85470a8c1a0c645193a0d02151c03103a6090426a807502a2053c08280fb02560acc4b383b701660cc4224403185461dcc01842a385463274018433f8486259a151c3fd006232743228341067e165c1b582a319860c6c56a433f8c8a0d042cb803106d6190412081a100ea0c5413b8127068e0062050c31b11b100c6018833f13e2168c41f859713da02843b4433f8c960cfc1f385a6867f00c42d18597067e1e7c3eb80a1074f0c6c3d7433f80620cfc42483a70352326c02486290c96168c32c8c8b01fa207c0d2844d03bd0e9e322834186361b3219fc33f0426326c07a81a9150a31fa050c1a90432084c31486590c82090418a83a701420acc21c8966867f165c1b58529067a01d419c82cd031100c6325840f0b4600c41d5883f101a071c54585ed05070d0c1aa4031850600c215dc075078e104a151c31b11510a0e12082058c82360c18840778c8224f2018c40f0b2e168c3258a0113da1e2c03b87d712760dac18d81c71516084c2f685e7087a110c44c8355050604f419f8341054616cc35980310a820aec102440f927e103c20dc31f109510661db85de881f103c320824103420c6c47e841780ea0f1c18a841387c6049c011440f940e280c29f85d1081e084c1fe440f940e1c5c44d43fd863623f21fbc15b15bd0fd61a186b687df09041fe43eb886602ca1f4c4fb13c90f9e27c89dc87c708f41048276878f086437a418b9936062c0d443ab8fb6168c3cf436b863623e21b3c66b04950d7e2e583ee83e3132c0f8435d89661d020dbc68309d214da0c8c4eb03a606440db814a85d70ddc2ad419589de0a0422f805f80be065209dc37702750ad615882b5019e0baa1abc23d0045048611e822e80b3016409040b980b202e2017c059005d015e02c805680a70164029416780b2059a1a3c0590e850cd602c84a4865701643d9419b80b2066a191c0590f3906c602c81b0861b016463241a780b2069a182c059199505ae02c816a83e301640f842f780b23112179c05918350b6602c8bfc8593016441c42b380b218aa157c0590c710ab602c86d6834b01640d2429780b21b7a143c0590b55014602c805084df0164334426b80b20daa130c0591425094602c880e849f01643df406180b201820e1c0590d3d06e602c82f6835f01643ae41ab80b209820d1c0590dd1067602c869483330164179418f80b20f8a0c5c05906bd05ee02c8c4a81670164059402380b2008a0bcc059187d05de31489b082e7113c25681de82db0dec16386050aa905862e180950569041e18d800a814f03f4050c0590ca9017e4b2819680bb0e24286405b84861aea02cc059063e017402d830f09b20cf402f892d09521354053873713aa06a43168bf702c10166495805d00b601643cd830f067a0c54320816c80bf017c02d84c312f90166495873b0ede24ac02f805d00b218d40b987930e52162202cc92b00be0164050878f020e1d6c1c0876306ee113c549846c814314ec49581770e620c642ca874b014217ea0bbc05f00ba016413b81f713a615620b9c05d00b61e020b6caa50f250586396876d04361aa43b5415f89ce1a720a2c3c30b1504ee277825482470fd42f741218c4e1f2423a8166823f151c0f4828481e7104c44384ad10f903b625f8b0481bb21ec06cc31b019b1e5c2d888e28197139c23240c98356122c5e28426818f0ecc1e440b98c86128c49a861d005d022616882d9114102162de8a5a807f131c2738254805f1cd44c1400384d632ec04481e904d6000c017803f00b202141d98a12811302240018581079102260f4826b000600bc0a28c9a80af1294127405380521184514404389622092017c03f045a150c21640178b863172001c1e904d6091402b83c704d607a401f805900860e1c1c8875d18ca089c00182ad08fe03ec00b80cd0295005e07d86410626052c002c1b30845000e002800303d2016400b80430eba036401f826b078602141c3839107d215ec14586410ada015c03883c716ae0c4c1f18a45018e067438d802f029603246018bff00a6301a002c003007e09ac0f48059078e005c03880570c820f0c0428043070e1d74632822701b215841c883e90af60a2c2b68b57059a0acc405819d10c21c6c017826306260f8c14b832314ba00143258957107a03044194005985230845e080dd1861000e1458043072a01640f4826b078e005c03880570c8200fc1e18085070e1d74632822701b215841c883e90a9e15ec2b68b570006050405c831301e6) (ReplayFast.packedGroup 6 0x6f61a88420837313ec03a852f038a053c1d282f08237192c18d804f00a2164c01a811b193a23c44558ad311b5066e316811c8237164c0278035023626d447881890826263a08dc62d0b26013c01a811b031222ac1fa88da8313133c0a4c10f05760e14439411b8c5a164c01a803102361b6408e87bc823724943e3834301a3071c1aa82cd19fa19e2028c075098628c468c8caa809f0c7c3258035009e03440d48c9b1916251407a881f16760142027c0350b26168406881a91936322c4a280f5104219d402740d181a20dac2cd8b2881a3164c2d08b0c818712c4410405b8042005411540519056166c4de404f8c8a164c58340358236322c01a40418206326a01ac11b00a200c40688041006a070422281c1039100d601880510236010424384cf14a200d405485fd142e17e433282750266016c0c44035899e294432085fd009e133c2fe8a510c4e19040de8587034600d430f854b0a920f4c260819b066a0522020c11b00620144068804103721764061851483730724061c1b502be142a020c11b099e00c402880d1018617640dc812b081e01041e489db14ae090c2bd8188837300c4028811b01a2030c2ec84cf0c4e02cc03883d107a626fc207839714ae08fc0cd419f82b6310a061c11b099e01440188a51033e090c06180a90bfa285c2fc866504ea04cc0c440c3833e294426786410bfa013e027858507920f441c7803506ea030a027c24307660edc2be8335033a17a401a818904520e5c027419f8c82161c30f83170982049c15941898c4e05e436d4133872e0f4c01e825481a30ee422d84b518d2332409981890bb202cc26b80d102be07c20c4c45b096a33241dc8c69031206e208dc0310546067c08d81bf038211140df81c10a2a0edc1d481bc837f19041898311037e11d428a85d90751046e0cf80310546046c0e083d7088b176428a43d78062067c08d805103820a8c0e4c5150392142a08dc19f09ea046c2e389328237014401882a30c5a067c27a864107ae0edc0e4858508960e7c3fc8971089e046c24743d780a200c4151862d033e191428a80a90bfa285c548844b06b1067e320819f07ae00c423a83a90bb21114243c33d0c5a1ca2222c313025602cc03883cd14ae11121ebc19f0c5a190418883d7067a1ca223fc00307990f5e32083d70b0d0ea612186410752161223ac24307660c32222c1270c520f341e88be5027208ca1acc5af073e04743fc419f806201441cf82a30ff211d4316803106b2014432285af023b13ec33d8523033e047431140c38bb2030a045c24f0166067404543598d061354222411d8cea113c49789e1091a123c08e8c7906b111961d984650b0511d6254844b0d06111622285d915b1112e22584670b4202ee05d898c88cf206c257881c88c31f64499444b993212b42588be0888b13545f98b0501650a8e32083b9025a106c15144238f92326a1a4c3490165103e4df89da87af152c1d4c5490619040e08b8102871313b41ce828104960e2419a439d89da11740bc8335073a095213ac54b04e906c6277861f03620a0213ac61f0a920cd414041c98d0602ac0e4408d8d060232129c1cf029d07c622d81f10b0231a40998d7a83e328ec5584189848619c422d8131004606243358abe8373126c2c44189948e0a02039c6830b7601b609281a7036d01460188189048211140de805100da02cc182807280db14241d4405187de187c12081bd07722bb41298051060a01b413a804d0799062601881b90311021616f8084837b17641db858883731354294807505e20ce41db82e3034606f40a7418983420c6c1eb80310c8209044c2852900ea0cf419c8277059a0b7c0fb81b903e213140c487ad1192218c52a840f1171062664f84fb03110e961d2811b0925103e2dd838f13d10f5e1eb803087e30b7c00c834a87af119c0d082410c8201d44c2833904ee0b7c17181f7037214a419e81f114720f5c25480db02a10f5e18d82df059a090432383f110c61eb446b8a55089e19ec237850306aa0f5c15343f1884606260c487a883e3190400c8d82806319141f8885103e2103c0184129896a116c03a80250c9e04a42608a31076a0ec401181ab047a09e2207c31b0efe2b1c09684c300ea0f1c15d83e3076202e21f8c1f1083607c41a0c3b90c8604b4151c4c314ce24d42c28a3b195507c6018859d07e2164c32288510546103c4d081f10681111e0e984f2881f00c42c9859d07e2271c22784ad0546191426a885119ce11b21f8c64507e200c42ce85a110620a8c18d86cd081e322c412440f8b3a168431484d50c82103c40986590352326c08580fd0566111c5f2800307a5111e320831512ce046c1d28490881f16742d0883b0a021a6a1f8c40f05450d4611e8023070a0d441e742a38062164c2ce82a313ee271c1f887e1095e071c29184f713c5110e1b683cc87e332741a0c31b0efd0a8e15180310b4216743228341108a20c459788250636322c36643418c8209040d08075130a0ce413b81b9068e316417480a901560fc41a08627099e10f60a8865708ea059a1a0c0310b3a0d0418d88f487e333341f843418062167443780310b3a090418d842311a10a8e01885a10b3a0a8c1a087a08847113c27d84af084614745e744238c5a259c1d2848c8547068412086410062167403a898504ee06e4151831b0f69)) (q (ReplayFast.packedGroup 6 0x7408f82f70cba0ddc0c28bc909861134097862d08da0b8412783e91049061606481a902f61c2c1228307003a05340a78b11030a00120bdccab060104be2d1859b0636240a064c04f006203241ca815d01a3133c1e940c9809e00c4040812f01a20ddc2a186410c4a03241e182a314560a142e3865d0db611340bd412f92fe168c070c0e108cd0326018804f019219044868543025d032601880d107320e1c2a186410c4a090c011812703b603441e08243006203441cc8387004618942a1804f0102142c2b6812701921b6c2268a2b0b8e0ddc0bdc46d08c10346027803102ba0f4c25480d082bb150c12d864100062434097c4190b0d0346018854304b6013c04083cd0766057418040818a8619041dc890d048602040d782d715d9020623f825a80cb0f0416b404f810200c42dc804f06560194093808514b61a0c292812e80cb00c4040804f065619044c485430062189432584d5046d013e01880810b72019452d804f05c616e412886410536090406880b280cb00c42dc806501022a441d68a5a825f0c3c19e86d280cb00c42dc808114b61a0c17280d3190e0194312878d0c8226242a1838702f604bc19885330cbe108a097c4bb09ad019601885b901022a4452d82e5190e08c406986010d0616e423b878d0c8226241cc8387092e089c404811f00ca243444083b90782032c29b40f9866a2692068c12f0629020601885b901f20944093803101a21d6c30b83950ace16e407c8251002225240bc8081003e0c4c06e831504d2000c2fe8b910799037625a83650941034601880f901a2036616f82170ea50346068803101f207242dc825100ea09ac09380fb028e264c00c85b91a3225d42fe85c70c8a036427e40cf842e033c15b40d1845600c42dc80f904a2049c13581c901a2037431685b912ea17f42e380d90ced034626e87cd04d20342115c03101f209ac03a85b904a2049c142827b12e208ac3e680dc839300c42dc80f9027f09440088949027e18943c6864113120a6c12082a3058224341e08065052d03e60e4803101f216e41ba8225042205941c0838704c10dd614286f502c90d660d7828704fd072601885b903920c5e1ca84cf062d072607c835903920dd412784af05c10dd625884ad136a166c41441c981f207240184365838202420e4c5b903910a562618abc819f0a54067890e86b300c407c85b903920c06316864506b1034606885fc85c3263c2cd881c849f25ec2cd881a82cb077c093828681f300c42dc878d070e262407c815d93de05ea07cc0310a8616e43c6864113120a8c14d80f902ba093c16d83230c96059215cc913095e24520b2c0310b721e3432089890546059415c888085b703ec44542b9806216e43c68399053626243208227023e006418a8bf9047d0576325815c85470f0c001890c82bb00c42dc86410c4a150c0ae832301f2262411bc127062a000c0edc1650f9205320aec03101f202044c485b90f1a0e6414d8641027e17942a78759044e36bc63181db023e24341e1814d025602cc05a856d02a2321c12685a50e320c041708cf50dd61a8411b87ef16862d045a282b9053a0b6a07cc031054616e43c686410782243412181af024e0c4c06ec33d0c8a18b406e867a819303e40ae80c902e904fe2dc813f04a21be42a2861706b60e4403a8657156e26142618269177217f209fc6f90a8a185c30d861f07220d6c312813f07a6000c4c28504827f1be41ad84770b72077c26186f90a8e151423b8391024e04fc0118045956e01141a8c36d0819034630080d10bc50c5e1c6827f0c3e151c02b41df8c2e077a15dc17b0a8a0182115c5b912ea0b8c06d41df862a047c12241c9885206fe08f84dc831302ac068c0b103b1013e21881bc806b1d6401d83d2806300c4068804f006a06240de41778cb205da0dec68309aa0bc432b8365086610d456c418981a210c4027408d811a16ec204841082e7000c1e7412986da116208dc54d10c1034608d812901a2013c0c48768825303440df8109009e05cc32c81291916189c08d80a10636133c03a85b5015e05341cb861908be06f447241bf809e03440948c8b023606fc25780a0837f322c05084fb06361a442914173837e013c06881c90c5e046c0b984fb0636062443c88a882e7013c18d818911b1034608d80d1037e263418d88ef02e626ca068c0d1023606fc1df81df12f208ac64e8756845713ec57887ba83bf046c0ef8c9d0636236422786b9067a0cdc0a9871311c9077e08d831b03be13ec0b98af10f5d077e08d88d90aa226aa068c11b037e0efc08d81c9037e0c6c31780d1122e1adc4bc40d18236034464e8ad681a30724317811b0062077c1a186b9068603443e241df839218bc08d811d124506fe0ef81bf009d077e028804e8393072408d803519160daa0e4c11b006a27b44cb831b11f215444ec41b9867a1a3208dc64b006a013c08d81bf0b2606e44da81c9131e322c45d41c9889e0c6c0ef88f08373046c018804f037e196403a81b9193a072431384cf021216d4057814d072e186422f812b06a209e41f883108393164c01a81f10636066c46641b9823618b401a804f037e164c0e484cf191606e40f8c31b11b507262c98035039213ec0cd8af10f7907262c9803512f60c6c46d8551135906fe321812d0986264c26e8b0b047a195c02582c90121) (q (ReplayFast.packedGroup 6 0x268a02fc05f013602a40b84423934e17444d1442195d62c0220cc1f70aad053e239846908d901be03781d7029d0ac657282b08577135415d81bc882f250450587991409104e03a84d503b510460c48238881f24a437e888c881317f42e386ee862f05e418b406780ce0f2a1fcc71f0ab625b42fd837b133d0fd635180b282e70ecc63081730b150fc61bd89a887df0db41e4427f8a86220432e827e85530aa463e43e990320f6441e43d787f211221e7c53b18750f0629f85d10ade12142bb43bf89ce06043418565079223a424c43a9987219321d2c993025a190c26e823d0ba60b2414a438b8c62193203dc5cb080201ea1bec63106cd0de6254865686eb18c4257864c86df043c43443698aaa182c2384367895a19321b2c1d116c90d8627a89e686b316fc26a8477072206b462e836d1ae60f2a067cbcd019d08d611a88c5095e232214fc36d0795044e29e8555053e1842081c03f02060834119410182260404143435384360d6a147c179051e229a194c4cb088d03b628480ec85e70da446e40f98a8a03e216cc4b10bad08b631f82f2834b0b64116407d8c520692007c07d001d0c960b085b708f9012e02583a28647069c092431782061a2a184c0050f210c0632082410342105a081c397070a040c170c17913490b7622e8102828b15c42da81b10c32051214dc4d5053603ec16bc60304a10b06261842c857701d432b81970745098626a8260853701d40e984d2852f114c2808402814f029c64d4281842206a213dc28f03e909ae3fe84b10fed09861c88656849f233425688da846f0b5452a4235896212b446b422b933612b44e0422382a2039c0a74221872e012412a41ef82f2133c14084cf0a560cd20f2c8ef0962232a0edc3d107a60ecc1d141d5979a0f8406740bb993202ea0e4c9d109f22bda0cdc1af0701065e2618784831b180466d41298b760f74276838f025218220c2ccf71199005600a809682f7303c117415d8b7613b41c78609082a35cc63d83cc809f07dc02740cf8b7a0b7c0678b26825f170c194411d8972116c276805d066a0df208ac5b9062d00ee01d819681f30e2c37b403785ba01bc13d4031825a0752002c031000a034401b40df872a131c34580c308ba117c00940d1872a027e03a80d0809f096c12f861f0a8a151c3358335046900de18d8005009e00c407c8037013e165c2b488cc813f15a44684037806200142b48005063603e401b8597013e18b446d84ad089e047447886cb099900de01b804f0062001418d809f06ee15a459588de806f00c402780050636027c0bd88df095a0c6c005804f013e237c22780f914de00c4002815d0c5a00dc097811d11e900de005853f0e8a1d1c460846f0c2216cc2368705006e0c940f280df06f204520bdc21b078e08cc07e82f682bb15a4481412f835a0e4408fc36d0ebd03e6002804f0062190412085790eaa243206ac8c100160f64475409f825a00143218031013e0874105843100ea264c261814f0592194414a8c748193157c1e9409f825a0014321804f00621894322843100ea264c2618753029e1a1462c80d500a217045508b0b031a0762016c54307dd004e10e820b004500160188013000a2be41ca84c701862f8c1e98003026e0c5200fc17901f10016027812f000a004c018854f0352327426a8221044a251400f85bf0ac2326c04f82e7063e1774064811f183a30345b8835317ba05041e78b4d06da00b4617401f800a00c40d4822504220d6400f830c825f00c432080050026013c0d48211044a04bc32e86630cd6220464d826106de0b5c2998143828614b2097c0050062150c0d4822504221904009827f09aa0d6415180fd1611001618f8004823f047c2e5836081e301ec1b08678800b013c00281c8819301dc2cb8821095a20b203bc825095a20c2002c005006201dc2b0804f02ba12740094077800a004c26a80310a861904027862500ee0c8c325823680ef1e34026854300ee089a032c9430cd6198c4d7853700ca14ca002c031009e250c32e854314e626bc32086250db601dc0d78127130a1f240788a7117da07bc0024077848601da009c03100260e540bd812e808704dc26c4013830a00c409780c9009e076c2d1859b134227dc00980030086088c0cd89c683b704bc64d8031009e032409781850026000c1118137061e0cf40ed822a825f013c064812f0192013c0e4c31b049d06160d4804f0192010c0c2812f0391093e4008597100906160c28013078604b46558a45067a13d4323867a830b00c412d86170c36187c06480130c4a2f24035812705ed004e02780c90062004c2548043072a0f4a061c25b04be187c1b34043830a010c2cb80c31081010e0218844830b168c2cd89f7096226820bdc17b042208940bc850e82f7096c11985450a8e040a00ec5c10645004e0188013072a0342009c04f002605ec00e818500620884173824c844708941088643062a04c415d865d06b10616064817b128a18b40278223067a0612115c8450d7220c2111c17b003a00c41108013009e0c3c64d813502720b9c3ef411f823e21520c2c18503b7165c42086b910590596111816504fd072631681850b2e2104410811d105906164228825023a20c20bdc1a90039047e2cb884e803b004c26e83008027032465d81a90062013c064862502f6091418483070026) (ReplayFast.packedGroup 6 0x2c16588c507822332181c0050f2212a40968cab00de0cf464f84f506050cc6322839f1596297216cc2b9000a0b62181c1f100610c060b5835c85b30b646558d190f990b6618d81bd05962334468879911490b2e1e78b2111b50aee1bb858c849314ec12485fa81bb037435642b984820ef2158cb15090a11ea149c5eb0dd909ee03a84d507e909b6017894480bb117402e4007999a02c412085e3000e09b405f865d000a196c30a81e7067a1a3c5778c6c84ef0ee42324145899e051206ec45b01b905ae0b5802483bf150c0ef42738d4a255a12dc86310b605b442e413b895204ea0c3c82f0cea208a052c53b014a30ec21f88c882d323d40b688d08247172c0914101917a0dec46640f38c4e116c321812d1791035e03880d6802300441b8808081a70cc4517408180222bfc00889af002226240d4800506ee00ac1cf808107e20a12015c98904e6090413b80d305d10046015801101e6040412d40f3872a00ae18484a90056195c0d4862507e2190c09683e304b500ae079801104f617040d4816900560ad426e83f081e7004413d85c1035200140b4802b056a137414a402b8b8201d4539820f0c3e03cc1818251030e00aa079c61f12c203ca0d7c377052505a649889630c3e185c0d7802b130a05a459f82cb048909ee1bb8011035200141c3839904f60ac418484a9057219141cf82d90b5d0ae620982b885630c241c3839904f6192425480110352074c15c82b107e10ae603a82db06ae09da158c42701e10a560d5864c84f7004431285b90a2209ec18489310c3e06a414a82b90636033434d42958ca6223c655427b8b72004400284eb0d062a4457784370d0e1e420dcc31b119903ce2e08251073206bc14382b504f5004600882bb0611033e25c80c2802303cc0d48011000a033c3c883f114e614e434483990b820ac413e831b001629bc2d940cf835203cc0678011060206e20f8c3b5069100460d480f303e200143c886490b8203c42548010850b249c32641f192c6033c21441b987e20a4a008c251050a2524008846302620ab40dc8970835718c431781f081e706a400283ad03560c24316829501e625fc18d82d5078e002a14ac1a9082d06ae1d681a9000a24c42b389630a8a0e640d5862d0c9a0fc4254802300ea1d4c093822312e206240d141ab8c2e187c261812d18ce1f34214829503561d4a1d6c1a909aa0eb4184842107e201d4209815104462c441e94421861206a41d68649082f1f34078841398b21d4a078c64514ba32ac19e80f10cf20c7453743ad89aa16e410d868315222bbc1d6843505e1103e18f80e087e30e7c25687f885270e7c49787f88203187c080829287c7187c30d8bc8878f172c2f8437f88b612e4321812d01210dc62e0894286030ddc2b34057899e015a15dc4a901850ad638582b4833b178c0ce85fc8473254c0418882816f00bc11c4089811202da11cc9450351086e2dc8a5a8427084c2cc897301062282109c96f01062272104c7a31032020c3f941c981fa042c011419b92722474255892882df215c2cf8a10820720544a6859f128102a622b837e8083040c05480210081025e04b8968808306a41068040825327344fe84ab134d026e108809a822f038442388330956209a04dc2870335025e255895a811b16643f1402f860200ba028c99506f625a2017c28b193a072464e821300a208e401740518252014410980970412326c07a808d022e0aec04d834308de2cec307840e8253084c094805180a2025c0d481f7043631b40b7877b15cd04a6094820882df251c4a0816f12990d4e4c0898b0f12265215dc91d1252158c49c423986a6082210cc4950471026e449809a8413327410481c984260722104c0510411030e1ca80c284130a2c64d80f5012e322c0d481f70436082410c8b55037a21ec3bd856f0cf60d0c4a5422b95a6273210cc0bb0825082620b80e916aa05bc0a3c3f112e503a62ac860b0a7611c44d140e79392268c25589f881771564371853b1419025e1098096814f008c16480e70941025e2b48301014e025c0d482090576326c63f80e90432008c002818d01660ebc11582f0812f327405d802f878e32ac6758097005e06a205dc0a701760c240de8117895232741e380750cae0f8c11c83830312088c63940bb9916327405d81a907be00be1048629195613740968269000634640718147023600ba05dc005035207dc05d8219022e029a05dc62d0c9a02ec38f85fb138a0dd44fa402f8c8618a41e38cab025a223c01782c900460dc425343518c9a181c317842c845712a43c8414986920cda0a1c14315c5029e053830909520522053c301193a029c0e4c1a91936082404c40a7878e177418484a90c52029c3218cab09ba04b42258ceb05d208f405c80231a5210e2053c005061208ac0e484a9035207dc1fc83c7193a0eac053809707060d441e4422b8456111c21084ad1379112e07e844b046503ae00880eb02620ab444786ac839318b415c897f06862a940e4867a8897049c4c280030299111e3cc85cd0d9221c2222c5cd0d9110b623787bd130e2464581898e88431084364886d0f3221fa14fc29f08150ae615c84ad09622482209ca0912d6281431d89de862f1f9453689fc83e71de40f9809995d2026415dc291110905c61c98b58822f104c15d40a9822e0c5a04dc9a70e0a))))) (q (q (q (ReplayFast.packedGroup 6 0x3c0fb80d50aae183429d82ff10ce1ec411b89028077139c0e9810900760ca201fc00f03ee0bac01f40439916010a037c1f70329017e2088150808f133c3208627045201d412081a1067202fc4c28c590879010e020804703ee010a023c041008e010a024c2e904f1011e00280410a9e08a403a84cf05d60f4a021c00f021213bc2da80af008e0e5c22f801900bd010604980430352083464d80490c52001407e818b00de0104036c4e909aa0e0c03681f4808300140218c9b0352062c07e8041012607dc024862909aa0fe4036c64105660ecc0b9806d12cd067626a83c88083024c0208042820319040b94093808600bc64d810f000a06a4106828d00df03f4024862904da137416482af00db000c05f4043808601b420d806d0682010a036c06f00da010c00284d5020213a4049814503230fc43c84145871e07bc1e98243033d040603784d500da1fe402180050a9e0df41cf84e70756008400781d30b6a0424194814b072e06441708145060e2ae2010c2750c82008411081a504860c541888a1b12cd01be198806d8086018e3208241130a06841a382b88087018c02184bf00da251403785bd1956021c548826f001e32bc4d8406f80da056429d8043128a0014322806f191a06741cf8c3b04e501be0ce800e80db018c021842700c6010c09684bf00de1c940e7810101260e92021c0630086021c0f481590a76018c02186830b7a001426a806d0832003a0f4c063010a010e0f487f900860564002837d073e0aec2da41e980c6010c0d7c4d500ea08643f6415986360c7c400404382b2018c26a81e909d2010c1f881af03eb0fbc03440438b8613541c7804319760ad20f4c4d50ff20014007837d073e139c11081ef03d2010c1bb800f03ee156a021c68b007e010c1e9419f8a1a010c12a41598202018c266837702b200140fa87908203003c10a820700c60404053c4e703dd018e0028645033e018c64680a70b5e2bcc1cf419d8b860ad426e40a7833e072c031c19f014e08cc03183dd0f9a062465581b30339018e053819f04660f742e180628333000c26c40638f9a25140c48063056a0adc3f881b3033108ce4a2800e814f067c1a480a705be0b043e689930ea623cc63a8652814f067c1a48293000a067c2a7834906ae029c1f984c30582264c1198b370bc209a2149c2c10f9a07060d18752814f067c1a4812d0c8612a416087cd132608cc3fa823d03461d4c10a86ad014e0704059818d0a9e067c1a489930fea190c2548357058208cc11e87cd03461d4c10a80a7000a01d405f83f3078a09a61238299147209a408d8afd16622cf415f841f0525068e0d18caa86af153c0cf8349000a003c0fb89eb0952264c3fa804b0cad0d261ee823b801e193c012843309720dfc11d81b50fe2000c518419f833e0cc6322831d8b5e1fe425783088607003c0fb89ea83c3070c184419f833e06ac00281f0833f067c0b5c11102d5067e0f0819e85b30c7c0c342cb863e208a049c0930726005a155ccbb06290a36316840f0c9909ae19e823e84b733946c0831082db191413985af02da0e7a127cccd0a510746277810906c902c605885e28397264c3928105039607441d2424b81e6093c11ac5cd15c20d3465c4233805e1f3403a81e50fe2068c13840f3863603ca0fac0050636163412741f183861932080c02f001e07dc00285570ab614ec18d810083cb190c0178993130a28e20e1c31b046905ae03a85b5099e02bc1cb83850c3e117c0e18347047a07d4138828f0de605aa0f0c5c309da0e3c03a84cf10d2092c02e80ff0c3e0e741a3823d04e20aac20a419f801e07dc00281958e3e041a0c2c075065105ae2678109032902f622180bc82d3101c2ab40e181c20c7411a4021804219ca0acc38f09990296052875082271c7c17c8112813f0e3c04f40f391a212b446f403189f61d3a007c011001e00c4079802f102d03ce008800f0d0200c6079802f0062003c008831f046620ac07a8a1d024719d440f40f38062003c00880f30636001446c837511dd03ce008800f00620c6c18f87ff000a0ae40de836b11fa03762e68401154900c60d4831b0062003c008800b063e1ffc3278cc309ea15bc1b54031801e0044002803106360372018c00f00220c6c18f87af1196002c3ff812d097e01bc4728451188e067c27a88a9006207c465540dd83ca1e42066c23d09b9003e0d4800f0d4a033406e82b9063622e445a88bd095e2f5a06ec12d0c86033406e800f0d4a264c07a80cd000a0c6c45988b909620ea2066c00f0d4a001406682b9037a035618d88bd118217342008cb8819b0b6400786a5132603d43e681c506361e9445b8ca10606228a052c2f90aad003e0d480d5000a0c6c0528309001e12bc3fc82b911b612a4673858c801f192418d80050c8a16bc3d682b911e2235c39c853b0b1a17ec47180cd052e114c26f84e10c2205640f0828d001d029618f831b01aa00142618309014a09ac22d816b1006092c32f80f2814b0354096864301ba03543928cc3132603d40e28309063600140c283cf014a1e9c0b481830ea6020c16f825a81ab06a416584e70c5a001432287910952035452e853d0fd61c7c089812306ee0be41df8aa681ab0ae400282cb0c5a0b640de831b001629bc03d80d519b10b660028300859718b4002879106620b6415c83030636) (ReplayFast.packedGroup 6 0x330c03182b9099a017405140518b1a2414018c55b05fa0da200ac023005e0054321812d019a264c39284c3015606240d18753181e23cc15681b501210056018817f004600fc00a82df00c61d4c0fb805f012e02a41bb80ad00a102a621289f8812f02a41bb837b012e02b654f8665023e01a2054c2df0ea607dc0a7842501cd017e4c089950c6a13ec2118676802b00c40bf8023005e00fc054801511ee26ec44b82010c6a26ec01788f713fa03b429e837706f2012a00ac03f004600c4017817f015202b400a805f01761afc470401580ea05fc1bb837b01d216ec05e875f06da102c2068665147a17e41718015172103a601f809680bf00bc074853b00be1562056c03f004600c4017817f015201d41208339057207dc07683770ebe0edc182812b19c9025e04b80ac81db1b8c094814e815300fc4c088d3132a220c27d8635040219ec19e8893069a1b441504031851600c2023c5cd0bdd00c602383770cde00c2049c17b052500c60118031005e00fc04980a901da23dc4fc89bb0b22113c31b80a58a760292076c09301da00fc07240a9807e26544c083ff134500e62c8853b0c6e155c01c81f905f21d4422a80a880bf080417e805e81db164406e40e5939202d607386be812700fc4ff89cf00ab22fc35f404b889e16b459d40318516011c1bb87270c8209044c2804706ee00c4011802f007e01d4031833905720b3462c8a2d05d202d432b84a90096024c51c80550faa23dc4dd80f716750156120856d007e00bc12386bf0ee223843e581c701ee148c293835516f6107427f8054812713c41628bdf0325012e01f89950d7e2602023c28b005e008c023803f0096024c0668993015603d407240e98e56039c0a7404b80ea018c19c82b918b207dc1a0804b005e053c25480bb02a203d457a404b868226544c0851d0a51011e011802f007e011c025899301ea0334055802f01cb0a4c0fb80e8809700fc4d488bf007e24dc4854047804600fc4d4802f12160d0445f89368063008c145804700c600fc0728a21028e00c42a7804a806300fc02880ed06f6025c01840ed807e0ffc4c040e58516008c0238063005e153c07280930097264c261804a81272cd401f80e70125039601f828b005e153c04984a9117e264c025c0750cae065c02540bb91ee2984469409381262cd40764093921624dc4d44047807e00bc14580230176011c0a38a2100a2164404980cd13261c9405580f5031203940d181f70ea5024e01885910a76155c049820105fa220c02fc5631119011e01180bb007e00bc1458075008e03344c98725015603d40c481a3159203a2023c04701ce2cd445f4047808e017c2d4859101db268c49b89048177153c01f8535057206840fb8b130682195c254805f028e0144018c0ad06f600c2056c6bf12b5017e0a7899512a626a4018c0311301008e02f8023014f132c03a856502be01240eb83eb05e1012609582528047017c0118075003e043405780a6803f132c27389a504aa117c22e8397068e02b400f402380be01240868075014e08f413c805f0092043407f80230996034c17440498996139c12a872100ea0eac1cb82e1047a0122059c72100ea0eac17483388047033401283b1004502be10388ac815b08f414780b280bf12dc01f80af00be02b403a84cf0176133c1998335070a195a05dc1f707a60ddc05d40e58bf605a448240ad81fe043403a84cf0c82200c15c81a10566142c43d817500b20f4a02fc075099e264c0a8814d031202b419c805e808f011c2c6889c81ab23dc4708ad3116102be0b58019015e02cc0bc83970b6902ce11e823f1b021362029c22b1295011e0e68aa2808309046724029825a00a4029824309b100fe01f80410a9e011c038c4dd00cf00bc3724047808200fc02180d500e212fc03384e9008e0e7c18d831f01ca1fec2dd8125036e114427a81d709be0f54240407181aa00fc25f81d30dba28c403880ed0165039602380d5007e0c6c18f8805046a106c0ac40d5808e19142d7803f0086011c1cf84b10611011e01f8431008e153c020803f019a019c39284c30312068c3a98171045d02ae09686431326130c07d810500460b241d884a280cf153c020803f00860014033822902da003c3168087083603c2033c0410a9e00fc021812d000a011c00781f713d612a4607812103c9011e0e5803e80870f746468005060208ea01fc043007e00bc002831f061206a40fb871f059612b4417403f80860dbc01f4043808e010c0028190808f0c6c023804300ce06f412583088127173415886c910bd01be18d81b910ba11143364067800a010c0e18295008f0104021803f000a011c02ec0750672135403983e6808f070c3c84043807e0104021815d0082010c01f80050c8a011c3fc8631099e21a41c783d31ae6050432684af0b5e03943318c5c808f010401f80050a9e133c1c780750712017411e804700ce0ba4037827080cf02ac0334047808e0ae2021c111007f001401f8043193a00bc00781f713d61c7c2ad82d908d60b2a021c041007e010c002854f0322024c00780a30999024e002803f0322010c2a78093010e1e4418d824a8127068415c8b130999010e00281e1005e32742078302807f322c02184e70082153c01d800f045200fc2e781bd039e075c13d403f8086153c020803b001e0014023803f01ea)) (q (ReplayFast.packedGroup 6 0x1ca014c1fd05a2295403988c280470a2c01f80170f6e0054403802112160144482841b11c223b4229891b052e140419e84831161005e010828b002a00fc2a78017010e00a4428841b112a017c01880470f9e09cc2278023146a05ba02fc54f0452021c17387230112146c5f385e709a20f6a014c28b002a00fc0108017005200c43e7804700be09ca023c4d50b8602541f287ec8063074c0888c8d0aba09cc44a815307b6297428084e280530a2c00a803f0042021c2a780ac802f00841458015007e2b4401484d5002e16f4039827307b600e43e780f706f62c7200bc03100421354014803f002a0a2c568854f10a2106c44a80470f9e03dc227847118a20ddc2a98273002e0bb403f808f02060f242b583b702a60522023c01505160084018854f10a2106c44a803f0052011c13983db0a02114c623816e8063008426a8029007e00541458ad100d21f3c02f827309d2170c018851b0d060c8c2e7403181ee0a2c00a803f006205a41bb81ff18ba01fc06e818310a607141a7841b08f2225427a8c9280d3008427384d5002a0a2c18088950c6a044c52e404789ce13541c783dd195201a41ed8895089a0f545314029807e00541458ad10042153c1148723129e00a434184d500e600d4139808314aa0b341a68a5b0bfa035c5b1866b031e14b2014c03f002a0a2c4a787230a9e08a456880210a360b9c0448a5504e613a426a8be7017a21442cf85e700521f3c150827d008e106c419404781ee18d433c8343069e05f46588814805304cc0a2402383fe0bf44138c51103100861458023007e00a400a88070b2a24141a088e111ee049400a828b007e00a4011880704ba1654482834101aa153c023801914ba238447b84fb09de074408885b5099e008413982bd11da142c1ec8bf0808f00fc1458029004600544038595120a0d0406a88e111ee13ec31a86410cf60cf424f402380520a2c00a803f0a9e029401180c50c8604b4646804706322c2c4138019011629741398a3506f60bf449b84a918a2113404840c5802a0a2c2d78895020a008e00a828b0b5e029401f80f1191a0c6441388150682214c01183da814b0a2c00a803f15a2029418c8015051616bc01f812d0d5a0cf42a78029008e071c1aa82cd0682102442940a5814a005414585af01fe2252052c319002a0a2c01f8ad1102a0cbc0ad83da808f0d0442840298516029402380150b5e00a401f80c501da04843218c8d1616234c52e808b159609ca045c72f02aa10bc045412191c229740908125812e234a090c1090a7a1afc09d855481db031400a828b014a011c01f80ed191a297408fc53d0e3e1fac0fb8377064a2b02076c03f0516029406a40c5802a0a2c01f80a5100e16bc3db81c7023e0314655833d01d903162d788e10c6a13ec33d833d066e0314476411f802a0a2c2d7803f014a1edc0e3880711620d0c076ca5d0e3e095c1aa40a5808e005414585af007e029452e80ed020a2254655833d07b613e433d86070eea0f541ec872f04e50416145801501ff00fc35c833d066e054c6cb83da81db00541458a5d0a7a00fc0768895191a1f3c018805f0e3e0ddc13981f7064903b601f828b002a03b42d740f1802a0a2c2d7803f112a03b618c80a8814b00541458029008e16f42d7803f15a2029452e871f03ee0bf45368b47038e054c03f8337189a0ada052c015051616bc01f8ad10052011c2de8a5d0e3e07dc0ff82fd05f220545a382c30659011e00a828b007e0294403886b03fa011a054cad31029029601f801505161c8c38f8a5c808f1c7c0054033934603dc3f14029851600fc0768033121623dc052804711a600fc1458015100e014404b890511c204b401484c3020a01ac0a6404781e2005401f828b0f2a242c47b80ff0bea02a421f81f71186011c0b080bb167e137207fc795121623dc2fa843f0222230a052c015007e0a2c019879511ee03b43db80a5116203c446981c7051600fc04b88e1158632aa078c28b007e005407f890a814b0a2c01f803311ee1edc0e380150f2a0a0a019c28b002a00cc076803f01e20c64413803106ee0dec35a881880670a2c00a803f0a3603c405285af15a200cc17e8a6d02a60cec52e827d03d9029600a828b007e2b44052851a81e3005414585af007e146c07680f101ff19642d78685025e09cc1af8a5c81e30c641458015007e205406e8ad310a6200c44a40a581e207fc38e81690c1603dc4ca891d014a262a078c847104e20f41fb8814806705a43e7831901ee1e8a013c2d3037617d41538033004e1a9c0f1826681db0a2c01f854f002a08a405e890b100e21ac16980e983fa0b9c5f440bd851600fc2a78015015b08a439182e701122fa2054c0a90ab5011e469804701530ddc35a8ac0814b13e420140a3855604e464b409789561afa02fc37b006101462cf86330b9a0922023c46d0c16155201cc68302be069c2b2402388a213e43198acd12b20c9c3a84015802a0a24011802f007e153c02e8431037a00e4023805f035e13341bb8a8d01ee01442c88b4b139d01465a589c8808f00e40178023002a153c02e8289007e13341bb8050807300bc01180150a9e017421881bd051200fc4d189a911a61d843b28981152e1dec2e685fb0b1a080c0fc80a5008e00e433b867908aa115c220843b0a060d14349405f92161644482405d805e) (ReplayFast.packedGroup 6 0x5c62a8021100e238405d892f05a20ddc2b381f714ba006409e88b0804316e444a84ab125e0bec03c83770c6e09fc18c8852802f002c35581150f9e16bc0418017100e238405d892f05a20ddc15381f70acd005e5678894802b189423b839106b61be407c84970c3e186c30b82870a0a0112009c28b00021b3c2d780170f9e004c1398021087e2254255895e8027002c35584770f9e16bc00980150043025c470401785160004013808900161aac1ca87d3002e3154139804f14a9005e26783950b7e0e6c43484ed08ee36940cf829e802b1dec00a8a0f1352273c45f804b09f6188c2b98766802b005c44680151391005e3bd84fb07fe22744d180e703f6113c59d80f713ca005a009c85910660ffc4294001801600040108013004601a43b4402380020084005876901a2070c54c80050715004e0008005005a18940118075019a04b439284c3017e31643a9821d01720ec400988610abe195a011c001005a0084068800d000a070c011864c805b0084000800b0ed1008601080310b722524016803f00bd00c6000862d005a0084002800d0c9a0b1c254806f08b60e5457d85210186184c34b866b041607cc0758250805b0004010862d000a03440f8400d8c4a19040d084770482150c2bc800d010100860008021019a04b402184c30156024a010c00b08090006145800b000227cc01085b9129209440168643009a04c4189818d00b500b6145800b000227cc01085b904a226ec093804113f227f42e884d113ad00861458001001627cc4ff8021005a27e44fe86330f0e32aa010c0010516002c4f9802113fd0006018800100a601a62dc803f1292017e128818d02621ab402dc7250156036a029c0310e4a033409684c3015605ec0c481c080630004145805b0b72094406881270082014c02f80310bee273202fc623012e108a02dc28b0016270c31a84fb00b60a9433d405b80160a2c50289c309f618d433b85d11411000602d828b00be00b402d828b00be18943218c6d0bba01d439280cd025a130c4c9800118b21d4c10e80b905920ec40b380c910c1017e0058a0b0682002c50287ab0b9a316c33c402b8c820684120802b0a8615e4006c0410622004c00680ef0615016e02d805f051601a44e789c90c6617345e8406980b6034414586bf01ce01561ff805480bf190415c81a104822614009405b8516002c50589c3001613ec31a83ff0cf60a94502405186362a9a01fc03f13110136145800b13e616e44638989009a00fc0df8226807f09042e28991002500e606784b90f0500c64e4892911222732013c94f10d5008e318862f136900864dd863510f62f4458a85c70af227e200ac5990029005e013846c802b0b4c2e4400b8016153c00b8015035208b413640158016005c01080151936062c0d486410c52008c32c87b918c210e426a83cb026e0662011c1a909aa0eac102800300920fd200ac0210c82005c005828b002a00fc2a7803100b6312401186831936019c1868ce5062207ac09a812b02720d2c38085368047153c624805b193a1904314808905ce326c033830d19ca04dc0ab816719ca04e409581350c820c441a58c8114b21122010c00b193a005c00a80310042326c106818b004616f426a83ab048a1a0c52d8a9115de247c05883af0ef20d2c1e88137061d008e145803f0016005400b80310042326c08780fd043e062c0fb86290a9e2144036854f10a20142010c0310016005c1458629002a00fc2a7805b0072042c087854f00421a0c01185e3172210dc0a184e9074613543be84788047153c010805f09d226c40118d1480bf1a0c2a783a309aa017c33585ff01a60b9202fc4d50d060674215852c80a3156c2ab853b1441008e64385ce8043214404482e70051005e00586290046326c0d4821f041a005c164818b025a32ac13683bb0f72223c35740178016008c0d481f7193603d41458629002a00fc00b8641193a062c087854900be0144285887b0e3e099413180210cb21de421c82a912ce000c5a440218a7a006c2ac8377004211bc25480c6802f002c64d828b002a00fc00b810f0116017a029c0e513f101464d389cd012e27f2011c00b0a9e01c4005806b0c5200542a780730c8200c40fb8c4900b6023c011865900a6326a011c28b007e00540288069004604f4131807e811f322c0054073851600fc005806b002a153c018805b191601cc18681eb00be07742ca833d160e1ae44fc408b8b2a2c1c05a89f880ff211c054883280e7017c2ca8023160e2b4c4fc406b8016153c038854f002a00c402d81f7051600fc0058c9d0e3e014464d830d01ea32040a9831680a30a2c01f801500a101a644b888d15a621d202fc847022e1afc4194017801606a40fb8c9b051600fc08780f5002d00a62ee802880a731ac0b3405180a6210a01ccc9b001500c60d4800a805331b460940239272066c35f892880431f041a9891c802f155c305853b1346039c237400b80420a2c00a803f0a9e005c4038023010e1b344858051120a00a4018811f001500c626a8329021216d40d8806b07860cfc1704029900e021c3ca854f0d9a08a4074886a8047008426a803f0516005400b88070f6e008c014886b0b7a00e4469803104ba01cc1398a3514b900c6145803f002e1edc00a80210046201c26a802910d616f401c803115821fac005403189aa))) (q (q (ReplayFast.packedGroup 6 0xbc64d80a30351000600484d50002002c1448007002a003c009800c801f1704320878d1286150c1078399054600740938223062605343998906801b001c0048289001e09cc008800700120a2400680c114b9003e00380090512002c00a80010722003a00ac73f0d55003e2e0816504bd00260078341001e001c00480010027083c214400f800e0024007817f022a0054009801100021704195812703be0e041bb892e80231fe444f400f800200241078001001217043128007001e19042a1828b122211dc4a1878d0b5e00441398341003a0a8c21f8015024e058c3e48a71038a0dca009c39f0f9d00360068950801f001c21480070516003c00980158b5e03845a9889e8027001c145800f00260c242d78055113d003e00480010b82003c1ca838d00ad004e0ac88d480230144367400f8c3e0e840bc4009800e002c39f828b000e002c35540078002003c042800703960022003c001001e0754000800f05be002409680cd1986130c4c980750ea6004c13c8a390d5a005c00386610235003e00484310002004400780110c8a002400580cd002a264c39283fd0ed21a0400981c5004212c41b940158012033400880050c8a0004005811d00c60dac3b48363004100460008009002204b42e0821704a2130c03a80370ea6005c4ba4013804a0ec419a401180160044004812d0002018c356833d140a19fc3d584c880231394004c0010026021400a80010012003e10b801080130054005801302fe003c0028375001100560098001010a005400980d9000100560008063002605fc00589f31386005404b8020802b002c0bf8a05013e25ac4ef863b141100461ad80108027000400985c1179a085c14583e104a2004453b812712e20cf400a4017844605340d980fb03b100563bd8c6d0cf1004e0058001002a0a2400f8021001e19fc00b80630026204400582890cfe004c2e6800f0c6a00844b588ff0cf20d341a781af0be61f7400c80f70081007e00a84e7000201d400f810d015e07ba010c7571339005e000800b0516005400784cd06ee0e3c0238019000a005a00cc8ff0fba267407b8b4a802b002c145800100c6004c005800f00120ffc33f401386d62812007c0a1138500263b489f28003002c00980090002006439f4001800210c4004c00900260084007800b0026002400a873e801f004c004800f004300043fc80050322002c39f808109aa139c16783951b4a00340c0826b1235003e00084d500260024028800b0e7e0d6423b87ed02b213d4547400d86360bba004c0010012135403a81bd0672012417183f48013000426a8075001e00240e982db05ad00260098001001e0034010800501be13540d586450c9a03cc01a8081041601bc25685dd0522041c2e585f117f62dcc14e8877001218ec444400f80420004009800500160284318800f030a0d9c3ab400f8026002c340800f03ee002c00983a710ca08dc1fe40218002004c002800b04c202842668377071e005e3ab84ad0509004e00b80210026000401384bd097e04b43c181d3191a28c44a8814b0f9e00f422880f501f611c41bb82f6804f005c00980010512227c015803b0f9e113c4a88501004e137a015c0010042135423b81ad07220fba013ca5d04e60fa41ec831911d9005e0008017083600040098021004e086c6438032804f005c3208013000200841448c55004e0224016802b04e601940fb8a54805b004c0008289004e02241738c55038a00ac139809d010629540c182fd100e09745b4402b80020d6401040178002004c0108625005a190c25f812d0f060f8c498801300421894000802d025a190c1f18039097e0a2462a802705ce0224367801704e600ac01a80831462052c51f803d0f920462016c01300020084144802d006200ce23c821b1b4208c428a4031804e0224173877b18aa0d64139808309aa11e401a84f50baa2d7a016c0210002004c144802d190e086a016c0890d9e0d64015c027038a3154139808314aa060c17e8807120a097406e402391421f9c52a897280430004009800b05121aaa009c01308620002009c013004216e409f8021037a0002010c0130c4a00ac123802106421bc400080130512242c48288e10c6e21ac3a4874d0b9a098446186790cee0fb41a2844105e90086011800100260a2426a80750042273c31a802d09d6074c11182510cc614c46368698805b26a44e7844f155200b2010c00100260a24011807509aa0a6c0108033139200c44d1402189aa00fc4c087cb0d82008201fc63504c200fc22784d50b9a008426887d080830fec0c1403f91061f044a9823905aa173452a867905fa0d3c0c14031889e00b6238837707a5008e00980df0001004e00084310002008c009802d00ba002c4e18a050c6e021c50585cd06c219da016c2890001008e000800b051223fc4e187dd09aa004c4ce844f004303dc67384708027002c000828909aa01d402480a709ce282c0098641099a0ae40d080b3049e09d402c40139386281431b85cd0cee14044ef40018002004c145800b0e7e0c7400cc4c3002e1e0c040401380020a2c00580130d56130c3c180191312258c214401985160004009800b0d56005c13985af01121b3c21f85f3068231b200bc39108ee16fc3128643025a130c1f1878304b1004e000828b001616bc01386ab002604543e7801504e6) (ReplayFast.packedGroup 4 0x1405f400f8cb219046728311026e33ac66080e28017004400480070c82000431482810392318421c89af121a000c32085430c52090c44087c905ba0bcc13b83cc8013000400880fd000e042c159810f0c8200bc005818b0012004c0068ce5027204d41d983d70b1d0036000802f0022043c0048013000e06a4001800d00920eac1fa400d805e043c26a801280170004008810f01ea001c017800b05ce00240068015001e339200ac0670001002629a80078002327400080070022005411280170011003e09b824c80130004008800f001200bc316800501ea193418f807700f6061a007c001000e00541128011001e005e07e809a801f00040038575002a003c1ef81f7051600bc17380890bba31b40148b6b00460824109808c801f00440008015000e084407a8575005e0024007800506b2103c04c8350801f001c0088001002a08941458575005e03f41ac809b05ce02242ee8c6d0a1621ec6084007800200bc0058007001e002464d80f50026003418f89c30036277c280801702ee25ac6238a08802f2b7448d401583520002009c00b00260c7c4e1899d012e27ca009c82b107e025c40f401199360002007c001000e00bc0058c9b01ea043c006831f000200bc428800b140a0374505400d9056048c426400999160002003c0010c7a)) (q (ReplayFast.packedGroup 2 0x231c00486590cb633fc52b87e90d85002600380050002000c463888105e6326a002c0070c82001432c800d04b50016000802f000e000c2ed86290022042c07e810f056601f400984d5035226c408081db019605042e740038022000401780090aea0b9c0038641193a002c32d81e70352003c00181570112) (q (ReplayFast.packedGroup 1 0x223c0e483bb0d61001e00280030002001c2a180610351001e00180010c5200143bb84dd0316019a002c003016e0002001c001005e001c00180050aea) (ReplayFast.packedGroup 0 0x100060014003861d0cb2326c65584dd0486)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32183 : (runProg 6 (evenMask 217) (s32183,get4 s32183 0) p32183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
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
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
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
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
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
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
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
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h46 h54 h58 h63 h64 h69 h76 h87 h89 h91 h94 h96 h100 h104 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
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
  have u148 := (R Z3509 u208 208)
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
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s32183 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5083,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z882,(R Z5853 u117 117),Z882,Z882⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z7714,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R Z2929 u104 104) u116 116)⟩,⟨⟨Z263,(R Z5273 u117 117),Z263,Z263⟩,⟨Z1027,Z6224,Z1027,Z1027⟩,Z2188,(R u126 Z3302 126)⟩,⟨⟨Z473,(R Z5408 u117 117),Z473,Z473⟩,⟨(R (R (R Z1336 u89 89) u92 92) u94 94),Z6532,(R (R (R Z1336 u89 89) u92 92) u94 94),(R (R (R Z1336 u89 89) u92 92) u94 94)⟩,(R u63 Z2413 63),Z3649⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5759,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1735 u36 36),(R Z7080 u116 116),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2658,Z4654⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5152,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z908,Z5996,Z908,Z908⟩,⟨(R u7 Z1990 7),(R Z7823 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 (R Z2964 u89 89) 121)⟩,⟨⟨(R u7 Z306 7),Z5310,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6292,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,Z2238,Z3359⟩,⟨⟨(R (R Z517 u12 12) u27 27),Z5552,(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R u28 (R (R Z1418 u12 12) u27 27) 28),Z6652,(R u28 (R (R Z1418 u12 12) u27 27) 28),(R u28 (R (R Z1418 u12 12) u27 27) 28)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176),Z3823⟩,⟨⟨(R u7 Z714 7),Z5780,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1758,(R Z7243 u104 104),Z1758,Z1758⟩,Z2681,Z4918⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5173,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 Z952 91),Z6068,(R u91 Z952 91),(R u91 Z952 91)⟩,Z2046,(R u121 (R u91 Z3059 91) 121)⟩,⟨⟨(R u7 Z340 7),Z5370,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1141 7),Z6376,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u100 Z2276 100),Z3427⟩,⟨⟨(R u76 Z583 76),Z5575,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u32 Z1556 32),Z6718,(R u32 Z1556 32),(R u32 Z1556 32)⟩,(R u57 Z2525 57),(R Z4298 u117 117)⟩,⟨⟨(R u71 Z751 71),Z5804,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1846 100),(R Z7388 u104 104),(R u100 Z1846 100),(R u100 Z1846 100)⟩,(R u126 Z2816 126),Z5019⟩⟩,⟨⟨⟨Z141,(R Z5200 u109 109),Z141,Z141⟩,⟨(R u28 Z987 28),(R Z6152 u104 104),(R u28 Z987 28),(R u28 Z987 28)⟩,(R u121 Z2123 121),(R u126 Z3200 126)⟩,⟨⟨(R u1 Z398 1),Z5388,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1224,Z6460,Z1224,Z1224⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3519⟩,⟨⟨Z620,(R (R Z5728 u109 109) u117 117),Z620,Z620⟩,⟨(R u1 Z1677 1),(R Z6944 u116 116),(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2605,Z4581⟩,⟨⟨(R u1 Z819 1),(R (R Z5828 u109 109) u117 117),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1895,Z7487,Z1895,Z1895⟩,(R (R Z2876 u87 87) u127 127),Z5048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5107 u109 109),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z892,(R Z5858 u117 117),Z892,Z892⟩,⟨Z1959,Z7727,Z1959,Z1959⟩,(R u57 Z2941 57)⟩,⟨⟨Z270,Z5280,Z270,Z270⟩,⟨Z1046,Z6240,Z1046,Z1046⟩,Z2198,Z3318⟩,⟨⟨(R u76 Z479 76),(R Z5413 u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u91 Z1385 91),(R Z6584 u104 104),(R u91 Z1385 91),(R u91 Z1385 91)⟩,Z2434,Z3666⟩,⟨⟨Z683,(R (R Z5764 u109 109) u117 117),Z683,Z683⟩,⟨Z1743,Z7092,Z1743,Z1743⟩,(R Z2662 u116 116),Z4666⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5158,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z912,Z6016,Z912,Z912⟩,⟨(R u7 Z1996 7),(R Z7833 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u71 Z320 71),Z5334,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1103,Z6308,Z1103,Z1103⟩,Z2242,Z3380⟩,⟨⟨(R u76 Z523 76),Z5557,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1461,(R Z6668 u116 116),Z1461,Z1461⟩,Z2487,Z3868⟩,⟨⟨(R u7 Z722 7),Z5786,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1788 u36 36),(R Z7263 u116 116),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R Z2691 u36 36),Z4943⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5178,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z972 28),Z6088,(R u28 Z972 28),(R u28 Z972 28)⟩,Z2054,(R u28 Z3081 28)⟩,⟨⟨(R u7 Z344 7),Z5375,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R Z6396 u116 116),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2280,Z3443⟩,⟨⟨(R u76 Z594 76),(R Z5581 u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u91 Z1591 91),Z6836,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 Z2547 121),Z4305⟩,⟨⟨(R Z780 u12 12),Z5809,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u116 116),Z7457,(R (R (R u100 Z1865 100) u104 104) u116 116),(R (R (R u100 Z1865 100) u104 104) u116 116)⟩,Z2826,(R Z5025 u117 117)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),(R Z5204 u117 117),(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z997,Z6172,Z997,Z997⟩,Z2145,(R u126 Z3205 126)⟩,⟨⟨(R u65 Z418 65),(R (R Z5393 u109 109) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1232 u87 87) u96 96),(R Z6476 u104 104),(R (R Z1232 u87 87) u96 96),(R (R Z1232 u87 87) u96 96)⟩,(R u126 Z2388 126),Z3545⟩,⟨⟨Z631,Z5736,Z631,Z631⟩,⟨(R u65 Z1694 65),(R Z6990 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2611,Z4595⟩,⟨⟨(R u65 Z840 65),(R (R Z5833 u109 109) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z7520 u116 116),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,Z2885,Z5064⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5111 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,(R Z5869 u117 117),Z899,Z899⟩,⟨(R Z1974 u104 104),Z7731,(R Z1974 u104 104),(R Z1974 u104 104)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z291,(R (R Z5288 u109 109) u117 117),Z291,Z291⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z6260,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,(R Z2213 u171 171),Z3323⟩,⟨⟨Z483,(R Z5538 u117 117),Z483,Z483⟩,⟨(R (R u91 (R Z1389 u89 89) 91) u92 92),Z6600,(R (R u91 (R Z1389 u89 89) 91) u92 92),(R (R u91 (R Z1389 u89 89) 91) u92 92)⟩,(R (R Z2451 u109 109) u127 127),Z3696⟩,⟨⟨(R Z701 u94 94),(R Z5770 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1750 100),(R Z7164 u104 104),(R u100 Z1750 100),(R u100 Z1750 100)⟩,Z2667,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5162,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z916,Z6032,Z916,Z916⟩,⟨(R u71 Z2019 71),(R Z7843 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z331 71),Z5338,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1124 u94 94),(R Z6332 u104 104),(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2254,Z3386⟩,⟨⟨(R u91 Z535 91),(R (R Z5562 u109 109) u117 117),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R Z6682 u104 104) u116 116),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2503,Z4182⟩,⟨⟨(R u71 Z736 71),(R Z5794 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1793 100),(R Z7281 u116 116),(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4947⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5184,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u28 Z978 28),Z6108,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u57 Z2089 57),(R (R Z3119 u92 92) u116 116)⟩,⟨⟨(R u71 Z365 71),Z5379,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u32 Z1193 32),Z6416,(R u32 Z1193 32),(R u32 Z1193 32)⟩,(R u76 Z2284 76),Z3469⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5712,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u32 Z1614 32),Z6893,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2563,Z4393⟩,⟨⟨(R u76 Z795 76),(R Z5818 u109 109),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u116 116),Z7471,(R (R (R u100 Z1869 100) u104 104) u116 116),(R (R (R u100 Z1869 100) u104 104) u116 116)⟩,(R u63 Z2836 63),(R Z5034 u109 109)⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z5229,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R Z1017 u92 92),Z6188,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),(R u63 Z3229 63)⟩,⟨⟨(R u65 Z431 65),Z5398,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1245 57),Z6492,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u126 Z2394 126),Z3581⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z5748 u117 117),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u65 Z1701 65),Z7033,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2623,Z4615⟩,⟨⟨(R u65 Z853 65),Z5840,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),Z7554,(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z5070⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5146,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z904,Z5972,Z904,Z904⟩,⟨(R u7 Z1981 7),(R Z7809 u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 Z2956 121)⟩,⟨⟨(R Z295 u69 69),Z5298,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1076,(R Z6276 u104 104),Z1076,Z1076⟩,Z2226,Z3351⟩,⟨⟨Z491,Z5546,Z491,Z491⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z6636 u104 104),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,Z2459,Z3793⟩,⟨⟨Z705,(R Z5775 u117 117),Z705,Z705⟩,⟨(R u100 Z1754 100),(R Z7197 u104 104),(R u100 Z1754 100),(R u100 Z1754 100)⟩,Z2673,(R Z4714 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5168 u109 109) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z942 u27 27),Z6048,(R Z942 u27 27),(R Z942 u27 27)⟩,(R Z2024 u104 104),(R u121 Z3046 121)⟩,⟨⟨(R u7 Z336 7),Z5366,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1132 7),Z6352,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u76 Z2272 76),Z3413⟩,⟨⟨(R u76 Z576 76),Z5570,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1497 u94 94),(R Z6704 u116 116),(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2507,Z4285⟩,⟨⟨(R u71 Z745 71),Z5799,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1799 100),(R Z7290 u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,(R u126 Z2809 126),(R Z4975 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5190,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z982,Z6128,Z982,Z982⟩,(R u57 Z2102 57),(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z387,Z5384,Z387,Z387⟩,⟨(R u32 Z1200 32),Z6440,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R u100 (R u76 Z2288 76) 100),Z3498⟩,⟨⟨Z606,(R Z5721 u117 117),Z606,Z606⟩,⟨(R u1 Z1663 1),Z6900,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4535⟩,⟨⟨(R Z808 u96 96),(R Z5823 u109 109),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1879,(R (R Z7481 u104 104) u116 116),Z1879,Z1879⟩,Z2857,(R Z5043 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5266,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1021 u92 92) u116 116),Z6208,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,Z2183,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R Z461 u12 12),Z5403,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 Z1290 28),(R Z6516 u104 104),(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u63 Z2404 63),Z3642⟩,⟨⟨Z657,Z5755,Z657,Z657⟩,⟨Z1717,(R Z7066 u116 116),Z1717,Z1717⟩,(R Z2635 u179 179),(R (R Z4635 u109 109) u117 117)⟩,⟨⟨Z873,Z5845,Z873,Z873⟩,⟨Z1931,(R Z7679 u104 104),Z1931,Z1931⟩,(R (R Z2925 u104 104) u116 116),Z5079⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5084 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,Z5854,Z884,Z884⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7718 u104 104),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R (R Z2930 u104 104) u116 116)⟩,⟨⟨Z267,Z5275,Z267,Z267⟩,⟨Z1032,(R Z6228 u116 116),Z1032,Z1032⟩,Z2189,(R u126 Z3304 126)⟩,⟨⟨Z476,Z5409,Z476,Z476⟩,⟨(R (R (R Z1337 u89 89) u92 92) u94 94),Z6572,(R (R (R Z1337 u89 89) u92 92) u94 94),(R (R (R Z1337 u89 89) u92 92) u94 94)⟩,(R u63 Z2420 63),Z3651⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5761 u109 109),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u100 Z1739 100),Z7087,(R u100 Z1739 100),(R u100 Z1739 100)⟩,Z2659,Z4655⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5153 u117 117),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z909,Z6004,Z909,Z909⟩,⟨(R u7 Z1992 7),(R (R Z7825 u104 104) u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z316 7),Z5329,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6296,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,Z2239,Z3372⟩,⟨⟨(R (R Z518 u12 12) u27 27),Z5553,(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1447,(R Z6656 u104 104),Z1447,Z1447⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z3824⟩,⟨⟨(R u7 Z716 7),Z5781,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1763,Z7244,Z1763,Z1763⟩,Z2684,Z4919⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5174 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u91 Z958 91),Z6076,(R u91 Z958 91),(R u91 Z958 91)⟩,Z2050,(R u121 (R u91 Z3060 91) 121)⟩,⟨⟨(R u7 Z341 7),Z5371,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1143 7),Z6380,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u100 (R u76 Z2277 76) 100),Z3428⟩,⟨⟨(R u76 Z585 76),(R Z5577 u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u63 (R u32 Z1557 32) 63),Z6806,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,(R u121 Z2535 121),(R Z4299 u117 117)⟩,⟨⟨Z754,Z5805,Z754,Z754⟩,⟨(R u100 Z1848 100),(R Z7393 u116 116),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u126 Z2818 126),(R Z5021 u109 109)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z5201,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u28 Z988 28),Z6160,(R u28 Z988 28),(R u28 Z988 28)⟩,(R u121 Z2125 121),(R u126 Z3201 126)⟩,⟨⟨(R u1 Z404 1),(R Z5390 u109 109),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1227,Z6464,Z1227,Z1227⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z3521⟩,⟨⟨Z621,(R Z5730 u109 109),Z621,Z621⟩,⟨(R u1 Z1678 1),Z6950,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R Z2607 u116 116),Z4582⟩,⟨⟨(R u1 Z823 1),(R Z5829 u109 109),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1897,(R Z7488 u116 116),Z1897,Z1897⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),Z5049⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5108,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z894,Z5860,Z894,Z894⟩,⟨(R Z1971 u104 104),(R Z7728 u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩,(R u57 Z2945 57)⟩,⟨⟨Z287,(R Z5281 u117 117),Z287,Z287⟩,⟨Z1047,Z6244,Z1047,Z1047⟩,Z2207,Z3319⟩,⟨⟨(R u76 Z480 76),Z5415,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u91 Z1386 91),Z6588,(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R (R Z2448 u109 109) u127 127),Z3689⟩,⟨⟨Z689,(R Z5766 u109 109),Z689,Z689⟩,⟨Z1744,Z7124,Z1744,Z1744⟩,(R Z2663 u116 116),Z4673⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5159,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z913,Z6020,Z913,Z913⟩,⟨(R u7 Z1997 7),(R (R Z7835 u104 104) u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3018⟩,⟨⟨(R u71 Z322 71),Z5335,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1105,Z6316,Z1105,Z1105⟩,Z2243,Z3382⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z5559 u109 109),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨Z1464,Z6672,Z1464,Z1464⟩,Z2493,Z4103⟩,⟨⟨(R u7 Z723 7),(R Z5790 u109 109),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1790 u36 36),(R Z7273 u104 104),(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2732,(R Z4944 u109 109)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5180,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z973,Z6092,Z973,Z973⟩,(R Z2055 u36 36),(R u28 Z3091 28)⟩,⟨⟨(R u71 Z361 71),Z5376,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),Z6400,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u76 Z2281 76),Z3445⟩,⟨⟨(R (R u76 Z595 76) u92 92),(R Z5582 u117 117),(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R (R (R Z1603 u87 87) u96 96) u127 127),(R Z6837 u116 116),(R (R (R Z1603 u87 87) u96 96) u127 127),(R (R (R Z1603 u87 87) u96 96) u127 127)⟩,(R u121 Z2548 121),Z4306⟩,⟨⟨(R u76 Z785 76),(R Z5811 u117 117),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z7463 u104 104),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,(R u63 Z2827 63),Z5027⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z5206,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z999,Z6176,Z999,Z999⟩,Z2151,(R u126 Z3207 126)⟩,⟨⟨(R u65 Z422 65),(R Z5394 u109 109),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1233 u87 87) u96 96),Z6480,(R (R Z1233 u87 87) u96 96),(R (R Z1233 u87 87) u96 96)⟩,(R u126 Z2390 126),Z3547⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5741,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u65 Z1695 65),Z6991,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2612 u116 116),Z4598⟩,⟨⟨(R u65 Z843 65),(R Z5835 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1920 u69 69) u117 117),Z7539,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z2888,(R Z5065 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5112,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z901,Z5956,Z901,Z901⟩,⟨Z1975,(R Z7732 u116 116),Z1975,Z1975⟩,(R u121 Z2950 121)⟩,⟨⟨Z292,(R Z5290 u109 109),Z292,Z292⟩,⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z6264,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,(R Z2214 u171 171),Z3324⟩,⟨⟨Z484,Z5542,Z484,Z484⟩,⟨(R (R u91 (R Z1390 u89 89) 91) u92 92),Z6620,(R (R u91 (R Z1390 u89 89) 91) u92 92),(R (R u91 (R Z1390 u89 89) 91) u92 92)⟩,(R Z2452 u127 127),Z3754⟩,⟨⟨(R Z702 u94 94),Z5771,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1751 100),(R (R Z7165 u104 104) u116 116),(R u100 Z1751 100),(R u100 Z1751 100)⟩,Z2668,Z4702⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5163,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z938 u27 27),Z6036,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u71 Z2021 71),(R (R Z7844 u104 104) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u87 87),Z5363,(R (R u71 (R Z333 u69 69) 71) u87 87),(R (R u71 (R Z333 u69 69) 71) u87 87)⟩,⟨(R Z1126 u94 94),Z6340,(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2269,Z3388⟩,⟨⟨(R u91 Z538 91),(R Z5563 u109 109),(R u91 Z538 91),(R u91 Z538 91)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z6684 u104 104) u116 116),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R Z2504 u104 104),(R Z4221 u109 109)⟩,⟨⟨(R u71 Z739 71),Z5796,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u100 Z1794 100),(R Z7283 u104 104),(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4948 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5185,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z979 28),Z6112,(R u28 Z979 28),(R u28 Z979 28)⟩,(R u57 Z2095 57),(R Z3120 u92 92)⟩,⟨⟨(R u71 Z366 71),Z5380,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1195,Z6424,Z1195,Z1195⟩,(R u100 Z2285 100),Z3470⟩,⟨⟨Z599,Z5715,Z599,Z599⟩,⟨(R u32 (R u28 Z1623 28) 32),Z6894,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2576,(R Z4405 u117 117)⟩,⟨⟨(R u76 Z797 76),(R (R Z5819 u109 109) u117 117),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u116 116),(R Z7472 u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116),(R (R (R u100 Z1870 100) u104 104) u116 116)⟩,(R u63 Z2839 63),(R Z5038 u117 117)⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z5231 u117 117),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R (R Z1018 u92 92) u116 116),Z6192,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),(R u63 Z3230 63)⟩,⟨⟨(R Z436 u89 89),(R Z5399 u117 117),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u57 Z1254 57),Z6500,(R u57 Z1254 57),(R u57 Z1254 57)⟩,(R Z2396 u109 109),Z3613⟩,⟨⟨Z652,Z5750,Z652,Z652⟩,⟨(R u65 Z1703 65),(R Z7036 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2625,(R Z4622 u109 109)⟩,⟨⟨(R u65 Z856 65),Z5841,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,(R Z7558 u104 104),Z1924,Z1924⟩,(R (R (R Z2902 u54 54) u64 64) u184 184),Z5071⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5148,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z905,Z5976,Z905,Z905⟩,⟨(R u7 Z1984 7),Z7812,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u121 Z2958 121)⟩,⟨⟨(R Z296 u69 69),Z5300,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1077,Z6280,Z1077,Z1077⟩,Z2233,Z3352⟩,⟨⟨Z493,(R Z5547 u117 117),Z493,Z493⟩,⟨(R u32 (R u28 Z1407 28) 32),Z6640,(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,Z2461,Z3794⟩,⟨⟨(R u7 Z707 7),Z5776,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1755,(R Z7200 u116 116),Z1755,Z1755⟩,Z2675,Z4722⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5169 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z943 u27 27),Z6052,(R Z943 u27 27),(R Z943 u27 27)⟩,Z2033,(R u121 Z3047 121)⟩,⟨⟨(R u7 Z337 7),Z5367,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1135 7),Z6356,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u100 Z2273 100),Z3422⟩,⟨⟨(R u76 Z577 76),Z5572,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R (R Z1498 u89 89) u94 94),Z6708,(R (R Z1498 u89 89) u94 94),(R (R Z1498 u89 89) u94 94)⟩,(R u57 Z2509 57),Z4286⟩,⟨⟨(R u71 Z746 71),Z5800,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1805,(R Z7305 u116 116),Z1805,Z1805⟩,(R u126 Z2812 126),Z5015⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5197,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u28 Z984 28),Z6136,(R u28 Z984 28),(R u28 Z984 28)⟩,(R u121 Z2112 121),(R u126 Z3195 126)⟩,⟨⟨(R u1 Z389 1),Z5385,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1205,(R Z6444 u116 116),Z1205,Z1205⟩,Z2310,Z3501⟩,⟨⟨Z609,Z5723,Z609,Z609⟩,⟨(R u1 Z1666 1),(R Z6912 u104 104),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),Z4562⟩,⟨⟨Z811,(R (R Z5824 u109 109) u117 117),Z811,Z811⟩,⟨Z1888,(R Z7484 u116 116),Z1888,Z1888⟩,(R (R Z2872 u117 117) u127 127),Z5044⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5268,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1022 u92 92) u116 116),Z6212,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,Z2185,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z467 76),(R Z5404 u117 117),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 Z1291 28),Z6524,(R u28 Z1291 28),(R u28 Z1291 28)⟩,(R u63 Z2407 63),Z3644⟩,⟨⟨Z663,Z5756,Z663,Z663⟩,⟨Z1729,Z7069,Z1729,Z1729⟩,Z2652,(R Z4641 u109 109)⟩,⟨⟨Z875,(R Z5847 u117 117),Z875,Z875⟩,⟨Z1937,(R Z7687 u116 116),Z1937,Z1937⟩,(R Z2926 u116 116),(R Z5080 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5085,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z888,Z5855,Z888,Z888⟩,⟨Z1955,Z7719,Z1955,Z1955⟩,(R u57 Z2939 57)⟩,⟨⟨Z268,(R Z5277 u109 109),Z268,Z268⟩,⟨Z1038,Z6232,Z1038,Z1038⟩,Z2194,(R (R Z3315 u96 96) u127 127)⟩,⟨⟨(R u76 Z477 76),Z5410,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R Z1340 u92 92) u94 94),Z6576,(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,Z2423,Z3663⟩,⟨⟨Z679,(R Z5762 u109 109),Z679,Z679⟩,⟨(R u100 Z1740 100),Z7088,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R Z2660 u116 116),(R Z4658 u117 117)⟩⟩,⟨⟨⟨Z35,Z5154,Z35,Z35⟩,⟨Z910,Z6008,Z910,Z910⟩,⟨(R u7 Z1993 7),(R Z7828 u116 116),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z317 7),Z5330,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6300,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,Z2240,Z3373⟩,⟨⟨(R Z519 u27 27),Z5554,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1458,Z6660,Z1458,Z1458⟩,(R (R (R Z2478 u46 46) u64 64) u176 176),Z3854⟩,⟨⟨(R u7 Z719 7),(R Z5783 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,(R Z7246 u116 116),Z1765,Z1765⟩,(R Z2689 u36 36),Z4941⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5175,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z966 u87 87),Z6080,(R Z966 u87 87),(R Z966 u87 87)⟩,(R Z2052 u36 36),Z3071⟩,⟨⟨(R u7 Z342 7),Z5373,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1145 7),(R Z6384 u104 104),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u76 Z2278 76),Z3430⟩,⟨⟨(R u76 Z587 76),Z5578,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u63 (R u32 Z1562 32) 63),Z6807,(R u63 (R u32 Z1562 32) 63),(R u63 (R u32 Z1562 32) 63)⟩,(R u121 Z2541 121),Z4301⟩,⟨⟨Z758,(R Z5807 u117 117),Z758,Z758⟩,⟨(R u100 Z1853 100),Z7440,(R u100 Z1853 100),(R u100 Z1853 100)⟩,(R Z2821 u117 117),Z5023⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5202,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u28 Z990 28),(R Z6164 u116 116),(R u28 Z990 28),(R u28 Z990 28)⟩,(R Z2131 u109 109),(R u126 Z3202 126)⟩,⟨⟨(R u1 Z405 1),(R Z5391 u109 109),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R Z1229 u87 87) u96 96),Z6468,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3522⟩,⟨⟨Z623,Z5733,Z623,Z623⟩,⟨(R u65 Z1689 65),Z6956,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2608 u116 116),Z4583⟩,⟨⟨(R u1 Z828 1),(R Z5830 u109 109),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1898,Z7504,Z1898,Z1898⟩,Z2878,(R Z5052 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5109,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z895,(R Z5864 u117 117),Z895,Z895⟩,⟨(R Z1972 u104 104),Z7729,(R Z1972 u104 104),(R Z1972 u104 104)⟩,(R u57 Z2946 57)⟩,⟨⟨Z288,Z5283,Z288,Z288⟩,⟨Z1049,Z6248,Z1049,Z1049⟩,(R Z2210 u171 171),Z3320⟩,⟨⟨(R u76 Z481 76),(R Z5534 u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u91 Z1387 91),Z6592,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R Z2449 u109 109),Z3690⟩,⟨⟨Z691,Z5768,Z691,Z691⟩,⟨Z1746,(R Z7156 u116 116),Z1746,Z1746⟩,(R Z2664 u116 116),Z4675⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5160,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z914,(R Z6024 u116 116),Z914,Z914⟩,⟨(R u71 Z2016 71),(R Z7838 u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u71 Z327 71),(R Z5336 u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1108,Z6324,Z1108,Z1108⟩,Z2245,Z3384⟩,⟨⟨(R u91 (R u76 Z529 76) 91),(R Z5560 u109 109),(R u91 (R u76 Z529 76) 91),(R u91 (R u76 Z529 76) 91)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6676 u104 104),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R Z2501 u104 104),Z4154⟩,⟨⟨(R u7 Z725 7),(R Z5791 u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,(R Z7276 u116 116),Z1791,Z1791⟩,Z2735,Z4945⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5181,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z975 28),Z6100,(R u28 Z975 28),(R u28 Z975 28)⟩,Z2083,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z362 71),Z5377,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1182,Z6404,Z1182,Z1182⟩,(R u100 Z2282 100),Z3446⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z5584,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z6880,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,(R Z2556 u117 117),Z4307⟩,⟨⟨Z788,(R Z5812 u117 117),Z788,Z788⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z7464,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,(R u63 Z2830 63),(R Z5030 u109 109)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z5225,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1002,Z6180,Z1002,Z1002⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),(R u126 (R Z3210 u94 94) 126)⟩,⟨⟨(R u65 Z424 65),(R Z5395 u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1242 57),Z6484,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 Z2391 126),Z3551⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R Z5743 u117 117),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨(R u65 Z1698 65),(R Z7020 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2613,Z4602⟩,⟨⟨(R u65 Z847 65),Z5838,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R Z7541 u104 104),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,Z2897,Z5068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5113,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z902,Z5964,Z902,Z902⟩,⟨(R Z1976 u104 104),(R Z7780 u116 116),(R Z1976 u104 104),(R Z1976 u104 104)⟩,(R u121 Z2954 121)⟩,⟨⟨Z293,(R Z5294 u117 117),Z293,Z293⟩,⟨(R (R Z1074 u69 69) u117 117),Z6268,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,Z2220,Z3326⟩,⟨⟨Z485,Z5544,Z485,Z485⟩,⟨(R (R u91 (R Z1391 u89 89) 91) u92 92),Z6628,(R (R u91 (R Z1391 u89 89) 91) u92 92),(R (R u91 (R Z1391 u89 89) 91) u92 92)⟩,(R (R Z2453 u109 109) u127 127),Z3756⟩,⟨⟨(R Z703 u94 94),Z5772,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1752 100),(R Z7183 u104 104),(R u100 Z1752 100),(R u100 Z1752 100)⟩,Z2670,Z4703⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5165 u109 109),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z940,Z6040,Z940,Z940⟩,⟨(R u71 Z2022 71),(R Z7849 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨Z334,Z5364,Z334,Z334⟩,⟨(R Z1127 u94 94),(R Z6344 u116 116),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u100 Z2270 100),Z3390⟩,⟨⟨(R u76 Z573 76),(R Z5564 u109 109),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R (R Z1495 u89 89) u94 94),(R Z6688 u104 104),(R (R Z1495 u89 89) u94 94),(R (R Z1495 u89 89) u94 94)⟩,(R Z2505 u104 104),Z4226⟩,⟨⟨(R u71 Z740 71),Z5797,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u100 Z1796 100),(R (R Z7285 u104 104) u116 116),(R u100 Z1796 100),(R u100 Z1796 100)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4949⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5187 u117 117),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z980,Z6116,Z980,Z980⟩,(R u57 Z2097 57),(R (R Z3121 u92 92) u116 116)⟩,⟨⟨(R u71 Z368 71),(R Z5382 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u32 Z1197 32),Z6428,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R u100 (R u76 Z2286 76) 100),Z3471⟩,⟨⟨Z602,(R Z5717 u109 109),Z602,Z602⟩,⟨(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R Z6896 u104 104),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160),(R (R (R u32 (R Z1630 u30 30) 32) u64 64) u160 160)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z4407 u117 117)⟩,⟨⟨Z799,(R Z5820 u109 109),Z799,Z799⟩,⟨Z1871,(R Z7477 u116 116),Z1871,Z1871⟩,(R u63 Z2840 63),Z5040⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z5233,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R Z1019 u116 116),Z6200,(R Z1019 u116 116),(R Z1019 u116 116)⟩,Z2171,(R u63 Z3231 63)⟩,⟨⟨Z440,Z5400,Z440,Z440⟩,⟨(R Z1256 u27 27),Z6508,(R Z1256 u27 27),(R Z1256 u27 27)⟩,Z2401,Z3632⟩,⟨⟨Z653,(R Z5753 u109 109),Z653,Z653⟩,⟨(R u65 Z1704 65),(R Z7048 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2632,(R Z4631 u109 109)⟩,⟨⟨(R Z859 u89 89),(R Z5843 u117 117),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1925,(R Z7566 u116 116),Z1925,Z1925⟩,(R (R (R Z2904 u54 54) u64 64) u184 184),Z5077⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5150,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z906,Z5984,Z906,Z906⟩,⟨(R u7 Z1986 7),Z7814,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u121 Z2959 121)⟩,⟨⟨(R Z297 u69 69),Z5305,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1079,Z6284,Z1079,Z1079⟩,Z2236,Z3353⟩,⟨⟨(R (R Z514 u12 12) u27 27),Z5549,(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R u28 Z1409 28),Z6644,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2463,Z3795⟩,⟨⟨(R u7 Z710 7),Z5777,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1756,(R Z7233 u104 104),Z1756,Z1756⟩,Z2677,Z4914⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5170 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u91 Z945 91),Z6056,(R u91 Z945 91),(R u91 Z945 91)⟩,Z2038,(R u121 (R u91 Z3048 91) 121)⟩,⟨⟨(R u7 Z338 7),Z5368,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1137 7),Z6360,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2274,Z3424⟩,⟨⟨(R u76 Z579 76),(R Z5573 u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1553,(R Z6710 u116 116),Z1553,Z1553⟩,(R u57 Z2512 57),Z4295⟩,⟨⟨(R u71 Z748 71),Z5802,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1808,Z7349,Z1808,Z1808⟩,(R u126 Z2813 126),Z5016⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5198,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u28 Z985 28),Z6144,(R u28 Z985 28),(R u28 Z985 28)⟩,(R u121 Z2117 121),(R u126 Z3197 126)⟩,⟨⟨(R u1 Z392 1),(R Z5386 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1220,Z6448,Z1220,Z1220⟩,Z2313,Z3503⟩,⟨⟨Z615,(R Z5725 u109 109),Z615,Z615⟩,⟨(R u1 Z1672 1),(R Z6915 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2592,Z4571⟩,⟨⟨(R u1 Z814 1),(R Z5825 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1893,Z7485,Z1893,Z1893⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),Z5045⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5270,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1023,(R Z6216 u104 104),Z1023,Z1023⟩,Z2186,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R u76 Z469 76),Z5405,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 Z1302 28),(R Z6526 u116 116),(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u63 Z2409 63),Z3645⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5757 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1732,(R Z7077 u104 104),Z1732,Z1732⟩,Z2655,(R Z4642 u109 109)⟩,⟨⟨Z877,(R Z5848 u117 117),Z877,Z877⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7701,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R (R Z2927 u104 104) u116 116),Z5081⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z5086,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z891,(R Z5857 u117 117),Z891,Z891⟩,⟨Z1957,(R Z7724 u104 104),Z1957,Z1957⟩,(R u57 Z2940 57)⟩,⟨⟨Z269,Z5278,Z269,Z269⟩,⟨Z1044,Z6236,Z1044,Z1044⟩,Z2196,Z3317⟩,⟨⟨(R u76 Z478 76),(R Z5412 u117 117),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u91 Z1384 91),Z6580,(R u91 Z1384 91),(R u91 Z1384 91)⟩,Z2432,Z3665⟩,⟨⟨Z680,(R Z5763 u109 109),Z680,Z680⟩,⟨(R u100 Z1741 100),(R Z7090 u104 104),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R Z2661 u116 116),Z4662⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5155,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z911,(R Z6012 u104 104),Z911,Z911⟩,⟨(R u7 Z1995 7),(R Z7830 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z319 71),(R Z5332 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6304,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,Z2241,Z3375⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R Z5555 u117 117),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨Z1459,Z6664,Z1459,Z1459⟩,(R (R (R Z2480 u46 46) u64 64) u176 176),Z3866⟩,⟨⟨(R u7 Z720 7),(R Z5784 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1787 u36 36),(R Z7260 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R Z2690 u36 36),Z4942⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5176,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z970,(R Z6084 u104 104),Z970,Z970⟩,(R Z2053 u36 36),(R u28 Z3080 28)⟩,⟨⟨(R u7 Z343 7),(R Z5374 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1146 7),Z6392,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u100 Z2279 100),Z3441⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5579,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R u63 Z1568 63),(R Z6816 u116 116),(R u63 Z1568 63),(R u63 Z1568 63)⟩,(R u121 Z2542 121),Z4303⟩,⟨⟨(R u32 Z774 32),Z5808,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u100 Z1859 100),Z7441,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z2825,Z5024⟩⟩,⟨⟨⟨(R Z164 u36 36),Z5203,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z993 u148 148),Z6168,(R Z993 u148 148),(R Z993 u148 148)⟩,Z2136,(R u126 Z3204 126)⟩,⟨⟨(R u65 Z415 65),(R Z5392 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1230 u87 87) u96 96),Z6472,(R (R Z1230 u87 87) u96 96),(R (R Z1230 u87 87) u96 96)⟩,(R u126 Z2386 126),Z3525⟩,⟨⟨Z625,(R Z5734 u117 117),Z625,Z625⟩,⟨(R u65 Z1692 65),Z6988,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2610 u116 116),Z4594⟩,⟨⟨(R u1 Z830 1),(R (R Z5832 u109 109) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1918 u109 109) u117 117),(R Z7517 u104 104),(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,Z2884,Z5054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5110,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z897,Z5866,Z897,Z897⟩,⟨(R Z1973 u104 104),(R Z7730 u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩,(R u57 Z2947 57)⟩,⟨⟨Z289,(R Z5287 u109 109),Z289,Z289⟩,⟨Z1054,Z6252,Z1054,Z1054⟩,(R Z2212 u171 171),Z3322⟩,⟨⟨(R u76 Z482 76),Z5537,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R u91 (R Z1388 u89 89) 91) u92 92),(R Z6596 u116 116),(R (R u91 (R Z1388 u89 89) 91) u92 92),(R (R u91 (R Z1388 u89 89) 91) u92 92)⟩,(R (R Z2450 u109 109) u127 127),Z3691⟩,⟨⟨(R Z699 u94 94),Z5769,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u100 Z1749 100),(R Z7161 u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,Z2665,Z4686⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5161 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z915,Z6028,Z915,Z915⟩,⟨(R u71 Z2018 71),Z7839,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z329 71),Z5337,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1114,Z6328,Z1114,Z1114⟩,Z2248,Z3385⟩,⟨⟨(R u91 Z531 91),(R Z5561 u109 109),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z6680 u104 104),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R Z2502 u104 104),Z4171⟩,⟨⟨(R u71 Z733 71),(R (R Z5792 u109 109) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1792 100),(R Z7278 u104 104),(R u100 Z1792 100),(R u100 Z1792 100)⟩,Z2738,Z4946⟩⟩,⟨⟨⟨Z87,(R Z5183 u117 117),Z87,Z87⟩,⟨Z976,Z6104,Z976,Z976⟩,(R u57 Z2086 57),(R Z3118 u116 116)⟩,⟨⟨(R u71 Z363 71),(R Z5378 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1186,Z6408,Z1186,Z1186⟩,(R u100 (R u76 Z2283 76) 100),Z3449⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5710,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u32 (R u28 Z1612 28) 32),(R Z6883 u116 116),(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2560,(R Z4390 u109 109)⟩,⟨⟨(R u76 Z791 76),Z5814,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R u100 Z1868 100) u116 116),Z7465,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u63 Z2834 63),(R (R Z5032 u109 109) u117 117)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5227 u109 109),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z1008,Z6184,Z1008,Z1008⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),(R u63 Z3228 63)⟩,⟨⟨(R u65 Z428 65),Z5397,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u57 Z1244 57),(R Z6488 u116 116),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u126 Z2393 126),Z3559⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5745,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u65 Z1700 65),(R Z7025 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2619,Z4614⟩,⟨⟨(R u65 Z849 65),(R Z5839 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z7545,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z5069 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5142,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z903,Z5968,Z903,Z903⟩,⟨Z1977,(R (R Z7789 u104 104) u116 116),Z1977,Z1977⟩,(R u121 Z2955 121)⟩,⟨⟨(R Z294 u69 69),Z5296,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z6272,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,Z2222,Z3328⟩,⟨⟨Z486,Z5545,Z486,Z486⟩,⟨(R u91 (R Z1393 u89 89) 91),Z6632,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,Z2454,Z3757⟩,⟨⟨(R Z704 u94 94),Z5774,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u100 Z1753 100),(R Z7186 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,Z2671,(R Z4713 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5166 u109 109),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z941 u27 27),Z6044,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u71 Z2023 71),(R Z7851 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z335 7),(R Z5365 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1128 u94 94),Z6348,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2271,Z3412⟩,⟨⟨(R u76 Z574 76),(R Z5568 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R (R Z1496 u89 89) u94 94),(R Z6696 u116 116),(R (R Z1496 u89 89) u94 94),(R (R Z1496 u89 89) u94 94)⟩,(R Z2506 u104 104),Z4278⟩,⟨⟨(R u71 Z742 71),(R Z5798 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1797 100),(R Z7288 u116 116),(R u100 Z1797 100),(R u100 Z1797 100)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4950⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5188 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u28 Z981 28),Z6124,(R u28 Z981 28),(R u28 Z981 28)⟩,(R u57 Z2099 57),(R (R Z3123 u92 92) u116 116)⟩,⟨⟨(R Z386 u104 104),Z5383,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1198,(R Z6432 u104 104),Z1198,Z1198⟩,(R u76 Z2287 76),Z3495⟩,⟨⟨Z605,Z5718,Z605,Z605⟩,⟨Z1659,Z6898,Z1659,Z1659⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4526⟩,⟨⟨(R u76 Z802 76),(R Z5821 u109 109),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1876,(R Z7480 u104 104),Z1876,Z1876⟩,Z2848,Z5042⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5259,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1020 u92 92) u116 116),Z6204,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,Z2177,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z459,Z5401,Z459,Z459⟩,⟨Z1288,Z6512,Z1288,Z1288⟩,Z2402,Z3633⟩,⟨⟨Z654,Z5754,Z654,Z654⟩,⟨Z1712,(R Z7051 u116 116),Z1712,Z1712⟩,(R Z2634 u179 179),(R (R Z4634 u109 109) u117 117)⟩,⟨⟨Z864,Z5844,Z864,Z864⟩,⟨Z1928,(R Z7586 u116 116),Z1928,Z1928⟩,Z2913,Z5078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5151,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z907,Z5988,Z907,Z907⟩,⟨(R u7 Z1987 7),(R Z7821 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R Z298 u69 69),(R Z5308 u117 117),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1082,(R Z6288 u116 116),Z1082,Z1082⟩,Z2237,Z3357⟩,⟨⟨(R Z515 u12 12),(R Z5551 u109 109),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z6648 u116 116),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,Z2472,Z3800⟩,⟨⟨(R u7 Z713 7),(R Z5779 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1757,(R Z7236 u116 116),Z1757,Z1757⟩,Z2679,Z4915⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5172,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z947,Z6060,Z947,Z947⟩,Z2044,(R u121 Z3058 121)⟩,⟨⟨(R u7 Z339 7),(R Z5369 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1139 7),Z6368,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u76 Z2275 76),Z3425⟩,⟨⟨(R u76 Z581 76),Z5574,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u32 Z1555 32),(R Z6712 u116 116),(R u32 Z1555 32),(R u32 Z1555 32)⟩,(R u57 Z2518 57),(R Z4297 u117 117)⟩,⟨⟨(R u71 Z749 71),(R Z5803 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1817,(R Z7381 u116 116),Z1817,Z1817⟩,(R u126 Z2815 126),(R Z5017 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5199,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z986,Z6148,Z986,Z986⟩,(R u121 Z2119 121),(R u126 Z3198 126)⟩,⟨⟨(R u1 Z395 1),Z5387,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1221,Z6452,Z1221,Z1221⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3505⟩,⟨⟨Z618,(R Z5727 u109 109),Z618,Z618⟩,⟨(R u1 Z1674 1),Z6935,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2596,(R Z4575 u117 117)⟩,⟨⟨(R u1 Z817 1),(R Z5826 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1894,(R Z7486 u116 116),Z1894,Z1894⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z5047 u117 117)⟩⟩,⟨⟨⟨Z247,Z5272,Z247,Z247⟩,⟨Z1025,Z6220,Z1025,Z1025⟩,Z2187,(R u126 Z3301 126)⟩,⟨⟨(R u76 Z470 76),Z5406,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R Z1313 u30 30) u58 58) u154 154),(R Z6528 u116 116),(R (R (R Z1313 u30 30) u58 58) u154 154),(R (R (R Z1313 u30 30) u58 58) u154 154)⟩,(R u63 Z2411 63),Z3647⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5758,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1734 u36 36),Z7079,(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2657,(R Z4643 u109 109)⟩,⟨⟨Z879,Z5850,Z879,Z879⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7713 u104 104),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R Z2928 u104 104),Z5082⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32183 ok32183)
