import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s27787 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 123152416636952) (lf 286725) (lf 286725)) (node (lf 12282388643) (lf 15033172058) (lf 12282388643) (lf 12282388643)) (node (lf 761941) (lf 1103490773510832196) (lf 761941) (lf 761941)) (node (lf 3391829) (lf 936849888703545382) (lf 3391829) (lf 3391829))) (node (node (lf 927837190414745734) (lf 1116978477548617756) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 69823350956091) (lf 8265096210403906191418) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711999717) (lf 101165002129428) (lf 16711999717) (lf 16711999717)) (node (lf 3539327) (lf 936856480941473860) (lf 3539327) (lf 3539327))) (node (node (lf 990895282651873420) (lf 125351037157416) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1035937878814244998) (lf 8486511190180933402696) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859795) (lf 828755799991205910) (lf 1859795) (lf 1859795)) (lf 1138778)) (node (node (lf 58827831877675) (lf 1008900881645305900) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510330785989) (lf 1144040757645885542) (lf 121510330785989) (lf 121510330785989)) (node (lf 1148555360443678910) (lf 101166478606368) (lf 1148555360443678910) (lf 1148555360443678910)) (lf 1026906483658555416))) (node (node (node (lf 1335443) (lf 1144000075715117084) (lf 1335443) (lf 1335443)) (node (lf 105015777091735) (lf 136354877866086) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332689952801) (lf 6051225687487578062860) (lf 53332689952801) (lf 53332689952801)) (node (lf 3440993) (lf 972870984309342250) (lf 3440993) (lf 3440993))) (node (node (lf 1220629) (lf 1116978477548781596) (lf 1220629) (lf 1220629)) (node (lf 1144019321196298414) (lf 9372062984415078187066) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1941613) (lf 7969759133148945661972) (lf 1941613) (lf 1941613)) (lf 123154362794008)) (node (node (lf 53330676293661) (lf 1144050653250650152) (lf 53330676293661) (lf 53330676293661)) (node (lf 14564270279) (lf 1008922871206723668) (lf 14564270279) (lf 14564270279)) (node (lf 8523800663) (lf 7969876227838769135638) (lf 8523800663) (lf 8523800663)) (lf 100064886964278)) (node (node (lf 26941055082509) (lf 126456051843126) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215151174) (lf 1103472078725873686) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293449) (lf 909831583300042784) (lf 3293449) (lf 3293449)) (lf 12885426200))) (node (node (node (lf 13221798021) (lf 136349911810076) (lf 13221798021) (lf 13221798021)) (node (lf 136902151184567) (lf 900819988146356278) (lf 136902151184567) (lf 136902151184567)) (node (lf 15369789603) (lf 8781388846397831544844) (lf 15369789603) (lf 15369789603)) (node (lf 3457387) (lf 972881985465417790) (lf 3457387) (lf 3457387))) (node (node (lf 12215050374) (lf 737320) (lf 12215050374) (lf 12215050374)) (node (lf 13356277955) (lf 1026926274868330560) (lf 13356277955) (lf 13356277955)) (node (lf 1144045712428351662) (lf 7969903248337021779988) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1144000076588236828)) (node (node (lf 8338730055520019054755) (lf 8412535047308448284716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12249124504285802479684) (lf 1117015860944044118) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 206716307144792) (lf 6272631660065350516762) (lf 206716307144792) (lf 206716307144792)) (lf 1035937874518523976)) (node (node (lf 8707709976289488486564) (lf 12885606464) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 53332287332377) (lf 1130512368456482842) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244331) (lf 828753601907441700) (lf 3244331) (lf 3244331)) (lf 864793387331960856))) (node (node (node (lf 95118293082253) (lf 8265042150715703230492) (lf 95118293082253) (lf 95118293082253)) (node (lf 105015911211163) (lf 8486511180285328752694) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892455) (lf 675621310113693716) (lf 1892455) (lf 1892455)) (node (lf 3539321) (lf 1071967774337515594) (lf 3539321) (lf 3539321))) (node (node (lf 1286173) (lf 1008911876090232872) (lf 1286173) (lf 1286173)) (node (lf 125908377182403) (lf 954873077937373256) (lf 125908377182403) (lf 125908377182403)) (node (lf 1007715) (lf 936831191234117654) (lf 1007715) (lf 1007715)) (lf 954857688331354156)) (node (node (lf 56628540153895) (lf 9150485875051465343020) (lf 56628540153895) (lf 56628540153895)) (node (lf 15101206673) (lf 1117019159478976602) (lf 15101206673) (lf 15101206673)) (node (lf 2056429) (lf 7453340374375221149722) (lf 2056429) (lf 2056429)) (lf 136348770959446)) (node (node (lf 35737416605737) (lf 139651399532616) (lf 35737416605737) (lf 35737416605737)) (node (lf 136354476007624) (lf 101166076616740) (lf 136354476007624) (lf 136354476007624)) (node (lf 3522875) (lf 1071957877390688292) (lf 3522875) (lf 3522875)) (lf 1117002666804314136)))) (node (node (node (node (lf 1106053) (lf 1117019159478976536) (lf 1106053) (lf 1106053)) (node (lf 837769598262853778) (lf 16643981402) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 15101304989) (lf 134703462727750) (lf 15101304989) (lf 15101304989)) (node (lf 3359063) (lf 7453367402570055188518) (lf 3359063) (lf 3359063))) (node (node (lf 114361021636748) (lf 1035913683048022044) (lf 114361021636748) (lf 114361021636748)) (node (lf 106115691405495) (lf 1116994970223034426) (lf 106115691405495) (lf 106115691405495)) (node (lf 2040037) (lf 972858889278324756) (lf 2040037) (lf 2040037)) (node (lf 94567060045848) (lf 1071964470836445252) (lf 94567060045848) (lf 94567060045848))) (node (node (lf 270359) (lf 139646433148968) (lf 270359) (lf 270359)) (node (lf 44535120453701) (lf 1026930673317609544) (lf 44535120453701) (lf 44535120453701)) (node (lf 991349) (lf 792716004097916950) (lf 991349) (lf 991349)) (lf 15301959780)) (node (node (lf 102816082665643) (lf 9371972904725949218860) (lf 102816082665643) (lf 102816082665643)) (node (lf 121510599237781) (lf 675621316220600340) (lf 121510599237781) (lf 121510599237781)) (node (lf 3187075) (lf 101166881308704) (lf 3187075) (lf 3187075)) (lf 1144000075715018776))) (node (node (node (lf 1089541) (lf 9150359765465805717532) (lf 1089541) (lf 1089541)) (node (lf 105015642841255) (lf 139654620758136) (lf 105015642841255) (lf 105015642841255)) (node (lf 12986944727638820388896) (lf 7231817308207136849932) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3391845) (lf 909828291610361904) (lf 3391845) (lf 3391845))) (node (node (lf 117108525670547) (lf 94563771711528) (lf 117108525670547) (lf 117108525670547)) (node (lf 175926223028256) (lf 8265042170506912530496) (lf 175926223028256) (lf 175926223028256)) (node (lf 893029) (lf 882806691967041556) (lf 893029) (lf 893029)) (lf 136348502523928)) (node (node (lf 2617548835) (lf 109962706092076) (lf 2617548835) (lf 2617548835)) (node (lf 1663051) (lf 9150593983432754987092) (lf 1663051) (lf 1663051)) (node (lf 7986667575) (lf 7969885235038023893014) (lf 7986667575) (lf 7986667575)) (lf 900822189115768890)) (node (node (lf 97318390292621) (lf 105565599039546) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287348821) (lf 1103489670912180246) (lf 53332287348821) (lf 53332287348821)) (node (lf 3195157) (lf 107758448312352) (lf 3195157) (lf 3195157)) (lf 737304))) (node (node (node (lf 1630343) (lf 9150404801462079504412) (lf 1630343) (lf 1630343)) (node (lf 16644513974) (lf 8412670160794827784246) (lf 16644513974) (lf 16644513974)) (node (lf 1876069) (lf 7969759128750899150860) (lf 1876069) (lf 1876069)) (node (lf 3391859) (lf 909834889216999492) (lf 3391859) (lf 3391859))) (node (node (lf 48930482233367) (lf 868392) (lf 48930482233367) (lf 48930482233367)) (node (lf 13624729795) (lf 1008911876090445888) (lf 13624729795) (lf 13624729795)) (node (lf 1958097) (lf 828747003898052630) (lf 1958097) (lf 1958097)) (lf 102263909990440)) (node (node (lf 88255274378863047984037892) (lf 8264979109117012951084) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027448519) (lf 1144040757645852758) (lf 14027448519) (lf 14027448519)) (node (lf 16711884985) (lf 828753601236353050) (lf 16711884985) (lf 16711884985)) (lf 116557292945492)) (node (node (lf 8707709976289488437388) (lf 126456722931776) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526963769417) (lf 1130534358689366042) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178801) (lf 7305676355290286866468) (lf 3178801) (lf 3178801)) (lf 954868679756480536))) (node (node (node (lf 774698310208405636) (lf 9150485866255372320796) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9224218816401005428890) (lf 9150620988537844842550) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 13208400242012121219110) (lf 7305586274501646270484) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391869) (lf 1071975470918910040) (lf 3391869) (lf 3391869))) (node (node (lf 18143888187405) (lf 109956934729768) (lf 18143888187405) (lf 18143888187405)) (node (lf 954873085387358340) (lf 9150539933640156676168) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 679987) (lf 6493992586751244533782) (lf 679987) (lf 679987)) (lf 1144008872681259052)) (node (node (lf 127005875298467) (lf 954857686116761644) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107603027) (lf 8486529217773582450784) (lf 6107603027) (lf 6107603027)) (node (lf 2007261) (lf 7674755346455666966554) (lf 2007261) (lf 2007261)) (lf 9060565082)) (node (node (lf 167130062790696) (lf 125358553464916) (lf 167130062790696) (lf 167130062790696)) (node (lf 104576584825608357357961290) (lf 1103490771497566246) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3506497) (lf 7969930278730879074340) (lf 3506497) (lf 3506497)) (lf 1035944469373550616)))) (node (node (node (node (lf 1597573) (lf 1144050653250650136) (lf 1597573) (lf 1597573)) (node (lf 11437512784544503578662) (lf 15033253984) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701915) (lf 5682263784414951669772) (lf 69825498701915) (lf 69825498701915)) (node (lf 3359067) (lf 7969930279830390702118) (lf 3359067) (lf 3359067))) (node (node (lf 10403094675) (lf 8486511165991677591580) (lf 10403094675) (lf 10403094675)) (node (lf 140200686117039) (lf 8486511182484352008250) (lf 140200686117039) (lf 140200686117039)) (node (lf 136354878750920) (lf 828752501322055700) (lf 136354878750920) (lf 136354878750920)) (node (lf 100064618266648) (lf 972886377472131142) (lf 100064618266648) (lf 100064618266648))) (node (node (lf 516123) (lf 1035951066443415592) (lf 516123) (lf 516123)) (node (lf 5973286983) (lf 1117002666804592712) (lf 5973286983) (lf 5973286983)) (node (lf 2007269) (lf 909828289865531414) (lf 2007269) (lf 2007269)) (lf 1138794)) (node (node (lf 837765199746654346) (lf 102266795671606) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 9003002018649834406036) (lf 137998641659924) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3318163) (lf 107764488110112) (lf 3318163) (lf 3318163)) (lf 123151745089560))) (node (node (node (lf 565253) (lf 109961632350236) (lf 565253) (lf 565253)) (node (lf 135802505322647) (lf 7379562420672666271798) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101296848) (lf 8781343810401557757964) (lf 15101296848) (lf 15101296848)) (node (lf 3539301) (lf 7453376415266868084784) (lf 3539301) (lf 3539301))) (node (node (lf 116558702747794) (lf 1116987273641295912) (lf 116558702747794) (lf 116558702747794)) (node (lf 106115691389105) (lf 9150485886046581620800) (lf 106115691389105) (lf 106115691389105)) (node (lf 1941677) (lf 972878684514615316) (lf 1941677) (lf 1941677)) (lf 774704907143184412)) (node (node (lf 11476967587) (lf 123156845821996) (lf 11476967587) (lf 11476967587)) (node (lf 113263322349706) (lf 1144030862041235540) (lf 113263322349706) (lf 113263322349706)) (node (lf 17114783975) (lf 7969930271034297679894) (lf 17114783975) (lf 17114783975)) (lf 1144016569262653498)) (node (node (lf 130303739125901) (lf 123157785346106) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332287348809) (lf 1130534358420930582) (lf 53332287348809) (lf 53332287348809)) (node (lf 3195173) (lf 108857959956512) (lf 3195173) (lf 3195173)) (lf 868376))) (node (node (node (lf 145140367032324) (lf 8265006121918684200988) (lf 145140367032324) (lf 145140367032324)) (node (lf 34638576050203) (lf 9371900852629469298742) (lf 34638576050203) (lf 34638576050203)) (node (lf 107598678076771388835266596) (lf 882806691430170636) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3539315) (lf 1071964475802632260) (lf 3539315) (lf 3539315))) (node (node (lf 5972959257) (lf 864791188308672552) (lf 5972959257) (lf 5972959257)) (node (lf 15235375299) (lf 1008911876761583680) (lf 15235375299) (lf 15235375299)) (node (lf 1941681) (lf 738672804677025814) (lf 1941681) (lf 1941681)) (lf 123154362794024)) (node (node (lf 94569074278532) (lf 8265006130714777223212) (lf 94569074278532) (lf 94569074278532)) (node (lf 16040714439) (lf 1035951066443415642) (lf 16040714439) (lf 16040714439)) (node (lf 1007723) (lf 7969759136447480545306) (lf 1007723) (lf 1007723)) (lf 1008922874092453972)) (node (node (lf 16040468655) (lf 116561655005256) (lf 16040468655) (lf 16040468655)) (node (lf 123709622493385) (lf 108859503460384) (lf 123709622493385) (lf 123709622493385)) (node (lf 3359031) (lf 7969786163542802956324) (lf 3359031) (lf 3359031)) (lf 1116998268757737496))) (node (node (node (lf 1187975) (lf 8265096193911231774748) (lf 1187975) (lf 1187975)) (node (lf 12685107357) (lf 8486367067296275890234) (lf 12685107357) (lf 12685107357)) (node (lf 15504007335) (lf 675621314274443284) (lf 15504007335) (lf 15504007335)) (node (lf 3506557) (lf 7674737351848366751806) (lf 3506557) (lf 3506557))) (node (node (lf 121506572230805) (lf 1117002666804314152) (lf 121506572230805) (lf 121506572230805)) (node (lf 1026937276696404100) (lf 109958277021768) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 2007219) (lf 7969732112650693017622) (lf 2007219) (lf 2007219)) (lf 12483387450)) (node (node (lf 1035927981061849222) (lf 1026915279752052780) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 116562394103954) (lf 9371981940512506298464) (lf 116562394103954) (lf 116562394103954)) (node (lf 1810621) (lf 891802890870751264) (lf 1810621) (lf 1810621)) (lf 1117015861950873696)) (node (node (lf 106114751766673) (lf 139652204838996) (lf 106114751766673) (lf 106114751766673)) (node (lf 1810525) (lf 1103490772168654896) (lf 1810525) (lf 1810525)) (node (lf 3293511) (lf 7969759143044550311974) (lf 3293511) (lf 3293511)) (lf 123151745466392)))) (node (node (node (node (lf 1597575) (lf 900805692213231644) (lf 1597575) (lf 1597575)) (node (lf 105015777091763) (lf 15301689444) (lf 105015777091763) (lf 105015777091763)) (node (lf 8523604059) (lf 7969660049559096819724) (lf 8523604059) (lf 8523604059)) (node (lf 3490139) (lf 855785095679164458) (lf 3490139) (lf 3490139))) (node (node (lf 12013723795) (lf 8486529180390187106332) (lf 12013723795) (lf 12013723795)) (node (lf 864796144299327662) (lf 1026922976736215098) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 109412288176133265261609034) (lf 7969732111551181389844) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 116557561364504) (lf 1071971067906211920) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 778303) (lf 1117019159478976552) (lf 778303) (lf 778303)) (node (lf 12101460473106039095364) (lf 1008922871206690900) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 8121147495) (lf 1071957876451164182) (lf 8121147495) (lf 8121147495)) (lf 837769595577647158)) (node (node (lf 26941055131685) (lf 12214517814) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232775720983) (lf 1103500665894404116) (lf 52232775720983) (lf 52232775720983)) (node (lf 3383707) (lf 118759604551712) (lf 3383707) (lf 3383707)) (lf 1035922479140667416))) (node (node (node (lf 11074117765) (lf 123155772080156) (lf 11074117765) (lf 11074117765)) (node (lf 9076653869361651925142) (lf 900819986804178998) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7181475939) (lf 972854491231813644) (lf 7181475939) (lf 7181475939)) (node (lf 3457383) (lf 882809992917844030) (lf 3457383) (lf 3457383))) (node (node (lf 1237015) (lf 12885426216) (lf 1237015) (lf 1237015)) (node (lf 106115624304816) (lf 954868681233039424) (lf 106115624304816) (lf 106115624304816)) (node (lf 17114718439) (lf 882786897133862932) (lf 17114718439) (lf 17114718439)) (lf 954848892238331932)) (node (node (lf 12013854883) (lf 136350985551916) (lf 12013854883) (lf 12013854883)) (node (lf 7315480645) (lf 7114276950) (lf 7315480645) (lf 7315480645)) (node (lf 2039929) (lf 882790193923620890) (lf 2039929) (lf 2039929)) (lf 1144019867529101376)) (node (node (lf 130304007577741) (lf 136351925076026) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106505241) (lf 1130496975293464602) (lf 48934106505241) (lf 48934106505241)) (node (lf 3227943) (lf 972891874627551264) (lf 3227943) (lf 3227943)) (lf 864791188308672536))) (node (node (node (lf 1663115) (lf 9371810766343270563868) (lf 1663115) (lf 1663115)) (node (lf 105016045559979) (lf 1116992771199778870) (lf 105016045559979) (lf 105016045559979)) (node (lf 15906676933) (lf 972878683977744396) (lf 15906676933) (lf 15906676933)) (node (lf 3424633) (lf 108863999950918) (lf 3424633) (lf 3424633))) (node (node (lf 85772310036618) (lf 864793387331960872) (lf 85772310036618) (lf 85772310036618)) (node (lf 5704851525) (lf 9371981922920320254016) (lf 5704851525) (lf 5704851525)) (node (lf 1007735) (lf 855766396733489174) (lf 1007735) (lf 1007735)) (lf 136348770959400)) (node (node (lf 1026915284114751620) (lf 7822320301741961707564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027448521) (lf 1035953265466703962) (lf 14027448521) (lf 14027448521)) (node (lf 2056379) (lf 909828290133966874) (lf 2056379) (lf 2056379)) (lf 123154362794070)) (node (node (lf 12819226791) (lf 125357748158536) (lf 12819226791) (lf 12819226791)) (node (lf 1117015867454554312) (lf 138004682096672) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3359035) (lf 909828290805055524) (lf 3359035) (lf 3359035)) (lf 109957203165208))) (node (node (node (lf 1695883) (lf 9371900838335818137628) (lf 1695883) (lf 1695883)) (node (lf 864795044787617948) (lf 8265042167208377647162) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15503777959) (lf 7453178241490100633620) (lf 15503777959) (lf 15503777959)) (node (lf 3408255) (lf 7674737355146901635140) (lf 3408255) (lf 3408255))) (node (node (lf 121506572181645) (lf 1035944469373550632) (lf 121506572181645) (lf 121506572181645)) (node (lf 1468229558448218178) (lf 1026930672914874440) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 2023603) (lf 7453232285785140805654) (lf 2023603) (lf 2023603)) (lf 14228185172)) (node (node (lf 3288670247) (lf 1026915279752085548) (lf 3288670247) (lf 3288670247)) (node (lf 102762974726246480931749908) (lf 9371981942711529554020) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14093884496544902529118) (lf 891803990382395424) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 10469212184)) (node (node (lf 864788446912544912) (lf 15435874390) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241869853) (lf 134704671424600) (lf 6241869853) (lf 6241869853)) (node (lf 3375437) (lf 855785095410728998) (lf 3375437) (lf 3375437)) (lf 139646433148952))))) (node (node (node (node (node (lf 548869) (lf 1117015860944044056) (lf 548869) (lf 548869)) (node (lf 12282388627) (lf 15301640282) (lf 12282388627) (lf 12282388627)) (node (lf 6241820701) (lf 1103500669115629636) (lf 6241820701) (lf 6241820701)) (node (lf 3424597) (lf 972878685722574886) (lf 3424597) (lf 3424597))) (node (node (lf 11879456909) (lf 1144000075715493916) (lf 11879456909) (lf 11879456909)) (node (lf 69823350956087) (lf 8412670162993851039802) (lf 69823350956087) (lf 69823350956087)) (node (lf 2040039) (lf 882786895388737556) (lf 2040039) (lf 2040039)) (node (lf 85770966892568) (lf 8781587035567761784900) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 8117414155484147122316) (lf 126450683002920) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035941177416278150) (lf 1008916274808094792) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1859763) (lf 765694406333644822) (lf 1859763) (lf 1859763)) (lf 15033491552)) (node (node (lf 1342104577746755618) (lf 9150593961442522431532) (lf 1342104577746755618) (lf 1342104577746755618)) (node (lf 121510330785941) (lf 9372063008604333998182) (lf 121510330785941) (lf 121510330785941)) (node (lf 140204511772862) (lf 891806189405683744) (lf 140204511772862) (lf 140204511772862)) (lf 1035913683047514136))) (node (node (node (lf 1597587) (lf 94568469331996) (lf 1597587) (lf 1597587)) (node (lf 135802505339063) (lf 139653412798566) (lf 135802505339063) (lf 135802505339063)) (node (lf 12986944728738600517712) (lf 6272586616372495335436) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490145) (lf 855785096081817648) (lf 3490145) (lf 3490145))) (node (node (lf 46731190542357) (lf 1144000075715657756) (lf 46731190542357) (lf 46731190542357)) (node (lf 1581121) (lf 7822320312737077985344) (lf 1581121) (lf 1581121)) (node (lf 7315742821) (lf 828759098391920660) (lf 7315742821) (lf 7315742821)) (lf 123154631229464)) (node (node (lf 53330676293657) (lf 100067101294636) (lf 53330676293657) (lf 53330676293657)) (node (lf 14564270277) (lf 116555346821204) (lf 14564270277) (lf 14564270277)) (node (lf 8523800631) (lf 882787996645490710) (lf 8523800631) (lf 8523800631)) (lf 100064886997046)) (node (node (lf 11068532859376786292772) (lf 12214681654) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 103367511432038939215151126) (lf 134702523662358) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3195149) (lf 972881979022753824) (lf 3195149) (lf 3195149)) (lf 13422362648))) (node (node (node (lf 882795696851353733) (lf 139648446742556) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 12886417590) (lf 9150485880549023481910) (lf 12886417590) (lf 12886417590)) (node (lf 15504007363) (lf 828753600296828940) (lf 15504007363) (lf 15504007363)) (node (lf 3285391) (lf 104465953439806) (lf 3285391) (lf 3285391))) (node (node (lf 18143619768341) (lf 15033172008) (lf 18143619768341) (lf 18143619768341)) (node (lf 13624713411) (lf 105560230510656) (lf 13624713411) (lf 13624713411)) (node (lf 1958125) (lf 7969930269934786052116) (lf 1958125) (lf 1958125)) (lf 94567328481320)) (node (node (lf 1351717) (lf 7379535393577343860780) (lf 1351717) (lf 1351717)) (node (lf 12249124504285399777292) (lf 1144037459110920278) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16712130777) (lf 6493992588950267789338) (lf 16712130777) (lf 16712130777)) (lf 1117002667811340360)) (node (node (lf 8707655931444491223180) (lf 12885639232) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 66526426865737) (lf 1130514567479771162) (lf 66526426865737) (lf 66526426865737)) (node (lf 3309867) (lf 7305658340891777351716) (lf 3309867) (lf 3309867)) (lf 102261695397912))) (node (node (node (lf 95118293049477) (lf 8412616103305648078876) (lf 95118293049477) (lf 95118293049477)) (node (lf 9224227824150620029098) (lf 9150593966940080570422) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 56631493189671) (lf 6493929535256949604372) (lf 56631493189671) (lf 56631493189671)) (node (lf 3187075) (lf 972891881070067792) (lf 3187075) (lf 3187075))) (node (node (lf 18143888236565) (lf 1026926274868150312) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377215173) (lf 8265096218100487585864) (lf 125908377215173) (lf 125908377215173)) (node (lf 1007699) (lf 972859988789952534) (lf 1007699) (lf 1007699)) (lf 94567328825388)) (node (node (lf 1324087979945549858) (lf 9371846803936382615596) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 1008921229322158224) (lf 136347495776346) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2056413) (lf 7969849208440028119066) (lf 2056413) (lf 2056413)) (lf 139647037456470)) (node (node (lf 1369129474381414440) (lf 14227783764) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1117015867454554312) (lf 1103490771363348516) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3375425) (lf 7453376408669798318116) (lf 3375425) (lf 3375425)) (lf 1144024264971190296)))) (node (node (node (node (lf 1138821) (lf 1144040757645852696) (lf 1138821) (lf 1138821)) (node (lf 1499191) (lf 17046683738) (lf 1499191) (lf 1499191)) (node (lf 14832803997) (lf 134704133816400) (lf 14832803997) (lf 14832803997)) (node (lf 3408215) (lf 7969876236634862157862) (lf 3408215) (lf 3408215))) (node (node (lf 1543675923) (lf 85769021243420) (lf 1543675923) (lf 1543675923)) (node (lf 140200686117051) (lf 1008908577555562554) (lf 140200686117051) (lf 140200686117051)) (node (lf 1876169) (lf 81370168950804) (lf 1876169) (lf 1876169)) (node (lf 94567328481304) (lf 7969903275824812474438) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 516129) (lf 7114276904) (lf 516129) (lf 516129)) (node (lf 48933166964805) (lf 1035937872572366920) (lf 48933166964805) (lf 48933166964805)) (node (lf 958565) (lf 855785094336987158) (lf 958565) (lf 958565)) (lf 15436144742)) (node (node (lf 102815948431523) (lf 1116987273641803820) (lf 102815948431523) (lf 102815948431523)) (node (lf 119311307415701) (lf 1130485979774369812) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195139) (lf 891809487940616224) (lf 3195139) (lf 3195139)) (lf 327704))) (node (node (node (lf 106501) (lf 100066027552796) (lf 106501) (lf 106501)) (node (lf 100617327796375) (lf 7379535399074901999670) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709890961617) (lf 7305604284502109274124) (lf 123709890961617) (lf 123709890961617)) (node (lf 3424613) (lf 972878686393663536) (lf 3424613) (lf 3424613))) (node (node (lf 117108525670533) (lf 1008900880973791272) (lf 117108525670533) (lf 117108525670533)) (node (lf 175926222913568) (lf 8412616123096857378880) (lf 175926222913568) (lf 175926222913568)) (node (lf 7315693613) (lf 891813891221798932) (lf 7315693613) (lf 7315693613)) (lf 139647037456408)) (node (node (lf 2885984291) (lf 116559775957036) (lf 2885984291) (lf 2885984291)) (node (lf 7181393995) (lf 9371954912317672259668) (lf 7181393995) (lf 7181393995)) (node (lf 17114800375) (lf 891795195900248086) (lf 17114800375) (lf 17114800375)) (lf 102263910252602)) (node (node (lf 130304007577771) (lf 109963645616186) (lf 130304007577771) (lf 130304007577771)) (node (lf 48934106603593) (lf 1103500666028621846) (lf 48934106603593) (lf 48934106603593)) (node (lf 3227925) (lf 909835981346619424) (lf 3227925) (lf 3227925)) (lf 15033171992))) (node (node (node (lf 4899282969) (lf 7379535384781250838556) (lf 4899282969) (lf 4899282969)) (node (lf 136352328261814) (lf 8486457137089800208438) (lf 136352328261814) (lf 136352328261814)) (node (lf 13134604257418382426180) (lf 828759097855049740) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3424627) (lf 936856486981271620) (lf 3424627) (lf 3424627))) (node (node (lf 5972893719) (lf 16643981352) (lf 5972893719) (lf 5972893719)) (node (lf 14161600707) (lf 1026926274868363328) (lf 14161600707) (lf 14161600707)) (node (lf 1958065) (lf 7453178242589612261398) (lf 1958065) (lf 1958065)) (lf 105562176487464)) (node (node (lf 10773348923200854310916) (lf 8486340038001930223660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16040730831) (lf 136347495776342) (lf 16040730831) (lf 16040730831)) (node (lf 1121531563521802424) (lf 7453232287984164061210) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 116557561380948)) (node (node (lf 11879702699) (lf 12885770304) (lf 11879702699) (lf 11879702699)) (node (lf 53332287234073) (lf 134701180551200) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211569) (lf 7969759141945038684196) (lf 3211569) (lf 3211569)) (lf 105558888153112))) (node (node (node (lf 774704907479523466) (lf 9371846795140289593372) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 9224227823600260169882) (lf 9371981917422762115126) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13208400238163494748198) (lf 7453160227091591118868) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3416479) (lf 130854232637534) (lf 3416479) (lf 3416479))) (node (node (lf 51129505521677) (lf 109957203165224) (lf 51129505521677) (lf 51129505521677)) (node (lf 1026930679425286276) (lf 9371900862525073948744) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 111830139851395718072385586) (lf 828752501456273430) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 12214919222)) (node (node (lf 127005875364007) (lf 9150539918246993887276) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107619411) (lf 1026943867457142880) (lf 6107619411) (lf 6107619411)) (node (lf 2007229) (lf 747687700647411744) (lf 2007229) (lf 2007229)) (lf 9329000538)) (node (node (lf 106114751783085) (lf 126458065109076) (lf 106114751783085) (lf 106114751783085)) (node (lf 104576584825608357357961242) (lf 1103500667102363686) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3522881) (lf 972867685774458916) (lf 3522881) (lf 3522881)) (lf 116555346771992)))) (node (node (node (node (lf 1138823) (lf 774704900767809564) (lf 1138823) (lf 1138823)) (node (lf 11437512784544503578646) (lf 136354475212896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701911) (lf 828743704692031500) (lf 69825498701911) (lf 69825498701911)) (node (lf 3391835) (lf 972868785286086694) (lf 3391835) (lf 3391835))) (node (node (lf 12013707411) (lf 1008892085552283676) (lf 12013707411) (lf 12013707411)) (node (lf 140200551866551) (lf 1008908578226700346) (lf 140200551866551) (lf 140200551866551)) (node (lf 61030076801099) (lf 7231862348601457147924) (lf 61030076801099) (lf 61030076801099)) (node (lf 105562176487448) (lf 8781623065464292442182) (lf 105562176487448) (lf 105562176487448))) (node (node (lf 778267) (lf 1117015860944044072) (lf 778267) (lf 778267)) (node (lf 5436416069) (lf 1144024264971468872) (lf 5436416069) (lf 5436416069)) (node (lf 2007253) (lf 936849887629803542) (lf 2007253) (lf 2007253)) (lf 16644104312)) (node (node (lf 837764100167843978) (lf 105565330604086) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 9002984002601856041108) (lf 1103472078591655956) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3449251) (lf 108863999754272) (lf 3449251) (lf 3449251)) (lf 136347495235608))) (node (node (node (lf 1409392645) (lf 116558702215196) (lf 1409392645) (lf 1409392645)) (node (lf 135801968320663) (lf 8486367065097252634678) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101264080) (lf 101164465258508) (lf 15101264080) (lf 15101264080)) (node (lf 3359079) (lf 7674737344151785357360) (lf 3359079) (lf 3359079))) (node (node (lf 116558232961156) (lf 1144008871808172072) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115557171377) (lf 9371846814931498893376) (lf 106115557171377) (lf 106115557171377)) (node (lf 15906676909) (lf 101165002637332) (lf 15906676909) (lf 15906676909)) (lf 10470088732)) (node (node (lf 12013838499) (lf 125355869110316) (lf 12013838499) (lf 12013838499)) (node (lf 5436432453) (lf 9372062998708729348180) (lf 5436432453) (lf 5436432453)) (node (lf 17114783927) (lf 972859989193064470) (lf 17114783927) (lf 17114783927)) (lf 900825487650652224)) (node (node (lf 103915728511141) (lf 125356808634426) (lf 103915728511141) (lf 103915728511141)) (node (lf 66526963769431) (lf 137999044313114) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227941) (lf 1071965570347876384) (lf 3227941) (lf 3227941)) (lf 16643981336))) (node (node (node (lf 1155211) (lf 8486367050803601473564) (lf 1155211) (lf 1155211)) (node (lf 11585104751532957909034) (lf 1008906378532274230) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 13134604257418382180388) (lf 891813890684928012) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3252619) (lf 909835988728627270) (lf 3252619) (lf 3252619))) (node (node (lf 1269787) (lf 900819985864507432) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 9150593972437638709312) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906513073) (lf 747680004065984534) (lf 15906513073) (lf 15906513073)) (lf 126452897726504)) (node (node (lf 125355869642914) (lf 8412580083304722071596) (lf 125355869642914) (lf 125355869642914)) (node (lf 1071971074416656582) (lf 123152416637018) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1007707) (lf 7453277323980437848090) (lf 1007707) (lf 1007707)) (lf 116557561544788)) (node (node (lf 11745452199) (lf 13422477384) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930389) (lf 134703462531104) (lf 136904298930389) (lf 136904298930389)) (node (lf 3408183) (lf 855785095276511268) (lf 3408183) (lf 3408183)) (lf 1144019866924613656))) (node (node (node (lf 1433745) (lf 8486457122796149047324) (lf 1433745) (lf 1433745)) (node (lf 12953559213) (lf 7822320309438543102010) (lf 12953559213) (lf 12953559213)) (node (lf 16040911047) (lf 828747003763834900) (lf 16040911047) (lf 16040911047)) (node (lf 3539325) (lf 972881979425620030) (lf 3539325) (lf 3539325))) (node (node (lf 103914386186381) (lf 116554004594728) (lf 103914386186381) (lf 103914386186381)) (node (lf 1630279) (lf 1117002666804428872) (lf 1630279) (lf 1630279)) (node (lf 2056439) (lf 738672808569372694) (lf 2056439) (lf 2056439)) (lf 12886007872)) (node (node (lf 1035927981531652230) (lf 1035922479141011500) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1744981) (lf 1117015860944126048) (lf 1744981) (lf 1744981)) (node (lf 1126034063100707004) (lf 972867685371379744) (lf 1126034063100707004) (lf 1126034063100707004)) (lf 1144037459983581280)) (node (node (lf 12953460909) (lf 737366) (lf 12953460909) (lf 12953460909)) (node (lf 6510321755) (lf 1103500667773452336) (lf 6510321755) (lf 6510321755)) (node (lf 3408201) (lf 828759099599880230) (lf 3408201) (lf 3408201)) (lf 125351037157400)))) (node (node (node (node (lf 1204363) (lf 85767678656540) (lf 1204363) (lf 1204363)) (node (lf 101717107957927) (lf 136354743648356) (lf 101717107957927) (lf 101717107957927)) (node (lf 1843297) (lf 666609716973174796) (lf 1843297) (lf 1843297)) (node (lf 3318163) (lf 972878685991010346) (lf 3318163) (lf 3318163))) (node (node (lf 14161207443) (lf 1026906484061798428) (lf 14161207443) (lf 14161207443)) (node (lf 1144019871287689398) (lf 9371981919621785370682) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 109412288176133265261609002) (lf 6494001592850987663380) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 9060401176) (lf 1071975465952723032) (lf 9060401176) (lf 9060401176))) (node (node (lf 2214830105) (lf 1144040757645852712) (lf 2214830105) (lf 2214830105)) (node (lf 13490512069) (lf 116555346788436) (lf 13490512069) (lf 13490512069)) (node (lf 8121147479) (lf 855766398881218582) (lf 8121147479) (lf 8121147479)) (lf 900819990092513334)) (node (node (lf 26941055131661) (lf 12214550582) (lf 26941055131661) (lf 26941055131661)) (node (lf 48934106488855) (lf 972858891627593748) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178761) (lf 12348801056) (lf 3178761) (lf 3178761)) (lf 1116987273641295896))) (node (node (node (lf 13221601413) (lf 125354795368476) (lf 13221601413) (lf 13221601413)) (node (lf 9076626847213796245654) (lf 900819987072614454) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181492323) (lf 828752500785184780) (lf 7181492323) (lf 7181492323)) (node (lf 3359083) (lf 891817192172601406) (lf 3359083) (lf 3359083))) (node (node (lf 47832447000599) (lf 13422362664) (lf 47832447000599) (lf 47832447000599)) (node (lf 106115624272048) (lf 9150539929242110165056) (lf 106115624272048) (lf 106115624272048)) (node (lf 16040911055) (lf 7674737328758622568468) (lf 16040911055) (lf 16040911055)) (lf 85771235803164)) (node (node (lf 15235080355) (lf 139649520484396) (lf 15235080355) (lf 15235080355)) (node (lf 5033730061) (lf 136347495645270) (lf 5033730061) (lf 5033730061)) (node (lf 1693419988264583256) (lf 891797393312579610) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 109960223178824)) (node (node (lf 103915460010125) (lf 139650460008506) (lf 103915460010125) (lf 103915460010125)) (node (lf 66526426882073) (lf 1130500273828397082) (lf 66526426882073) (lf 66526426882073)) (node (lf 3309863) (lf 118753564753952) (lf 3309863) (lf 3309863)) (lf 900819985864507416))) (node (node (node (lf 1155085) (lf 7822320292945868685340) (lf 1155085) (lf 1155085)) (node (lf 105016045559963) (lf 1026920777310224438) (lf 105016045559963) (lf 105016045559963)) (node (lf 15906676901) (lf 7674728317161321299980) (lf 15906676901) (lf 15906676901)) (node (lf 3449251) (lf 1071965575314260038) (lf 3449251) (lf 3449251))) (node (node (lf 102265051635850) (lf 1035930175722176552) (lf 102265051635850) (lf 102265051635850)) (node (lf 6778593349) (lf 1116998268758081600) (lf 6778593349) (lf 6778593349)) (node (lf 974947) (lf 882787994900365334) (lf 974947) (lf 974947)) (lf 11543830572)) (node (node (lf 125355869642884) (lf 900814489246040108) (lf 125355869642884) (lf 125355869642884)) (node (lf 15101206735) (lf 125351439925338) (lf 15101206735) (lf 15101206735)) (node (lf 1007725) (lf 936849887898239002) (lf 1007725) (lf 1007725)) (lf 123154631229526)) (node (node (lf 16040452263) (lf 126457259802696) (lf 16040452263) (lf 16040452263)) (node (lf 123159866671304) (lf 1103473179177041956) (lf 123159866671304) (lf 123159866671304)) (node (lf 3391803) (lf 936849888569327652) (lf 3391803) (lf 3391803)) (lf 1008916274136809496))) (node (node (node (lf 1433735) (lf 85767947468828) (lf 1433735) (lf 1433735)) (node (lf 1564735) (lf 900822187169611834) (lf 1564735) (lf 1564735)) (node (lf 131407143297191) (lf 7969687075554907602964) (lf 131407143297191) (lf 131407143297191)) (node (lf 3441023) (lf 7969885260326791331908) (lf 3441023) (lf 3441023))) (node (node (lf 846763051944411276) (lf 1117009263874179112) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 113812943986883) (lf 109958277054536) (lf 113812943986883) (lf 113812943986883)) (node (lf 2056419) (lf 7674593214670058078230) (lf 2056419) (lf 2056419)) (lf 1106006)) (node (node (lf 3288670245) (lf 1035922479141044268) (lf 3288670245) (lf 3288670245)) (node (lf 121510599237843) (lf 1117018059967381604) (lf 121510599237843) (lf 121510599237843)) (node (lf 14093884496544902529086) (lf 909818389160312864) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 900805692213133336)) (node (node (lf 1466419) (lf 868438) (lf 1466419) (lf 1466419)) (node (lf 6510321749) (lf 138003206307928) (lf 6510321749) (lf 6510321749)) (node (lf 3457357) (lf 882806693175001126) (lf 3457357) (lf 3457357)) (lf 123151745499160))))) (node (node (node (node (node (lf 548899) (lf 1144037459110920216) (lf 548899) (lf 548899)) (node (lf 12550824099) (lf 15435874394) (lf 12550824099) (lf 12550824099)) (node (lf 761885) (lf 1103496271203270726) (lf 761885) (lf 761885)) (node (lf 3473749) (lf 101166210596902) (lf 3473749) (lf 3473749))) (node (node (lf 14026940557) (lf 1008892084881145884) (lf 14026940557) (lf 14026940557)) (node (lf 4228341815) (lf 8486457139288823463994) (lf 4228341815) (lf 4228341815)) (node (lf 1892553) (lf 891794094777696276) (lf 1892553) (lf 1892553)) (node (lf 85771235328024) (lf 972885277960503364) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 990895282651824268) (lf 7114244136) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1035941177349128326) (lf 9150593976835685220424) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1728691) (lf 7674638250666331865110) (lf 1728691) (lf 1728691)) (lf 15033524320)) (node (node (lf 1342130966025822242) (lf 1026915280154820652) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 117112149942421) (lf 1144050653250650218) (lf 117112149942421) (lf 117112149942421)) (node (lf 140204511707326) (lf 909820588183601184) (lf 140204511707326) (lf 140204511707326)) (lf 85769020735512))) (node (node (node (lf 1597603) (lf 7379472334386467536924) (lf 1597603) (lf 1597603)) (node (lf 101717107859607) (lf 16643981418) (lf 101717107859607) (lf 101717107859607)) (node (lf 12986944728738600517664) (lf 6493947545257412608012) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3514795) (lf 882806693846089776) (lf 3514795) (lf 3514795))) (node (node (lf 83418980732527781374738436) (lf 9372062967922403770396) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738356162593) (lf 900825484362317888) (lf 35738356162593) (lf 35738356162593)) (node (lf 893035) (lf 7969786154746709934100) (lf 893035) (lf 893035)) (lf 126452897726488)) (node (node (lf 10625756967207516209176) (lf 102266124582956) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 14564335817) (lf 1117009263874228308) (lf 14564335817) (lf 14564335817)) (node (lf 7986798679) (lf 8781532967083465801750) (lf 7986798679) (lf 7986798679)) (lf 100064887128118)) (node (node (lf 11068532857727317475340) (lf 136351656640566) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 103367511405016791359471638) (lf 138001058545686) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3244301) (lf 891820483057057824) (lf 3244301) (lf 3244301)) (lf 14227767320))) (node (node (node (lf 1237127) (lf 7379517370382741323804) (lf 1237127) (lf 1237127)) (node (lf 136352328261814) (lf 9371846809433940754486) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007331) (lf 7305658327697637818380) (lf 15504007331) (lf 15504007331)) (node (lf 3482023) (lf 1071961177267748926) (lf 3482023) (lf 3482023))) (node (node (lf 1677910037) (lf 15301640232) (lf 1677910037) (lf 1677910037)) (node (lf 14161584323) (lf 1116998268757917760) (lf 14161584323) (lf 14161584323)) (node (lf 16040960209) (lf 693636808134836246) (lf 16040960209) (lf 16040960209)) (lf 1105960)) (node (node (lf 55528357437477) (lf 837764094462738476) (lf 55528357437477) (lf 55528357437477)) (node (lf 12249124504285802430476) (lf 1144039658134208598) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16712130745) (lf 828752501724708890) (lf 16712130745) (lf 16712130745)) (lf 1117002668079775816)) (node (node (lf 8707709976289488486540) (lf 123158187999296) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48933972287513) (lf 1130517866014703642) (lf 48933972287513) (lf 48933972287513)) (node (lf 3391789) (lf 7969741127546529169444) (lf 3391789) (lf 3391789)) (lf 1144016568389681176))) (node (node (node (lf 6346382602072256233604) (lf 8486403079600620503068) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 9224227824150620029082) (lf 8486529194683838267446) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 61029808136231) (lf 828744804740546580) (lf 61029808136231) (lf 61029808136231)) (node (lf 3219847) (lf 114361558089808) (lf 3219847) (lf 3219847))) (node (node (lf 18143888236557) (lf 1116998268757737512) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377182341) (lf 8412670170690432434248) (lf 125908377182341) (lf 125908377182341)) (node (lf 811091) (lf 82469680578582) (lf 811091) (lf 811091)) (lf 1035922481624170540)) (node (node (lf 1324114368224616482) (lf 954857684774584364) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 1728595) (lf 139646433312858) (lf 1728595) (lf 1728595)) (node (lf 2056381) (lf 7453367395972985421850) (lf 2056381) (lf 2056381)) (lf 139647305891926)) (node (node (lf 167129056116776) (lf 14227816532) (lf 167129056116776) (lf 167129056116776)) (node (lf 52233044189259) (lf 134701181026340) (lf 52233044189259) (lf 52233044189259)) (node (lf 3408193) (lf 7674737337554715590692) (lf 3408193) (lf 3408193)) (lf 116554004594712)))) (node (node (node (node (lf 1204357) (lf 136347495776280) (lf 1204357) (lf 1204357)) (node (lf 34638307581975) (lf 125359358771296) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160135106716) (lf 134704670687320) (lf 123160135106716) (lf 123160135106716)) (node (lf 3424599) (lf 7674737338654227218470) (lf 3424599) (lf 3424599))) (node (node (lf 1812111379) (lf 1116978477548650524) (lf 1812111379) (lf 1812111379)) (node (lf 106115691372719) (lf 1026922976333479994) (lf 106115691372719) (lf 106115691372719)) (node (lf 16711983305) (lf 6125057704176870785044) (lf 16711983305) (lf 16711983305)) (node (lf 1105944) (lf 909835982688829510) (lf 1105944) (lf 1105944))) (node (node (lf 778273) (lf 136347495645224) (lf 778273) (lf 778273)) (node (lf 4899528773) (lf 9150620998433449492552) (lf 4899528773) (lf 4899528773)) (node (lf 958549) (lf 882806692101259286) (lf 958549) (lf 958549)) (lf 15436177510)) (node (node (lf 6862972516324592599178) (lf 1144008871808679980) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 121510330671253) (lf 693635714730115092) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227907) (lf 909823886718533664) (lf 3227907) (lf 3227907)) (lf 105557411561496))) (node (node (node (lf 172037) (lf 102265050841116) (lf 172037) (lf 172037)) (node (lf 105015642742935) (lf 8486340043499488362550) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709823844560) (lf 7453178237092054122508) (lf 123709823844560) (lf 123709823844560)) (node (lf 3457381) (lf 1071957878195994672) (lf 3457381) (lf 3457381))) (node (node (lf 85771907383428) (lf 1026915279751708712) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691421881) (lf 8486403099391829803072) (lf 106115691421881) (lf 106115691421881)) (node (lf 892973) (lf 909828289731313684) (lf 892973) (lf 892973)) (lf 139647305891864)) (node (node (lf 2886000675) (lf 11543429164) (lf 2886000675) (lf 2886000675)) (node (lf 13826089098) (lf 9150621005030519259220) (lf 13826089098) (lf 13826089098)) (node (lf 16712130791) (lf 8781541974282720559126) (lf 16712130791) (lf 16712130791)) (lf 1026922978950807610)) (node (node (lf 103915460059301) (lf 12482953274) (lf 103915460059301) (lf 103915460059301)) (node (lf 66526426882133) (lf 1130522263792844822) (lf 66526426882133) (lf 66526426882133)) (node (lf 3277077) (lf 936857579513495584) (lf 3277077) (lf 3277077)) (lf 15301640216))) (node (node (node (lf 145138219417604) (lf 7379562406379015110684) (lf 145138219417604) (lf 145138219417604)) (node (lf 16644571321) (lf 954863183674900534) (lf 16644571321) (lf 16644571321)) (node (lf 13134604257418382426148) (lf 7969786150348663422988) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3473779) (lf 972885284000301124) (lf 3473779) (lf 3473779))) (node (node (lf 2214797333) (lf 17046683688) (lf 2214797333) (lf 2214797333)) (node (lf 15235342531) (lf 105560230543424) (lf 15235342531) (lf 15235342531)) (node (lf 16040730801) (lf 7674539171474529533974) (lf 16040730801) (lf 16040730801)) (lf 109960223064104)) (node (node (lf 125905692565667) (lf 837764095804915756) (lf 125905692565667) (lf 125905692565667)) (node (lf 13893198023) (lf 1144050653250650198) (lf 13893198023) (lf 13893198023)) (node (lf 2056315) (lf 828755800259641370) (lf 2056315) (lf 2056315)) (lf 116557292978260)) (node (node (lf 11879702695) (lf 136352327729216) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769369) (lf 16443179040) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244337) (lf 828759099465662500) (lf 3244337) (lf 3244337)) (lf 1008911876090232856))) (node (node (node (lf 774704907278172292) (lf 954848888681562140) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12953559227) (lf 1116992771199942710) (lf 12953559227) (lf 12953559227)) (node (lf 13208400242012120989734) (lf 7674521155976508391444) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3441021) (lf 7305793463174249873470) (lf 3441021) (lf 3441021))) (node (node (lf 86322065875085) (lf 1008916274136809512) (lf 86322065875085) (lf 86322065875085)) (node (lf 8412670170696942895236) (lf 1008916274136924232) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2023669) (lf 7453223278585886048278) (lf 2023669) (lf 2023669)) (lf 12214951990)) (node (node (lf 819750800901554310) (lf 9371900847131911159852) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14295916739) (lf 9371972933313251541088) (lf 14295916739) (lf 14295916739)) (node (lf 1941725) (lf 792723697592205344) (lf 1941725) (lf 1941725)) (lf 136348502523994)) (node (node (lf 11879702701) (lf 14227947604) (lf 11879702701) (lf 11879702701)) (node (lf 104576584825608357357895706) (lf 134701315244070) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3547567) (lf 828755801064947750) (lf 3547567) (lf 3547567)) (lf 1117009263874179096)))) (node (node (node (node (lf 1204359) (lf 10469310492) (lf 1204359) (lf 1204359)) (node (lf 11437512780695877238806) (lf 139653010145376) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6510338135) (lf 7010429357724455305228) (lf 6510338135) (lf 6510338135)) (node (lf 3440987) (lf 828759099868315690) (lf 3440987) (lf 3440987))) (node (node (lf 14161191059) (lf 9150593952646429409308) (lf 14161191059) (lf 14161191059)) (node (lf 140200551866543) (lf 9150593969139103825978) (lf 140200551866543) (lf 140200551866543)) (node (lf 61030076604459) (lf 7305649324896429572116) (lf 61030076604459) (lf 61030076604459)) (node (lf 109960223064088) (lf 1071965570348073030) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 516119) (lf 1144037459110920232) (lf 516119) (lf 516119)) (node (lf 5973286981) (lf 9372062992111659581512) (lf 5973286981) (lf 5973286981)) (node (lf 2023543) (lf 972878684648833046) (lf 2023543) (lf 2023543)) (lf 16644137080)) (node (node (lf 837765199679471754) (lf 109963377180726) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 9003002017000365523092) (lf 134702523645972) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 111063023042592) (lf 3514795) (lf 3514795)) (lf 11543085080))) (node (node (node (lf 2483134469) (lf 10469687324) (lf 2483134469) (lf 2483134469)) (node (lf 7010591510958326464662) (lf 9150449851752004452406) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709823844560) (lf 882782497342226444) (lf 123709823844560) (lf 123709823844560)) (node (lf 3408231) (lf 7969885249331675054128) (lf 3408231) (lf 3408231))) (node (node (lf 954848892909928580) (lf 12214255656) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 869299194305118384) (lf 954868679890862144) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1957999) (lf 7305793440084505690132) (lf 1957999) (lf 1957999)) (lf 10470121500)) (node (node (lf 15235063971) (lf 126455380754476) (lf 15235063971) (lf 15235063971)) (node (lf 5436432397) (lf 123151745499222) (lf 5436432397) (lf 5436432397)) (node (lf 16577781943) (lf 747682203089240090) (lf 16577781943) (lf 16577781943)) (lf 105562176667712)) (node (node (lf 97318390243469) (lf 126456320278586) (lf 97318390243469) (lf 97318390243469)) (node (lf 53332287348761) (lf 1130493676758532122) (lf 53332287348761) (lf 53332287348761)) (node (lf 3162407) (lf 972888576092618784) (lf 3162407) (lf 3162407)) (lf 17046683672))) (node (node (node (lf 1269899) (lf 864776897476165660) (lf 1269899) (lf 1269899)) (node (lf 11585104751532957909018) (lf 1026920777310191670) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15369789637) (lf 909828289194442764) (lf 15369789637) (lf 15369789637)) (node (lf 3375481) (lf 936857586492899398) (lf 3375481) (lf 3375481))) (node (node (lf 50031738724379) (lf 100061329932328) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 1026926275271098432) (lf 1613893) (lf 1613893)) (node (lf 1712305) (lf 792716001010778134) (lf 1712305) (lf 1712305)) (lf 9329000488)) (node (node (lf 1026915284114751620) (lf 8486367059599694495788) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1712209) (lf 1117015860944044122) (lf 1712209) (lf 1712209)) (node (lf 1007675) (lf 882806692369694746) (lf 1007675) (lf 1007675)) (lf 9060434006)) (node (node (lf 12819226795) (lf 13422510152) (lf 12819226795) (lf 12819226795)) (node (lf 136903762026697) (lf 134704670638112) (lf 136903762026697) (lf 136903762026697)) (node (lf 3424567) (lf 882806693040783396) (lf 3424567) (lf 3424567)) (lf 954873077803057176))) (node (node (node (lf 1695889) (lf 954848890023739420) (lf 1695889) (lf 1695889)) (node (lf 12953559197) (lf 900822185827434554) (lf 12953559197) (lf 12953559197)) (node (lf 16040911015) (lf 7231817312605183361044) (lf 16040911015) (lf 16040911015)) (node (lf 3359103) (lf 8781623061066245931070) (lf 3359103) (lf 3359103))) (node (node (lf 121506572230797) (lf 1008922871206674472) (lf 121506572230797) (lf 121506572230797)) (node (lf 56629748359235) (lf 1144024264971305032) (lf 56629748359235) (lf 56629748359235)) (node (lf 2023651) (lf 6494001593950499291158) (lf 2023651) (lf 2023651)) (lf 13422878792)) (node (node (lf 8486322024707295297670) (lf 1116987273641639980) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 102762974726248130400632900) (lf 1144037459111002208) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2089087) (lf 792724797103849504) (lf 2089087) (lf 2089087)) (lf 1117019160754192486)) (node (node (lf 11879686289) (lf 15033172054) (lf 11879686289) (lf 11879686289)) (node (lf 6241869909) (lf 134701986332720) (lf 6241869909) (lf 6241869909)) (node (lf 3457353) (lf 7305703377987562766374) (lf 3457353) (lf 3457353)) (lf 7114244120)))) (node (node (node (node (lf 1335435) (lf 1008892084880736284) (lf 1335435) (lf 1335435)) (node (lf 101717107957911) (lf 139653278580836) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690051105) (lf 675616912067182604) (lf 53332690051105) (lf 53332690051105)) (node (lf 3375457) (lf 7453367404769078444074) (lf 3375457) (lf 3375457))) (node (node (lf 12013756563) (lf 9371972895929856196636) (lf 12013756563) (lf 12013756563)) (node (lf 1144019871287689390) (lf 1116994970223198266) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 109412288167125515646877738) (lf 7305658332095684329492) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 9328836632)) (node (node (lf 35736342732825) (lf 136347495776296) (lf 35736342732825) (lf 35736342732825)) (node (lf 119311039013063) (lf 1117009263874195540) (lf 119311039013063) (lf 119311039013063)) (node (lf 8121147447) (lf 7305793441184017317910) (lf 8121147447) (lf 8121147447)) (lf 954863185889493046)) (node (node (lf 24741897609229) (lf 123157516910646) (lf 24741897609229) (lf 24741897609229)) (node (lf 47834326425623) (lf 1130488178931875862) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211529) (lf 130854232637472) (lf 3211529) (lf 3211529)) (lf 12214255640))) (node (node (node (lf 11074183301) (lf 126454307012636) (lf 11074183301) (lf 11074183301)) (node (lf 9076653869361651826838) (lf 8265042165009354391606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15504023779) (lf 7305649320498383061004) (lf 15504023779) (lf 15504023779)) (node (lf 3391851) (lf 909831590682116158) (lf 3391851) (lf 3391851))) (node (node (lf 100065692762246) (lf 14227767336) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115490054320) (lf 105559156768832) (lf 106115490054320) (lf 106115490054320)) (node (lf 17114718415) (lf 7969885233938512265236) (lf 17114718415) (lf 17114718415)) (lf 85771235835932)) (node (node (lf 12013887651) (lf 7379517379178834346028) (lf 12013887651) (lf 12013887651)) (node (lf 7315529797) (lf 1026943867054456918) (lf 7315529797) (lf 7315529797)) (node (lf 206716307161204) (lf 909811792090497050) (lf 206716307161204) (lf 206716307161204)) (lf 109960491614280)) (node (node (lf 130303739076749) (lf 109964048269376) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287332425) (lf 138001058578458) (lf 53332287332425) (lf 53332287332425)) (node (lf 3457321) (lf 1071975465952673824) (lf 3457321) (lf 3457321)) (lf 954863182198259736))) (node (node (node (lf 3020136461) (lf 900805693153017884) (lf 3020136461) (lf 3020136461)) (node (lf 105015911276715) (lf 1116992771199811638) (lf 105015911276715) (lf 105015911276715)) (node (lf 15369543845) (lf 7969885229540465754124) (lf 15369543845) (lf 15369543845)) (node (lf 3473785) (lf 936859785516154954) (lf 3473785) (lf 3473785))) (node (node (lf 837755303000948874) (lf 1144016568389681192) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 55531042054213) (lf 1144019866924957760) (lf 55531042054213) (lf 55531042054213)) (node (lf 974931) (lf 891795194289324054) (lf 974931) (lf 974931)) (lf 11543863340)) (node (node (lf 1368103) (lf 8265042159511796252716) (lf 1368103) (lf 1368103)) (node (lf 15101206729) (lf 1144039658134208602) (lf 15101206729) (lf 15101206729)) (node (lf 893021) (lf 972878684917268506) (lf 893021) (lf 893021)) (lf 9329000534)) (node (node (lf 16040583343) (lf 13422641224) (lf 16040583343) (lf 16040583343)) (node (lf 136354476007636) (lf 1103478676735262756) (lf 136354476007636) (lf 136354476007636)) (node (lf 3440955) (lf 972878685588357156) (lf 3440955) (lf 3440955)) (lf 1026930672914726936))) (node (node (node (lf 1695879) (lf 1008892084881113116) (lf 1695879) (lf 1695879)) (node (lf 35738356244535) (lf 9150485882748046737466) (lf 35738356244535) (lf 35738356244535)) (node (lf 9076870067985174806694) (lf 693635712783958036) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3473791) (lf 891820484667686980) (lf 3473791) (lf 3473791))) (node (node (lf 990878240020267148) (lf 1144030862041055272) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 927851487757353094) (lf 1117002666804461640) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 2056403) (lf 7969741119849947774998) (lf 2056403) (lf 2056403)) (lf 1138774)) (node (node (lf 1333091880732508196) (lf 94565114265644) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 119311307530437) (lf 1144039658134257764) (lf 119311307530437) (lf 119311307530437)) (node (lf 14093884496544902398014) (lf 972868784883023904) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 85767678558232)) (node (node (lf 3959873587) (lf 16643981398) (lf 3959873587) (lf 3959873587)) (node (lf 794717) (lf 1103500668712976446) (lf 794717) (lf 794717)) (node (lf 3490125) (lf 891813892429758502) (lf 3490125) (lf 3490125)) (lf 136347495645208))))) (node (node (node (node (node (lf 1161964990027153412) (lf 126450951569432) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 12550824083) (lf 868442) (lf 12550824083) (lf 12550824083)) (node (lf 15101305045) (lf 1103500669249847366) (lf 15101305045) (lf 15101305045)) (node (lf 3490133) (lf 1071957877524906022) (lf 3490133) (lf 3490133))) (node (node (lf 14027202705) (lf 1026906483659063324) (lf 14027202705) (lf 14027202705)) (node (lf 69823216705591) (lf 9150539925943575281722) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711999689) (lf 909808493555613716) (lf 16711999689) (lf 16711999689)) (node (lf 9060024344) (lf 8781623064364780814404) (lf 9060024344) (lf 9060024344))) (node (node (lf 270363) (lf 136347495612456) (lf 270363) (lf 270363)) (node (lf 1646665) (lf 9371954905720602493000) (lf 1646665) (lf 1646665)) (node (lf 9224480056518695862450) (lf 7969786155846221561878) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 15301927012)) (node (node (lf 1342130966965346338) (lf 9150611975841031946284) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 121510599237829) (lf 1103464382010146836) (lf 121510599237829) (lf 121510599237829)) (node (lf 3162371) (lf 972870983906312224) (lf 3162371) (lf 3162371)) (lf 1116978477548142616))) (node (node (node (lf 7158066364012550996100) (lf 774704903854850076) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 135802102669479) (lf 17046683754) (lf 135802102669479) (lf 135802102669479)) (node (lf 12986944728738332016672) (lf 828747003226963980) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3375461) (lf 891813893100847152) (lf 3375461) (lf 3375461))) (node (node (lf 10182981046451145187332) (lf 11543085096) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 175926223028272) (lf 900825484630753344) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315742765) (lf 855785094202769428) (lf 7315742765) (lf 7315742765)) (lf 9060565016)) (node (node (lf 1335331) (lf 105564659515436) (lf 1335331) (lf 1335331)) (node (lf 972891882211819716) (lf 1144030862041104468) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7986798647) (lf 7674737329858134196246) (lf 7986798647) (lf 7986798647)) (lf 1144014369970962486)) (node (node (lf 97318390292645) (lf 139650191573046) (lf 97318390292645) (lf 97318390292645)) (node (lf 1777753) (lf 1130507970141470742) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 972885277557686304) (lf 3293453) (lf 3293453)) (lf 704536))) (node (node (node (lf 1368199) (lf 8486322014807327686684) (lf 1368199) (lf 1368199)) (node (lf 136352328261814) (lf 8265096208204882935862) (lf 136352328261814) (lf 136352328261814)) (node (lf 1035953273856082082) (lf 828755799320117260) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3359091) (lf 891820490707484740) (lf 3359091) (lf 3359091))) (node (node (lf 2214797335) (lf 15435874344) (lf 2214797335) (lf 2214797335)) (node (lf 15235326147) (lf 1144019866924793920) (lf 15235326147) (lf 15235326147)) (node (lf 16040960177) (lf 6125012669280108625942) (lf 16040960177) (lf 16040960177)) (lf 1138728)) (node (node (lf 10773096719422698307588) (lf 837764094731173932) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14027448523) (lf 1117019159478976598) (lf 14027448523) (lf 14027448523)) (node (lf 136905775325369) (lf 7453223280784909303834) (lf 136905775325369) (lf 136905775325369)) (lf 1144024265575612488)) (node (node (lf 8707709974640019669132) (lf 125357211287616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526426865689) (lf 137999044821018) (lf 66526426865689) (lf 66526426865689)) (node (lf 3522861) (lf 828755800930730020) (lf 3522861) (lf 3522861)) (lf 900825483422728216))) (node (node (node (lf 702640716170477700) (lf 900805694495195164) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 9224227824150619963546) (lf 9371972910223507357750) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 13208400242012121219142) (lf 7231799298206673846292) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375485) (lf 118759604600920) (lf 3375485) (lf 3375485))) (node (node (lf 15944730714125) (lf 954873077803057192) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026937276696404162) (lf 954873079279550536) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 811059) (lf 6125057705276382412822) (lf 811059) (lf 811059)) (lf 94567328989228)) (node (node (lf 100617059360931) (lf 954857685043019820) (lf 100617059360931) (lf 100617059360931)) (node (lf 5839167571) (lf 1144050653250650202) (lf 5839167571) (lf 5839167571)) (node (lf 2007277) (lf 7453376403172240179226) (lf 2007277) (lf 2007277)) (lf 123154631229530)) (node (node (lf 167130062790700) (lf 123159530176596) (lf 167130062790700) (lf 167130062790700)) (node (lf 52232909840411) (lf 1103478676869480486) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440961) (lf 7969885242734605287460) (lf 3440961) (lf 3440961)) (lf 1008922871206674456)))) (node (node (node (node (lf 1335429) (lf 139646433312792) (lf 1335429) (lf 1335429)) (node (lf 11437260579116744491030) (lf 126458870415456) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332690034775) (lf 5534689831825006821388) (lf 53332690034775) (lf 53332690034775)) (node (lf 3490135) (lf 7969885243834116915238) (lf 3490135) (lf 3490135))) (node (node (lf 10134659219) (lf 1144000075715526684) (lf 10134659219) (lf 10134659219)) (node (lf 140200686117047) (lf 1116994970223067194) (lf 140200686117047) (lf 140200686117047)) (node (lf 2040009) (lf 6493992585651732906004) (lf 2040009) (lf 2040009)) (node (lf 1138712) (lf 7969930297422576746566) (lf 1138712) (lf 1138712))) (node (node (lf 221207) (lf 1026943867054456872) (lf 221207) (lf 221207)) (node (lf 5436416071) (lf 9371981927318366765128) (lf 5436416071) (lf 5436416071)) (node (lf 2040053) (lf 891813891356016662) (lf 2040053) (lf 2040053)) (lf 1106026)) (node (node (lf 783720904639398026) (lf 9372062976718496792620) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002018649834406084) (lf 1130488178797658132) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260675) (lf 104465953177632) (lf 3260675) (lf 3260675)) (lf 5771690008))) (node (node (node (lf 303109) (lf 105563585773596) (lf 303109) (lf 303109)) (node (lf 135802505322663) (lf 9150422830154240180278) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101296856) (lf 7969687071156861091852) (lf 15101296856) (lf 15101296856)) (node (lf 3506533) (lf 7969876242132420296752) (lf 3506533) (lf 3506533))) (node (node (lf 954848892909928580) (lf 1035922479140667432) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691421873) (lf 900825485704495168) (lf 106115691421873) (lf 106115691421873)) (node (lf 1941733) (lf 936849887495585812) (lf 1941733) (lf 1941733)) (lf 85770966990876)) (node (node (lf 11208532131) (lf 11543461932) (lf 11208532131) (lf 11208532131)) (node (lf 13624688778) (lf 1117009263874359380) (lf 13624688778) (lf 13624688778)) (node (lf 16712130743) (lf 7969903249436533407766) (lf 16712130743) (lf 16712130743)) (lf 1035930178205564986)) (node (node (lf 95119232770189) (lf 12482986042) (lf 95119232770189) (lf 95119232770189)) (node (lf 48934106603545) (lf 137998776385558) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244321) (lf 972886377069330464) (lf 3244321) (lf 3244321)) (lf 15435874328))) (node (node (node (lf 145140366901252) (lf 864776896133988380) (lf 145140366901252) (lf 145140366901252)) (node (lf 1531963) (lf 9150539923744552026166) (lf 1531963) (lf 1531963)) (node (lf 13134604253569890156580) (lf 855785093665898508) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3506547) (lf 107764488323140) (lf 3506547) (lf 3506547))) (node (node (lf 5972893717) (lf 837769590141796392) (lf 5972893717) (lf 5972893717)) (node (lf 14161633475) (lf 8486511185782886891584) (lf 14161633475) (lf 14161633475)) (node (lf 1941713) (lf 693636812295585814) (lf 1941713) (lf 1941713)) (lf 9060401192)) (node (node (lf 125905692565637) (lf 864785692495446060) (lf 125905692565637) (lf 125905692565637)) (node (lf 16040714443) (lf 1026943867054456922) (lf 16040714443) (lf 16040714443)) (node (lf 1040507) (lf 7453250302382673575962) (lf 1040507) (lf 1040507)) (lf 116557561413716)) (node (node (lf 12819243183) (lf 139650862661696) (lf 12819243183) (lf 12819243183)) (node (lf 66526426767385) (lf 12349038624) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309873) (lf 7305703376888051138596) (lf 3309873) (lf 3309873)) (lf 105560230330392))) (node (node (node (lf 1187979) (lf 954848888949997596) (lf 1187979) (lf 1187979)) (node (lf 12685107373) (lf 7379562422871689527354) (lf 12685107373) (lf 12685107373)) (node (lf 15504007367) (lf 7969669061156398088212) (lf 15504007367) (lf 15504007367)) (node (lf 3473789) (lf 7674728344649111994430) (lf 3473789) (lf 3473789))) (node (node (lf 103914386186389) (lf 1026930672914726952) (lf 103914386186389) (lf 103914386186389)) (node (lf 1026937276495052932) (lf 1026930672914841672) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 2007267) (lf 7674584207470803320854) (lf 2007267) (lf 2007267)) (lf 12483354682)) (node (node (lf 1035923583015338118) (lf 94564040491052) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14295916691) (lf 9150621011627589025888) (lf 14295916691) (lf 14295916691)) (node (lf 1941693) (lf 101166075904032) (lf 1941693) (lf 1941693)) (lf 139647305891930)) (node (node (lf 12953460911) (lf 136353669906516) (lf 12953460911) (lf 12953460911)) (node (lf 104576584816600607743361050) (lf 1103489672657010736) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162439) (lf 7231889380094826070054) (lf 3162439) (lf 3162439)) (lf 6040502296)))) (node (node (node (node (lf 1335431) (lf 864776894657396764) (lf 1335431) (lf 1335431)) (node (lf 11437512784544503480342) (lf 126459138850916) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825364451415) (lf 7305577262904345001996) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473755) (lf 7969786166841337839658) (lf 3473755) (lf 3473755))) (node (node (lf 10403111059) (lf 9371954881531346681884) (lf 10403111059) (lf 10403111059)) (node (lf 140200551833775) (lf 9371954898024021098554) (lf 140200551833775) (lf 140200551833775)) (node (lf 58830516477995) (lf 7674584206371291693076) (lf 58830516477995) (lf 58830516477995)) (node (lf 109960491499544) (lf 972891875030270032) (lf 109960491499544) (lf 109960491499544))) (node (node (lf 778263) (lf 1144039658134208552) (lf 778263) (lf 778263)) (node (lf 5973352521) (lf 116554273046612) (lf 5973352521) (lf 5973352521)) (node (lf 8523817079) (lf 101165136855062) (lf 8523817079) (lf 8523817079)) (lf 17046757502)) (node (node (lf 1417261) (lf 116560447045686) (lf 1417261) (lf 1417261)) (node (lf 9003002018649834291348) (lf 138001058529300) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3547567) (lf 114361557975072) (lf 3547567) (lf 3547567)) (lf 900814488306286616))) (node (node (node (lf 10000375941) (lf 10469720092) (lf 10000375941) (lf 10000375941)) (node (lf 9076653869361651925158) (lf 7822320307239519846454) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6913040483) (lf 891789696731185164) (lf 6913040483) (lf 6913040483)) (node (lf 3424615) (lf 972874282844225584) (lf 3424615) (lf 3424615))) (node (node (lf 116558702747780) (lf 12482723880) (lf 116558702747780) (lf 116558702747780)) (node (lf 106115624304824) (lf 8265096213702441074752) (lf 106115624304824) (lf 106115624304824)) (node (lf 69826438324327) (lf 7969876226739257507860) (lf 69826438324327) (lf 69826438324327)) (lf 819740903416971292)) (node (node (lf 11476983971) (lf 11543593004) (lf 11476983971) (lf 11476983971)) (node (lf 6241738821) (lf 125351037190230) (lf 6241738821) (lf 6241738821)) (node (lf 1144050661371723958) (lf 101165404782618) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 1116998269764829248)) (node (node (lf 103915728511117) (lf 12483117114) (lf 103915728511117) (lf 103915728511117)) (node (lf 66526426882121) (lf 1130494776270176282) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211559) (lf 111056983244832) (lf 3211559) (lf 3211559)) (lf 837769590141796376))) (node (node (node (lf 1400971) (lf 9150449837458353291292) (lf 1400971) (lf 1400971)) (node (lf 11585104749883086422042) (lf 1035927976699150390) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15369789605) (lf 936849886958714892) (lf 15369789605) (lf 15369789605)) (node (lf 3408249) (lf 972886383511928902) (lf 3408249) (lf 3408249))) (node (node (lf 102814874558611) (lf 1035927976698888232) (lf 102814874558611) (lf 102814874558611)) (node (lf 4899512387) (lf 1035933474525855808) (lf 4899512387) (lf 4899512387)) (node (lf 130857723101360) (lf 101165136347158) (lf 130857723101360) (lf 130857723101360)) (lf 136348502523944)) (node (node (lf 125355399856260) (lf 864785693569187884) (lf 125355399856260) (lf 125355399856260)) (node (lf 6510223433) (lf 1144037459110920282) (lf 6510223433) (lf 6510223433)) (node (lf 2089211) (lf 891813891624452122) (lf 2089211) (lf 2089211)) (lf 9328869462)) (node (node (lf 16040452267) (lf 123158724870216) (lf 16040452267) (lf 16040452267)) (node (lf 136904298930377) (lf 16845094944) (lf 136904298930377) (lf 136904298930377)) (node (lf 3522871) (lf 891813892295540772) (lf 3522871) (lf 3522871)) (lf 109956934729752))) (node (node (node (lf 1433739) (lf 9150539909450900865052) (lf 1433739) (lf 1433739)) (node (lf 12684992669) (lf 900822186095870010) (lf 12684992669) (lf 12684992669)) (node (lf 16577781959) (lf 7305604288900155785236) (lf 16577781959) (lf 16577781959)) (node (lf 3383707) (lf 7453376426261984362564) (lf 3383707) (lf 3383707))) (node (node (lf 103914386137229) (lf 1026937269984591912) (lf 103914386137229) (lf 103914386137229)) (node (lf 56630687899719) (lf 1008916274136957000) (lf 56630687899719) (lf 56630687899719)) (node (lf 2023635) (lf 7305658333195195957270) (lf 2023635) (lf 2023635)) (lf 13422911560)) (node (node (lf 2751782949) (lf 1008900880974168108) (lf 2751782949) (lf 2751782949)) (node (lf 102762974726248130400632852) (lf 9372063005305799114848) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826438225983) (lf 101166210138144) (lf 69826438225983) (lf 69826438225983)) (lf 85764591550488)) (node (node (lf 12953460881) (lf 15301640278) (lf 12953460881) (lf 12953460881)) (node (lf 761947) (lf 138001461477438) (lf 761947) (lf 761947)) (node (lf 3490121) (lf 7969786164642314584102) (lf 3490121) (lf 3490121)) (lf 136347495612440)))) (node (node (node (node (lf 1597579) (lf 1116978477548240924) (lf 1597579) (lf 1597579)) (node (lf 105015777091751) (lf 15435907174) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690018337) (lf 7674521151578461880332) (lf 53332690018337) (lf 53332690018337)) (node (lf 3408225) (lf 7674728333653995716650) (lf 3408225) (lf 3408225))) (node (node (lf 14161240211) (lf 9371981903129110954012) (lf 14161240211) (lf 14161240211)) (node (lf 1144019871287656622) (lf 1144016568390074426) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 109412288176132714901618730) (lf 7969741118750436147220) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 9328869400)) (node (node (lf 53328528777241) (lf 139646433312808) (lf 53328528777241) (lf 53328528777241)) (node (lf 14027399367) (lf 1144030862041071700) (lf 14027399367) (lf 14027399367)) (node (lf 8523800679) (lf 7674728322658879438870) (lf 8523800679) (lf 8523800679)) (lf 100064618528822)) (node (node (lf 59926403964941) (lf 125356540198966) (lf 59926403964941) (lf 59926403964941)) (node (lf 52232641372183) (lf 137998775877654) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227913) (lf 891817184522125344) (lf 3227913) (lf 3227913)) (lf 12482723864))) (node (node (node (lf 13221666949) (lf 10469851164) (lf 13221666949) (lf 13221666949)) (node (lf 9076653868811560468630) (lf 8412616117599299239990) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789635) (lf 7969732107153134878732) (lf 15369789635) (lf 15369789635)) (node (lf 3441003) (lf 936853188446388286) (lf 3441003) (lf 3441003))) (node (node (lf 10134634630) (lf 704552) (lf 10134634630) (lf 10134634630)) (node (lf 5033746499) (lf 1008911876090413120) (lf 5033746499) (lf 5033746499)) (node (lf 17114718383) (lf 891794096388620308) (lf 17114718383) (lf 17114718383)) (lf 85771235967004)) (node (node (lf 15235113123) (lf 7822239236948668891180) (lf 15235113123) (lf 15235113123)) (node (lf 5436383245) (lf 123152416637014) (lf 5436383245) (lf 5436383245)) (node (lf 1693419988264583256) (lf 972862187813208090) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1008916276754251848)) (node (node (lf 6936768500368374268044) (lf 116561118134336) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 66526963769429) (lf 1130507970409906202) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162411) (lf 6272640672762163413028) (lf 3162411) (lf 3162411)) (lf 1144014369366392856))) (node (node (node (lf 1206988891270258692) (lf 900805693421453340) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 105015911276699) (lf 8412724203990356328502) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074083391570215076) (lf 5682272796012252938260) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506553) (lf 972888582535184458) (lf 3506553) (lf 3506553))) (node (node (lf 102264984453258) (lf 900825483422728232) (lf 102264984453258) (lf 102264984453258)) (node (lf 6778691653) (lf 9372062987713613070400) (lf 6778691653) (lf 6778691653)) (node (lf 974899) (lf 909809593067241494) (lf 974899) (lf 974899)) (lf 837764098019508268)) (node (node (lf 56627600613411) (lf 900814490588217388) (lf 56627600613411) (lf 56627600613411)) (node (lf 14027399313) (lf 126450951569498) (lf 14027399313) (lf 14027399313)) (node (lf 1711434936395595868) (lf 101165405290522) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 136348502523990)) (node (node (lf 1450033) (lf 136352864600136) (lf 1450033) (lf 1450033)) (node (lf 136354006204616) (lf 134702523777060) (lf 136354006204616) (lf 136354006204616)) (node (lf 3506491) (lf 101166076379172) (lf 3506491) (lf 3506491)) (lf 109958276907032))) (node (node (node (lf 1695919) (lf 85769021210652) (lf 1695919) (lf 1695919)) (node (lf 4362592315) (lf 9371846811632964010042) (lf 4362592315) (lf 4362592315)) (node (lf 1892581) (lf 792714901499150356) (lf 1892581) (lf 1892581)) (node (lf 3506559) (lf 7969930296323065118788) (lf 3506559) (lf 3506559))) (node (node (lf 990895282651873428) (lf 123151745466408) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 8486430125394151096454) (lf 8412724213885960978504) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056371) (lf 747680007824130070) (lf 2056371) (lf 2056371)) (lf 1106010)) (node (node (lf 1400875) (lf 1116987273641672748) (lf 1400875) (lf 1400875)) (node (lf 119311307530389) (lf 9372063007504822370404) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204511772910) (lf 91265773649952) (lf 140204511772910) (lf 140204511772910)) (lf 85767946993688)) (node (node (lf 12550856883) (lf 17046683734) (lf 12550856883) (lf 12550856883)) (node (lf 6510321693) (lf 138001460740158) (lf 6510321693) (lf 6510321693)) (node (lf 3375445) (lf 909828290939273254) (lf 3375445) (lf 3375445)) (lf 1035951066443415576))))))
set_option maxRecDepth 524288 in
private def p27787 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a427d84f30b922ec423e85f111b622bc7a68561000616241878bc48b932e9c2ab8f74824f037c09345ad8c8616b206fc0df0b92042408b8bd68b932e7c0868bae824f2ffc5d38f530aae15645db8bbb02f2172402b8f3b03aa06540cb829d0542049c7a245c99ea62e9c2ab85590b923dcc5dc4bbd8aae15640ec82a1043e3d4c5de4bff974e3d4c27f84f30aae15640e7829d05420ac47ac823a83cb065c0f24bc788ea05ba5d3cf53178e2e9c08b8bfe8b933d4c2e44bc79ea62f1a2f7c5ef0b352f1e08a8119175e037c5e34f4382f23d0a7bac5591ee70774150820b053a0a8c0f44649808e0c7c3244f4380fe01e42ac81950322049c0cb8f429ee307d40404f6f80820baa7b6c0d50d092f2602c83308b6b14a42da4bc3868e3d3a0f4c17903d23cd2196c059069e0cb2324c479060517260348bc3179107a62e481e88b7719ac32484ea8b4f017c2d385ba919f0a044674f6b807a02b27b2c177005e01327aec1f305713cde0cb81f897b3015c5ec4f21826207125dfc08f1e6d2ed619183de976700e40d7813102a1237609788dc973b14e412440bd808a02f25c8c53904992e3e2cf85a4971709440c147c387e60dac20783ea8b7b103c5b6417d8c3605f42de865c8c3714247ae454d83c20aaa034c0690a9a1ec22edc66b0bb51536790809101be2e445c580cd173d01a62a688c90aca01a45dd8bb302f22ef45db821f044a2efc15c8b9d018e186a034c069173a2ecc06387b080d33d945c7808f119215942b187c3176e05dc5da803d015a0404029808300d13da62a4824c8f8715341128bbc8c37155c2ac87c28b87170c2d3c61b0b4d3d9e04181b503f1203e32c85e68f87203c3e182810f9d3d963d880cd176501a60da80689ec707340b64f618a7a3d7e2af86570cd619a22dec6450b7915362a68f5f0aae268c1438a269e7f011479f453f8a120da41e383f50a7d16562ca86068a9b15347afc559136d15362a689a29ebb145c29e4f578cf2184e33586128a9b3d742a68f5f1e1a3d5c33c4f5f940e105c4fd4f578cd6176c7ab4f5d8aae289a32cc65b0cb12e9e5df80df174d3d6e1ae84349eb3037c5de460f8c1e189433f46018cd618022bec521082615f27abc1fd050e09525c8c0c7018a2e4233ac6770cea3c5a5e1cbb9092a2f0a7aac34b01013cde0228f369ea7044c0838bd68b7f198c2df45b98ca616e27a8c2210181167e329859e818301140604ebd82f23af22ecc6770bb13d3e02c832c9e97014c0344ebd805a01322d1c6650b4517c65db8bc308ca3b645e045b589d6157c75e86468b3316642be45918a12166478b4589868e3d2a001c5b50b7616242c8859b0be2000c0284f4d825a05927a5c0530659037e02a80de9e93017c0f185a30cca172a2e7c5910b9d000e00182f89e8f12dc49a48dd83b2011c10f816c91b715642ab818111ba12dc46d4f4584160a8c7a1406780a6019a79ecf3d0b693d0e0f185c902c53d0633185b48ac315942b08559038a072402b81d517b304c40ca45ef8cc617ba06dc05501b52ec65d88bd89e7f023c05e4f3d8cc6166a2d4c6650b513cee2ac815b80ae056a79cc6790c7b19ac31e4f37844202f206fc55901bd056e0ea819082a7054c007815a97631564083810917922ec402a80de9e6b04b40b140df812e037a799c07305413cc61c580b29e5f011c0ec812f02dd3cb628b857b1e573ac429d4f2980920b041804f27802200940a84f258a3e3c8e2bd85998cea1664333c6670abd3c862ac8f1f80aa037a759c5171d65175e25c85808b2f165c2eb413b827204ec283453f86ee181c29f85958b2a197a78ec5130ae53c6e1ff811f08493c6628c853a9e2f145c78345938cb2164c2f382a69e2b149417b83a09e2714bc28782410a953c4631185950bd20aa2787cecb004d3c36291857c9e17178c2e8c6770ba13c2621186010cd6187a783c54f0af93c1605d82128c97192c27546038cb6180a781c5570a561602780c2b109ae15b42a484348bbf186431285de9dff17fc308c6770c213bf630886770ca917562c985d50425182633b86089df715641328267040a063a77cc4470a0d07de0fb81ef01013bde2618572888f008401184469deb14a41da8ef381760e8a778c2750ae53bbe0ea818c9ddb074c0c74eeb8a763ba62118ee78cb2196c3104ee58a1a0eac1b383749dc7003401182e89dc300fc1784133826604c47694edf84ca3b4c02b813103aa063a0d6c131035a063276ec28b04c93b6e04980ac9db301641a682c906613b5e04780ac9dab02b401081568b9316d433185c884d3156413782689da715641344ed18aae11de139857285fb012417e446f88de11dc2834ecf8a16114c766c55f0c56196c3364ecb826604d42834ec980920d3417e4ec78a1e14ac2a54ec58abe0a9c334866b0bc93b0e28e83cd0a7d3b061fb8553065612941f48ebf8abe184475ec6770ccd3aee0eb81909d73142429e844d1d6f195c314c66b0c513ad62a983f706560fba759c53d0af63ac632a8eaf8cee19d2756c5090a360eec29f409f813e0362755c50907921502754c5090a3a14fa753c36d06de009a752c55503fa09f41294175826e074c0ba4ea387e6154c207836b07d13a761d883571d393a8675083b3076e2aa2750caa507922afa74fcac515a60ec4558453b8a1214ea74ec2f70631) (ReplayFast.packedGroup 6 0xa627d9c49b1f6309ec0bf82629f5f136c2bc4fad853a097c7764fab81063d2a7d4c28903fe098a758c2871d523ac47834fa782c237e27d2c43708993e8e31986269f43188c33f4f9f880e15ca05bc407071d02c605b800d01613e760ea829e85930b2417f4f9b8c4a18fa7ccc4af0ae53e5e28782f184ee12c42b942e785ce00441784f958c0e19b27c9c5fb06853e462088f8f87e610927c6c6010c52112c27283749f170b8c1cb4f8985b2180c1ba4f878ca2190424e4f85874e10b27c1c27b04c93e0631d85f89eff18042098f7d8c3e108a7bdcee70a753de620883ec9eef181c32f853a9eeb180c1bb4f738a2e14ea7b8c441087e009a7b3c1ed1ee13d8e13785729eb33d142c24cad87ea32b27a2c4bf097a02041b084309e7b12fc0404eb3901e0aa2750c3a70a7536de32086509b0b17ec30b4d6983e6135a6b0c6590c7d35667af853a9a7b1f0c66fc6150cb214ea665c439093932b61b483ee990f075413082a098f300340a8464788d218e432345ef8076019a17cc03d02ad014617c85ef00a131ae074805e977f14440ab4bbd88120412338c30d062238ba337c03b1e95013e027866f1a7a03340638d5918f2332c5df810b1ac119be338804f0cde19cc750466f995a321c6358bbd0cdd32b664382b10cdd321e65680cd1b2931ae6438cdf019a31aa643c0c5018e321a0dbc1b70ae5359e20585729acb14cc2bf42cd859a0b2c2834d4f86920bfa6a3c0b3185b102c080423d8c6e18541f4404f809e08f2321c4bd0afd16b61b483e8847b353c0838d84830f04a47b28f3d02c5013e2d68671025a08f46b28d67185a00ac6b481771a8e356469e84d50c86013c2cd85bf030e093c7a28109199535a6015804d0b3635640e782b11d65359e6b281cf1ace05dc6a38d5905623d9a6b3cd651ab2073c1588f671a8e3d94759859a9acb041c0898db6847b19bc11e8d608c8735a4183830f0626359c3218d649ea700840564f4d856615ca7a4c4d10ae513ae275859704253d160e782b104420a62750c1071d413bb614e829f04e23bb2337c1110cdd190e02086429e87134c2b94f2d80fe0d8a786c03700cd2ee6041803917713bbe14f8eed83fe3b4a764c2770962071a5dcc1b51e9506160958185177205225e0c02b178119c676486709dbf0d2417e4edd88e60c1276dc34906c506f62678572837706f40dd85729dab12240a94ec98b5a05e44644d4b804a0baa5ebc50f0ae516b65eb8d4a8387070c14c4007814a16b40034ebb802e0542759c12d1e8216fc0b181870416093c14c4ea1821e337a74fc03900cd070e0ee857e837f070c2b781be9b433b342284159804205626c6c45d05d935ee18383629aa700e45ffc08500cd2f5e0838d7a978f02147a54bc5806e01b25e0c05f0b8606125dec22104852eee2af82c78bd60aa2162c2c7058a141a5dcc5b30b812ede336862308452ec601a81a11e9119de1a085fd0cd919ce04780be8b930c1c2e446719aa6041c6c6466f820e368211ec10b1a7908d611a84f9047916662a785988b23153c2c8466b8a9e3aca334c03d1da919962ac8ede8cc73a8474f465b807a0542329c54f1e59192e2a78f0c8c8b156476e449f8aa2127a24ec5510939126e2a8849a8933154424c43ed8aa60fb21f4c55307d1113e285844e88a3142c22843798a1a0de21bbc50d06ed14f6284853c8af3153c2bc42538aaa094a1f7c55307dd0fae2a983ea84af155412b42558aaa09522a0c5090a810dd628683748af7153c2bd44538a16114a225c50b08951136285844c8c6f196c325462b8cb618da306c65b0c19189632d862a8bdb19ac33445c58cd617122c6c6530b1916ce32985b28b57194c2d545878cc6161a2f5c5ed0bd517862f685e08b8f17b42e346238c4a188a30cc6250c31181e31286068bfb18942fe45f78c4a17da320c6450c8118e632286388bf719142fd45f58c8a17d2316c6450c59163e33b858e8c7719dc31d46338cee18ca2c5c6650b1516c633285b08abf19cc2af466d8ce2157a334c6690abd1946337855e8c9f19b42af44eb8ca213aa326c64f09d5191e32684ea8b1f191c27540078b1e001a2c6c58d000d162e2c580068b0f161c0034649869219225d7c0471ec51f0e2a987c28afb153c2be45d78aae175a5d3c0571dd92e7e02b8eee92df00f476d41ad80ae06b2036c05300d905b6023816c865f01641974171808e05c20b7c04702dd05ce0238172832b015c0ca418d80ae06320c7c057031d064602b81908327015c0c945858aae16122c0c5570b0109962ac82648aff155c2bf45838aae160a1c8c51307210bfe02482fe80cb014c032406b80a601aa05fc045017d117e288845e872f144c1cb43938a260e4a1c7c513071d0e5628983948a97143c2a5426b8ab209aa133c55904cd098e2ac8262813f015404f40d980aa036206ec05501b90c0602483008607012418148db85923b220bac04702e922be21f82d281fb09cc0e040fb81fa15c407d4643858217c622e82ea860b012418245c98a920f822d3c41312dd162679a819b0b4d158609784f383b6011c5e3433180ae3aea093c36b1d81037e040801b017d01a606f8ba7177a037c093805917fe2e9c7a985570ab22edc5dd80691772075414e82a1032a0a8c10580251e860cc2034cbff1ea62eec5db8179024e3b645e08329174e)) (q (ReplayFast.packedGroup 6 0x2405943258a920c9403e807106c63992722c0c71b35322e06280c7191532ce68b80c519650c962a483251cc9381e0248e589c0317ac3404c6d818e03346364dff8ae6102c1744dfb84f63c0a372c28b04da0ae2359c6b30d191b6e37286da9bdb011c022829303fe08fa6afc6a50d2a0bdc34d4d4d82f205dc6e64d4982f21a1a681c1791c4d3406004801702ad3326244815698bf01f403883628007000c0b24c479e160aa2621c5010a0a0502616c1ff0ee709bc132476b88160e3a3b2c0110032007c0128ea707251d761a882fe8eb714cc2c0475785a2141a3a9c09b01791d2e172803d08bd1cbe091872d9d661502392c27702022ef4391c0911e3d1c66328864109311c4632086168e0f02fc11f46ed84da3ea2373c7ad1076028c4f446b38d66028c37c46e58e0e051436240df808a037a371c6570c52112a370c55904da15ca36fc4b90a6215fa358c4a90d611b7616e86bf8872112a35dc40908611ad6299828f0b051ac616d844a8d5b10dc254844b068217f431743458ca217ec1a2468b87e610441f445dd807601b22afcded1bfe1254703419f9842013e35a804f0dbe1c647fe8077001600740b686c9033e0584397847f0e5a05540a28ceb00aa043c6a2419f8dbe0164029800b00ae00746f68c431bfe066c0ce8df31b8213540aa845d1c020ccc6fd404f8d6a3ff4376804f0e1a067c2af86e30d16152c2ee86e68d171ac4029801b001601541e980af0dc21a2c05180bb18bd177603c80770a5a14ac37284c105421ba425b82871c89157e35a870d1ffa157c35d86bf0302015c34280bb1a01157e35a855f0d6a1ab42ee81810ed51ab613d8ff70d3f14ac2c145dd83fa01dc02b82530bba180c70c82a10a56152c3ab83d30e9e1a7c20180a320011a8e13d85d78a62175a027c04f033f067c38a45e18342311a128c14508a5013e128804f0bc21554371875b0e961c4480186a306d21d5a351c3fb0a1a014c02a866d0c0e03ec05083768bc309d402980551859013e02782510d6a1aec02a87230ead013e12886b50bc21a8c3ab86dd00b2015402b804f07ce014c61386e300ba1aea351c7570dc6015c02a81810d7603546a645e18d5a102c35a82510d461782323c1610c8d1ab613a82510d46143c03485730d6a01dc26184d10afe0a8415a46a38a561d5c3ad84110ec9094635a86a304ea0944356872484a31a8c13a86b50dda0944356c52b0a9615fc142850f00d2102c77b42518d6a3ff403b82a100ae01546af8e43050e094435680bb1a051c96392876708261dba392c40f082e1dca351c6ed0d6a3ff402a87250d4602ec0898cc88d471a7c20786a28e4b01546af87251eda1a7a392c0bb1a2d1c8e06a8d5e8e43132c2bf46dd80ee00740b646b78412141a347cfc1084917862a58285891e0f6a0cfc6b50dba0a14347819f0bc21ada380c6570a751786391855f81aa014c02a805d184d067e7fe86b50dba0a1434787210e02142403b805300ae007402a83f901aa07f42aa8d4d184e33240cf855f0bc20954106816d1a911c8635e87210a3a14242aa83f71ec1193632686998c0e0dd2347c70d0e090a1636e8069050a1bb434c85090aaa1a3c35e868507e63b0c32b85ed0e43129c35f468f8a12155438083f30e4217b432b8ec30d1d1c86205827509423c7234cc6ed0d320fec1f9874e8d33106c2aa8699077e1c8234cc699094e1d4a390c5090aaa3aa432b87110bd9176616f8374850b1b74284855507fe0a1439286670c221c8c06a87c30e410a1636e851d07fe14242aa87110bda195c29d83b30eba07f41ff82850bb13fee7f985ec98e7320463980e518253096029800b00ae00740ab81c698470f441c74c2184e6014c02b81f31ff51c3613a805300aa1c323a8c43908991ad635a82488e3b014c02b805501aa01746108c250332308a386c40902011a6628486990e3a1d447af8ec28d6b1ad413a8d408def0cac24c46f186560fa2363c36906ed1ad603b801d02da3ff435a86ed0d1e1bc4363870101aa1bdc05d86fc8def0154663816100961c3424386f698bf317c60780e518c13c162948f04a0070f0434e500186ce0ebc1bb4d4787fa193a6a1c32b09393506029801b001601546a380fa9843014c02b8055184235040cd8d429fff002c00e81509ffb006c05e4ffb896207127fcc6510c5a112a7fbc76f050e1c8a7fac00b003a055a6dbcdb709353fce36e8711894e1c422ecc5550bb13fc62088ec08bab175433d4fef8426165e2cb86609fdb197c7544725894e1c927f5c41107d53fa631b867a9eeb3dd43274f959f2a0dd27f3c571057930e60738c389fcb074c09b816e9fc707347ee48e791ee0b6c4734f258a9e129c25b8f248bb3129c0c086670bb2094a09fc13d027e141a7f0c507027e3b4a7efcea30766103c309861f08493f76097816e9fb72f1c13b80668b0f04a42c34fd9810606a47a54fd784c203727eac51f0af53f4e72683131cc53f461a883028ceb19d432a4fcf9d6e14f2228c43908a13efe7df808100aa3b4a7e6c5091f973d7c7544fc99ac2126a7e3cf5707d5085e121854a841f083c26f82169f8b0c5c1898d209f8700f40594b8f971e017a7e0c6230cd93efe02b81d501013ef62588f4a813b027478f4fbb833604b40c14fb988863ede29a8506869b025c05e42c9869a0b227dac26103aa) (ReplayFast.packedGroup 6 0x37f464e8cf71c1a2fa42a486cf1af2031c0de85490d9e011c0248be90ade40cc32d8d3b1e621a246e18c45034237d2018c5c900621a8405a80510d9606cc343842b021a01a403d8049002a002400b8c851b262f4c2a4865b0ae635c48198177015a34ec79880e104e2403c61b8d8b031a082c2c48d828d0f01f40d980711af506ce36585c906261a8403481b3016a012472a8cbb180a196c6f281770d0d1b3e00a8009071202bc20483e28d0f01140248d270d0e031c6d6465b8a92005400480170166093432d838908ed1b2e36585c9062606cc02484cf20411b2e05a83070a92133c2b6843107c1172635081b3016a0c1c0248e470d9617240248e470a9232d41ef838908611b2e0d986a10092011468e80b51b4a031c1aa8e47074e0c642a485f50d5219742a046a1861e0c3403481b3016a014418380450d42382c367854907be0e24365869b073e40a468f46cb80a206cc18680450d96043466d46cb80961b2c02846cf861a06cc0288045022e3432350c045022e319a0d9c3070032002417581b3060e11fc6af804b0da61b3a0dbc07b00e23d340db81f8836701240d987491976012402286a118d11d263b880b48d07060475241b3836602d418386af0ee210ac024806905da40342b98071008a006400a800918d232140638fdb05d2305c1e990311d2e1a0c06e805d04de1a22210c27101b106ce183801900120ba405a8051009201141c58cab18ca0e7c640804518ca031c34d40b583660c1c00c801500121084204840705d2317c05a8748996f146c29d4c9585b216562ca837498bf005400480b500920c4418a8cb488431abc2104749809232f41868cb6884f04842144421836601440248017084e317c64a90170e923a3c6d78313084232e473d4749860e01240228fa9062a0c5c73c8d27071a0e643a44c958622011c0228017061a0c3c73f8e111a62409c1cf8de902ee1b3a62fc0150012102420380ae836701440d98f490092011464a901719860c5c6938e330732317a661c049008a34a40848dae992b0114188830f022e34c262fc1790d9d1abe1838c5e836706cc26a84278092109c65e83171975109e188830f198506ce0288017084e3d24742842d0366011c02286af06220c3c69890150d970e7c36746af856601ec0388049202e32540bb81f90d9e1b2c368827707621aba7a4c30700fa01c421783629d0b012473ece7d06220c3c7314e7d9cae0c5c72a4427860e012421382ed09aa3014645c30f061a0c4473f4c05980a0c4c600442780d23d22028c3071916109c73e830d062201448128e8480a30144213842ea06700540048277015906ce0d9865a9cfb01446458427060e01247488315206639f281bc6750c3540d613780dc8b9716c42e54d3b80e2002469d42ed80320024289851105d940ce2179025803200241c682e89c1700540048e0a9e6301ec0388015001207e4034902f1c17144c0594ded8a6637b2363c3f50d8d109e213830d009201146d4cd2b1b62031c34644279916109c346477187163c2a3acc01900120ba2213c01500123cc40228d23018e36a2028c051084d19c60bb8dda884f1d642138c8b061e0c443b8830d061e011c73f8e0b09aa40cc338475980a240d4183807d00e201243ac8e7b0626409281ac427206a322a3b8c047002e409c80a86d08eb3109c1428771076e1d6281ac30700fa01c41b1801900120ba41c590170092005c65cd0271972325280bc049008e383c65fc3171c1932566f383171bc91a8664280c700921a840238c9d060e006400482eb08ba405c64a4c8b8092322c65f5031809231dc64280fb2062305a819c1790da132e60bb86d099170c1c186804518e232e4645801900120bac23f8d5ea063039434144278836109a817c015001215cc13a80aca05b10e4251844ca05713442b982b3049940a600a8009037a02b474bc2750499109e0288357060e109c188807d00e20d8c74b502788ba0be280ad01502ee05ec70884d51bed40566e28de902f213546e84427850a40541ab82850092011c7478e0f09aa38d40bc86d70092011469485410cbe188c0848426a04b0d8c7474d35821234d2811cd0d018e3642810ce55203f0c347254d8d803200246c64d3b81ee0192680c45d1a0130ae6158d3b01ce30da615c0e901c630aa80ec5111f31406e024804519ba031464250198a2e15e280bc1770d0d40561e483b10ebd404e1408f16a02301f400c8bc8a01f09d4123500d80320024805c45905d50146183828507c100161fd842480030014000805084a312ac1284e0784e607cc15e46a180920c3c1898cb4864b011478e4285850a1a842a4832507aa381c37a500987e61662703c30f1c0d0a1614286a0a00b0c3c1898e469ffb055c664c4b30ae51a8680486a1200a332424786949993002400b8ff702ee33247fe50098d420c94024830f1d21401e1b38374a00b123c3664ce78736339a801cdc302f637d27d4cfa90e7e0eac3ac4fa987520ef439d46af8d5e04846d743258d1a12241928009002e055c7d486a11ffa05dc3624ffd808a33c40638d728d43123c3504fa99fee3ea437d4ff7808e011467e80c71af93ea61da87028d431a847d4875907961cea7d4c3b507721cfa350c6a10d2a0ec434d4f6d82f205dc6e846d385ee1b4a78ecf1d018e03346324f1d9902031466b4f0b802a))) (q (q (ReplayFast.packedGroup 6 0x146c3b84e978c263df274ac023002202ca742c17f1845332e2518cca9c670dac58d4e0d8c0e18ba66fccdf1ae1330e661867a9bfb0eb41e18af09beb0efc1e18b029b87025c06c4da5877e356265cc54f1971367e5c28b630a9e360a6c6c5170b8218fa6c5c6570a812cfe333861107d2105c59f4d839d7e35c26bdc41705ee3a5258bc41108262c5a6bcc43b193935c61b4868a9a3f0da434585171a3d357e1d589f49a9314ac3214d3b86d234ec6564d3f940e28445128a2706d20efc3458d3b9dfe0dd2682c4391a0a112a68ecd1d0c85349e5b38b83162a2d3417b840f1d212b5e7c686568c8f14344628a03143a285c4cf83690876147c25b864695732b4455c8adb159a2b5c6348cad1dfa3c6229fc0a30a7d348e00881569a3f3bf429e4d1d89da15ca68dc34f09ad34260f881c89a0b3e6c24e46758cea14ea680c2f708cd127e21d84b7093d33ee31b863f093933ce098845e99df3dcc672c53b19c3146c4ff4cdb87ae10b266ccf7706e9333e78e87b2999b3acc7544cc5829e117a661c6590c3532ee284850d13dd32e62f686570c3532d678e87db07561fc264ec5511f0d31b601686f498d7358478c4c69877a0efc5884c678a2e3ae2632c41313f5317e4f489ed188b142c6114c39877a0ea44e94c3782461de2617c3b30fc92a5e54884b7152d308e2a884a308723e1a60fc54f183b145c6ac4c059ebe15025f4ca1b094628925e9c5550aa226da5d8cf731d52269a5d4c24517f12e9e1de83bf13bd2e3e2a78551144d1dc61d98d588eb30efc1e087b28e9304842dc472f80d240ba392c4090e491b8e1e6872e8dbb148c75846ad85b61ab217ac4a305e91b4e25186dc8da302147de46cf87e63de2335c5090cd5086e2038c22827304e410d445189461142365c097017d1abe141864a8d4302147ed464584da1912344c5091d8502d623880b4835b07540d6468785860e522f8c465000117261e8842c8b83196429e45b783fe08da2d8c3d30a95168e66f8ea28b3b0a3c3ad459b828a12ac7d2458d839a05ca2c5c021001a055a10dc21b02e1162609781708b0f358429d442b8a0a08ea001c08500d50006000800285eb0b7c22842f18b1630e469f42ed880e0e420f2c5250a3614845c1404d9da6069c332402b805601320dbc445004d063628b85c8830f11cc3ae4183826e2e9a026cb8f0099059680181790b11058e14e8d650531042e40a8823028a20ea079c40905e102d627a84ef09f6140409d81cd02dd022e2d885b680fb0ebc1da83bb16510196254844a8063146421b86e30a7900b603e8071008a0c1c032858d005a0c441878d3106c600b42c68065060e0114188830d1a4202d4217402d8b1a0194085802d00d20c1c03e807100320024186816306c617042f8402d8306042c2c68065006215c42b5856f008a01a40508047005a0c3c35785f119f63404677817719c231b47b2859b0b3a168c0458d05036e063460f819718d5022e7a08045008e33ec094816505ea022c60f80f3199a02342c3408b81d2022a085c58d0306019401883070d0e0c340858163085601a40de4163808a0bb45d4410b861a00b4183807b008e01140b180cd020e042c0868d23199e346c67f84d51a02096c15682991a1233cc1058179030d058e0228069008e005466d8cd319ca07942a484d51a02044c08c8c1d19aa33446628cd902f2096c06e80e102c51a1e18380650b1a17c405a8045030600c4050830f0a923384636858d00ca011418783070be20bb403481830d0e40ac68246878b1a0114032830f008e352467d45f1808a0c341878d1e8b9f0fd41b483748b43195c1fa83690b41172679585788b830ba4175838708b215ca2dfc5930a8116e67e084288b53088c10c850684b310ac2b941ad84b206b22d2c15108bd079617681e48b4318041ba459f86e2141a2c6c031018a1a322c5c0e901c630ba16bc4f70a0a08fa127c0690ae50796806807d00e200241b18fdb016a15ca0d9cd99021234520c1c0450306335c0868d168307042408b8d9a82c704a45d8808b054616942dc81630416091a045c1a100bd01960188049008e17246c98d7900ca362c04580a5037206d46b8817700e20024033804917a601a4183807d036e10241b186d106ae36b2052c07100123d2a045c049008a337404580471af2028480d802d060e00640048c37030607942d2805f032e06cc6b88f65025216742c585a905ae02946d2837305d107960c18049008a337404580471af2028480d802d060e167c2d58f65014a35c41b98d8d09aa36941898dac830701240228cdd0116028480d802d01c230ac0c181151b3d060e00a80dd049e01ec038804905623f5c6c18f37008e01246bc812d060e006400481830b82167c2c68f651ae20b5c2f88da480cb00c402480450b9233740238d790142406c00a8ebd0b3616fc08a8d9f0d0e03840328c3718563f5c06e8d83049e3eea032c0310b92012434380e10142406c0238d791d7a16842e7817900e200240f280648d0f01240228cdd0116028480d80471af23af42ce85a9005a0c1c05283730eb20b646d2465b850240da079c071002a0024079903500c91726024804502120434695458982ee373a0d9c0091d75063603d80711e9a07e205ac0190012101c17440518a020e52018c0b5060e0124023804500d21a842e483130062) (ReplayFast.packedGroup 6 0x3a665068a0313b2285c2088357096e3a6266fca15143a288c35689e08207337c0818efda11234162888bc304de3cdc2048f4f065e01fc1a78d1b00460b441618d691dde069c22f4419904e41fc44341038832337c1bc83291e9e0cbc03a8347004600447a5907d211e34141fa81029a0b24e483f8a1a820734141388409085a02cc1d381031ee6034c77e4d058aa2413c4114b7f8c4a179a20cc40116fe337c1bc826f06523d3c19784a500fe0d1c1a780231ad23414204842d074e106450d8a091f0b0da482e441988323e12682c4a51dde05fc682441986d23dcc32b861308320fa27c2ca03106e10e42048f8520352dfe2008cdf1e9e0d1c252909920762dfa84cc4a50aa214342f686570a8241c61d3843296f312942a8850d16f219b40bf86191dde32b40698eed04cd409e81f8b5c9e4b129c336449f88760da42a8850d0c2618f42dd8cad1e4a127a744c0d302fe3b4a2bcc4b70a3e15e2741c4b705b20d5c7414cdfa132337c1948f4f065e0d3c161847f0916409c5048a1320ce277c20882d91d11409e2009027077e347c7b98a050cae12948385099a132337a84dc3691f2942668468a0b145228541b483bf08fe122c51189e10b2b0b642ca8f189f1b0b7c7c64b3d882e2cf284bc3690872145c2a8850d1ae2104430a86170c3218dc320867f03f6332c7d88f16a12b051475c50939406347c50650919d4627fa82ec2df1b074174302837499bf337c194908b0802423c1b484a50aa214348488d8320fe24c2848cff11419423e501907f125d422e194907da0fa24ea81ccd1b1e9d408613d81fb04c5337e845826f0652100466f8a1b1412284c1b487592071337e1378cdf141a28041b490252071337e1df9021077e145c66f8a02a11b0fd41fd8b56a11709bc1948a1d141628a450a83f506d20efc81cc4a305be0dd4302862d0bf6190417a83431996050c02d817f038d0de681c8379211340bc1975087a08e3d3a81cc0e104de3d3c197807f068e0d3c01182d1058635a4777837908be191e0d38d1a86f3191c1948a270a9e100c2868a0714320da425482df0c9e199c32886030c2217ec1bc8cad01ce0d0a792c17f210d254e253895296f331146bc8b789763028c3da46478c8e100c07080591e9e0cbc03f8347069e008c06c8bb104da35a477d902f1e492ec607084030a1a3d3c823832f00463d3c03f832904de3bbc0bf90391af2122423f8a208c8f191c5d8508781a642160fd8ed28c8f09b42a8840301c23b647a7832f00fe0d1c1a7802500460b446b4818f01b2129481786ed1da605b40fd84f908fa40ec3234bb19762128c201903a9ddf03647775057a08a28146b88a0e976314341978bb1205e415a5d8c0e1065e008c25280d9080609bc19782c305a23d3c03f85510a1a0ca43278659210a11fc22f848b210e0a7c1338bb102fe0f0c6bc89daa10f09bc0ff804d1a3542162869057940628741b48ec1082e27da777ceef04cd414621c850b080a14e482b864f0c4a414282cd0591271420e0bf8ccaa10307fc37682890a5e09040c18236a0ff10042a8904ca0fb154450e8401209941ee6b08498a0f3058446450778876283a83ac4370a323ae2814cea92051340621d84b71a0141ce0a288bca0e318f4822506f824616e2836c535047541ae1d683c315d93e562868f948b0f05fc2c38ccaa0d3143c3705067945212dc5105065824204743d54f479e8e24ea831c4b7141d4186295857ea0bf149c2858f60a09340bc824505d8c5a1afa82dc5190a79416649980311269415e2a884a513d632ec8255055896a135a829c03900d94146358848513a1413e41d904d85be1294286866d0c9e308c2fe86250686067417a4757859e1d5a825c6510c82411266dc35d19b541268238bc8a05f0094008902ea08f01fc03a9032a08b10ec25b84989e4b09ec252850d1e4a0b7c8214f25943a286c4998f250906285a821c4390aa23fe2820c05d068540fe21c84a50aa214343278625207b0b7c032503b85be10e42a8850d1ff140e66118fdb0906286a81ac26d03fe0a241324985895212b44c2503383f2346a818c4ad183d40be16882c30b4940ae22f848b05d11c6e016871a90e3100420283fd10e12eee0908bbaa0533c644d050278aa214345098a150a2e12946ac9025875a27d2810c43920370b7c80bc0651d6e3dca38cc4b70e3132d61df8cb4a02b15dc1534da58a2e369268dc3471a351ab61ab86ac9f7b0d1c5e4403185be00c262fcc5f1f7a14347ed8c45143e0b7c807c4a90061403614990038a66160a7edca19142e35e62528d789faf0b7c8034d0590760b7c6824fc18ab207fc7dc4fbd943631145124681918e233446484b71fa90b1e16386809ddf03647774efd9dfa32b27ddc4a30bd93ea606983ec9f0f27944f489bf132e279c4f789ed13e2104425182830b213b0e1418ec29ef7154421c84a31ef33b342264f658946307a38cc5510872128c38c4f63899215fa7a4c6131d453d0602c8ea7071e0e4416180a9004d3cde2ac8f629af712dc6bd4f31882e0fa2795c40f0d1d3bfe2908ec3882e166275fc7b50d12269a343c059004e02b43434ac38cae184c5614ebd82421e12566cf7b08492b0e5668ea315853aee2098b369d6318fc31286be9d4b14242858a1a999b00b43a34743805a1d0a2efc2831999095e2ef82568ee3)) (q (ReplayFast.packedGroup 6 0xe3c1d38d3f8a12356268ec27b04cd3416777856f206518ae2908439096e411417b863f0c56119a679c93b0a123dec0a288cc999f3adc29d4cb5807e0baa64acd8d208931ae2848c1c98d3051446149538946254a62fc40507fa22522efc2831d52177c32a841d1d5e192a428c3fd080a214244bc3fd080a225a62dc63f0c5611a25bec3fd080a20e25bcc405107519ee20886150cf61b3c5b5cf1701a63e0a081c4af205d00c6018810313d92d9625b90451e723f52081cf4f020635242418031065212944f289f113d6278c20b804c865b143c2ac81ff0a5e141a081c1030b460cb22cac595031d2d4e4f289f11256279c4f584a716a5168e2578f4f065e0d1c1a78d69205d0cb6081832d00620ca47a783470b452d4e208804c8b4715444f289ef13e227a4252851720a220cc35d89e70b46278a59fc4b11ad1164e2c9853c95b73ba47b94ab983fe09aa38cc4a31f9e1afa2d1c3b30b4505f61b58b1c820700c44f7817d02061c645b589e88e3300c480689970dbe27ac4f284a30aa20fdc82f410382fa00c408189e9095e341448545e7894631ac8224103887200c44f8817d178627bc65d89e506523d3c197807f059e0fdc38c89eb0bce040c20b89e28bcf3f042b48485085a27441d382db202d05f601889ef13ca0ca44f3817d0dbe27ac82d86570c263a8c4f1417d806227944f389f1082205f419484a508fe01344f5417d8062279c4f289f1082227bc28b83f31976154419489e9094616646118f870cda09ec0bf81ff0c323ea4135410393e226fc4cb829f05060914721404da08a3ce42bc40318652040c36f832d02fa00c428884af121609bc79b8f4f065e0d3c3218d491a36008c16882c30b0a13e428a81df0916117c13d81a7009a2d9406985e7157100c60818afb00612b0e25585ec8063040c36f832d02fa3d3c32184f909da14541a7858504f62b0c4c28a19144a00c450f4ac39e9e0cbc011832909623cdc68d83f115862cfc5b24ac383be179c56d8ad1158614f22f3c2a70bca179c30986590a7a2dcc5a58ea316c505f6081832d02fa2bec5a98b6b8a2212bc485826f1e6e3d3c19784090c86346c01182d1058613e406c804d08bd2da616e8d8296b70b7436986998d3218ba5a9c17d1786040c7a7832f00fe00940118b53031e2d6a5b2c571081203647694b5f86ce2cea5adc4a50aa2190c27c900d0dbe0ca42008b5b0ada15bc2168ed3074e034c286866d0bda186432b8cad205228225adc64309f215645ad8271081234725adc0d91da615c42184b5382063d3c36f832f0c8613b427c817d00460ca42588f3707e2102406c8269167f05fc62f490b895e41220bec17d0206242c57dcd491e9d242e081890b065b0a2c19685849217040c80683291e9e0cbc32180230022145424580bd048a02cc6678cb50a763c7432b87ab0f523d243d3417d82061b7c7a7834f0c8635242c284f909da1454145832f002200947a7807f080215442868329094a05f40c790590cda1864823856f1da6034c656907f140505f62528329096209bc79b840d02ae05f421c890b0c7e332c0bf81c701ea3b4a485c62505be112a0beca0d1436280c4fb83bf0b45057e76686be8207040c7a783470ada10c408184af0652057c241890b080205f2485c1031e9e0d3c0af8483095e0d1c194840116f11ab65008a050d5a27520afc103095e0ca40af840114320b7c69f415f8652040c2b784b1095e057c845489d9f820a7c13184f906f305b423e415f8aa210040af8379209a24e21bcc551080241344989097125d057e8498a1a8207057c5e1810306f21aec41f415f82be1224081889d02be0ca444cc48302fb123c0be45d986ae3a020beca191422287c35689dc82bf057c77e83790206057c5138a07144a2f0c28b836907ea20fc50c8409085a0e9c29d86570c0217620afc10302be42240be4595888233ca0bec89d0652165444c890b13162dec5b984ab02f9242e1b4854f0a1a347c5b5898109562cfa44cc54f113a14344be8b5b16c62d4c2558da48b2b261444e8b6516fa2e145ba855306d20efc24f417d8a1a347c6cf415f820622741bc8329032e22647a7832f068e346c16882c308fe077c245845f0b2a050c0da81a716d22d8c5a9890b16be2bec0be82d906ae057c70f8bc118b52266081832911322d6c5be8b7b1a3e2daa5b4c36916d22dcc5818df5192a186a5b4c3691ae2347c63486151f122c422cac89d16ca2e145c08b1306d237d42ca489d87ea0fec5a94899865222645038a251a3e284244cc40116ca2e145ba855306d20efc443c4a9093f0b7c7ca4419877a0b741ba41038206143c1bc805906522da48448e831786421c13686e10d760fc47a7832f094a01fc1a780250046120c0c780d91df63b4c78084f90a960e9c24f905d06d2106224fc89d110e127c44c4e8386523d3c2008347069e120c5bcc48f2035127e1b485510a1a10ec25b851f208a127c31f86790c6e40842bd4b698206143c1bc850d065209bc79b83f11e9e0cbc03f8347069e008c2448d6909062da42048eef02fe308c6bc889896d3143c79b83f104de0ca47a7832f00fe0d1c1a78023058635a4241848f16f240fc2a8850d094a3a0c7f8904b16d13fc61b4850d1fe13a0e5a78af91d062d625bccb79204d406e2528cdf1d32406c31382df0d7d406e308863b20ad) (ReplayFast.packedGroup 6 0x291c1e18a3c9d272c145bb8b7316822dbc17b84b71d2540861b38f948d2b00b434a401380aa004c7984d3b87ea34ea77dcefb04c52e9e8108ba71e021fb403e8b1ca04340a48359020a0532c6459483b715c5409e02a801d1d01408658283ab1681406e05f82348b4b0094008843f0b49405e6328a26a02328241d989f29fe314ac74b4fdf93f61ec44d18fa906d63bd27edcf65142627f41da87b29f9f154c2a88a069f83147428d89989f67103c4fe4fa9940e103c4fd4f9987c20e3a7c4cf890f460ed44e94f8987960ec43d34f879f06282c20789fe9f07104c20889f29ecb3d243d583bb13e93d261e683b30f4d3d0613880fe9e7314246024f3184ca099c02b8efa9e2f015402b82669e030f341d983c90fad3a66138889d01ae3a6277ecefd07760f3c5764efd8fb60edc3f84e9984e202fc74c4efb840a081c0134ea184ce099402b84f91d413ba62a9855116c53afe2078ec09d77072c0c74ea185163bec13381d70b013a660ff82930a663ba411f4e978516160a721c6670c223ad2367c32b0d9d263625284ad131937d62a986670c220cac7514d7187660f2457a4d61881e3a5c7514d1d879641ba68dc43b096e3ecc7ea4d05894a12b44c54cdf881609c428885591f313276256897c957b104c55e404d86560132635c0d304c90f9630d8cb90caa3abc1f285788d9f0fcc2a886670c22194432084110d9e1a2c06984e509ba12742cc817f1a392d461b58f30966b14bc0ff86ad84e21ab244ec1ff0526099244cc1ff0526098a383c55321351ab6132826301ae060c383464788263c6a315c3a10bb3183430a40598062227402c8329140e28441f9862b0bb2226451245d980b218ac50c84a91422281c28483290bb118ae3158059065e040c4c28a11065228642858a070bb30fcc2a985d88c570cbc7a780310c560b0c25882d108be190c68d84f9034e31aa315cf4f069e0d1c59f832f058612c4168845f0046191c13784b100fe144c2ac8d671ddd176633386111d4627ea167c4b11e6d01660188059059e101c1e98bc308590b3e02c8f4f065e0b0c24182cf07e20d1c1a7848f09123524194862b0946337c35685d91ac118ae74c8cde859f00c402c8f4f065e0b3c161838f07aa0d1c24485131a0a12842418d49065232746b88d610c561ab42ecc411009a276c16d85d88c570ff41fb8b51166a18ac57b4d7194be337a6b4c4111d7535864eb8a0f0c5627d2682c6e11e6e411a64eca1d141a285c64e89f699e70a0c2be4c9d8826013202cc03100b222762038bc30861016602c803106523d3c197889d0dbe190c27c8a09142628844fe84a50876103c1b58ea30c2e190424e817f18d63a947604c6b8046144c257902f04d23cdc20580d8913b01641948a09142628a42528411009a288423f8ea5024e27f2344c3f707fa2d52343c4110d5d111629a84450a0d164604184d68b0f105c2088b4080b300c47a78347069e0164321858509f214541458e1f065e0b0c16780110046009480885510b0e128c2c8840b1e820e9c69f867b87fa179e1fb8a008b23128c284855106522df406c8d711ad23a022c3c5130ab20ca42c3840b04e215cc25787ad141a390c50189c713ee048c7ef458796fa0de62848551094a3d8202cc32f05a20b3c0088023004a3d3c1a7834700fe404476c80310652161c13685a3167e1a1c252818f0dda01642058f41074e0de42c885e71bea14247428f648b23282c50a8ebf0cae184c8484379941a280c50e899f0f5a1044344804d0cb219ec50b40599e9e01fc1978025069e0d1c59f818f0dda168c252826d05a2008c76c805906522df406c8efb06f209ec44e8cf316ca283c50284110b21227650e8b65142d161e7a783470062387c19782c305a20b3c00880251e9e0d3c03f90111db200c41948c6b1a0a32742058f41074e358428b85e70b0e22746fac48507c1227628b89c9141e28143d7841102462b322c3c587113935864e78a5f1df9327621c84a304de0cbc0118f4f00fe14241948b7d1939341619782c3059e00440128f4f068e40440188d051ac2102c7a083a71bea3c042528ea09e03280c4e38a0d0f5a104409184251dce186a750c517065211fc245853b0cae18f482289db1d071ebc02588c69beb273c50a8a1d0f6a122c09189e106ae09346cb4d6180623d3c1978023059e0b0c6358d0504de01fc77784a5065e0b0c1688f4f069e0d1c2a883291ac211fc6fa4d6182fe14241948fdb0962117c0d384d69a0b0ca42ae83f114be390c1c7851708fe3a148228d611d4131ae19782c305a20b3c0088023004a3d3c1a7807f20223b642a880310a260ca42528103031e3a0c44e8d0508163d041d38c6b139e3bf65058a150f6a048c7ef89fe9a0b01d403f8d04913b009428983f116fa297c1c78271074e179c44e8e849d0715647218a03143a2834741841103fe3ee40268a169dd3060c1314e85941e0fcc5024e838a12280c50e89c7141a267c2088517050616621bcce8109f211f41bc818303b2099a740ced304ca07540c74e4394060fcc5064df58a122df433386111406283475189f68d0f101c35d86868cf70de427c867a94cf14247e58a6694bf0ff46fa4a5b94be0fcc52d4e1f880e10c26fac3f716ad36961ab84229b3f0ff41fb8ac89b1b146428d8b489ae33a141344c9d9dde05fc64e4d698ae2)))) (q (q (q (ReplayFast.packedGroup 6 0x195c32a86131d5e2dac1f54c1d89460514611489d8872128c84a415f913a057c7ed489d9af20fcc2a98fe10a1609c46fa8937095619b430c83f30aa63f2c4d189fb0f863074069889d144d19d628b86749beb35e47f08ebf1d32128c285907d09460fcc2858df513fd41f61f98c1e9d7f35e47f0850b20fa3afc4cc507d89460fcc2a9850b1f95404635889d49af341f42ba8fe10a16057c497901107fa12ac6bc507da0fa4034505507d9fc2057c497901107fa3dea7f0cfe102be142c5128ebf13f94136091904b8176335a7f0c15f14113f7e2518c229a7b0ecc69e43ed88a20cac313861107d9180e1b586028bcb051447e45c58b8a17927abc4ab0946262a325c3fb08223fac7ab864a8cef12f433b4fd78a1215442538fcb133d3f1e0af8a1a9ef712ac2858fcf1f96266a758ceb1214d2d5e5ab854098d3128c6348c229e83057c5094ec18a52193275bcfcb13452cae7e783bf07f62caa744c939141216d45124d6186ce41724b4c4ab094625a2611c53b16af3adc3a84b2b8a163562301c5290176180a345c5290d15180e20786028d1702ec301467783ee0ae2301cd6107d50d066c28340898714a4848415f8986057c3328a0c8987057c2618a108bcf09ec27245b58aa24132261c15f09863fc450a8a0113ea142c1b584171d8113ae8468b2a89cb14841b584171f8e3c1a261c15f04e2130c27581ff166a09ec2f384e50946142c5008eff13e9139625185510a162d5c5a18a5f06d6199c195861109c913ae0af850b0946130c4e28a15140226744fa85e705063bfa272c3ef1d12308a261c4c301a6057c2f384a30aa2142c33384e51401130e82584390aa2142c0af8271098616d40fd909704ce09ec500899d13ea1eac1b58529017613aa2dac50f209609c42958fe108163d041bf82168987143c825852b0872128c2a8850b02be09c47bd81fb09860fc4500899d13ea279c1b485b48987156428782710ae6130c830415f82be420433b86650c0628746b4868b14052c9e1fd83f3164d3a0683e8e808c07142c0af90810cee143c3328271215e153c7c3860308161b8425083fd0bda182c858850b0a9e0ff42f68679216615e42418a048c07153c285908104e20ff44c285ed0c9e182c3018fd71fbe42ce28586cea1633f7c50350af8a1619dc4ff8a2714163e1c09345f78bee18ba856c6250c411a2e4fb8a19133e1eb41b58ef50c16184c195868a9faf27cc4f283a91fad3ebe7d7849aa09b0cac8264d07818a341a163c2c70af9169e20885a6a157148429189988fdf104420987ee957b104455e50a9896e2552853c43909353f862ac8fe11d01425e102825d212d42960b084689e570fcc7954d618bb20e8a68ec711093119de7f8815f8cca057c50c815f091e19941fe89d914060d5c19589f7076235820afc3fd091e19944c2815f13ba281c285855313960d5c68e87b082bf19944c2867705b61544285815e8cef199424789d50aa2142c4c290a506ae0b6c1958676a14b154428589850cce18441958ea313a5428e1958340a107142c19585530cce308c74484e49a770cac16f85cf1a761814069864121063b4a5b4c3bd16d1428650189f3213f0b7c8104ebf86d63afa84eca1921370b7c3834985894a26127bdc5591d023b4c0108f7aa1330b341824f7b804a0dc409f4cc18a163dea272c6110c761392061c0c319810bd62a8850d1d9a0bd2061cd2f018636d284bcf0303ae063a83ec00f004241f27c9cf930c2d424e07f8101006e02ca848c3670c9942168428ae1076a1f526afcd5f15da0ebc3ed4f258aa23c9269ec51b1a7919962448664a11f075c2c24dfb896a37ea845c509183d0f961f28c94a11318441f5508782461a3a842c3b107961f927bfc3bd1efe3b927bec3bd1ef941fe0078021016541f605980fe9e130b641ab83bd1e12173a837c27b0d3d41ae1b5840f1de9417e1ab8d1c89cb0cac75a84e520b3126482bc4b520c13e5616c8f949f3b3b4c7ce8264a0a300840128370868706741a1504b85262cd2750c28b1d4140fe2a7855117093fb61fe8cb89af3307c50546658916199266fcc9d183d2d4e21d8d790b1e05fc8424ab7880240fa332d04f19be2e9c3328ab707fa3fb44ef89ef141228941b4832b16a53fb666f8665156e413c5d38fcf1976412c7f6899b07fa3f2a7f6c3fd209e3f3c65d8fed1f9626527f6c36905b22d4c2e7832b0c0e3fb44d14f7d86d20b641ab8b530b9e0cac30090171ef9412e66f8665156e0ff48278ba71f9e32ec7dbcf5f1d52265a55bcba713ae267450989e7156e2802656c36906560ef45a9c2d906ae0dd41a085fb0c092ade16c851d1eee173a332d00d19be2e9c5a9904b197610048278fcf03fe156433685ed0c0e186432b86651f6e2822332d04f04e20da4656870706ee034c16a80a1156e199422f856d01fd3ede20089d505b23c647ca8fb71409413e25284ad126d32b67f58cad0656289a825c40113ae28044c082d90e0d2d4e66f89e513da0cac23f8b52a0930da475a5047801e00941744fb786ca3eda81fc3fd07ee2c8281dc4dd1f293ede288843d1f6d32762528c9c9fd70da47f54981894a12b44c04cd98822253a26fc4e909be3362819c5530aa22c8a575cb2b07922baa55bc50308823a02551caa3156d0a9e0f082a6a05f277c50983bd13dd2a8e1e48aa2a053) (ReplayFast.packedGroup 6 0x28944fe87b3134a28a4504852906d60cac1fb841707d617641f44127852a185409381ff130a19dc0af868b88123d6a30ac29503fe049c1a1815f07a2261433b44c3954a28c405d87c6852b0d0c4c28127052a127c7e7850b02be09c41e884c30c2a33bc32b86290d0d130e4f089d50fd6274a14ac51302be09c4204855909860a540af83d10ced1a1e21c86b08cef3f047e7850b0cee131e7e784c7140d19de7e0853b0cae18a428584391ab20fdc80844e587ee282a093c12709ca0d0a30acb8f140e27ec3f58a2689cb144c0af8559081209c414ac1bd0859049e30a81ff04e20d0c0af829507a63d5c285812709c9193628f8b46824f27f45048a29082e27f40938a088c2b0d0c0af83d3052a27344fe89a50f662824514841706d635e22f2c24d0469139681f8b63170a1fac5a54295852a127e0af8497881210ba14ac29502be13e41a183d307a21d0c38a8664852b0d0c0af83d307a21d0c1389027052a10247ac429584e20d0c0af83d107a61d0c14a86bb06b60d847df4451887212621f5c41707d507be0af840904e215640f784f109f2127c2b941ef82be1c34138828b08a2098c15c84ed03de19dc00b818e88a3057c20482710ab20a2c22843438bca125c0ff8343140e154c27289ec8bcb179424b81ff03f60d0c2a884390a16100416f8615125e248c1b4851d0c9918562da8f7a8bf302ec68a45e5892e07fc1a189e507ee128c2a8850b1f6d125e24b89ed0802261484e8a06892f09c42f284971a7624ba24bc5e504e234ec1a184971416145c63545e5892e0d0c4f284a30a1627c41fb8c1e898f0fdc6ac44978686130c24b84c7140e154c272c3f5126e142c2558eb6898f130c1388d3b125e266c28e889d1181125e24b84c38a660a4c356449793ca0fdc1a189692066142c7e5864f0cb23c6436f8a4a87d70dac779434387d60d0c24b449f85160ae42638580892f250474489ee8687057c13884090ab2081c27883432126097c228c2b91e861aea1a1c15f04e210242ac8bd7091e0b9c1a18b8f094211444fd85e513d9114624782e706862e3c0ff81fb0a1610e4228868708020da424b90ab05be193224bc50b13fe269c16f8ec088a3057c13884090ab22f5c24782e7068612840ff868707ee11421a1c1ff03f6142c0af90971f9e2bec1a189fb13da268c16f840106ce14a432684370906287a1a1c48f04e210242ac8bd7094207fc0fd8439068610047c284010a1627cc4cd82df09850d0e21c850b13c6265c49589e513a214a419583f706d60b6c2c78e1d0c4e17e41a144518a16278c4df899713e242ac7614343868611421f5c6cf130a0fac81f8271092e25043a6817d207e34ec24f4497a07e142c1388b1d1666250424b8b2487d726140af840909ca420452680d319b61f7c30a83f506d21d4416f8a270d16173c2ff861107d6105c3fa804b12091d461388d3a8c2b1d444f189f1082e0fdc1b5893f07d61854312845120e624aa49fc2db13a11f7e4f28a0713e60b7c1b384011b0513964c2850b04e22e3c27287df127e0fd484d493f96622c6c3f5c3f7092d1f7e5c78b391646179616f85e48ea32cc41fb87ea8bcb100481044e584e2261434384e51a76278a272ca4d171e034c28582710bca1f7c3a88b3504f60fdc2724751882e0dac28589bf07ee0fac30c867f0d5e3c9449f45e586d6293406982711a761792343cb8f130a279420086868bcb25b42f28eb50c2a18943a84a4d82be09c42048e8092e3422433347df87ea125a345caf114821a2c3ef47eb963629344b887ea8d17105c3454971882e0dac34546cf8fe61b3a4a0c3f708022c923f9c3f7080227923b4c2db04a11d5614a84bf0b011b3e4c286cf0a561d540be852b1dd214c428a850b04e2127c69d8b2d0656110c33380d316a51d5629587548d9f1b3c3b4817d0aa626143f9849f893e2cba3f9c6cf0ed209c469d89ee8ed31da43f983691c651fce2a98985093e27b23b4c98504e2420a3aacee9164a1d3684f8b3a8d9f261436787690e9a35843aa46cf84e2057c81386648d0f42844f2466588123d142bf417d86d205f22efc40b0721125e20b8c6889271c4475a415f82be1994506866502be28641fe86650bbe1b3c25281ff09f207ec721815f1d2e1a1c2848a030fe627dc28b8d690a760dac2a886570caa184c31e85bb1d5e3a8c24b84931f5d1b3e1fe86ce8d0f0ecc34347f38aa226242538a668bbf390c0af86651d7e3d04721815f0cca09c42ef86cf0aba0fcc5ae8b370a2e0ecc29d86570caa18f47578d1b0afa2d6413d85350d591b3e7a08e4302be199413886cf094e26244b889790b4e145c1d98c228d9f3d0472185090aa2057c33282710ee22cdc3678b448d0f0f343f945df9e82390c0af86650d0e296c1f98acb16ba177c59b46879e82390c2a8815f0cca09c434384a7128226244b8897908260ecc1b58b6b1d511a1e28485ed0ee219e459b8b4515821a1c52a4ebf83fe3afa7a0d00d1e811dc628487709e83390c0af86651d7f24cc7a483fd1fad390e332815f1f8d19de138828b0cee16026fac6b113c131ae60e88c08bbf0ecc2ef44438aa20fdc72141b7888606da634c36b0cda3bfc30c827b18d60faa0afc15f1eca37d20afc15f142237d40af893113ea146c6344df582be3d026bcc52101761abc307c60f0745308e1b5853b16d7)) (q (ReplayFast.packedGroup 6 0x2c5c46c8da7054a38ba54ac34509d72bac2758b8f131a3ce45144a6785020aa2526c939054e232a2d2c345046212bc2d249699c4238dc0f48e128e530d0c2538cb88b1f36ec73982a51c6d137e55b8a95050239ca1a2c4af0a2209dc6118ba7068a115c5268345065e1104030827708fe014c25784df038207b426a84cb016a0f64180835316b21ca404044df80c209dc0d4819503ae299a1a2cba7095e08c422f847f036a016c1a28b31156e016c1a2896d04ee150439f8657162e18042c784e906ee028426f896901fe025c1268f1d165d137e55b805b0b1e018407a84de8b1f2adc1a2896d166a163a1a2cab7068905f60be8b5f16492cd639f8b171f0e0d9c4fa4a4d84ee12bc2888c23174e1444257823108fe10fc22f81b514992cce8318a10949b293413b824e92d313a455b854112d2195c4b686010e7e2c5c1bb80a115773c7c07f473393c22d9c5998b770e662e12526c06100b60fc407a9039149a0b4c1b283d91576137c5988b4889bf0f644b4896d0e7e2c5c26f88d90cd612d426b836300fe0a746b181071b45236616c88d895770d144b68b310b1f2e3c28485411576145c32a8f870b1e41dc5084abb8e7e285455d8b34949b3f4476d84d68cef243439988f08b43405c20884b714090d1650a8abb0b420d12118c4af0a2219dc2ac82711ace11fc1184a37946e28f41df8a42846319dc2ac84af0a2209c43a8815f00760ba433b8559095e1444138875108ba37040de84d501f203d40e0824d1fca0b042ac8acf149a0b143b98f9d04622dac4668f1d0ff529367f28a4c9be7145c7f78f729b8300ec1388dc109ae07b47ec824f01ea09a47d682669b8300ec17482c1004a156413887510996093c66181c101ea0f645268773058a3e741118ba71b3204347334a4d84ba2932554c8f106ae244a33bc47f0ced29d629a8cef0a0d28ae1408a2a91b32aa41408a7491a30ff482f48cf91b2233c4684d4d9c32374c0cc8e22959f2b3c6a68dc0964f3c0477e4a73879229ca275cb2709d5363611d8d838136141a6bcc4c109ad35864dc818114492c8e5c28181154119de01d86771f562c8a2c9c2810b25196e32d818c99df0804677495b808e01ec4ad4b238cee34ec2578b2309ad34ee01d8bc68cb734ec32d8d59929612dc4a64d3ba152255a591c677007613047a54a4d974e0f641268b591646293473344c180e601d4260449f893e40ba693c983082225fa567c17b159d19de22e867699df080c01348d985060a1c46c4cdb805a1b32661c1db02dd32b67c389d695532af45544b3587fa0d144f88b35195a13741ba4345970a2c5481f8345166532b629d865f13c2188c6d24c95894a325233bc677081609dc635c4af18d314441274c39824610a61fe842896d7345c0848d9a88530d5c2144677807619dc13b84af0a222dac1274c2380d21d425b7c5871d262c862098b3a962f2c5c5904b6b80760ba4012806104ee102407c8a6703da05bc12683e3174e2d647338d99196203343fd4b59849a233454bce0302ee3772533c1c109ae3cb40ca473f8c36063481b865f0502188c53383fd0e7e108a53dc36309ad299e54b8a928e7f153c28b9037050234fc1ab84a514f50d16252850d06ae0d12399c4a519591ca601687430e761cfc39987290826196a33bc277095e299c257851103ae065401280691bfd0a5614a867696a70dac20b8f14966f102c753802701520e42598cab7142627bc50489df16623c2259ac6070cbe285475589e095d72cdc59a8aea9693349c5bb4b3996722a1a52dca131412104452d4b3985b229f255dc9f105b227822d0c541141616844f84a778056316253aca77082e29d2551caa315622aec1de8ad295472a8c1e183bf15512cde58a8b33077a2dda59ac3c3077e2c1a598ca09082e27f2597c7a9082e1e9a591ce411c560a946cc47c584fa1f12590cb19082e2c823fdc7ef0ff6105c3f84af198724212573c40f0ff12b3e6a68df2949b2af45264acb84120b12564c03f01652a565438a8f152a3c2453e409381260254283496992d2282a55acf1f01f5299e26581c094b7296c533874d13be27bc7848a0894cf27845058f0913e1296e509818d1429295629b85068fbf2c943ef8afc949b2aa45648acf157e105c17b8e588fbf0d5c3ef496d938a26f44e189bf08223c224b4cab7142a27844f88f871e112596489816116dd256e022829d0469256604080610e4924fe126901a8feb14645a447eb8a7a186c6c647e5850219aa3efc2d9077a39fa3e4c2830c951d4620485728e9b330c80c46cf80c20712356c27700c207c40e246778cee2aea14ac295075a0a541e387ca878b002400c804905de0c9a14acab507761f220f7c29503de0f141d78af28cef2b141d787d08c2b27841db89fe8bb30f0c1e787e4893f127c1e183ad12b5127e4b283b712b10d0e6fe8ae7076e2c6a14acb1d0fda0ee457441ef8fc20eac3fb4127824e0d0c289815f08120a542ac82710ae607bc14484d1057107be0f7815f093e0f447e086770a76195c32a86290c12176421c89a30c2a281a2eccfc12022176435889948bb31ac42ec4677944e10e46678df48c2b1ec41f589fa8bb31e8c1f589d2852b057c1a1812703de127c1e883d3052a289449c89fd13be28a481a82db01a628241fb8417119605141f64295824e057c1a181ef07a6) (ReplayFast.packedGroup 6 0x37e23fac3e50cdf11043374681804e035c79844e585061a0226fcddd14ee05dc70144c7838a0654039807f03ae29ea0f2c1e50fe90f960e381c903da06521a2c181034506161a28185074e137c2174345830a0d145148d7114290d160af858f12922c9c0c2c47f0a2212bc0c2896b068a26342f18a290a12139460243458b1e061428884af12d60d1468289cd13720a045048a21144a0cac5b243458b1e061428884af12d60f947b986610bd6195475784c7068a14242568c1f07ee26ba263c509095a307c1fb89c287cb145c2848955098e14244a6894707ca252a4aac50912aa253c4ab83e5894a0f92263c2810ca6413c7a384c692d7156413887508ff70bdc5a647d9917a0b6445d465b880224aa0c2c1851452057c4c685e30a12297c60245e38aaa154454f45a585c20db41ca418588fe057c2c78185139a26e4140896d0bc63abc5108a2520ce3f520c2c15f0b1e06143ec85091b3e40c20c2c5a5030a196a3eccf730cc217ac32a8eaf0fb20d1614083448fb314243fd898115262a2c1f28a908b4b142432d85a50502194c4be841107ee1f624a4c9cd142626e41408a4d0bc63abc2be89fc8ff714242568fec8fbf015402b8ed28cdf12bc33744eb89d6135a2f0ce150bc2371a39fce391c9e15dc72847298e52385c626819d1ba11ca6394819903423122394cc3f0336372a12ac28104a916963ef894883f301bc03b81f88397072c0c844eb80fe169226fc40b0e52163c20483f108fe13ac26f8ba719761fec1408a5b0e7e15dc4b54a5b9a0a2a1c59c8707151d1ca6204815e8b4b01d40fc458f895e163c20485a48b1f163c394410382062f224b5c96b14b519de5098a950ced1cce7018e2b02f22332394c73304ea00a42578a79160e07cc0a6872903892c9662c8e63067e3932591c07300fe29ea583c73315023f0c3998a8114f200a455a4a81804231e253cc27502be07cc70382b905120922539cb3b06562d2a399c275095e1444399824e94b7260465c496b831a104464e8cb892d325a453c83c3150125a61df8a7292a30cbc21f82c308bd1fee65d87fb1302307c50947fb997625444b44733974e00a43fd84af04ea168465d83f1171e263460287328ff712bc01482750b420fc43fd8a13130232ec60f47fb99761fec4b4cd0513de28247be89de92a340dc2088cde8cdf003c012902a8187030c64480c718dd16860f981c8818703140668ce2805300a406185a11c0e296a2d0c0290186144425786e101ea40d412441a98492381a061c0290a2212bc13a81a90185163e28884af04ea06a6205824e818700a413a84af018611fc2d0840901ea06a401d82e9004a24542578d3b0b1e19ba0d4c4af08be11040d4891583e623760e087298572127e0ea819483530fc40c98cbb03522bac24f8729205d06a61f18951171e32ec0d4898d180a23620d4ccbb0ff6284c6b0897f12d6349c0d4467791f619dc48e47fba09e307a3efcd59128e10443a647d99302307a2d4cd611271169613a8c68818700a413a84af0a22308c22e802904ea12bc28880c301f2093a061c47f005209d428880c30b42158c2d281f31c0e0ae422b85a90491169625785a48b4309d463540c388fe00a413a84af0a2213f42b980f50b4a01847038bb3095e11fc2d281f3057209ec151824907c6082c46e822101862bac2d08f8712d1168648a8b0700962012061c3e303e611fc15185a3018640bc2d08b3f1db62dbc4b445a1899225a42c387df16a9030e1f1866b206e2e9c4a887fb018612542d08a108b4b00e42d24231817e08ea014c7d90052102c11884af0a222c941ca8b230a02117a592c0f718452c8e01c85110fb200a42058231072a13f40dd8bc708612c862058f988fb314441188029095e1f641f0840b071e28de27e85728fb300a4205823101ee0f841cb47438b0e2cec2098b548d0340a41e48a3683533c244b0402980521564257851104e21d445d382310052296c0308559095e1444138875103520d8c76d81bd068e0f6407a80f9049a39346cc8e571cbe32c46ae8e67061a0f9c06687d8835300a41188a5b0ab212bc28882710ea211fc340845f0a0610fc22083d900c6014c5908743004e035c13481a91fca09347e98acf11e12c862ac82710ea209347268e631fa62c8407c8f369643366465880cd0fc61f6c3ea87d90666347a340c0290462296c2ac84af0a2209c43a8847f07b21a0258bc66b206e168459946818d0209346cc8fd3196203343d14681836a06bc076868104d215040ff82450b123f4c7158e0302f223c2340c6551d5e06d40d7827101da09a413381ff04f609142c48681152b38ac0bc8e0294b71564257851104e21d440af402994b600a24bec97d096e25ea52dc40907be10ba326c1e50c9925b61408a4c92a335440838d8691b32c8c4c74345854e1a02014c02900720d1423f84af0b4b2f1c7a5858f810635e2014ca950052137e55b896c830b33644a84029846211fc1a285a5152a061455b8449095e08c423f83450b4a117c2208029152906160ef8083099607e40e78ba700fe0bfc1ec81851d26137c2088b20830b186c39f8661162e17ac80a8e7511b23a1a014c32f03262c9426b8085178e0d8c014807f053a05bc5d38a5b030a0f642c741858aee093471e8e19159e35346e9849503092c9625a8ba714b7296c39f865307b2))) (q (q (ReplayFast.packedGroup 6 0x41c08689610d9631f2075c0eb0ebe039407484070a261e5c39d4961821a04246384797860e038406d80d90dc20034011900a8edb101c217475f880e1ce23a3c13f173d1cee0868c7c81d7101c0758739871610ba075c4070a2601a43b682ed07a21ce43b682ed07a20e9c3af80eb09621e5a075c4a101d203ac072873b0962422c3a386b51a7e147428d8a388f2f01743cb476d880e0df4217475f880e1d7c3b1c3d3085d1d7e258805d12c11d1e02e896283a700340e9473b971a031c3658b888e7311dc02e892883a7008c175416d804a008c5654137826e074c0b640b5816a3f8c22f40fd896203f20edc1db02e51cde2078f8e8e6b0ffc3474727880e25f238fcfe91e0d1c5e753838e8cfb18e433e470f8a12101465c470b887218b43208a8708991c0e1398f5c8dff14242028c048ddf12c437046c38312057a355c13b02e11a9e02b8053037e1b0a2f9c0cd018e318a2a3c6010be5012602486fa873b0a3c1244285818e33c213fce03041a3902024c70300921bfc142404980921a32107c4b11da1012613f85290092083c05d839d0e263ab432a85d10b063a5c13d86ef03fa084a20ac27b0b050e7610587470e0509fe13f84150e0509fe34680490e060ed414287130dd632dc35a8ded0cc21bcc37785eb024609fc1544049841e1c0c0248047008a0e741d386a70df632dc32a8eaf0e2e104c2be818d04f612d42a386eb047e140c23e870b0af21c3a2a3c703073a1a9c37d8717074e32dc32a8eaf0a8e1a9c1058b9c8a8f011c20985470af91aa600a800907aa02ca353c6fb0e061c4c38b84130509175629085d50af90e761ce87168a8f2b34702439d8e061a9c14286fb0e260ecc0228d330d1a031c6dd420f8e06083c1ce82850a561aac1da86fa873b083c1ce820f0a8e1d7a348ce0114cd151e38183b50d51083e10786910a8e0a1439a87030d52048c1268d9a8a8f083c34887350e0601ec393875f0a5614bc14f871f0ec60a0c016873b0a8e151472045478a561c0c00a800907aa151c05983250d551c9e39386910e06103c3b64727841e1a4439a852f0e06104c2958727008a1aac09180bb19ae151c67147358e061cdc142852b0e72104c39a46918d221c0c37d86ff881e1bfa353c70308261bea349c3fd0bd91a4610786910a72011434982470d4b391468b469395d6083c29c8047002a19d413d893e8d232bac10786930cea0a0c34885350d4e1a92575c6fb15d614cc38b4aeb8e06083c34685390e8f091c02286f3209a1baa353c18d096e1a9a1cec39d0e051a6e0c0849c89cf03543e1439d87660f3434d420f8df61c0c1ce8aeb0e8e0ecc28a853b0cba195431c85d1162e2c9429986eb0a621c2c28a8215041e139c13d8585096a11a258bc5150a621c2c29986eb073e2c5c1d9853b0caa174432e8639166209ec14586ef042307f41084b318b0a12d4236439d95d614cc37586fb0092011c0228b25073a33dc05d868c873b1c0c3a38aeb164a14cc37586fb0766145429d86550ba22cc4274839d04292cc637d85150e8e1c0c1d98aeb0a661bac29d86550c123bd43464b258a661bac298870b162f05843624aeb8e061bec02480450e2e104c5758da8960f031c6d84aeb8e061bec38b84130e8e0ecc57587030df61c5c2098047008a33fc34680c71afd2bae575870b0a6a1bac29c867504922b32575c46503192b36022820d1a2d1d1e38187130df60a1429584130e2d1aae35584130d351cee39d84130e8d2b0e2058ef08e3f1c7c209872695470fec1df8acc953f011c022850309ea08ea549c11d19a52a460fe827d04212a2e25186290c7a3e94543ca77028605fc0e04a7b89660146028845e94f311ec66144518946114253bc4a3214d297e2ab901c8d7f128c35f45e38a9e178a52dc96b02bd108e2858ac283e3108c7d08f0683d707c40f58080949b0fdc3274981807e3b8c057497d87a210ba4b6c2f71cad0ba601f82e892d30ccc6dc49499d6614f23fac4bd1e791ede25f85848e7b0a44040473382420ffc21247078392071c0f581948cef0184684464d80aa014c080459987f63dfa111c2230a0d004e138805500ae01dc77680128b270a042cc458f87ea1c1a272c2811355137e1dd83cf0e79131e28b864c868709d45de418585021eda096c3fd0ee103c61b78f1e8053061413b8029081631aa014c47f030a09dc25785110052093a018c105020202447e140298b1e09340c28277032e00a425780e1081200c4078814d098e069c7f1834303be0f8c265812d15462bac81789690a2e164a1a1c32f00463f0c55a40f184ee12bc3fa403188120f8c2c783f1049a061413b8029095e00c44a480f1038a3f9426f8343205e19da26fc3e315d61cca1a1c3e3049a32ec1328343094a32e2132ce5f18b20cec72640f1830a03c4018858f08120f8c1268197005203840d38fe309962e9c096ce1b1cbe380c62c8e69025a12545e040f19292061420483e30b1e093413b8197005212bc0e381c908be3f9426a850309ca03c48178b2481e325b413d826501e2035c26f496d88122c5a4a4c1850b1e00a4257845d1dc62b2420483e3049a09dc0cb81c71fca13944a4902f1c0637740bb88ca92933f9477184df01f513961f18aeb16b1137e20483e301c2098480d834d1e3a137c4a484e5154525561018f1e9293374c627802b02ee) (ReplayFast.packedGroup 6 0x268c3d880bb1ac5359e29f8cc50e06057c5e98d17144a146c6614d63850e1a7c5134b7f86d6281a551c4b103e631842d043a386ce146c1df853b15461954304810907450a1e14381fd0ba90f062cd8b7f0a99001609183c1000935860fe8f049abf0f4c1c84d598ea63cfc1c8497187f203544b84d51881210d26a6c4011f19352e2008f949973142465c4d39886e2cca664c511199117e61dd85f8899b161426682b89a4f418426484328a7f14fc3d84d1f8a92381a66cc4b108ed14fe29f8cd913b93476285843709523b343584d1787ee281a684c4370d6133fe0348cde8a7f33fc513848f144a3424316865d1ee60e9c29f4d09890a287c2458a19086e14fc1e8903d13d933fe2478a250a7e27ec28d83d113da0e9c36f8a1f0916286421b853b0cae18a481e453f891e28941ae842d080e102467f89ed107e281c51386df143e146429f4cff891e0d742168a07081220fc20389ed144a145c29fc53f0f6133de2cd88c899bf144c7cf4cd980962322667c9fb198b2c6451283bb0f61330e8278d3e9633123c58c89dc9827122450c4b199192012c3d84af186263a3a572c27318252b8e6ce80c71a31255e25184ab12ad11a621d84b708d12b8629982308faf142c2868ae48fab0f741ae83de8bb31f541db85d88fab1f541dd83c715c11f563ea83ad0fad1f9e5788d5f15c61f9c1dc8b18996f0e2c7704ca784120b3210ac1610176085263ec03f07163b8c0594c7b847208ec0ec81d089270cac249849898f310dc81e4c778a1a3dd2639c51d18e314247b04c698aaa07f42dd441d8502422c7b986750cc210746344c6f879a3dca634c5eb14cd15f6140857c98c707dc6024c6182a6055c2588f2098b70ff46d24c5988ea076a627c05b03361782626c2cd05f923be16f89d091cf239c62682d911dd313616f88e6989306840cd8dbe976f20f44f580a30f5d070e0e185828533076414c4ab384fa0a1c559431f863e3b6a19cc33306722eda270c101006e03fa225c64f09c2112a048c09101b12ffe01b8bfe988b0b341804c3f8e862dda61ac3bf1a7d30be617817b02ee35d2617cd6d02f235aa614ca03118224bc2cd8a04984f138475c4c238a3627ca210c42104c5306e0118011015901f603e8c1b078e0f3458c4c1b80fa2d0403e83c11639306660c88030fda0ea43fb495583fe255260ccc19204a1f9a60cc3bf185d305e27b850504713056822843b18b5304e0f982b486830fdc252832b06821bc253cc5ab14f13046259845e8bcf3b4c13180d30bcd303e14381fd01760eec6f947c1875a1efe1b382df08020dd211bc50309ea08da0c2c1850f7e0a0c14387c0980b09d415c411188e63f4204bc097017e04420e8c13b02dd021e04381d0812f025c088cc0f022e306a04bc097182a3d446094097812e0444608418f832a1dcc0c74bb1863e3b7a0e8c1d11ea92a6e09f8194863b0c741a44a6b88f205ba516c4070729026604c8d8292fb190c04040e981d231ca3e9c97d153609f453547c592fa0a0c1408a2c8f7f06143e287d2830b06143df4a799b32032c66b40cf8196033c0688c6088f71e5441180a312550c161a88a7908f6009418248e18a1e07cc12688e1175315a45a4c4d5086123863ac8bf90a1e144c1ee481d818e2f3240bc50f17511e461d38569085a1d663ac850f0a261e441d483b313dd1e46287879116911ee61a883048f230eb45094185830a1ee23c6cbb110851dde3bb878d0246047c40b478d91c2047440e47778f221e34090877694570a0c51543a186d60e825e0c3fd13ad110e252844286ef0d9c1d6837692c30cac62242f185e2258235ec40507ee1af235cc40508021ae25dec40917092eee20383d11f151cae2a985550e552ece610815e8ecf0fdc1fe8766973f014c02b8ec88e9f10041fb874e973b0cac2528d1d07d12e361ff8bba8fbf363c0638d0a8edf0314653476383fe1f7a3a4c05700aa07fc134473198561d8a38ec3ff0e911ba603b804f05311b06398876f0dd21c743604ab980ae01541498ab88dab1b5435381810d910826012802304112e262a884a5080a17b25c2c5570ae52dbe25982e519892d960e3808300cd06d628881b496bf0b7c35f4b5985be27ba3acc50f0a26278c3ac89f496ab230c5068145126106d60da81529693144c4f34b3b886e3fe259cc50f13f92cd62519042929314744a44b338a4e4292598c06103912c9628982771acd2c5e0a2902c95d7144c56cc23b1b1a02fa566c3111bc9172e0078d4a8423050c75c41e382c208420a3c12b005e06640bd81e30b96051a565c56d0ade0402548c025003a005c00782711df52a1e28d840f1dd5183e290860f1e0d29c62b6857103891c5e20587168ebf145c38c46d38da60f0c667473b807e0e3a378c36b0de103a6074873b0ebd28ce205839481d303a43af497d95b229c41438a3283af075c0ca49638a4e0584548434986920c0a073c73d0b05038e4b180e701c630d24b1cc2901d234e23b1c763182d258660c8c7b01ca32223cbcc7501ca320a3b1cc8501ca31da3afcc3301c6309a39dc0e71a6d1ce60a28a1a8b5f267c0a289228b5703440638d14850b0344142441b82e605bc113813a87db0fdc1f64125812602b2019c4070e7200ca075c2750201029e203876280670dcc20d82a30e7600cc07580cd024a16bc2d580a68e77)) (q (ReplayFast.packedGroup 6 0xb7c25484010d1a0bbc2418b0a8d671b7c2484695865634d2346c2df0b930cac82b8d348b872da46c542ef9f9e2cea0aac273057902ce172874b072902be81e8e0d0f7d0296579898680bf00d40ce812b00be170c5c54099813202fa038c40707bd01261b38c768013002436240479cae380c2328e68805b09d415e4009801231b200cc4a50ded005e1b38c68802b37ac0bb8e1280130124016806906ba005413981f30962337c00486950e5e011c35d86b2801300b4245827300e2002420480671545005624580b306ba101c20480a500120064177801702aa005405786b30db6324c64b833f012d011e023868d02ee05ec64d40b3816617240048015015a005c0a8802d00d2122c26886db0e4e1acc5c98f4d192117260048015016602b400b815106ba122c36d868d0b921aca059c02d00e20054004872701663d2c1a14695805a09cc0348009002e2efc7fe468d808e32340bc8c8e891b144c1e2c407170901161d79006805b00b47b4848d00890be66838ca4808b0be43468179078a011217cc2f91fee1a52246c01718da00240ab848d00590be66368695005a005c36b82f90d991b5e1e286950d1a011c0688c2e85f30be4246c48d04990f160248c6d09aa122c39383c4808b1a543468047008a032c6e881771bed011602380450d5333a40bb8cf48d2b1a54247824d00591a3634686a90dad1b3602280ce8d53123c66d468d972200b22d5c553149910ae2548b2a865b12a459d4325895231c2016c68d008a0054004802d06e602cc78e402d8df200b463686f3008a0c9419685f90df50cb602285ab008e011437586fb046a3ab413d8eb2864b0f44024402d805a1c4a13fc27f1a2901ee1c58ac8805b011c022807b08562a7c196895b1d8e35c434a802d0dea01ec022804708562a7c196895b1d8e1aa4192407b8de601ec2478d75053e1c6c24186cd05063332366c02d008e1d047d386cc8e37123c38d4d7f8a5a152a6bac049091e1a5476383d31e160c926b8c3d7009135b61418fa68b93101c2e44d6b894a3ce26b1c1d509fd16de7f285b6889f10dc227439788160e5a6afc40301460dda6a6c51301260e145034d358d7e345e7cd8450987712547144b6d9f0e2db450043458b8e0d120ccc199187525562bf82a084d725541358f1e99a7229444684171101331e137826298333a9c1ca407d80fa3062227c62d0c72113c0bb846a95430d8426b4227844e141a210c54f0aaa2a82083c421020e043c66944219a6a331a135c42104d533de187800096db285420b89f4967b2cf45b64ccf851609b41314cc5919a322e0a2893a844733bc1114af3964e2c141da87e0930f2c9c3fb8af307962d022a3cf57130e129c5bd431987563b942a3831898df09dc4204c4d989a11f259ac50b166929fe5158a7e901f0a044074c6582f2239a407c2a9101e186a60fc879078621aa609c16f1fca07340df478d8f1a27c2387c4a50e1d2ece60b81d9085504a609581291be12b463d98841014627ba533c12114cd20067578fd487d30fa45688893023a20025bfc77b109a048c43044ff89f213c427f8505153518ae1b5862b0de12d9e3a18b6696d312a46a644698a3e11a229fc1230a7d10661fd8418934714bc0604345894e0d12378c3f70de119de13a8676824f112409344ef880e357a14cc4ef134508b61168298964b1c345d940fd83e603f2263c575098d004e00f801283cb14e40f245a18962168258cc0850bdd245625889148d0309c4340470784e61c1a578c4a320b916d61fa85b495b70fec5b442f589520bd21f5c52107d52b5e148908e8e5f382c39740138016004a0f2c51703c9168613985a083df17640f74a2789463ac2512c26d1d41287e1fa8fea888b08042224a1982a6055c0988a70942314245044a07807a3c3a4fdc023017a08ac11982cc855f0abc2b9442b89ee10aa4eecc8b13ba0c5418b8e7893bb2bc473d49cba00a39524dbc40707a610b24d1c4f50a0613ec62247cf815602a40db458f83b205ca1f4c3e9023e048c42a43e99d7a1f3a19cc66d0b1e186419c83e88a7f299c4078c6e848314fc5088b19144a09044fd83b30a3614ec32f86230e6e281a3d8cc610391090612089cb0a7e1ec4508493795ae15022fbc5f71d3907c620981f08f63048c3d848c989622c9241fc27d1ac111b629482f7086e058423541e38a4e078a120c53f1422090450c848b13ba0d5c2368a27048228642448a250a7e284424589dd0792345c6328ada88db090450c847f143e11b4244859d144a268c46485190a7a19542e8858504f60a2c0f189b688db090450c848b0482286423f8a1f13f6149466284b513ba0bdc41f8a251e32197431c846d0d6a41e44d1483f98260906667850b1a2e14fc5088241144a27ec41f8a270826358c49b84ab183d20fe1208a250dbe287c78c86570c5210dc35a89a313f6146c285883f19ee24da41fcb7f0e0631a414589b6848327ec29f8a11048220fc3d88483143e35ac7f88a270826123c78d89dd0c4218345bf8f149ad7120c50f8bd31a2e123c68e89dc848314fc5088fa9048227ea6b3c4b90b39358e6b189ed84f61c0a120c53f14223314120827b163228946b1855705162f4c6b384a1209e2c941d189ec9acf14fc5088d170ee1358e33a8a26850f02ec143424184ea14fc5088703056e057c4db8d670482) (ReplayFast.packedGroup 6 0x13642ad4a75876629d204ac3850129097612e8d6295ff15446db444b8a16112a38fc54f0e3d2bee25b8c1495f30fec61a491584e62452249c4a50925156e2ad8c2695ef077c6274af187ee2e723a3cf3b0e8d00060bc800095df10045784adb89462b6a17ac40105e91cbe78b872e869b3cfc1a64aed8f2a1a0c3cf4ad5986e20e2561c4b119bd0ba628382c5070a0ba2559c7671e7121662028858955f178c79c4aad87f231ca445c40507ee222a449c40511252aae1e8849685db0f4417685f8954f10044f542ed817a3cfc1b782ec92e30dac20b89709533100454c4875880a100443a434b86962552552c513096215644b58b8a90c735a44314a65807a03ea3e9c51d0a3229923e2c7c50fa52a6e12089c1135a24b4341899894af146452b4a99880a21ca530c4b70481292e53083bf1495291e25785111de1255e1fe8401148d0ad612482b492a7255c4a98ad491270ff44494833880210144194a938f5a0eec4fb4a7f83fa2b0a52bc51b0a3a295a537c1f313a124f649e81c0948b297c014495f895a12944af4a4187ee2752467c8cf119915ee28b857a947f354469d834289c7138c1ba494d8aaa15444a64a3d84ee332251dc51b0a3227e251cc7b90afd020e0418f0c839b3f940e644bf807200f40824297852e12fc3ad4095812a2b22518c4f50a0613ec28085110ce631ea515c0730bdd07360b781cd038126de156857292bb1294120495b824210a2412c4ad104922461fe8405112124f674f81c491db32c40668d9891d7103c5b848e9839a106a36dc5590db5237e7f28fdd03811b762aa86dc91a7305c0e84863967a2d3a426c35906be02023c7c3b7079e1e3a422c0c71a252066006806315691f1e5c485ab10dd1cee39d83908f7726142f643c7878e1e941dd89e2878f0eb41e387a68747104c1d1470b8a9e3c8a36ec55115311a3637d85068ceb10144264603880a0fdc42f41138226277a2eac4a30e15044e089825513561e8c60789d28227044c1078a45147e1eec52085170c0609ec5ab85d48c071c0c49e889d11a5175633a8a39082e28ea261c17f01f9044e4ca89ab04aa044c3e38c0f1549044e54f811284ab083c4f0411383fa3aa436e86570bb6044c12a433f81761752177c411201109f613e8a3104fa2acc537427d94fe09f45158a44841f130c35a86b309863fc410786b315f627640a98818841f1acc17784c30aae218c57d8513041e07cc29586030b4203f456b81951536003c01085cb06f6019c05e8085067d180e17786b30986218c258855704e6337c24189d91356142c254868d15f6144c10783f10b12162c05e8845132a274c4ea87a31f12180a433c13f0325218e2ab82ef11921acc0a9886313b10cfe19f88ba90c72bec2ab88c91033030449488bb132a274c4ea87a30482051405d832b19d9130e40c900d09851f760ff88c9198e1dcc7f287db9b8608fa39ac50b1ff1130e26188190d6614ac177855702a6085c1d383d301822e2c4ec8929095226f428582430e6a05146b78b7f02422be2261c6b30a5620643aa82ef090605cc28982cf15f62c2420385571192030434f827b0fba142c42287db154e2ab446f8a31155e130c0b0832b19f11f6e7e78b8d160223b45768a3d0fb6058405d8a92908b211442f47dd95561f7457f8aef076a218a40cc6b312b6219c4ec848312ba26f239acfcf11da23ac47487771032103c39a495d935622ec3d1895d1252048c0a281e107820d14585495d92ba2c043628b0290cf0bbc43386b28d1b3f3c5808af7147a2bb4581832b06d61a324adc55705de1acc46489d9014e20c44de89d70a163f3c254895a90cf418426489b6908b2194422886710ba1dec40c832b0176058467c4ac3830233ea1f7c5131585095e195836b01aa095c1f74b8b9192057a584c4a9094a2c2253bc18114ed2e161f08d9896af290c1dd8a388c0703543014b378c4e18ec53b4b2b8dea0e423b8c3ff0ee12be63ed8aed147a04748254a7d8302332a430c40507fa2182142ca7d156209f452140cb850a35cc0658cd092d305144ec433f8f460cfc06580c71b4e25a46da433f8666034466a817b19a10cce6988d21066634ba19acaf9067e0cd41998c50867f392419f8c5495f3315c72e833b1c951ba614786e90e352bce602839d05792a8e16a8396953f277c3d183bb13a52a1e13e8123188e358253ac3f3150d29365ab8240869b0d3407f4a078a02141462649d1851630124c3c58109f2333a4bec51b18e1256e8378b8c90c72bfc577886315f204847888736801300246a64959801230623fac009140d088e00482228f9f00243e741b7801206da3ebc00918c5021e00480868f7f00244be4741801229d239ec0091ee1039e00480e68e2f002438b472f80123bea0f5c00903d51c6e004873c8e2700243fa468180121a02380c009166d199600486648df7002467746f98012256237bc0091ecd07de00481f68103002404040278012009a37ac0091d4d1bce31a8b328dd713d42bf46db81e6049a36bc11d05551a660a18cc08b23000c2c8806a825b12b4096442b801214cc332406588020b7c21584db09ba1a6403246cd96d21c022e1c3c70b8507560ca81d703aa16021a2c34520591a3621d868c8d8b166c0a281e1068b0d1431842ef85de2742346c1fd0a4e18dc31f905885df1acc3eb89d913aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24322ffc6330bfd0c261848b348eff1fdc5a0811f11010a8603f82a08d3b0dfc283431985b20c6234bc2d905ee0c6226fc4df0d3a0edc34b47098c061c241fb8405111e21ec68088888ceb216433a8405109e3404429477b87ee1ea213ec40504f91de620283f7104d1c261fb8c22836f3ee40db87408dfb0f242148ee71d551a5634a8a7a889714f432b86590c52112a351c55518e50eb61d686cc8d2b053c4ac468380ae014c0e345f9887612dc59945bb894a1f1a1fcc4b118490f3673184d51c550ece5cf86f71662020212ec4f903ae09742c040518ae215bc028439987fa2212155c4a50dfd0a56436887305ee216a13ec3f7106d092e1fe887c842b2adc63840c98aa214247dd40b78482032405b879c8193085405b83bb133102de05b83c7042902de06480b70a3a142429e86590f52413c2d542478b561dfa064c215079e14e454f87270191044e16f8694816f02dc089851d0a1214f4351865684370edc3d342138efa0edc3bd4113842a0f3c1dd80b70a72044c2458a9e822715444fb84a3106a2ab44f940c99eca085205bc2150a72091c06483c70a3a14e47b280b70e121eb205bc53d0cae184c1d3871905aa0e5c05b8f3f0f4e0db43d4832f0de20cac1cc8d10819308541e38215079e0eec28e824b0a7a19542e88277074e144c08984b31eca2ef4552821b04fa2524064821303fa26aa10dc6fd05c62eec10d80ab0a021c5c0a68c10822708541e785391eca2a943938112849714e410a824b07660a5429c82470556144c58580f3053606145fb43b3842a14e4552829485571f341d987ca8497085429c8295042a0f341dd853904962afc20582770e4e2912125c2ab16fe08541e783bb0a3a14e4089824b042a0f341dd8abe8557085429c82950ab208541e683bb0a2603cc55f424b958214f432b85510a1210e438c85bb05aa092a10ac241042a1e74155821507f222d4245846b809626521fcc5410cae18a445a85af205a267a155c2150556150432b8509171220aa155c4a50a72085415589e30e12255c5df42ab842a0aac4cf85410cae2da44cb42ab842a0aac25885410cbe188c13b8cff161626744d381231f22266a155c2151325092e1b2821a842b0854155851d0a76195c28488ed04961a8c28e853b0cae0fe42848b89009620c21fcc551114e20542538c7307f22302125c46b0a3a14ec32b85390496142434185f90d472e243bc45f98a3a14ec32b8509171214e41ef85f910691a0e25785110a3a14ec32a85d10cae14242038f37102d11ae29c824b08d62b545c2446b8a72092c29c83e1138217e43d0421585561a8c28884af12d6278c245847f0a3a14ec32a85d10cba18e432b85db042a2cf4235868315da012c4d5446b88d61e644a5883f12e511ae21d816112c611ac4a182f712892cf635182ab0a2212bc4b589e308fe085428e853b0cae176c4538683116d2a6e2c681db09ad085628e853b0caa174432b85db11721e844d48a9b139207f410a49e38a2201a407946a38a3a14ec32b85db055612bc28886a314b6278c57684af0a22296c28e853b0cae176c29c848b15360f8459e4b71815602a439e4b578b1a05cc0ed8b229607122c1f049e38aa212946cf8f3891db122c155470984ee13fe20584fe8d4714e415586a307e215442528fcc8daf05844e446a384ee13fe2458a4487d705e471142ed896201cc0fa84ff03810aae28e85090a76195c15588ed0556154417689e907d626147e683f514050fae28e853b0caa18244fb84b104ee1c243d68a0307d641ac50e8a0d177a13b433242ed85560bb428e853b0caa174432c850913ee2dc4552898516ad0aae17686a30556128c2a888331e710aae28e853b0cae18a481684a30aa2144c36b840713c60b3c0858f3907f20aac57cc78b028a1e52155c51d0a7619842f5811d055605ec46049e38a3a14ec32b86550ba2142440bcb8916051b5e28e853b0cc217ac29c824b0dae1e9c3d587710ef11b5e56a8817106a22fc0bd86d6902f02ec0608cd68d470bb428e853b0caa174432b85db0d46278c57c8817024e2e2a40bc53b0cba14e412582770962205c3ea806901e6238482a85d495f3147429d865713c6128c2a8853907ba2cf43d58af90f49278e5b489e2967b14e412585f88d47147429d865705da19542e885db0d4627d40938b3d17172bb441f8925183a22da4fac27710a312c467f46a385da147429d86570c5240b433085eb0caa17442ed86a3024e2cf45aa8aed107e048c492854d116d1a8e25185511e72147429d840b0a72092c13b8b0b069a214435183fd0f55214632a8eaf13ea27fc7c186ae8d4702ec5d288c885db271c28e853b0cae2e2c4e0860105da20bc3d08d5f137d0bb628e853b0cae18a45ce851310a2101c167851d0a76270432a85d10cba18e417689bd11721e844d4846d181e35844e486a3139d21465c5885109462efe2a88f389717147429d86570c522e2c5ce4817902e2fec0794b9d938e40b45c8c8b9028a249a5c5c51d1716271c25882770a76195c3008cff13821f044df4b8b938e14742a884a31b3e31c25bfc1fd135123b65c4883a8bf317e479f88ec95ab419456a42ed8a72091c17687a096e31eb441f89b296af16ac5014b3d824e2a6a585c55711912c0e41a882f0ef220fc4164b018ab22e2a374c28b0dd101961df80648ab7) (ReplayFast.packedGroup 6 0x79e257851105662e3c034857307e2330c28b8b3a8087079c2038511095e010a10ace57093e0c3c1e6418385121bb481a81831b8608d20f3c03503e600d40f3804f066208540f285e310e2330a11bc2b70ade117c05a8236842b14e401a84d504290cc6265859c83cf00d402786ed1d76411c408403588fe00d2096c72b156501ae29a818303220cc4433807f140d00d629c8035025a013c03586b5028e12cc13981c9122a003c4088067163235e20c9c85914620142035c04f0d6a12bc0f3804f13a216cc29c806b032516ce0c883311645127e4af886083270f840f287290325079e0278035080e079c2ce84c90861079e2578035080e1444021c6e10085064e2f18779209e31c2021d04f03ca178c13e8c70806b00d402785390d6a00a201ac04f008600d20a5c289093d010e0a38b8a806b013c4e884af0a72010c02783e3054619bc0c9814b006a0a5c2ce85dd000601b40b7801110fa061c4ee88ba82970a8c035803581621124394847b012e32646508ca5006a04ac0f385cd0b66052a0a3c2890e05010e29c85d9095e1c1c027845f08822744021827311b9010e383804f08be11044e881930162010c006806d028d010e383804f13a21ad4058845f087e11040358043004e1ae47f9908b0d811c1e29c87070bb309d42ec4707895e411c027898104e6070442e8706930317744c09047009e051c0c989d184da217614482b8828f0a8c29c83df0e5211ec6528c99028e3282109c40504260f3c1dd885c9323122c0f7421587be10ca096c27509fd013e56b89d1009e085429c84ff04e209dc4c88923133a26642aa812c93a3013c05b85390cde2da40f980fd13a2164210ac04f0a72085413b84ff170a02dc10a8b8b8cde24525c2c04f042a02dc5378b7e842b013c05b821504ea14e427f421595ae013c0af851d209e2f4c10a4b7f8a72164256bc04f0a72176413a80b693a32b5c4e8819496d311fc29c804f016e09d42ec8ab7209e09042a889ca8bb312bc2888bbd0b21013e5b4804f091617625b4c04f106609042528b6496cf32e44f044cd86c20d6c2664a759f8231c2027c48b16ce02dc29c804f01fa07cc09b8249159d013e02788c311760d5c4608a75117d2d9e0278b67209e11fc5ae851916fa2d225b2c5090a822d9432b4b678a12013c82785410cae2df45b2cfcf0bd92d267e78c70809f122c20380b7009e09cc0348cc8809f013c2038b48809f11fc027426193e6035441a404f809e101c29c824900d24074408805110b205c45e2829916cd013e130804e958337740bd8e2a809f02dc2578511080e1b8402785dd16ca413c13e8cb90f6a23344f0893b079e2b025b2c40708620d6c26483610e361612130c2e10bba02dc29c824900d212bc288826106022d945b3cacf16cd2d963558b650a6d2d9e45d88a7118e205445f805d05ee314a5b2c17303b60a442c24b5d93b60f2450743998cb216ac32b855117120e642f6488f8b9e223a5a3c571039121867e788611e712d062458b268dfb048437e44e389c617b259ec405208129561be8a548fb7278c786807303291dce3ed87728e0f1c1c515ca2b03291646245802880d701ac26085909677263479c4b3780961e22598c3c30b9d2cb628b854f18e222b625488ac8c8f0ed432348ad895a22b2576c4d10e512ba626489dc8d4f014c43e87290d4d17c63bb85f0951f0cac547408989960222315c2f70c5522c619587fc84c3140422f837d176903ee07d82610b01171640f805d1161022626480890e25068e0d185c5054d2a2e59b902c92c7163460243b389620eca2e9c5ed0ba6258a4e5cf39139631c2534c40507ee2232426c14512e5204e40983ff1155124e06a836b09251bce21c8a8b0de50cb616f832c8a530a444268b3e8a4f149c52c852514d1149e2938529168d2b0643e81370e5129fe2538a7e8d0b3c7407486848d3710e434d47fb8ff62c5255fcb1d165a0bdc57447978a163682071c0e30f2e025a556cf6308612a66198815b0b0117ce2f98c7f018a335243ac5bb0a322a622ddc5091a7e14ec43a84010cae19642dd459f858a167a4c4c4a91311292e26d89729397146428e8a4a8fa3272c3e88123112926262568988954b142c59d45f19b7a35f46d78da7061a17c242bc0911da51f463e889cb10ad29ee588832b15f9221e2008886900734941868d2c8f0f200c3c34a45817a3c724cdc99b1b21278e5b281c09397047c08e8ad29007200c09087d093370c346c949738a163de24abc5530aaa2a3a2dec5bd16b9252e03485068e871d0c61f8b67081e2d3242cc4af08bd1dbe3b78d0a8abf21642af494988ba12423ccc799123925164a2830d062639c24a2ce6f061e39b2072c731061a038c04b894501ca31d24a2cc83061a32124a1cfc51a6110f621e8a3091db0d442bf488588160b9a123c405048d205e5d8847c902312bc220845e899b1c6c26647cb8fee1ff420b8810814b1f2c052478f8f1e205a3e5cb270f9511de20384768b2f14ec2cb8d6090fb3db46fb817b1b8921b66f4830f1bcd0be6436817905f121b664f80c519f9216e6eb830f1bb521660bc8e15187638b2429c311197d213e707830f1c2120fe713830d1c49209e68b902c902f1e4c1dc89068f9b272c802901e8f971f2c1e583b10fed1f2e40183b916811f1e1cf8e5a8f3b3f4483047998656)) (q (ReplayFast.packedGroup 6 0x287480689b2867b0cf41f24253882e094a1ccc4a304810986130837907320a4c1db83f70952308c3ad888b074614f425a8439066e41ea1dbc39909520de413082930482154463885d714750e6613e83988747222c6118718873312a4128ccb904a109861208bd304fa12a42848c7109ba146c4d689f304c2110a1bcc035016d0dde284844b09b613647fc43318aa6347215fc55512e50ade54f83b7079e1e9a12ecaa109ae0d6c374413d827a097215ac17919ed0ace2ab83ee84db15643ee423d8aa608f212bc4bd0fad07c629081f08327147c57d4129861a300a021c723020900d601a86b5000e00d40948539032612c40f98c210cee010c14887130f7e14a429884908327064c003812902be2f4c4c2867b14e9064e01a81290e1a09d426686ba825300d435a8129032507f61458702832700d435a8035000e07f40c9826d16fa095c45688b70d4622d2136c9850482154413688c3102a1dc445f426d8516090451280d30bae295c44e8931125a34f4497419384ae064c01a88b70566175c13642b3916a147413d88bf0f160eec2cb426d83fa095c01a88c7086e22d428e8193116e229c00388ad0b0a09b412084b50a7606047e442579f8207f412b824084db001c29c83c70e4e124212bc5090a7a227432b8b891045064e29c8193006907f601a86b503f9094e1b58af083fb14e40038035032624cc5bc883b0482267c4d9818103fa27dc12b8a02832709b414586b504920ada032c3a71545013e6438aca806b064c0278007143a094c01a8a1500ca08b44f8403584a6001c027853904e612c40f980351c0e1c0c124828d0766124425d835b09ad094e0c98843080a001c50e84a904a32e3c6708c70846f0b7c49b41d5849200b20c9c04f0326090430d86570c7a18a432e8273096207cc07e85d502fe12dc6658687065627542428a048327013c0c981d5045b01a446441d5800e20ec38782408327001c4f48193141a0e8c4fb41938326001c462803513b2012c3d64193800e27a4200861b0cae1804373837713ed04a629c81a8809f001c0c9804f131223346458129142a0ff40e6c55b149631c2094c04f032604a43da81cd0c5a19740ea872713c107561e78ce4839b2334645812ba05a0902094c8cd13e224ec16f82510c5e181c3e089fe809f04ac0c9804f039a12ac30d86570a9e14240c18128839b064c095861b0cae18a40e68727025b04b445d41cd809e060e30d86570c522c5c120404f8c3619642a785090952013c6a38930809f186c32b8629009e2aac494812d8d0e0902095c193000e04ac0c1861b0cae18a42558145025a166c2a78423090a2a9a0c9c00703262872001c0031c3d064e0038933095a32e41fb8a028307186c32b8629030622f45af8240830723dc2008b2c829313441f7412d8c5204b4229404f8952013a096c76911dd04ae254865b197104a634988c2811b0f2462d408b80ba210a027c7791971010e13a82b4806b0d7435d402f88020f0c16c82b2800f11fc245804f030608dc0c980350a72001c2ab88c9174e155c464866f04ee065c2578533041611240e683e3049a2a5c1988ddd1c0600bc0ea81291c3605240458f34800f12bc11b819302be094c5e9800708be010c3b38ff306f204b2003c4af009e064c0c1825312a208dc0af829703222c9c29c8035049a0b9417081831e520dcc11b819302be013c299855701c2144409686fb07c2377472f8e1b1cae1c0422a802f02560afc0a0850705d2400c11680f119623c746ae808d000d04b67f9812c84a708dc0c9815f0a722e9c55b904f17a63ce20c1c183032508de2458237009e14cc0c9825309be1992129c193046e013c29c80350a82195c2ed82970a2212bc4b584090aae28f4126842b003a006c0fc816f15c224fc56781fb04f61b2436a82528497031466e423796fe064e11b8193168108de4ae80350326092a109c2f718b9064e0278035046e084c25785110a720f140c982e5201a036c12683990036014c05680bf0d090e6617082e50a66190c203829701020e641b0837d08590e6629985570a221bec22a850686f331c428c8b5c867b00dc3ed424b8a1215041cc853911260fa479c824d179d084e125848b0c2a122c125895d042632e2125c48b006a079429d865f0c46092c24f889706f22e3c63884a5067a2b74451842716e90de60f2853b0cbe188c1e688970cba17d41bc8b8116263a745ba449f8496122c24f895d0bc61bfc4358b371041127e1258237080e1444167898d03ca14ec32e863909162e3c24f8c70832709340c9424b89c6079429d865d0c72122c4ae8cb910c2224c44884051a02092a271c23709c600d42458511080e0b3c4ae8cb903ca14ec32e8639080a07942d98241106a20f425b8d010cd60a0442545b38cea2152271c48b03ca14ec32e8639209e32e424fc70911150f365a18ac715ea256c44143318a6609bc14985b711310ace28482b30cae14ec26c903a856718042714237906625747e78236855f370c2f24237947631c210ac07f0539079e17b8164808714045b88a32806b122c01a8b27006a010c1d3876c808714e40f78035809e010c19880348087010c0c1c5390051010e23f803503e600d40278331006a12bc027851103ce060c10a83f100d20abc0214215a09e2aba021c035009e010c0f381df0a7208dc1f08f290429) (ReplayFast.packedGroup 6 0x138608084e10da11b0638c8240882b048420a872c8d73058426c44239aca02da15bc53d0cae18f4120843909461c6405b85330aa21e5421186b9096a1b0424e8181056e1e7a360c2410e3214f432b87950aa20cdc21146b98872128c19b84988af715ec3f2849b04f61e7c0bf82c08d3b001c4fe469b91020bdc434411d8d360bdc3f0811d15611a6e3fb811d15891a4617b8a728c9b05e4716409b8ce602fc04d839286370c6c794462b917e051449645e399d6031c6b742098f72082484c45df992205ec65145db86c6101c17344e589221354272444b9fea112a2dfc08f00f514d666c815289cb1174567432386463dba26cce05021a35da1b8cf2715020dc20e2c023179106260c481c483470a040d144cd9cd61f1c68c447d948e124223cc95f1ebd11c61958228819f033c43e44458a6602da21ac3071e520c041a48023017a250a1e2c36b0c550dde0078f52869f0d3c18783111b710d3e6d683171b5d0cd6429884e8653232c39c893885db00d43cc418b8316057a11ec36b082e08f2168c6910af90b2625b84a307890b0e0a18034858307fc66342b785261602142c50b13b108ae4368317159908a6252904482d714f430d816a836f1d344f0416b8a322c3a0b4c24d0f99043e0878489091600a423f82c902d211740b581b71e4e3ef412482290f9a24a2114c2c90f9a180c2568b668387209465c886a836f1224124816b15ca02da0b5c16909161174087847f059212242d1824517861f345218b1511e22ac46b68b0c82d312bc4a8412d89ca26f2013c14f029a009a045c097011624ea087c12d05860b440b490030b0a13242448703048a02dc02c848b021e05ac3e6828482d712bc22f847f0b121224245810f128a22ec4ed816b02c226520b5c2491bf104b60968bc882d3040c096c34f0b09043e23f848b059103de5c889c6815314ac0e1405f8d5214d402f403b808200ec1f240658816177c1b78aba80bf01944fa805f05aa19ec254837680bf019413b84b100be102c2898a3707290196224898500be02a4120855100ca0fdc2ec406586ee019479c40a98892261402f8539090a02a416a84530c5a197415b854081530e5c1d38a4c80bf102c22480e10a7202a40b4856504ee09c413a80ef01ee054c126805f1a8a043c3398cea80bf144c3548539049a1214035844917222be40968b5502461b8c6198d3700be3602096cb9115f21aa42428539049a04b42eb8cc502d624fc354822b08ea1f7c57185770d4905ae28984d908e21a74217412d95f21aa4289827b0ce629e41d3837f0a8216fc32b81df0c5204b4283847109b104b622481530d5208a4567812c82d305a41c285130a7211240b5824d00d202ac1c582d5081612140de82eb058239f45848377086a2f020b5c0a90a261ae20b4c6a90816112429c816b071e13f40b480351192054a0b4c40b071e0db427e80ab0a2609342cb81690c9a1c020b5c6a9036e12140b541b7803e1b020b5c0ab08920dfc28986a90d9214e436a824d00d211140ab80a9099a0e9c20587cf004e06dc0de816b00e60bb44c2832908f2058c49f432985a61f3419485410cae18f412089ab0d3624a20b5c0ab0d521b2429c844906fe1b5412680690152144c0db84450f9e13341d3840b037a0cd4114816b14d6175c3e685e31612150479c86570c522f0412088bb01e6176c81643358a26102c29c824d00d206f4055847d1db22c840798f4b06691b5605580351fea054c21681570f9e2cfc0b488168d9314e436444cd8ab21d8c26646c986fe144c03486c9090a2c82364c751098a1aea360c37f0816193405585130f9e01a43a046b9806a3fd4034844a8323057c0c846a983aa02da2d9c5b313061cdc4bf40019d36384c7488e3708ca0002351cb6114ba0584486439b8736218c5a2425f8a2e31c204ec25f013916f68288eca8737218c2de40cf873605940bd817919cd030e06780c2859b0b3451c4697875e0ed447a439b82ca0e6c3544529817a1d4c00680230a51068e0f081a28be321f42f8469380e63cb20d0cc5d1bce068471a468d8b1e076c78146858fc6202c17b87f88b8b3f442bf420384063be22cbc4f70b2d084e4788919120e17143c7821289d70d241818fd109d519f61ab8696816b12cc7f2816f016a01cc49e4441896611040a6845e8ceb14045b786f48cb7306c3b245e58a66155c28884550bc917de20985f68c57103c578461590121ff4315880c8b6314bc2d845f78a4215e433e8d008beb271c09187ac8bcb0b941be82e10d19136629a84d88bb7051449445d991820514497423984623cbc05f82388b9b14bc28788d3046916de3f68b29023e21da223c099088e02fa197c757065d052e78d88a0826307140e48131029516ce4c1879b023e20a22ccc56f0579165e280850515b10cb628584010659156e16d85f71a1114a6175839289c70d9c1d58b5a89bf0d5c2cc44dd8ff62e0a26dd08b0f691366836808f046113360ff81b68977062c548449f81ae3b4a225c42d0fe904a60948c06885b009469141d58a7210b40f981d506f110b6224842b82a600d2213c4ab10990fa629c849087c7092457243cd804603621e2cfa51002189a1dbc6290255056601e815901590de6254837887472df4638437984c2050c13e81cc84c309840038b79000e09841bc895d197227dc28d8c710aaa))) (q (q (ReplayFast.packedGroup 6 0x1644019801b08fe122c01686070cbe186c44f8c1f1e3100b601682d910d6217c432807986563252016c077005a307c447407790ca2cc4444402d894a00b4017885e805b0cac0168f81045100ce244847f1442007c37f803280e3122400d89908067122424589de805b129485185cf06aa41c200fc01f005a1354038402d805a122c23f84af0692135a016c48b0221007e00d84890916007c219842f17861354204802d000e11746a980331b560434746403383de39ec19d8c5c805b00b40198a7b00961e62019cdab01a23a2a016c7ed0fc21ca43c982d91c6205ec73b845d1bc5007e245848907be006e23f8489091612bc2888407086210bc1a48355099213541d3801b00d2337c0168077049200cc00f8a2d00f20d9427b80b90d960934556847d08ee000c398808b144221a4450888d114a35ec440408b83ca14ec0e186550c120e943be804b1035007e16a845d000e007c0b2890d123a241c2f28701068101e604b8a2c80ef364c0868e58806700b423f84070862122c1a4801b09aa2f0c244824909ea001c0b2824d121a0bb448386b50e023a32016c47f080e10c42458349003601a421783a709922f0c2448511005a1644019837f07162ffc059807709ea08940038a210a4a1c2430a8db313be031c401407798a6394c19d8e468067122423f8407005a164425784310916006c0348cdf085e13540198077000e11742c480df145901de20385a5069201a41d38511144201dc292801f00a2185422a82e506fa3c741138233016500ce244847f080e00b42c884af0862122c1a4801b00d2337c2178511006601dc028845506fa04e203bca2102ba101c22e8fdd025e354c51680770d2a027c682873111422294396819280671224203842f09160924112847f005a16440ae84310692006c1d3800703ca14ec22e8fdd025e354c32e8a2d00ee1a5431c809f011630ac125883d0f0a11a43c4401b880e10bc1d3843108fe122c1a48489095e00cc00d815d1fca01a466f802d0b220374124821f00f201445168fdd025e354c1b780770d2a09ac27d81e50a76197431c860301ca20f417b887f08d2220a03cc489080e122c06e824908fe006c0168591095e10c426484d51fca057428884f517fe001c0df824d1442137468286e101221c2403c89df0d22064a06ec47f080e006c0168b8f0912164421783a701ba07942b240df89ee14141b7823881bb122423f8407003600b42c884af086213540348cdf006610bc1d3848b06922884292869b0c2a037478e80510d96354c07440dd8d3612bc288837f016610f422f8f2f0576277c08e899a816714dc355402d8862132455685850a66163a00dc033080e10bc21884d509922f0c23f8489091612bc00d824901ba00b451086e301660dfc06f848d0b0a06b426c855f02c229b206fc47f0912115c28885910a6e25bc4a540b388fe12242938407085e122c12483a7145a13dc3a98aad1e3a1852016c0b30916122423f840708621354217801b049203741d384c9095e144405b802d0dc2381c15d825d00da2a040608f1f09b202b40748f1d107a1e2423287188167122c244847f080e10c426a842f0036092406e8457074e12bc00680bd029e00f401c80b31e3a13dc55687230d0a131c30a85090c36136c32c855d048d03760038acf0dc5006e23f848b0912006c0038a2113be0bdc34e401b803600340198407085e0e9c218847f09160d2424484af0a22115c0a7803d007202cc03484f70b2e2ab439180dd0499006e019840708620d841ad8489095e144415682d3003a006c03b806901be337c0a88a2d0b2e025e04b82d682a3054407980ac85a70ab422b8033080e10bc1d3843109aa2f0c23f848b06921224288847100d213642cb82d30df62bac28a85330b221a8437189df02f220fa350cb8f0acb090413e84a51a7d11c60198407085e0e9c23f843109160d2424484af0a2213d4516895909ee0dbc0a68aad049a2f1c2c880dd8dc2037427d81e50a76195c31e860301ca20f417b887f10f611c444144fb94421a6c07289de89eb12242578511049a1ad42c88f6b150201a423b42ad8066101c21884d508fe122424584af000e007c408845f0dc61cf44ac84fb0a0613d4567808f19be08fc04bc2ad049900ce203842f074e10c426a835508fe122c24482d508ba0b941c58007003e28843718c6b0d4215942728c2f049217942c8870f0a4a04740198097019a18563f087cb0c2a1fda2b2c2e5080e10c423f848b091211740038a2118d6159437184d5003e10bc1be82e108aa13242888139044e13e4383873914aa163c2c247398912179438442278a0e1bec3554139849204e4113424b819a092a396c8a106562232394c8b11019136e82784da8e332cbc0c6408b8e32022a301c60312be2d9a391c4af0a2225ac55a470f99a61c3a36cc4a71971079e0ff877280f32d8c54e88a11316017406a8c30803f01dc00e816f003e01e417e80070eea1d8436c81e70e891c6613e904f1971070e30181c28e1f2284440834111191c2612084b71451068e0c081a28a4b147c2928b4c887f10fc22f47079c5a05ec6f0419f8d6a067a038c489091610cc0388430880b1014256864e8e03105c49046ff85ee27f2374c05f04c11b8e510890705ee23c22d7c5af11691b566628a1c8da32be43d6422f845e0742364c50d132d) (ReplayFast.packedGroup 6 0x265c19d836707560b74201837502721812059c489091e152c27b8f1309de0e4c05981d314890d067638f13134d0cee6bf8f13133220ac4d0849703c20bce2478489132a156c4cf40fd9e26120c0f980fd10f90b4e28588c48587006c0a941cd9eca0b4c12084a30aa20f1c1618c71039a146c28c81430dd227e2176c401163d0b4e00d8a9285870fdc4f983bb012d073e38980810b02073c26b42c1956e19420d1c4a70345097e251825e856f22f40518814855b29e404b42ab807e306c0568cb508aa024a153c2d909bd08a61fb8228852b12b459e426b8a361b4a12ec3cb1871095e1fa85ac8497295c29342478aa229fa02bc0570d4d08e62a98970846709dc1d94229894a428a113c07f069508962c580d88437259453141ed88ba17bc2d0416d829600bc0f08a13118603944ce81d50492283423f8a0f02c205b2072c1e1005e039424581ed141e00bc10d84b50b3a298450a421b83c21eac50981ed13ae0f3c50785190a76195c31e81ed141e28041208019887600620f6c47f03c200bc072c0e5141903f62c4817501f905b6572858f09b105a61c382e6805f09040f689d70436284c2528169005e279a0b4c189141e05b410d8a1304820624507805f02d1086e0c48483141d07b60c48485141d06260f08a13016e25740a5846103c2062450987eb0cae18f450a89c5048210ec25b849b0fca19ac0bf89b103c709ec16041898312078624789d71186070e02580968313284c284851903122adc29e8657048206b62a884a50bd9064e2528d428313052c58588391426142482d8657171209020b6c47f1419052e0a58a0f02da120c509414b82da284c2448241141a2d540a58cc1032626c20a5c9310302112421d816d1426230c5aa859b0d8a2a2c31389c5096a12dc2e88633142a052c2ce899c8307166c7d185f882db24c412084a70aa205b40c18a0f0a320e8a0b6c931095a060c507816d035a0fc40c485570306283c28c89310482057c21d853d1362195c33081810c7a17ac24d84b5148e271405b875b04f60a9c46141ad8306283c28c8b48831328542a78183141e146449881ad0312283425583a28313122c0c441ad926214e42568183141e16440b6c16d1419060e23f8a0d0d5211fc506893111862d540c18d670bae271414981e113620d14120418388fe230c4988a0d030628520c9c15f16f906264988a150a2e153c29c8509005220e42e0840481cb284c382824101ca0a3c2ce84b504ae09840a1882706562802072c241087212a450980e5142905b65aa907482d32df434c826082bb2a6c26c415184de07b40c4414b966637ec0f1413985ba113a08ecad106f21b9a019ca09006627f206ac3d5012e0f4406a811d02722c044ab8a1313fa0fcc09185ed139a182c83586b5134904e606a811d07aa0f445808957074e284c79589fc823b0f5450440d587aa28241ea83d1012e035408e83a7142627f420787370c3e184c019411d8fa2043635a81a881ab0f5450483d507a2025c06a87d11426317c1d385531f661a3a06ac3d507a2317c04b83a701aa289477480d30bda187c0868a0902960dac22140d587aa0f4462f8097074e255c2f686670c16187c308863b0272121451080d5021b2d2c5b98b63081e047206ac3d5012e0f4408684b50b3a28240a580d51425052e1ea89fc81ab41ac3e1884901aa28ba09cc5b312e904760a58b72821b10ec24d849903022a3a06fc4390f2d03760b68cb480cb09d41cb8065147e057a04bc0970f5a01c404880df0f65025e00d87ab07fa12243d9848b0f463aac32c850904821544252864e80e3037404b87ab00361eb404880710f65025e3da87a3012e1eb408684890f6504363d1821b01221eb400d87ab1ee6197c31187ef18b5037624787b30122122c3d640b38f56025e1fe84490a9e03743d6809109061eca038c48f09061ebc3d680710f6a1e9c29087a31a12189c3198d010481024629c80910f5e043404b80b30f69043629c86a901221ebc12084390946359c3da80e58586319a038c07101ca1e8c24780e50f461ecc80782df0e4e1e92072cd090c5a197407280df81be0902072d05b0f65037e24787a305b617243d440dd9a3a1eba059c4b90845025e3d980910f5e090421c861b0cae18a424286b10f450246120843909461ecc35480970f42416c32b86550c7a3abc05987b5012212dc2bd40b3848210e425185191d72050c36082b704c20b7c58587a4812f1ecc28c82410872128c3548eb920b6050c32b863d012e1ed42ce84b5093605fc376879f14ee03f43ca40978f66416c32b863d048210e425185191d72050c04884b70986126a048c7b30a2e1e54255854f0ef631c2045ca77048101c624187ae80671bc4120402d8912164200dc01b0481007e2ae8874803701c4019801b08fe00b428c8aa7003e15441554079a01a02dc03bc6e50516132c2c2402d80661544016801b094a16ea016c48900f2164200fc033003e006c23f848b005a01e414a808b10620f0c048884705b214747bb80768123122c23f8033000e00b403c801b003e117414a808b106202dc2d18589102a20dc415832b05b20584704408b80f21224019800708ba007c24585330afe132441886b505e605a203cc557006611fc244848b081211f42228aac805b00cc00d847f09121644016887310de01e443c402d8912)) (q (ReplayFast.packedGroup 6 0x40c2ab851109160acc06d8a5f136e022402841ab86da22ba028cb7d00a2414c1b281aa811312bc05683b70b2a0a2c0cf82b3178a02221e1c583095e0acc00d83b70b2a02b4145847f0a2a14ac2458fd116fa0d944ef801b16062ba2145cccf09f23a5a056c4af076e1654056828b130d0d960e68364815b006c25786eb10b212241e3857f09ee0acc54080ad07850f1e375859d091212bc00d83b70e960f341e38954879b006c257874b091216041e3c4f707872c0c1c943b785221eda107c509171e193a0b5c3b70892083c0b589e10a2e1b04130805f077105ae224820f02d6195475789e10482276c2bc89d3082e27521dbc143076e195c10441bb83762f1a0d9c0a503650eee15c8a2087730b6c47743b38822105c52941c38aea0cd40e188c0875315243e643a59a920d8a1d1c4c920c10e5e703854900110dfe1ed83798012085a1bac54909b10cee1e98008866b282c19a833b041e0dce2478a088677122c4ea433593aa0cd4245833a86cb2f4c661434d8036280a19fc01b0aae144c203853486771ad40ea8a02866b0cd44ea833b0916280a19dc9af0aaa12a42248c230a7a31c432b87f304fa18a4585805f18510cd680680b6866701cc03a86f8833b178457b819d1b9902ee46b891b1206244405d833f082613a4307432f94421a8c10d840f05710be60b089a48573296435c8906810f0a2c2c280870dc90ade1b48d4a854f006c5f44239895208e2067c4a505be3e4c82440ab849a02c405580ce854b1c440c9428d9082017449c425d95fa2c441e28b04824b02c42898124841307342a041e1803605b20e5ce3d1b2a0a9471441c982da0ff47b284ab16c906fe14682ba836f0a3404041b184ba42b468441ab81d21cb4434889506ae39720c5c22b02ee0cd20adc72f079a099a0a4cf21039104e62b689e30ada28ac1f241358ada055c341411f836e277a082cf1d012d03f6072809715aa047c41740dd91ca207c0908912819f2b4464040ab8fa21e1a051c21f1cf9019625d815e809f10dc21340418da21b9c23d8145056d00565ca8b970ae5002624184891e2603041978009091e1f9c0328f13012e00542c4858b06ca3f0c17c4015812e0cec19780090fce019478980fd054e33c405d846a8013120c004801500821dac1cb80ab04ea350438b8f13037e310c197818b00120054020876b072e02ac13a8d410e2e3c4c0df8c4309fa0fbc1b684f70676102c1a6806502b606ac0d880cf057228e40274041802a010422c809580d20fba020cf130082005404a8487037d025678980410b96072a020c48300120054789833b04ea102c1a68065063601a40a480ce801300542058009008211741c740418012005427e845b07dd002600a815300121dac27e88c88013028c7fa842d02a6005413a840b0a1e01040ab81350a8a01a400481bb020900562448f13002a025c24786690a52030a00ac097002a082478980dd07261d4c04a40dd9e263cfc1048095865e0cec789816d16da0ed469980bb1056047c6dd401584120cbc032833b1e26025406e809702da2db41da801481bb16345d78481090e172a04ac0a301ba04e42a284831e2601a428786ab012a046a09cc06510fa0cbc19d813903c10ac65aa86d1023e042a104c0650676028c789850f0a561a7c8308e9701820ac462c80cf0aae23b42398208865f1db424b80a3065e3d4421784330ae2135415c432f8162046a153c04b12d224a20e5c48302e1019619d809700ca0ee424788ba80cb019406e811b8186025a032cf130676025c79f83730176019404b811b19c50196032881481bb3c4c0604065812e0cec03283b911760374345869681bb0cec04b8065076a078419d840b012e01941dc8f5b11750196244832f00ca123c173406583963c4c0608bad1192143c205806501463c4c2a2848f054e0372197c1cb1e2603045d682750a1e34841ba840b0ed613dc282832f037a0cca1bac48f11cd0dce78988b483973c4c19d8097017622d20adc15b0396301219dc8bf091e0cea1b5ca1903910d960f9815286770cec04b434b86023ca43b2433b8096274a179c62b13ed06fe2c78962809f072402781be830f061c6a78b3e854f09d42878f97037a35440af4183837a2772051c2a70912028c4fb88bf1e26266476389ff05e624b40c1824085e709cc0f984b1048212dc37940a3891e0a9c0518d7f1e260bcc45a88bb06ca025a179c48f054e028c6bf8f13012e0bcc0b6849706761ae4235433b82e20ddc1a542f39afe3c4c19d82a71e261ae4179436581760bdc1dc84351a523cfc65e434b8b1216342ef43418b163f0a153cd7f054e35fc74142a7891e276a051c0a31afe0d045db8d7f0146123c4ed834113d63b1c511834b092e0a9c0f0434b814635fc4fc43418912123c2a580a109ee3c4c1a083928147152c05084f71e26028c1c9848f09120d060e980b3948a025a051c0a3016635fc789833b09b2058445e433b8b1e163415d4139876a025a051c0a301663b1c4ff813903c223341b3848f0912278450e846d0bfe106209cc0a31d8e0dcc24b878c814702cc2a580a3012e0ebc05d89a31a29028e09c8497106a028c04b413986e62adc09c848f0912274c4fb82dd13ee153c2548aa4827307841d484131ccd02ce1a0854b014214546bf8f13091e12244cc89a1116a26544cf82f70166) (ReplayFast.packedGroup 6 0x27bc50484a5056d009e000801b023e11fc2448029004e14cc24585c518be255c510816d1082277c12089cd13fa04841ab82f7076212945e885b8804f28842c4802680b3091405b81a8800300040464027848a065426c400188fe00a422e814d005a09bc05a8489023e006c013807300ea07d47a78001048a02dc14f84d901560162000c02700e601bc1378559005a047c0148457029e14440ff808f000206bc42b82691dde370c04f802304460412000c08f004e01d423f848b005215640378511029a0c0c7a7801b03ea037422e802d04de02d424483e102062e9c2068183195a0002081c02908ae15640a78511029a1174244848b003619d40d58223014a0992047c47f0052053422e802d04de02d408f8489055e30b2013c4b3005200b474f815108fe11740a6826f016a122408f814f0036009c12280b7053e13640ad810f0156069c02ccd8902f2061a013c4b3005200b474f815101ba09bc245847f023e1d240408059004e069c26a8eef06a6008c18040278052006c2ac87490a22053402c811f005a122c22e826f0912040c18f81bd081a19d40d5802702720e4c047824d036504e600d848b09120f82081c4b309ae0376014845d005a09bc2ac84890916006c2888ef7081a05241f0809b055902360168489011a047c0f08841139a26e4514812105a227f2046c11f005a078423f848b01ba1fac33085eb0cbe188c32a8eaf020626f44e78abd0119040e08189e114ce20c2081c3c912b6210c2be883481bb26a441686fd1355036e0b288b88157075c06e40a38dee135a014c48b091211fc00d80070396028c13b84ff005219bc0818ba707b2155c29982970b8a3d8c0b7887d09961d6c4ef851113ba39f422a8ee30432167a051c1cb0146400c24480071452006c08f8489000e11fc51081890912001c24580db0156277a06dc007091227f2055c48908fe001c51083b1082617dc62d86210c1a2d4c5b140a3823e1224003848b0036317c13d80a30156036c452889511020d5c1d881f081b7006c08f84890916001c62f827b014602ac09c847f1442036c090818882732b4c56f8663158a0d5c0f840db8036047c244848b000e09ec05180ab08fe2884154818913fa17a431183b1085102ae5588b0510d22c544e98121058d028e24480070916277c0ed845503960a4c2998557091611fc25980ab01b60c04288813901460e2c1748f63043239f2051c47f0912001c5108c6f13fa0bdc2b881db091612cc05580db0602072c051814100aa04fa0a0c2e50bca2caa09fc0530e61028e23f8489000e076c22a81cb0a66122c25980ab01b60c0400d801d040217947b1819f027e028c0a0413f9fca062a09cc2e50aae12cc2888a5f0272278c1c0813e83b7072c149848b096602ac00d84890882216428083e1071e0e4c2b8833c8157006c2448007023e02aa0e5c489023e09140e541d79442086c0b08a35024221220e5c4b3003611fc2458b570396001c245848908fe006c26c821b03ae076c13b84ff0205076e245801b000e122423f81cb09b2086c0eb811f01ba3ca43718d9283af1364510816109ca290c1ab8670839711fc22081710912047c122800703531364510819585f2232a0c3c8e50f32072a0a4c489049a047e00d84b30a2209cc0f981db091211fc245802d032a135c0a4824f081a07b41f0865b030e12d41f08ae9195a047a0a4c47f03b612cc0f981951af1019e49e81d7001e019c0a441958352122c0a381db005a07cc139801b096607dc220869303f201d40ca893c83f3122c0d481f304e6006c25983630e06021409841f783b600b422e8b190b41076e35a81a9891206a20a5c241126a129c29c814b048215440e68f388297006c0a58ab707fe20f40368590839f2c2c03641a1848a0eea0b2c6d71325015e24481a1052e006c299806d09162e9c23f8057039e1ad403a816480af00747ff816f0d6a07e402b41cf852e14cc3df41a1803601b41ee4165895e006c245816506c6073a0b2c06d0912059454080971f8602fc1268f1c82cb01cc036848b0036122423f866f000e05bc0818ba707b2093454b4103956e22ec47d890715521b8c18c40db85c210fa036c48b01b612240568051095e006c23f84eb02063d8c26b84b500da0f84574406d8cf601b2081c051095e11fc275848901b602b400d82e51292001c510810303422f1c0b284d70d12076c25a806d0146160a0d0c47f095e13ac4a480070036277c5108939005e27f417b83b10341067e48389130dc62aa41d88e8e82cb001c4ef89fd05ee059446541038912006c1f040db815a1c82036c9d31f9e257c4be806d144102b6028890b095e14c424584eb0a6614ac12280b7003602b4298852b144214cc25a81db00da0ae426c82f7065e3962056c4af091613ac12280b71442006c056858915020ae426c832f017a13342328e58815b28840568dd91ca63984371846502f613642c68e28815b28845398a7b0f320bdc6eb817702f613642c68e2680db274c588843b04b90146244809700a21ad412480c11e39014602882e308fe12244a480071e5212bc15982e500da006c2ab851107160edc1bb82ab02de14cc052821304922a5a028c0ad09920edc05684bd095e1654145819f078607dc147848900a202261248fe680a30f0c147847f015a12f400d84af076e165414584890496)))) (q (q (q (ReplayFast.packedGroup 6 0x7c037835d0eb101be606806f09da007c1ae8081099215fc3ac8c0d00f2045c5d54079844201e2040c01f00a2007c28785130faa2fe203ac01f0a1e144c3ea40518a1e144c03e835d03dd007e00f879100a22fe46068bab1ea201be08c8bfc80a315a4287851308620f7200fc79100a2050c0378b390a2227dc289801f0a2e3f7c3668b1a803f12a4289801f163e0bb411b406f802a159c26b851100a210b403785610f2212d42878513022e302c5fa8c0917da05e415a807508c6021c05788fa80eb1444289801f0a3614ec32b86290e9a23f463c891680df0d4476e40518f2200542b384d7096a14442b5850f0a2601d4028806f08ea3f9418281c101020ca400f86d5031a0e7c0bd8bf081032f941cf8be280a302e428785130102021c04688fb00a22882046c0150ace135c25a80b90102021c289801f03ca14ec32e8639011a23e447e8437031a0e7c233408d8a26007c05c808103ca0eb4043c5111189020600a856709ae12d428884b9090a11d402788c50a1e144c04088fb123a138c55b84030d76207a040c4ed09e2144c354823f04f6194c47e826b123d01d600a856709ae1444287851300ea12e42428475009e01bc480890711e6241448482dd0ebd01d628787910a22144c03a8901120e23cc00f81e50d9901d600a85670ad601bc7f281c100ea045c5f240758a220bca037c06f02f605e45ed406f802a2f740bb8be68063005418a8bee802b01bc0188015012e01d45e5401580de143c28880810062143c00a803504990056288801517be238436840318ad215ac28981b5006101be04b85130162143c5d483dd00fa2f540668b98802b2f342b4856b0ace01bc066867300290206470832880eb01d40668673172501e6288850f0e861aa41cd40758a22144c06680c7170e0d045d0406f903a2e8a030c2a5143d0166286841100e9013e02c848313b60164244824100c2129403784b7009e147c520828513da1c2a030c24100c222ec31a807900de17e44ca406180b212244ec850b14823f3c030407980de147c0278a4100b212244ec8285086e020412084a315fe01e4385817f03c50206530806e80f304b4385407586d21c7a027c059091229047e789d91176013c49440738a923752037c0590912095202cc9df00b2006c5e089df00de14247e78479041101be037802713b101be4ef82090cae11242848fcf16122f042f6405982d62762029c3751c1d007e120801f00a6082432b8ab70191014e02c8053004e015a02cc2090cae015400f8ab70a1201bc02a801f008a01cc0b683bf00b101ce003801f008a279c4df81cd082901be0d6889a80b3001c02980e5107610544e3405580a60164013805480c30e642f6405980aa09dc1fc8297008a016411980750f7d016602a827707f2403414b804517b2016432186f680b312c413b86cf0f7d0156284801f156e082432b815f00ae1eec4a681c90db9007e00f80530412195c02a8297008a190c00d84090aae09dc11980f307f2238404084bf00c2318202ac50900aa1d3c55c872b1ff501560228665003f098416180530412195c284801f0d7a2ae43958054803f12c40298297008a190c10486570a121bdc0408aa106c212e41308fdd003e079c4198bd300a9007e25c82090cae14241498bd308660e9c00f805592ba17b2022c06f0a5614cc029853114420164021801d02fa015465d851509f226944fe8a1b141209041fa84e313be0d745ac86bb008a01cc1398b3f03e612d437988ca80e70cac1fa8939051a091c06789b901a61912022c2410656286c4fe83f5134a010c258804480df14ac29980530a62288402c8043003a05f402a8cbb0a2a25044d289fd143628245ac824109c60cac4ef806f008b24e412389b9012e01141d78605024e17ec14a884080df0d7451084b1048a06540ae40598036007202ac52b00aa27ba00ec01d00ab14cc029c007016d010e21b843b16f5007600e8ab70a5627bc29589fd02da14c451080431436014621b80ae8087122c33e89de803b14ac03e40178bc206740cc8c4a800f007408f801d003600740038043002e11fc35a8bd316fa413c4e5401780a20072003c6b5003a001c22b801d000e005c22d82b2802f007400380431502005c28885570b7a0dc435b40439d2e005e00e801b00f214540e6853b0cae00740568ab70a6614c45e980171395007621580530d6a01bc02c808d0b06089c148801d01020184021856d00aa19da02cc6b500e6073428a81d50a761954304816d133e280c4fb906b012d0156148822717b21ab438d405380de007402c80750e262cfa021c275008603aa00ec27500aa00740058053026a040202cc1eb00de14e402c407380de1aec03786b508561c34043833300e6160c11380e680e701bc386842b010e1c9403184090aae13b40dd803480df023c36f808d0aea01bc18383350d6a07543e981cd0a7605b432b8613107601cc4d9408f8dbe15d40378307066a073435a81d50fa6098419f81d50a72047429d86570c021b1c4f4408d83fa10aa039c4e713ed01be36f83e880b309d4579401794ae1424120814b094e10ec4918925125a005c4954029960e34aa013c4890002009c806802908fe162408f8058804f006c0138001039a09045e9806f039e2adc6b5406f96fa35aa013c0010912122c00d8957004e073c4ef8241174e) (ReplayFast.packedGroup 6 0x373a00fc01f008a15fc08880070482007c25a832b003604ec228863f0c4a075435f401f8222006c39386b2803b00d4258826f026200741208027003e0a4c58580630382071c4f18083001a0914059406380f20fc42ac8b0b0276128c285814300c6141427c8207021a0b5416d804f01aa03941c9406384de051a00fc01d01ea00ca00ec241004e154409f803504de12c4098801d0382077c07a8140803b04c407a827b006a050c00f8293003a0904013813f0aa206b41378559006a06dc05e810f02ae091401e8104803f018c04e801e80c700d413d80f50286090401381b5027e06b4098826902aa018c53241b7840e127a0d6c13b19760bd408f4155804e08140ab401f8482009c09d8439027e03d40a1813104de3b4c06981cf03da001c0e7801f034d050665d8ab70281051e1128ed2823f047c4f3414184f63b140c64131800e009c09d80f5048205fc0d68960823f26fc5c68140821b10e425185510f2d041e122819509b103d6258826f000e154c05681d1003604ec2ac8ac3048207ac21c81d50e69022625887b0806b00d4040c0970097013c025814a80cf08b404081470d6a001c08f8067027502061398851006a09cc0f9811f0962022426b849108e603d4034808081eb013c1248e7d070e1f32044c1f3006a0f8c08680f5011202ba07ac2a11e660d8a01ac0350481019e285815b029a062c11c819c806b381c01a8b3f06b20d7c1248c21036e1c0a01ac48504e607cc08f82a3096212d438181dd02aa237c04b839d09820924105822102620a24033822d00d2020407c80f50be600d40f48106806b04ec5458035144d07d621c817f032500ce12080271d4a04ec251822d048215440d5866d0c32073c01941ef833a056c0b6818b0a420ff4209859283db001c120803302b6185c30c85210656190433f8f071f62127209dc13b1435010e09d8042832b04ec0ca41a1827606820f5c13b054d00ce09d803281ab04ec06a41e782761c220f2c13b1441078e09d832883c304ec2d441db82762afa0ebc13b0b6d075609d8b5883a304ec534417d827605f20e7c13b0e85073609d8956839704ec3bf41c9827610820e1c13b0a8d06f609d8ad0837704ec46c41b5827640fa0d9c13b1dd106be09d8586835b04ec34441ab8276317a0d4c13b0e29069e09d8b1c833f04ec544419d827627f20ccc13b1051063609d89cc831704ec4dc4189827626920c3c13b13dd060e09d8a4e82f304ec4c1416b8276263a0b2c13b1699057609d8b7682b704ec5144151827625d20a7c13b1271053609d8840829704ec4654149827623ea0a0c13b10ed04fe09d8be880df15640ff806e826f04dc0b8858f152104ee4ae80070412196428485aa820313f40804053860e14ac17b83b10b8a014a09cc2d9009d04d61eb8008806b050c01a8b59143504b61d5804e82570da41fd83388253393c72483e71aa9044669383d707a6049c693906107460f5c027854902221f32093c48905cd04864ee8327009d04762b68b46802b00546534119802a08ba08bc0151ded043e00a85bc820700541664101802a165a079c015040503ae00a844681cf00540e840e5802a112a035c01500d5037600a8c44819f00542374099802a0262064c0150db5031e00a89fa8173005447440b7802a106a05ac0150e8d02be00a86ee815b00544b54093802a024a055c0150ea1024600a8258811f005409d408d802a06f2043c0150589020600a857280df0054283405f8ce602fc1b7839480ab025c46787de80a31f340274007800e070c460848f00e200c6025804e805f0f2c027400780a228240038a0b00aa073c5018007066a282401785190a7a195c3148d08805f01440038a0b1412015402f8051000e282c5048055039e280a003ca09000e02dc504857500a2082432b86550cb218f47578241005e129c0408031135e083c13881ff1a361fcc02fc05f140900c6504802f0102090410486570c521afc31e86d9066e29f2017c2411412021c046802f00de26c41fe8030805f02341208a090412195475780071406270c00d880f202600bc20f84a5083902361208a090412195c3148007012e02344e1868716be14fc02789e50e4e00ba046c9af010f021c1208a09004e02342ae8030811b00540ff8a090412195475786570c7a014413b82411a3612c44b58575011a3a14128408d802a0144258896b141215d40468b4f07fa0942046c2411412153c028805f156e097a043c0150482282410486551d5e195c31e862900a2021c4a3827103fe296c25084af1a3625e45af897b00be259a043c007129e282410486551d5e404c2d38a0912ee006c0468978810315d40408a02800f021c04784371412001c5058517006a12a4108408f9412021c0288a0500be27942e18090811b082432b86290bb204aa043ca031412001c040c59100a101d616d8727009d014604b8051069a01d2028c08100a20cd4611854f04fa0c92040c05106e6013a03cc015059d01d60e1807100ea0144247804e80eb28245088b7d04823f3c10486570bda32742518027140501be00d8a8c80a3012c4604031894a32e200fc2df07d90056288851300de013c03a801505ce04a418a83111801005600a807500de007c02885110a260b9c601864918ca2faa00ac07500de013c00a85110a262fcc173803080df007c28785130faa)) (q (ReplayFast.packedGroup 6 0x16401a8003003606f4004804102a61b9c0de82e7077201ca02ec135037900d6204843104ea01a404640038142101c19d801b006a04ec001834304ea1db407f83a7019210c469d80f11459000e00d833b006a054c0f1813b00ea053c0e1810708a618bc31885fd0b8e0cec00d813b00ea00d40e180030482040c02e8295034a1254620410d9bae02ac6ed4107896a0cec021815b033a006c09d82410872094c00341038676053207ece6507ce356a07dc1af02ba103c0b240d58826018c39940d3803604ec03a81d48167010c0ad404f861a013a055c30f009d028e188804e81170c4c0274085862a013a041c30b009d01de18b804e80db0bdc02740638762013a030c521047901661cb80348077003c01d40578ade015a029c0530b1d015e2b684e080a7076408c401d8086000600e818b00a6001c4ae815b006a0004752818d05023bfc0ce405387ee001a019c035095a053a013c1970296078c0d1401d84821544013813b1d4a128c21c803303a21944320801d02fe064c003401d808600d475285510276128c0e8864f087206340ad801d04de098c0fd81ff0312148c1418637000e010c0ad826f0ab20bbc1b4816d1586061a019c035031a010c0ad84b1003a09bc2ac80ab02da00cc0c3800700a6099c13180d303fe1f240c44053803a001c0218035031a09bc2ac84b1015600cc0c3806502da0904013813b0872056c0bf86c300a60624291828300b2192c0fd80d3031d014e00e8007008609bc2ac84b1015600cc0c3816d0482009c09d843902b630b40698060808b0a0c46a40438086014c02284891309010e022848f00862c2c24482e70dbe007c02b879d07b6048202bc043161601142ab8f9704ee123c2958489003e132426a83a5010a047453880890b163f0c07d881880a70114247852b0086007c029808316020dfa029c01f02da015c022848f0912014c02186df00c62c2c4f4804f012e06c44f5406380a6018c2aa8045091e013c244807705a601b203bc045091201dc029848f009e0a8c49980970bea0f2c2a685e90c4610a203bc50b00a6018c2aa8045091e013c036c8d1012d018e0298057008a122436f806300da025c4d98123124a26d41e088b680c70114247804f0912010c36f85571f2e2c2c80683f115062a14198800680af0114247804f021a0ef400383690aa6352a022c0450106018c02b81c3039a0114041806300ae1b7c0f2801f027610dc0f1867b12e5018e0218b0b030e01140e6802702761b7c19681e4808b010c00f82711602011403184b1004e007409d81b30b02090409f84b50996175465d82c080c7010c00f815e80a7014c0c68043003e00d40af807680a7010c029806314de01de35a808280c7014c02180071616123c027801f137e018c1b4816d15b60902031c489138d014e00f86df008612242478053052e01b435a8077011603dc0a9819112a6271c7d286270c6218ec2e389a9124e09040c08a77068a371c0d281df043e016c624879d08ca018a045c0530d6a12244e3805300da1ad424489530eb612d403b80f71f4a189c31d89a90116249a03bc6df139101b674c804280a7010c00f815f0105010e02980d5009e028c041807700861b7c00f81e50922091403680450eaa05cc0d085c507b22e9c4b6405381fa035402780b301461b7c00f84890d1a05b44cf8a1702c2014c4fb40fd81aa013c00f8b7d05b603d659a824081ab028c02180770dbe007c245848f0386054c0f281ab0276078c122843717c225ca059c0d50166013c247814a81ab052c24488c48167007c0b680b30ab622fa059c6df118d02a616d804e80ef028c03b808281471ad405185571aca045c021900d04f1028e021805707e2028c2478241015204ea051c5330afe010c29980a30dbe015c24885c5009e007c26483db070e0ea2051c5330dbe17140218057003e3594264804f02a60d3c158822a80871b7c02184f90a6614ac041801d03ca00d46638175020d010e02180831d2e010c04180a3091e3d8c02786df0f3a01e401380b302d2085a051c043010600742c14043803e009c07e813b04821b7c0f280a305aa3d8c02140a38356128c2a88aa48087007c120802701fa04ec2518ea50dbe154435a8491008604841d380d502fa160c577827b023d010e80680fd0dbe0794013813b0482007c2ab84b1092206ac660814d0352050c00380431472040c190801105960bec09e80a313c612d42b880f50926044c1c781a681fb090404b86df091e171400f86b5009e1544013816d079603f4087813105ee27044fb8111106904c62a889c9142e20f4088c50b09460ffc184871c821f364c2a48dae821b007c0b640f593620f140cf40a983c63302041c08301521b7c041852b091e1e74060857f099200242a4804f0912347c3e680e582a6013c65b8f1d0da2216a059c3a90241020e36f801f010612bc2458b570166020c013848b009e01b40228a990dbe079400f80e505b206540f08def08ba36fa072c04503ca05240c181610b8a076c1ec8ba71c1d02ce36f81e50106009c03681430cde05c424580451532007c0ca81e1174e0f646f840838dbe079409d8ea5095202cc0f180350106052c0c4818b031a15542e940b3827612a436f81e5086e007c0b6818b07fa0afa04ec24907c202946ee4083803e155c55b88c90355018e6e48c3d0336) (ReplayFast.packedGroup 6 0x2031c0031351018600084890952292202fc0031381014e02188cc807700ec04b404d80f632dc000854308aa024a01dcd970022034406688451cc632bc2df805111b61b2c0398006806b00041d38549021e013c6c8402d8006273a00ccdd505aa0064045831d1bb5008e00d80068033375c0278dd480130bfc02840038002123c00080090a92000400c8023016200241ed8003012e00b4654803100321f62016c0010032008c058800907b6000c04b82e7090200c44638f29117e01b4655402380020064004803507b5006600080090a92006403080230bba0004011800900320e1c139806917ae06e415e4023804600040048019070e09cc24484b103e60224057803a804700a400080190012008c0348355070e0df4030833b074e010c24481530a86133c26a9069057609ec02980b5159e005c409802c804700042418019063600241ea838b00c2122407440198002001c24180090a9201841ea801900a2236c180802301b2047a00cc00100121524703804d000200242a48e07067600640038043091213547f3805f1e3a1b440078dde809b3b5400040198086000400483d50906018460d830106ee152402880191e7e05c400080090a921364241806106760e9c24484d50992381c0a982bb159e09ec04b85e3009a2b8c1588465021d006600080090a920f54241806118360c04028838906ee0cec24484d51c0e054c0df816f00be2b3c5b58007012e045c46288bf0bc60064662401b803604a2030c001081609d4030806917ad018600080090a9213442cc405d8602014202dc481000101364fc8911076a02ea025cf29069238e40458e3e801f003c5738804801f105c0074049901610443ff403989a6024201bce410146021471d8f291c7100be6e9817b1c4500b645488b303e222aa00ec1270001006e0278118801f10443f8400b8002123c00084890002006c005854b09ee0e4c2978f3f0559002e01680010816006c32d800b080e05641c1837709060c04007812109aa1324339801d012e00bc065402d8036026c08d40298906000200dc38d03a602fc08d400f880e158c2b680b7017213cc591400b8016000401b8383001e00b42b8856d0d0600dc205801b012d003e000803709ee152c1c180090816101c0a18ff5048600a400780390092048400d8693013e026c021848302de0b5c13d804b01c60bc4041873080971e043c1878905921e12024c001070600b2014c001006e0e0c014802d89060d2a014c0010ae2102c01b84f70a963fd437a8107025e00241218407024200b434984c902c60b5a005c3810016102c04b838d0052030a01bc38f07261dac0058037004e2ffc2b8856d09aa0daa01bc00100220e4c3b580370a5a048460d8300806f00441c78563024200dc06780dc806f0e4c1c7800b0ed6158c28181248023123c000400b8002123c000873b0022002c1c9803709060c02005c00109061cec0058f290816012c024809680970e3408d4037807e00f401b812109aa0472024c01b004e012400680be809300b476b8390805b026c014c0010ac60bac0e980bd0a5e021c10e854a804f1224000401b8002120c00d800f0a0213f427b81250051006e00084f706f2152c00d807904da0e0c11080c28037000427b801b00860de437a850109fa009c014c0990185009e0008009070a00f401b812118261a4c14e867305ad007600080090be1006e0538000803301b420b80288003007400c818d000e009c0008043005a122c00d80fb009212b40a8819902f2148406a80630c42183423f805d03c9012602184ad02d5009e01380b30086000400d80fb03ca0134120402788fe000609f8049004e000439380610096010c09d850b03dd000600080b30276142c2a781d10bda187c059814d02da06743238096804f00740e1800707ee154c09d80a902050006025804300b6056c0008027029d016e0c5801d00c207440e1813b01a6053c06f814a809700640c64027804e090200cc0190092025c393804a806739340278e568033006424280fd0092019c07a80c9013a054c0f18241027600cc0408019205a18c42e381e1034a016c04a806900d5025602483e1014a2bb404a40f581fa04ec05480f4813b03f4024806703c6054c04e40fd88fe0062040c04900ce053a00cc0190916020203ec031012d017603683a08033006402480670385006600c804900ce078c02181e5027610dc22686270c66052c0f38d390311006602480670386078c09d82410092019c02181e5086e1134313863b000e064c00c805d01fd012602180fd009203240e48cbb12ba056c0c3816d00fa001c208812a809302c407e81bd156e25741ee807d19122e6c0eb8049039503f60c3804301f9037e0a2804301bd03a60a980e50d9603a4085810c823f01cc0458128823339646ab83e71ca5045e4fc841711d5044e04580ab1c8d01060208ca880eb0cac03a40df848206d406f41119c72013c71d40f583a203d409d410780420364099410383c63b3a017c02f16a903fe25b81ba810f021c32d40fd8002053c00d813b048216d400340c980861644030c0b3000e0674120832b07ee04ec21c850b04e201845a881fb0c2e19040c9817f0bcd004e592801280bb017437640758272095c6c2822880e703f472e405d83ea090202ccd150146343a020c04f1955000e01a800300ba))) (q (q (ReplayFast.packedGroup 5 0x65c46480b505ce239c00b80f9204600ac62840179a1a32a40628096802b0024001800d004e01a4070803302a610b42c581970962232419188e71a1a00545dc8c51005603147e18ca8802b010c00f86931a9e020408a81108013000c0068027001201a4019801502a610b425888c90646005c00c801f80a21d7426b4019800e009c7fa804300060d543498d4f09920204035804700ca1a0401e8f1d100e012403a87e8802f00cc013832309aa017200ac003001a009c004806900662b3c26884d5002a221405a80c301c900560018027001213640198177003100260b9817100fe1a4c01285cb001100360148033001a000c0448027020a0ddc60d838b0cd205c41808035003213640bb80a8801b0044001800c8027163c2c68589005d00361ed80328007007c0198067000602c478e807080071aec00184cf0159000e0018033013a007c35d800d002600c40574013803e020c0348033013a38e40278e3b1dbe026c00a400d803e020c0068f1d015e342c0848d8e801b00cc04e8c7c8007000c006803a8007005c04b801f119a1f7c35280030aee02b42628ae2801b005c019809700d2027400f800d01761dbc045804d1c71003600b801f119a00cc033809d002600e483f8e950d02003401f803702260c041a8805b11ce1cfa01cc017012e007c466876f196600e420b80068073011402f4017802e1aea01bc03300ce027474a8ac905fa044a00bc01f010609c4056803300ce025c4668069007212c435280571e3a035c00380ed013e3f0c20b8017115100ce0088059006e01dc0148349004e0d6c1b080330bb610ba03bc0290076004403b406b89b20fac02380b280670214019405980d6024c068404789b219342328d02806f011c0528027005201ac03b84f7012a00ec2678349010a2d5c349801d0b96074c26c808100161cec05e8157006e001c02c8acf041a028c46683b31cb1011e014801101a2011c26480aa81a3004426a80ab80ee00ea023c01100ee00ec1a48033099e01ac04a80ab014a2d5c349801d008e002c6ac808104fe235a055ca950b122b0203bc0d101560c6c03b8e5681a301dc0458e4c810b028c0428e46819f103c0b6405591fe048c02f400380060152065c00301b5032600182148187000c27540bb8006233a000c5b1000102e63468000816f173400040b59f2e0002059c0030f8902be00181848153000c3bb40a7800603da052cec70001027e0018fb4813b0f5c000409b8a86000204ac52f0001024e296800081130f5400040878006238a041c00305350206001829e80f7000c4e44079800622e2039c003132501b62a4800080d7152c000406787a6) (ReplayFast.packedGroup 4 0x2540348009001a00840128201060208c4028837d01cd00260348003000a112404a807f060603ac019844900120142006c0690076000c04a816f002608ec05b81ff0192003418181128027000c0b7810100d20014224809501e602fa006c033000a1124004ccb7020900160138011012e00140188086800b00140048031120100260678006800b366c0918031121d000e0608029001a000c0b6800500be01cc04b807900f6007c35c8287026e018a002c003001200540b6803301122adc00288b500660e9c04b8123084a187475786af00a500160018009002a05b40198089156e001400b801313d5005e0198089074e1b2400c87bd0a9e01848434005800a27e44cc8013800605b40098016800b000c004801502da00cc0448ab7012e001430f8601200202846594015800605b400a8053002f005c00fc0cb005a02e426c4017801a005c00f8043144627fc35c8a87026e26ea00fc04310161ae42c7858d0b1204dc057802e8033010c52840178086269a00ac41300be27e445f899900270584141801309b1002600680030086009c00482d3119a153c00a8017115a006400f8ab711ce17b46ea867916aa16bc0538cf3117d007e0218b01010602ec02581108033009c021800d000600cc1738b010716025c04180bb0edd005e013806901c2)) (q (ReplayFast.packedGroup 3 0xcc0028097013a033401a400f800a000c019809d00020072004c003000a00cc04e802900d20254181800901b900360018095001a01bc064800e800b00a4002400f813208d2006c101000500260ff800300fe032405b40058022001400480330892025c65b8f1d03a602fa004c03300120c7400686cb000e006c1a381c5017d0036003800d0006002426a84c900660c7403480950d26039c01a8b6b022e033c007804700a90036006800300660f6c1b7810102de02fc5d9400d80060024019831d00d20f6c04a8021004a0804118808f02ce0dec1be8007011a02fc05b800d1f7a006a006c25b01e10026001803307b6) (q (ReplayFast.packedGroup 2 0x10c0088001001610bc0b680011f12001c04b800300622332001c4111b7600c40918078800301b402180030066001404e800100d20024006800f008201440588e95099e0d6c04880ef1792008a006c00500660274013800300020024173801280130014019809d005201a4181830105320024063800c8027) (ReplayFast.packedGroup 1 0x2010c0138011000622f446288cd0a9e22fc0968367110d000e008807c8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27787 : (runProg 6 (evenMask 217) (s27787,get4 s27787 0) p27787).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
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
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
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
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h4 h15 h26 h28 h30 h38 h64 h68 h76 h80 h84 h90 h102 h107 h109 h111 h116 h117 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u15 (R u7 Z304 7) 15)
  have u5 := (R u15 (R u7 Z308 7) 15)
  have u3 := (R u15 (R u7 Z311 7) 15)
  have u23 := (R u15 (R u7 Z314 7) 15)
  have u39 := (R u15 (R u7 Z315 7) 15)
  have u79 := (R u15 Z705 15)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s27787 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4885 u76 76) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 Z1276 121),(R (R (R Z5390 u26 26) u90 90) u109 109),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z6602,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3708,(R Z7592 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z5027 u107 107),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1557,Z5544,Z1557,Z1557⟩,⟨(R u116 Z2694 116),(R (R Z7072 u28 28) u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3886,(R Z7809 u111 111),Z3886,Z3886⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z5159 u84 84) u107 107),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1815 u107 107),Z5688,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u121 Z2961 121),(R Z7228 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4284 u26 26) u90 90) u109 109)⟩,⟨⟨Z1032,(R Z5294 u117 117),Z1032,Z1032⟩,⟨Z2167,(R Z5865 u117 117),Z2167,Z2167⟩,⟨(R Z3259 u128 128),(R (R Z7424 u28 28) u80 80),(R Z3259 u128 128),(R Z3259 u128 128)⟩,(R Z4745 u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4920 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1373,(R (R Z5410 u26 26) u90 90),Z1373,Z1373⟩,⟨Z2463,Z6918,Z2463,Z2463⟩,⟨Z3760,(R Z7682 u111 111),Z3760,Z3760⟩⟩,⟨⟨Z440,(R Z5052 u117 117),Z440,Z440⟩,⟨(R Z1605 u79 79),Z5586,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2772,Z7114,Z2772,Z2772⟩,(R Z4022 u76 76)⟩,⟨⟨Z774,(R Z5192 u84 84),Z774,Z774⟩,⟨(R u116 Z1852 116),(R Z5761 u109 109),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u57 Z3030 57),Z7268,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4336 u107 107)⟩,⟨⟨Z1088,(R (R Z5322 u26 26) u90 90),Z1088,Z1088⟩,⟨Z2210,Z6178,Z2210,Z2210⟩,⟨Z3357,(R Z7455 u80 80),Z3357,Z3357⟩,(R (R (R Z4786 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4950 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1427,(R Z5450 u117 117),Z1427,Z1427⟩,⟨(R u121 Z2542 121),Z6958,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3806,(R Z7737 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R u65 Z1689 65),(R Z5619 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2877 u117 117),Z7159,(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z4120⟩,⟨⟨Z859,Z5216,Z859,Z859⟩,⟨(R u38 Z1945 38),(R Z5800 u107 107),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7308,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,Z4494⟩,⟨⟨Z1124,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1124,Z1124⟩,⟨Z2255,Z6268,Z2255,Z2255⟩,⟨Z3521,(R Z7491 u28 28),Z3521,Z3521⟩,(R Z4813 u76 76)⟩⟩,⟨⟨⟨Z287,Z4995,Z287,Z287⟩,⟨Z1487,Z5489,Z1487,Z1487⟩,⟨Z2613,(R Z7038 u80 80),Z2613,Z2613⟩,⟨Z3864,(R Z7758 u28 28),Z3864,Z3864⟩⟩,⟨⟨Z652,(R Z5120 u84 84),Z652,Z652⟩,⟨Z1746,(R Z5663 u107 107),Z1746,Z1746⟩,⟨(R u57 Z2942 57),(R Z7197 u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩,Z4216⟩,⟨⟨Z926,Z5256,Z926,Z926⟩,⟨(R u120 Z2076 120),(R Z5830 u109 109),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u126 Z3197 126),Z7364,(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R Z4616 u107 107)⟩,⟨⟨Z1193,(R (R Z5362 u26 26) u90 90),Z1193,Z1193⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6363 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3596,(R Z7530 u28 28),Z3596,Z3596⟩,(R Z4847 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4896 u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1282 u90 90),(R (R (R Z5395 u26 26) u90 90) u109 109),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u126 Z2390 126),(R Z6642 u111 111),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3716,Z7606,Z3716,Z3716⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z5031 u109 109),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1580,(R Z5557 u107 107),Z1580,Z1580⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7078 u80 80),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨(R Z3982 u76 76),(R Z7816 u111 111),(R Z3982 u76 76),(R Z3982 u76 76)⟩⟩,⟨⟨(R u15 (R u7 Z710 7) 15),(R (R Z5164 u84 84) u107 107),(R u15 (R u7 Z710 7) 15),(R u15 (R u7 Z710 7) 15)⟩,⟨Z1819,(R Z5694 u117 117),Z1819,Z1819⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7245 u111 111),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4292 u26 26) u90 90)⟩,⟨⟨Z1051,Z5302,Z1051,Z1051⟩,⟨Z2175,Z6103,Z2175,Z2175⟩,⟨Z3318,(R (R Z7434 u28 28) u80 80),Z3318,Z3318⟩,(R Z4750 u76 76)⟩⟩,⟨⟨⟨Z35,Z4935,Z35,Z35⟩,⟨Z1378,(R (R Z5417 u26 26) u90 90),Z1378,Z1378⟩,⟨(R Z2480 u64 64),Z6924,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3776,(R Z7691 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z473,(R (R Z5064 u84 84) u107 107),Z473,Z473⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5591,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z7129 u28 28),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,(R Z4042 u76 76)⟩,⟨⟨(R u1 Z814 1),(R (R Z5196 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1871,Z5772,Z1871,Z1871⟩,⟨(R u57 Z3034 57),Z7274,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4374⟩,⟨⟨Z1105,(R (R Z5327 u26 26) u90 90),Z1105,Z1105⟩,⟨Z2243,Z6202,Z2243,Z2243⟩,⟨Z3413,(R (R Z7465 u80 80) u111 111),Z3413,Z3413⟩,(R (R (R (R Z4791 u26 26) u76 76) u90 90) u109 109)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4964,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5467,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2560,Z6978,Z2560,Z2560⟩,⟨Z3835,(R Z7742 u28 28),Z3835,Z3835⟩⟩,⟨⟨Z553,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z553,Z553⟩,⟨(R u65 Z1698 65),(R Z5625 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7178 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4136 u84 84)⟩,⟨⟨Z887,Z5228,Z887,Z887⟩,⟨(R u71 Z2010 71),(R Z5810 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u116 Z3117 116),(R Z7322 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩,(R Z4554 u107 107)⟩,⟨⟨Z1128,(R (R Z5347 u26 26) u90 90),Z1128,Z1128⟩,⟨Z2259,Z6292,Z2259,Z2259⟩,⟨Z3545,Z7505,Z3545,Z3545⟩,(R Z4828 u76 76)⟩⟩,⟨⟨⟨(R Z296 u102 102),Z5000,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1498,Z5501,Z1498,Z1498⟩,⟨(R Z2635 u52 52),Z7046,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3874,(R Z7765 u28 28),Z3874,Z3874⟩⟩,⟨⟨Z663,(R (R Z5129 u84 84) u107 107),Z663,Z663⟩,⟨(R Z1760 u102 102),Z5670,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u57 Z2947 57),Z7204,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4252⟩,⟨⟨Z958,(R Z5273 u117 117),Z958,Z958⟩,⟨(R u57 Z2089 57),Z5838,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3205 126),Z7383,(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R Z4634 u109 109) u117 117)⟩,⟨⟨(R (R (R Z1207 u8 8) u23 23) u56 56),(R (R Z5376 u26 26) u90 90),(R (R (R Z1207 u8 8) u23 23) u56 56),(R (R (R Z1207 u8 8) u23 23) u56 56)⟩,⟨Z2316,Z6422,Z2316,Z2316⟩,⟨Z3618,Z7557,Z3618,Z3618⟩,(R Z4863 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4903 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1363 u28 28),(R (R (R Z5399 u26 26) u90 90) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2404,Z6885,Z2404,Z2404⟩,⟨Z3733,Z7623,Z3733,Z3733⟩⟩,⟨⟨(R u65 Z418 65),Z5037,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1588,Z5567,Z1588,Z1588⟩,⟨(R u116 (R Z2716 u84 84) 116),(R Z7085 u28 28),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨(R Z3990 u76 76),(R Z7827 u111 111),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩,⟨⟨(R u15 (R u7 Z719 7) 15),(R Z5173 u84 84),(R u15 (R u7 Z719 7) 15),(R u15 (R u7 Z719 7) 15)⟩,⟨(R u4 Z1827 4),(R Z5703 u117 117),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7251 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4300 u26 26) u90 90) u117 117)⟩,⟨⟨(R Z1073 u117 117),(R (R Z5313 u26 26) u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2185,(R Z6112 u80 80),Z2185,Z2185⟩,⟨Z3326,(R (R Z7445 u28 28) u80 80),Z3326,Z3326⟩,(R (R Z4761 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4940 u26 26) u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1386,Z5431,Z1386,Z1386⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),Z6931,(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩,⟨Z3783,Z7712,Z3783,Z3783⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z5071 u84 84),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1637,Z5596,Z1637,Z1637⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7133 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,Z4056⟩,⟨⟨(R u65 Z843 65),(R (R Z5201 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5785 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z3055 121),Z7283,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4420⟩,⟨⟨Z1112,(R (R Z5333 u26 26) u90 90),Z1112,Z1112⟩,⟨Z2247,Z6232,Z2247,Z2247⟩,⟨Z3489,(R (R Z7471 u80 80) u111 111),Z3489,Z3489⟩,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117)⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u3 3) 4) u8 8),Z4984,(R (R u4 (R Z164 u3 3) 4) u8 8),(R (R u4 (R Z164 u3 3) 4) u8 8)⟩,⟨Z1461,Z5472,Z1461,Z1461⟩,⟨Z2585,(R Z6993 u28 28),Z2585,Z2585⟩,⟨Z3841,(R Z7747 u28 28),Z3841,Z3841⟩⟩,⟨⟨(R u4 Z564 4),(R Z5089 u84 84),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u65 Z1704 65),(R Z5634 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z7188 u80 80),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R Z4162 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5240,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),(R Z5818 u109 109),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7339,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4564⟩,⟨⟨(R u71 Z1165 71),(R (R Z5353 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2279,(R Z6321 u80 80),Z2279,Z2279⟩,⟨Z3572,Z7518,Z3572,Z3572⟩,(R Z4836 u76 76)⟩⟩,⟨⟨⟨(R u71 Z319 71),Z5014,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u126 Z1536 126),Z5516,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u116 Z2643 116),(R Z7050 u111 111),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3878,Z7777,Z3878,Z3878⟩⟩,⟨⟨Z685,(R Z5136 u84 84),Z685,Z685⟩,⟨(R Z1764 u102 102),(R (R Z5676 u107 107) u117 117),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u121 Z2953 121),Z7211,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4260 u26 26) u90 90)⟩,⟨⟨(R Z967 u84 84),(R Z5279 u107 107),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2131 u107 107) u109 109),Z5846,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u126 Z3209 126),(R Z7404 u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4666⟩,⟨⟨Z1222,(R (R Z5381 u26 26) u90 90),Z1222,Z1222⟩,⟨Z2348,Z6506,Z2348,Z2348⟩,⟨Z3649,Z7574,Z3649,Z3649⟩,(R (R Z4869 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4909 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1368,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1368,Z1368⟩,⟨(R u15 Z2417 15),Z6897,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3739,(R Z7643 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R u65 Z427 65),Z5042,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1600 u79 79),(R Z5573 u117 117),(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨Z2740,Z7091,Z2740,Z2740⟩,⟨(R Z4012 u76 76),(R Z7847 u111 111),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨(R u15 (R u7 Z725 7) 15),(R Z5185 u84 84),(R u15 (R u7 Z725 7) 15),(R u15 (R u7 Z725 7) 15)⟩,⟨(R Z1839 u52 52),(R Z5754 u107 107),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u57 Z3020 57),(R Z7256 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4316⟩,⟨⟨Z1077,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1077,Z1077⟩,⟨Z2196,Z6154,Z2196,Z2196⟩,⟨Z3341,(R (R Z7449 u28 28) u80 80),Z3341,Z3341⟩,(R Z4779 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4945 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1390,(R Z5445 u107 107),Z1390,Z1390⟩,⟨(R u57 Z2512 57),(R Z6942 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3789,(R Z7733 u28 28),Z3789,Z3789⟩⟩,⟨⟨Z493,(R (R (R Z5075 u26 26) u84 84) u90 90),Z493,Z493⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5613 u117 117),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u120 Z2856 120),(R Z7149 u111 111),(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z4084⟩,⟨⟨(R u65 Z851 65),(R (R Z5206 u26 26) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u38 Z1930 38),(R (R (R Z5792 u107 107) u109 109) u117 117),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z3071,(R Z7299 u80 80),Z3071,Z3071⟩,Z4466⟩,⟨⟨Z1118,(R (R Z5338 u26 26) u90 90),Z1118,Z1118⟩,⟨Z2251,Z6248,Z2251,Z2251⟩,⟨Z3501,(R Z7479 u80 80),Z3501,Z3501⟩,(R Z4800 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4990,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1475,(R Z5479 u107 107),Z1475,Z1475⟩,⟨(R u116 Z2598 116),(R Z6997 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3860,(R (R Z7751 u28 28) u111 111),Z3860,Z3860⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R Z5102 u84 84),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u38 Z1723 38),Z5646,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u57 Z2938 57),(R Z7193 u80 80),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4184 u84 84)⟩,⟨⟨(R Z915 u90 90),Z5248,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u120 Z2062 120),(R Z5823 u109 109),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7356 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4594 u107 107)⟩,⟨⟨(R u71 Z1172 71),(R (R Z5357 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2289 u107 107),(R Z6348 u80 80),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3589,(R Z7525 u28 28),Z3589,Z3589⟩,(R (R Z4841 u76 76) u109 109)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5020,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1547 u90 90),Z5525,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u116 Z2649 116),Z7062,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3882,Z7798,Z3882,Z3882⟩⟩,⟨⟨Z696,(R Z5152 u84 84),Z696,Z696⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5681 u109 109),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u121 Z2957 121),Z7221,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4274 u26 26) u90 90)⟩,⟨⟨(R u4 Z976 4),(R Z5286 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2161,Z5856,Z2161,Z2161⟩,⟨(R Z3232 u64 64),(R Z7416 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R (R (R Z4735 u26 26) u76 76) u90 90)⟩,⟨⟨(R Z1229 u84 84),(R (R (R Z5385 u26 26) u90 90) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2358 62),(R Z6554 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3671,(R Z7588 u28 28),Z3671,Z3671⟩,(R (R Z4875 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4887 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 Z1277 121),(R (R (R Z5391 u26 26) u90 90) u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2367 62),Z6614,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3710,(R Z7593 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z363 71),(R Z5028 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1560,Z5545,Z1560,Z1560⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7074 u80 80),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨(R Z3974 u76 76),Z7811,(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨Z703,(R (R Z5160 u84 84) u107 107),Z703,Z703⟩,⟨(R Z1816 u107 107),(R Z5689 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u121 Z2962 121),(R Z7235 u111 111),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4286 u26 26) u90 90)⟩,⟨⟨(R (R Z1044 u5 5) u23 23),Z5296,(R (R Z1044 u5 5) u23 23),(R (R Z1044 u5 5) u23 23)⟩,⟨Z2169,Z5868,Z2169,Z2169⟩,⟨(R (R Z3260 u111 111) u128 128),(R Z7427 u80 80),(R (R Z3260 u111 111) u128 128),(R (R Z3260 u111 111) u128 128)⟩,(R Z4746 u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4921 u26 26) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1374,(R (R Z5411 u26 26) u90 90),Z1374,Z1374⟩,⟨(R Z2475 u64 64),Z6920,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3762,(R Z7688 u28 28),Z3762,Z3762⟩⟩,⟨⟨Z453,(R Z5053 u117 117),Z453,Z453⟩,⟨Z1606,Z5588,Z1606,Z1606⟩,⟨(R u62 Z2777 62),(R Z7118 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4024 u76 76)⟩,⟨⟨Z777,(R (R Z5193 u26 26) u90 90),Z777,Z777⟩,⟨(R u116 Z1858 116),(R (R Z5764 u109 109) u117 117),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u57 Z3031 57),(R Z7269 u111 111),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4340 u109 109)⟩,⟨⟨(R Z1098 u30 30),(R (R (R Z5323 u26 26) u90 90) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2212,(R Z6194 u28 28),Z2212,Z2212⟩,⟨Z3373,(R Z7457 u80 80),Z3373,Z3373⟩,(R (R (R Z4787 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4951 u26 26) u90 90),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5452,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2547 121),(R Z6961 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3823,(R (R Z7738 u28 28) u111 111),Z3823,Z3823⟩⟩,⟨⟨Z547,(R (R (R Z5081 u26 26) u84 84) u90 90),Z547,Z547⟩,⟨(R u65 Z1692 65),(R (R Z5621 u107 107) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 (R u116 Z2905 116) 120),Z7163,(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,(R Z4124 u84 84)⟩,⟨⟨Z864,Z5223,Z864,Z864⟩,⟨(R u38 Z1949 38),(R Z5801 u107 107),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u116 Z3105 116),Z7309,(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4506⟩,⟨⟨Z1125,(R (R (R Z5344 u26 26) u90 90) u109 109),Z1125,Z1125⟩,⟨Z2256,Z6272,Z2256,Z2256⟩,⟨Z3524,Z7494,Z3524,Z3524⟩,(R (R Z4822 u76 76) u117 117)⟩⟩,⟨⟨⟨Z290,Z4996,Z290,Z290⟩,⟨Z1495,Z5492,Z1495,Z1495⟩,⟨Z2629,Z7042,Z2629,Z2629⟩,⟨Z3866,(R Z7759 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z653,(R Z5121 u84 84),Z653,Z653⟩,⟨Z1752,Z5665,Z1752,Z1752⟩,⟨(R u57 Z2943 57),(R Z7198 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4220 u107 107)⟩,⟨⟨(R (R Z938 u3 3) u23 23),Z5257,(R (R Z938 u3 3) u23 23),(R (R Z938 u3 3) u23 23)⟩,⟨(R Z2078 u102 102),(R (R Z5833 u109 109) u117 117),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3198 126),Z7366,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4618 u107 107)⟩,⟨⟨(R (R Z1203 u8 8) u23 23),(R (R (R Z5373 u26 26) u90 90) u107 107),(R (R Z1203 u8 8) u23 23),(R (R Z1203 u8 8) u23 23)⟩,⟨(R Z2294 u76 76),Z6374,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3614,Z7546,Z3614,Z3614⟩,(R Z4848 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4897 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1341,(R (R (R Z5396 u26 26) u90 90) u109 109),Z1341,Z1341⟩,⟨(R u126 Z2393 126),(R Z6678 u111 111),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3718,Z7608,Z3718,Z3718⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5032 u109 109) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1583,(R Z5559 u109 109),Z1583,Z1583⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z7079 u80 80) u111 111),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨(R Z3984 u76 76),Z7819,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨(R u15 (R u7 Z713 7) 15),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u15 (R u7 Z713 7) 15),(R u15 (R u7 Z713 7) 15)⟩,⟨Z1820,(R Z5698 u117 117),Z1820,Z1820⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7248 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4294 u26 26) u90 90)⟩,⟨⟨Z1054,(R Z5308 u117 117),Z1054,Z1054⟩,⟨Z2177,Z6104,Z2177,Z2177⟩,⟨Z3319,(R Z7437 u80 80),Z3319,Z3319⟩,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4937 u26 26) u90 90),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1381,Z5419,Z1381,Z1381⟩,⟨Z2491,Z6925,Z2491,Z2491⟩,⟨Z3778,(R Z7693 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z484,(R Z5066 u84 84),Z484,Z484⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5592,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2790 62),(R Z7130 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4046 u76 76)⟩,⟨⟨(R u1 Z817 1),(R (R Z5198 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u38 Z1879 38),Z5773,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u121 Z3045 121),(R Z7275 u111 111),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R Z4392 u109 109)⟩,⟨⟨Z1106,(R (R Z5328 u26 26) u90 90),Z1106,Z1106⟩,⟨Z2244,Z6218,Z2244,Z2244⟩,⟨Z3415,(R Z7468 u80 80),Z3415,Z3415⟩,(R (R (R Z4792 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u4 Z161 4),Z4967,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5468,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R Z2581 u52 52),(R Z6982 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3837,(R Z7743 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u65 Z1700 65),(R Z5626 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7182,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z4138 u84 84)⟩,⟨⟨(R Z889 u26 26),Z5230,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u71 Z2013 71),(R (R Z5812 u107 107) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3120 u128 128),Z7326,(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4556 u107 107)⟩,⟨⟨(R u71 Z1158 71),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2260,(R Z6294 u80 80),Z2260,Z2260⟩,⟨Z3546,Z7508,Z3546,Z3546⟩,(R (R Z4829 u76 76) u107 107)⟩⟩,⟨⟨⟨(R Z297 u102 102),Z5001,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1499,Z5502,Z1499,Z1499⟩,⟨(R Z2637 u52 52),Z7047,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3875,(R (R Z7767 u28 28) u111 111),Z3875,Z3875⟩⟩,⟨⟨Z667,(R (R Z5130 u84 84) u109 109),Z667,Z667⟩,⟨(R Z1761 u102 102),Z5671,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u57 Z2948 57),(R Z7205 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4254 u26 26) u90 90)⟩,⟨⟨Z961,Z5275,Z961,Z961⟩,⟨(R u57 Z2095 57),(R Z5839 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3206 126),(R Z7398 u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R Z4636 u109 109) u117 117)⟩,⟨⟨Z1210,(R (R Z5377 u26 26) u90 90),Z1210,Z1210⟩,⟨Z2318,Z6434,Z2318,Z2318⟩,⟨Z3619,(R Z7561 u111 111),Z3619,Z3619⟩,(R (R Z4864 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4904 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1364 u28 28),(R (R Z5401 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2407,(R Z6891 u28 28),Z2407,Z2407⟩,⟨Z3735,(R Z7627 u111 111),Z3735,Z3735⟩⟩,⟨⟨(R u65 Z421 65),(R Z5038 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1592,(R Z5568 u117 117),Z1592,Z1592⟩,⟨Z2731,Z7087,Z2731,Z2731⟩,⟨(R Z3998 u76 76),Z7829,(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩,⟨⟨(R u15 (R u7 Z720 7) 15),(R Z5176 u84 84),(R u15 (R u7 Z720 7) 15),(R u15 (R u7 Z720 7) 15)⟩,⟨(R u4 Z1831 4),(R Z5704 u117 117),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7252 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4306 u26 26) u90 90)⟩,⟨⟨(R Z1074 u117 117),(R (R Z5314 u26 26) u90 90),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2186,Z6114,Z2186,Z2186⟩,⟨Z3333,(R (R Z7446 u28 28) u80 80),Z3333,Z3333⟩,(R (R Z4766 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4942 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1387,Z5438,Z1387,Z1387⟩,⟨(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R Z6936 u28 28) u80 80),(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R (R Z2505 u80 80) u111 111) u128 128)⟩,⟨Z3784,Z7713,Z3784,Z3784⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5072 u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1643,Z5597,Z1643,Z1643⟩,⟨(R u126 Z2816 126),(R (R Z7134 u28 28) u111 111),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z4058 u26 26) u90 90)⟩,⟨⟨(R u65 Z845 65),(R (R Z5202 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u38 Z1925 38),Z5788,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u121 Z3057 121),(R Z7287 u111 111),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4422⟩,⟨⟨Z1113,(R (R Z5334 u26 26) u90 90),Z1113,Z1113⟩,⟨Z2248,(R Z6236 u80 80),Z2248,Z2248⟩,⟨Z3491,(R Z7473 u80 80),Z3491,Z3491⟩,(R (R (R Z4797 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4986,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1469 u30 30),(R Z5474 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2586 u52 52),(R Z6994 u28 28),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3854,(R Z7748 u28 28),Z3854,Z3854⟩⟩,⟨⟨Z599,(R Z5090 u84 84),Z599,Z599⟩,⟨Z1706,Z5636,Z1706,Z1706⟩,⟨(R u120 Z2920 120),(R Z7189 u80 80),(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R Z4170 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5241,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z2024 u111 111),(R (R Z5819 u109 109) u117 117),(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7347,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R Z4576 u117 117)⟩,⟨⟨(R u71 Z1167 71),(R (R (R Z5354 u26 26) u90 90) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2280,(R Z6322 u80 80),Z2280,Z2280⟩,⟨Z3574,(R Z7522 u28 28),Z3574,Z3574⟩,(R Z4837 u76 76)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5016,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u126 Z1541 126),Z5522,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2645 116),(R Z7058 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3879,(R Z7791 u111 111),Z3879,Z3879⟩⟩,⟨⟨Z686,(R (R Z5148 u84 84) u107 107),Z686,Z686⟩,⟨Z1765,(R Z5678 u107 107),Z1765,Z1765⟩,⟨(R u121 Z2954 121),(R Z7212 u111 111),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4262 u26 26) u90 90)⟩,⟨⟨(R Z968 u84 84),(R Z5280 u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2136,(R Z5848 u117 117),Z2136,Z2136⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z7407 u80 80),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩,Z4672⟩,⟨⟨(R u120 Z1223 120),(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u62 Z2351 62),Z6518,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3653,(R Z7578 u28 28),Z3653,Z3653⟩,(R (R Z4870 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4912 u84 84) u107 107),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1369,(R (R Z5406 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2454,(R Z6898 u111 111),Z2454,Z2454⟩,⟨Z3756,(R Z7648 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u65 Z428 65),(R Z5043 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1602 u79 79),Z5580,(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨Z2741,Z7096,Z2741,Z2741⟩,⟨(R (R Z4014 u76 76) u107 107),(R Z7850 u111 111),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨(R u15 Z759 15),(R Z5186 u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u116 Z1847 116),(R (R Z5757 u107 107) u117 117),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u57 Z3021 57),(R Z7262 u111 111),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4322⟩,⟨⟨Z1079,(R (R (R Z5319 u26 26) u90 90) u109 109),Z1079,Z1079⟩,⟨Z2198,Z6155,Z2198,Z2198⟩,⟨Z3351,(R (R (R Z7450 u28 28) u80 80) u111 111),Z3351,Z3351⟩,(R Z4782 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4946 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1391,(R Z5446 u109 109),Z1391,Z1391⟩,⟨(R u57 Z2518 57),(R Z6949 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3801,(R Z7734 u28 28),Z3801,Z3801⟩⟩,⟨⟨Z503,(R (R (R Z5076 u26 26) u84 84) u90 90),Z503,Z503⟩,⟨(R (R Z1657 u80 80) u128 128),Z5615,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u120 Z2857 120),Z7153,(R u120 Z2857 120),(R u120 Z2857 120)⟩,(R Z4088 u107 107)⟩,⟨⟨(R u65 Z853 65),(R (R Z5207 u26 26) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u38 Z1931 38),(R (R Z5794 u107 107) u109 109),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7300 u80 80),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4478 u107 107)⟩,⟨⟨Z1119,(R (R Z5339 u26 26) u90 90),Z1119,Z1119⟩,⟨Z2252,Z6252,Z2252,Z2252⟩,⟨Z3505,(R (R Z7483 u80 80) u111 111),Z3505,Z3505⟩,(R Z4801 u76 76)⟩⟩,⟨⟨⟨Z247,Z4992,Z247,Z247⟩,⟨Z1476,(R Z5482 u109 109),Z1476,Z1476⟩,⟨(R u116 Z2599 116),Z7011,(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3861,(R Z7753 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z5110 u84 84),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u38 Z1724 38),(R Z5648 u117 117),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u57 Z2939 57),(R Z7194 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4190 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5249 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u120 Z2064 120),(R (R Z5824 u109 109) u117 117),(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u62 Z3181 62),(R Z7357 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R Z4596 u107 107)⟩,⟨⟨(R u71 Z1174 71),(R (R Z5358 u26 26) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2290 u76 76) u107 107),Z6350,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3591,(R Z7526 u28 28),Z3591,Z3591⟩,(R Z4842 u76 76)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z5021 u107 107) u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1553,(R Z5528 u117 117),Z1553,Z1553⟩,⟨Z2658,Z7064,Z2658,Z2658⟩,⟨Z3883,Z7799,Z3883,Z3883⟩⟩,⟨⟨(R Z699 u80 80),(R Z5155 u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1792,(R (R Z5683 u109 109) u117 117),Z1792,Z1792⟩,⟨(R u121 Z2958 121),Z7222,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R (R Z4278 u26 26) u90 90) u107 107)⟩,⟨⟨(R u4 Z982 4),(R Z5287 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2163,(R Z5858 u117 117),Z2163,Z2163⟩,⟨(R Z3233 u64 64),(R Z7417 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R Z4739 u76 76)⟩,⟨⟨Z1235,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),Z1235,Z1235⟩,⟨(R u62 Z2360 62),(R Z6556 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3675,(R Z7589 u28 28),Z3675,Z3675⟩,(R (R Z4876 u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4888 u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 Z1279 121),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6634,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3712,(R (R Z7594 u28 28) u111 111),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z364 71),(R Z5029 u109 109),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u15 Z1565 15),Z5546,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7075 u80 80),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨(R Z3976 u76 76),(R Z7812 u111 111),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R Z704 u80 80),(R (R (R Z5161 u84 84) u107 107) u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1817 u107 107),Z5691,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2963 121),Z7243,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4288 u26 26) u90 90)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z5299 u117 117),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,⟨Z2171,(R Z5871 u117 117),Z2171,Z2171⟩,⟨(R (R Z3261 u111 111) u128 128),(R Z7428 u80 80),(R (R Z3261 u111 111) u128 128),(R (R Z3261 u111 111) u128 128)⟩,(R (R Z4747 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4925,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1375,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1375,Z1375⟩,⟨(R Z2477 u64 64),Z6921,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3763,(R Z7689 u28 28),Z3763,Z3763⟩⟩,⟨⟨Z462,Z5056,Z462,Z462⟩,⟨Z1614,(R Z5589 u107 107),Z1614,Z1614⟩,⟨(R u62 (R u38 Z2780 38) 62),Z7124,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,(R Z4030 u76 76)⟩,⟨⟨(R Z784 u8 8),(R (R Z5194 u26 26) u90 90),(R Z784 u8 8),(R Z784 u8 8)⟩,⟨(R u116 Z1861 116),(R Z5766 u109 109),(R u116 Z1861 116),(R u116 Z1861 116)⟩,⟨(R u57 Z3032 57),Z7271,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4356 u117 117)⟩,⟨⟨(R Z1101 u30 30),(R (R Z5325 u26 26) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2213,(R Z6196 u28 28),Z2213,Z2213⟩,⟨Z3375,(R Z7461 u80 80),Z3375,Z3375⟩,(R (R (R Z4789 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4954,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5453,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2548 121),Z6964,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3830,(R Z7740 u28 28),Z3830,Z3830⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1694 65),(R Z5623 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u120 Z2907 120),(R Z7173 u80 80),(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨Z877,(R Z5226 u107 107),Z877,Z877⟩,⟨(R u38 Z1950 38),(R Z5806 u107 107),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u116 Z3106 116),(R Z7310 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4508⟩,⟨⟨Z1126,(R (R Z5345 u26 26) u90 90),Z1126,Z1126⟩,⟨Z2257,Z6276,Z2257,Z2257⟩,⟨Z3528,Z7497,Z3528,Z3528⟩,(R Z4825 u76 76)⟩⟩,⟨⟨⟨Z294,Z4997,Z294,Z294⟩,⟨Z1496,Z5494,Z1496,Z1496⟩,⟨Z2632,(R Z7043 u28 28),Z2632,Z2632⟩,⟨Z3868,(R (R Z7760 u28 28) u111 111),Z3868,Z3868⟩⟩,⟨⟨Z654,(R Z5125 u84 84),Z654,Z654⟩,⟨Z1758,Z5666,Z1758,Z1758⟩,⟨(R u57 Z2945 57),(R (R Z7199 u80 80) u111 111),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4236⟩,⟨⟨(R (R Z940 u3 3) u23 23),(R Z5268 u107 107),(R (R Z940 u3 3) u23 23),(R (R Z940 u3 3) u23 23)⟩,⟨Z2083,(R (R Z5834 u109 109) u117 117),Z2083,Z2083⟩,⟨(R u126 Z3199 126),Z7371,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4620 u107 107)⟩,⟨⟨(R (R (R Z1205 u8 8) u23 23) u56 56),(R (R (R Z5374 u26 26) u90 90) u109 109),(R (R (R Z1205 u8 8) u23 23) u56 56),(R (R (R Z1205 u8 8) u23 23) u56 56)⟩,⟨Z2297,(R Z6390 u111 111),Z2297,Z2297⟩,⟨Z3615,Z7547,Z3615,Z3615⟩,(R (R Z4859 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4899 u76 76) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1358,(R (R Z5397 u26 26) u90 90),Z1358,Z1358⟩,⟨(R (R Z2396 u102 102) u109 109),(R Z6690 u111 111),(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3719,Z7613,Z3719,Z3719⟩⟩,⟨⟨(R u1 Z392 1),(R Z5034 u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1584,(R Z5560 u109 109),Z1584,Z1584⟩,⟨(R u116 Z2706 116),Z7082,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨(R (R (R Z3986 u26 26) u76 76) u90 90),(R Z7820 u111 111),(R (R (R Z3986 u26 26) u76 76) u90 90),(R (R (R Z3986 u26 26) u76 76) u90 90)⟩⟩,⟨⟨(R u15 (R u7 Z714 7) 15),(R (R Z5170 u84 84) u109 109),(R u15 (R u7 Z714 7) 15),(R u15 (R u7 Z714 7) 15)⟩,⟨(R u4 Z1822 4),Z5700,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7249 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4296 u26 26) u90 90)⟩,⟨⟨Z1070,(R Z5309 u117 117),Z1070,Z1070⟩,⟨Z2180,Z6107,Z2180,Z2180⟩,⟨Z3321,(R Z7438 u80 80),Z3321,Z3321⟩,(R (R Z4755 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4938 u26 26) u90 90),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1384,Z5426,Z1384,Z1384⟩,⟨(R (R Z2501 u111 111) u128 128),Z6926,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3780,(R Z7696 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z5067 u84 84),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1633,Z5593,Z1633,Z1633⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7131 u28 28),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,(R Z4048 u76 76)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),Z5781,(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z3046 121),Z7277,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4400⟩,⟨⟨Z1107,(R (R (R Z5331 u26 26) u90 90) u107 107),Z1107,Z1107⟩,⟨Z2245,Z6220,Z2245,Z2245⟩,⟨Z3417,(R Z7469 u80 80),Z3417,Z3417⟩,(R (R (R Z4793 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u3 3) 4) u8 8),Z4979,(R (R u4 (R Z162 u3 3) 4) u8 8),(R (R u4 (R Z162 u3 3) 4) u8 8)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5469 u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2582 u52 52),Z6988,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3839,(R Z7744 u28 28),Z3839,Z3839⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u65 Z1701 65),(R (R Z5628 u109 109) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 Z2914 120),Z7183,(R u120 Z2914 120),(R u120 Z2914 120)⟩,(R Z4142 u84 84)⟩,⟨⟨Z897,(R Z5231 u117 117),Z897,Z897⟩,⟨(R u71 Z2016 71),(R Z5816 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3124,(R Z7333 u28 28),Z3124,Z3124⟩,(R Z4558 u109 109)⟩,⟨⟨(R u71 Z1161 71),(R (R Z5350 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2261,(R (R Z6310 u28 28) u80 80),Z2261,Z2261⟩,⟨Z3547,(R Z7512 u28 28),Z3547,Z3547⟩,(R Z4831 u76 76)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R Z5012 u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u126 Z1530 126),(R Z5504 u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2638 u52 52),Z7048,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3876,Z7769,Z3876,Z3876⟩⟩,⟨⟨Z683,(R Z5131 u84 84),Z683,Z683⟩,⟨Z1762,(R Z5673 u107 107),Z1762,Z1762⟩,⟨(R u121 Z2949 121),Z7209,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4256 u26 26) u90 90)⟩,⟨⟨(R Z964 u84 84),Z5276,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2117 121),Z5842,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3207 126),(R Z7400 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4642 u109 109)⟩,⟨⟨(R u120 Z1212 120),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2319,(R Z6438 u111 111),Z2319,Z2319⟩,⟨Z3620,(R Z7568 u28 28),Z3620,Z3620⟩,(R Z4866 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1365 u28 28),(R (R Z5402 u26 26) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u15 Z2408 15),Z6892,(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3737,(R Z7633 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z422 65),Z5040,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1594,Z5570,Z1594,Z1594⟩,⟨Z2735,Z7088,Z2735,Z2735⟩,⟨(R Z4002 u76 76),(R Z7831 u111 111),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨(R u15 (R u7 Z722 7) 15),(R Z5177 u84 84),(R u15 (R u7 Z722 7) 15),(R u15 (R u7 Z722 7) 15)⟩,⟨(R u4 Z1833 4),Z5707,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z3018,(R Z7253 u28 28),Z3018,Z3018⟩,(R (R Z4308 u26 26) u90 90)⟩,⟨⟨(R Z1075 u117 117),(R (R Z5315 u26 26) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2187,(R Z6130 u28 28),Z2187,Z2187⟩,⟨Z3337,(R (R Z7447 u28 28) u80 80),Z3337,Z3337⟩,(R (R (R Z4768 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1388,Z5441,Z1388,Z1388⟩,⟨(R (R Z2506 u80 80) u128 128),(R Z6938 u80 80),(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3786,Z7714,Z3786,Z3786⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1654 u128 128),(R Z5608 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2825,Z7145,Z2825,Z2825⟩,(R (R Z4060 u26 26) u90 90)⟩,⟨⟨(R u65 Z847 65),(R (R Z5203 u26 26) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u38 Z1928 38),(R (R Z5789 u107 107) u109 109),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z3059 121),(R Z7294 u80 80),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4434 u107 107)⟩,⟨⟨Z1114,(R (R Z5335 u26 26) u90 90),Z1114,Z1114⟩,⟨Z2249,Z6240,Z2249,Z2249⟩,⟨Z3498,(R Z7475 u80 80),Z3498,Z3498⟩,(R (R (R Z4798 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4987 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1470 u30 30),(R Z5475 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u116 Z2589 116),(R Z6995 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3858,(R Z7749 u28 28),Z3858,Z3858⟩⟩,⟨⟨Z609,(R (R Z5093 u84 84) u107 107),Z609,Z609⟩,⟨Z1712,(R Z5639 u117 117),Z1712,Z1712⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7191 u80 80),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨(R Z913 u84 84),Z5242,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2030,(R Z5821 u109 109),Z2030,Z2030⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7354 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R (R Z4590 u107 107) u109 109)⟩,⟨⟨(R u71 Z1169 71),(R (R (R Z5355 u26 26) u90 90) u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2282,(R Z6334 u80 80),Z2282,Z2282⟩,⟨Z3575,(R Z7523 u28 28),Z3575,Z3575⟩,(R Z4839 u76 76)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z5017 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u126 Z1542 126),(R Z5523 u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u116 Z2646 116),Z7060,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3880,Z7793,Z3880,Z3880⟩⟩,⟨⟨Z687,(R Z5150 u84 84),Z687,Z687⟩,⟨Z1768,(R Z5679 u107 107),Z1768,Z1768⟩,⟨(R u121 Z2955 121),Z7216,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4266 u26 26) u90 90)⟩,⟨⟨Z969,(R Z5283 u107 107),Z969,Z969⟩,⟨Z2157,(R Z5849 u117 117),Z2157,Z2157⟩,⟨Z3211,(R Z7412 u80 80),Z3211,Z3211⟩,Z4704⟩,⟨⟨(R u120 Z1224 120),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u62 Z2354 62),(R Z6522 u111 111),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3656,Z7581,Z3656,Z3656⟩,(R (R (R Z4872 u76 76) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4914 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1370,(R (R Z5407 u26 26) u90 90),Z1370,Z1370⟩,⟨Z2458,(R Z6902 u80 80),Z2458,Z2458⟩,⟨Z3758,Z7661,Z3758,Z3758⟩⟩,⟨⟨(R u65 Z430 65),Z5046,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1603 u79 79),(R Z5582 u117 117),(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨Z2744,Z7100,Z2744,Z2744⟩,(R (R Z4016 u76 76) u107 107)⟩,⟨⟨Z770,(R (R Z5188 u84 84) u117 117),Z770,Z770⟩,⟨Z1849,(R Z5759 u107 107),Z1849,Z1849⟩,⟨(R u57 Z3022 57),Z7265,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4332⟩,⟨⟨Z1082,(R (R Z5320 u26 26) u90 90),Z1082,Z1082⟩,⟨Z2204,Z6172,Z2204,Z2204⟩,⟨Z3352,(R (R Z7452 u28 28) u80 80),Z3352,Z3352⟩,(R (R (R Z4784 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4947 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1392,Z5447,Z1392,Z1392⟩,⟨(R u121 Z2535 121),Z6952,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3803,(R Z7735 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R (R (R Z5078 u26 26) u84 84) u90 90),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨(R (R Z1658 u80 80) u128 128),(R (R Z5617 u107 107) u109 109),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u120 Z2859 120),Z7154,(R u120 Z2859 120),(R u120 Z2859 120)⟩,(R Z4092 u109 109)⟩,⟨⟨(R u65 Z854 65),Z5210,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u38 Z1936 38),(R Z5796 u107 107),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7301 u80 80),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,(R Z4480 u107 107)⟩,⟨⟨Z1121,(R (R Z5340 u26 26) u90 90),Z1121,Z1121⟩,⟨Z2253,(R Z6256 u28 28),Z2253,Z2253⟩,⟨Z3512,(R Z7485 u80 80),Z3512,Z3512⟩,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z4993 u107 107),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1484,(R Z5486 u109 109),Z1484,Z1484⟩,⟨(R u116 Z2602 116),Z7018,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3862,(R Z7754 u28 28),Z3862,Z3862⟩⟩,⟨⟨(R Z650 u109 109),(R Z5114 u84 84),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1726,(R Z5649 u117 117),Z1726,Z1726⟩,⟨(R u57 Z2940 57),(R Z7195 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4192 u26 26) u90 90)⟩,⟨⟨Z917,Z5251,Z917,Z917⟩,⟨(R u120 Z2073 120),(R Z5827 u109 109),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u62 Z3191 62),(R Z7358 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4608 u107 107) u117 117)⟩,⟨⟨(R u71 Z1175 71),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6358,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3593,(R Z7527 u28 28),Z3593,Z3593⟩,(R Z4843 u76 76)⟩⟩,⟨⟨⟨(R u71 Z329 71),(R Z5022 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1554,Z5530,Z1554,Z1554⟩,⟨Z2665,(R Z7065 u111 111),Z2665,Z2665⟩,⟨Z3884,(R Z7800 u111 111),Z3884,Z3884⟩⟩,⟨⟨(R Z700 u80 80),(R Z5156 u84 84),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R Z1813 u107 107),(R Z5685 u109 109),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z2959 121),Z7223,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R (R Z4280 u26 26) u90 90) u107 107)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z5288 u109 109) u117 117),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2164,(R Z5859 u117 117),Z2164,Z2164⟩,⟨(R Z3234 u64 64),(R Z7419 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R (R Z4742 u76 76) u107 107)⟩,⟨⟨(R u57 Z1248 57),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6586,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3677,(R Z7590 u28 28),Z3677,Z3677⟩,(R (R Z4881 u76 76) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z4894 u76 76) u117 117),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2386 126),Z6638,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3713,(R Z7596 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z370 71),(R Z5030 u109 109),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1566,Z5549,Z1566,Z1566⟩,⟨(R u116 Z2700 116),(R Z7076 u80 80),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨(R (R Z3978 u76 76) u84 84),Z7814,(R (R Z3978 u76 76) u84 84),(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨(R u15 (R u7 Z707 7) 15),(R (R Z5163 u84 84) u107 107),(R u15 (R u7 Z707 7) 15),(R u15 (R u7 Z707 7) 15)⟩,⟨Z1818,Z5692,Z1818,Z1818⟩,⟨(R u121 Z2964 121),Z7244,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4290 u26 26) u90 90)⟩,⟨⟨(R (R Z1049 u5 5) u23 23),Z5301,(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,⟨Z2173,Z6102,Z2173,Z2173⟩,⟨Z3317,(R Z7430 u80 80),Z3317,Z3317⟩,(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4929 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1376,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1376,Z1376⟩,⟨(R Z2479 u64 64),(R Z6922 u28 28),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3775,(R Z7690 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R Z466 u26 26),(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z466 u26 26),(R Z466 u26 26)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5590 u109 109),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2781 62),(R Z7128 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R (R Z4034 u76 76) u117 117)⟩,⟨⟨Z811,(R (R Z5195 u26 26) u90 90),Z811,Z811⟩,⟨(R Z1866 u68 68),(R Z5767 u109 109),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u57 Z3033 57),Z7273,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4366⟩,⟨⟨Z1103,(R (R Z5326 u26 26) u90 90),Z1103,Z1103⟩,⟨Z2242,Z6200,Z2242,Z2242⟩,⟨Z3378,(R Z7464 u80 80),Z3378,Z3378⟩,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4961,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5466,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2556 u117 117),(R Z6972 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3833,(R Z7741 u28 28),Z3833,Z3833⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1695 65),(R Z5624 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u120 Z2908 120),Z7175,(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩,⟨⟨(R Z885 u26 26),(R Z5227 u109 109),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u71 Z2007 71),(R Z5809 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3107,Z7314,Z3107,Z3107⟩,Z4510⟩,⟨⟨Z1127,(R (R Z5346 u26 26) u90 90),Z1127,Z1127⟩,⟨Z2258,(R Z6284 u111 111),Z2258,Z2258⟩,⟨Z3534,(R Z7502 u28 28),Z3534,Z3534⟩,(R Z4826 u76 76)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z4998 u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1497,Z5498,Z1497,Z1497⟩,⟨(R Z2634 u52 52),Z7045,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3873,(R (R Z7763 u28 28) u111 111),Z3873,Z3873⟩⟩,⟨⟨Z657,(R Z5128 u84 84),Z657,Z657⟩,⟨(R Z1759 u102 102),(R Z5668 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u57 Z2946 57),Z7202,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4240 u117 117)⟩,⟨⟨Z954,(R Z5269 u109 109),Z954,Z954⟩,⟨(R u57 Z2086 57),(R Z5837 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3204 126),Z7377,(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4624 u109 109)⟩,⟨⟨(R (R (R Z1206 u8 8) u23 23) u56 56),(R (R Z5375 u26 26) u90 90),(R (R (R Z1206 u8 8) u23 23) u56 56),(R (R (R Z1206 u8 8) u23 23) u56 56)⟩,⟨Z2310,Z6406,Z2310,Z2310⟩,⟨Z3616,Z7548,Z3616,Z3616⟩,(R Z4861 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4900 u76 76) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1362 u28 28),(R (R Z5398 u26 26) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2402,Z6884,Z2402,Z2402⟩,⟨Z3722,Z7614,Z3722,Z3722⟩⟩,⟨⟨(R u65 Z415 65),(R Z5035 u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1586,(R Z5564 u109 109),Z1586,Z1586⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7084,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨(R (R (R Z3988 u26 26) u76 76) u90 90),Z7823,(R (R (R Z3988 u26 26) u76 76) u90 90),(R (R (R Z3988 u26 26) u76 76) u90 90)⟩⟩,⟨⟨(R u15 (R u7 Z716 7) 15),(R Z5172 u84 84),(R u15 (R u7 Z716 7) 15),(R u15 (R u7 Z716 7) 15)⟩,⟨(R u4 Z1825 4),Z5701,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7250 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R (R Z4298 u26 26) u90 90) u117 117)⟩,⟨⟨(R Z1072 u117 117),Z5312,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2183,Z6108,Z2183,Z2183⟩,⟨Z3323,(R (R Z7444 u28 28) u80 80),Z3323,Z3323⟩,(R (R (R Z4759 u76 76) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4939 u26 26) u90 90),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1385,Z5429,Z1385,Z1385⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),Z6928,(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3782,Z7708,Z3782,Z3782⟩⟩,⟨⟨(R Z488 u76 76),(R Z5068 u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1634,(R Z5594 u117 117),Z1634,Z1634⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7132 u28 28),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z4050 u84 84)⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5200 u26 26) u90 90) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5784 u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z3048 121),Z7279,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4404⟩,⟨⟨Z1108,(R (R (R Z5332 u26 26) u90 90) u109 109),Z1108,Z1108⟩,⟨Z2246,(R Z6224 u111 111),Z2246,Z2246⟩,⟨Z3471,(R Z7470 u80 80),Z3471,Z3471⟩,(R (R (R Z4794 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u3 3) 4) u8 8),(R Z4982 u107 107),(R (R u4 (R Z163 u3 3) 4) u8 8),(R (R u4 (R Z163 u3 3) 4) u8 8)⟩,⟨Z1447,Z5471,Z1447,Z1447⟩,⟨(R Z2584 u52 52),(R Z6992 u28 28),(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3840,(R (R Z7745 u28 28) u111 111),Z3840,Z3840⟩⟩,⟨⟨(R u4 Z561 4),(R Z5088 u84 84),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u65 Z1703 65),Z5633,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 (R u116 Z2916 116) 120),(R Z7185 u111 111),(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z909,(R Z5239 u109 109),Z909,Z909⟩,⟨(R u71 Z2019 71),(R Z5817 u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7337,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4560 u109 109)⟩,⟨⟨(R u71 Z1163 71),(R (R Z5351 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2262,(R (R Z6311 u28 28) u80 80),Z2262,Z2262⟩,⟨Z3550,Z7515,Z3550,Z3550⟩,(R (R Z4834 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z5013 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u126 Z1535 126),Z5509,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u116 Z2642 116),Z7049,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3877,Z7771,Z3877,Z3877⟩⟩,⟨⟨Z684,(R Z5132 u84 84),Z684,Z684⟩,⟨(R Z1763 u102 102),(R Z5674 u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u121 Z2951 121),Z7210,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4258 u26 26) u90 90)⟩,⟨⟨(R Z966 u84 84),(R (R Z5277 u107 107) u109 109),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2119 121),Z5845,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3208 126),(R (R Z7401 u28 28) u80 80),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4648 u109 109)⟩,⟨⟨(R u120 Z1217 120),(R (R Z5380 u26 26) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2320,Z6502,Z2320,Z2320⟩,⟨Z3642,Z7570,Z3642,Z3642⟩,(R (R (R Z4868 u76 76) u107 107) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4908 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1366 u28 28),(R (R Z5403 u26 26) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2413,Z6894,Z2413,Z2413⟩,⟨Z3738,Z7639,Z3738,Z3738⟩⟩,⟨⟨(R u65 Z424 65),Z5041,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1597,Z5571,Z1597,Z1597⟩,⟨Z2738,Z7090,Z2738,Z2738⟩,⟨(R Z4004 u76 76),(R Z7843 u111 111),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩,⟨⟨(R u15 (R u7 Z723 7) 15),(R Z5182 u84 84),(R u15 (R u7 Z723 7) 15),(R u15 (R u7 Z723 7) 15)⟩,⟨(R u4 Z1836 4),(R (R Z5753 u107 107) u109 109),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u57 Z3019 57),(R (R Z7254 u28 28) u111 111),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4310 u26 26) u90 90)⟩,⟨⟨Z1076,(R (R Z5317 u26 26) u90 90),Z1076,Z1076⟩,⟨Z2188,(R Z6132 u28 28),Z2188,Z2188⟩,⟨Z3339,(R (R Z7448 u28 28) u80 80),Z3339,Z3339⟩,(R Z4772 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4944 u26 26) u90 90) u109 109),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1389,Z5444,Z1389,Z1389⟩,⟨(R u57 Z2509 57),(R Z6939 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3787,(R Z7727 u111 111),Z3787,Z3787⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z5074 u26 26) u84 84) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5610,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2836,Z7148,Z2836,Z2836⟩,Z4064⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u38 Z1929 38),(R (R Z5790 u107 107) u109 109),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R Z3069 u107 107),(R (R Z7297 u28 28) u80 80),(R Z3069 u107 107),(R Z3069 u107 107)⟩,Z4462⟩,⟨⟨Z1116,(R (R (R Z5336 u26 26) u90 90) u117 117),Z1116,Z1116⟩,⟨Z2250,Z6244,Z2250,Z2250⟩,⟨Z3500,(R (R Z7476 u80 80) u111 111),Z3500,Z3500⟩,(R Z4799 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4989,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1472 u30 30),(R Z5476 u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u116 Z2590 116),(R Z6996 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3859,(R Z7750 u28 28),Z3859,Z3859⟩⟩,⟨⟨Z631,(R Z5097 u84 84),Z631,Z631⟩,⟨(R u38 Z1713 38),(R Z5643 u117 117),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R (R u120 Z2928 120) u128 128),(R (R Z7192 u28 28) u80 80),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩,(R Z4182 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5243 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z2041 38),(R Z5822 u109 109),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7355 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,(R (R Z4592 u107 107) u109 109)⟩,⟨⟨(R u71 Z1171 71),(R (R Z5356 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2285,(R (R Z6340 u80 80) u111 111),Z2285,Z2285⟩,⟨Z3579,(R Z7524 u28 28),Z3579,Z3579⟩,(R (R Z4840 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5019,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u126 Z1546 126),(R Z5524 u109 109),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2647 116),Z7061,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3881,Z7797,Z3881,Z3881⟩⟩,⟨⟨Z695,(R Z5151 u84 84),Z695,Z695⟩,⟨Z1773,(R Z5680 u109 109),Z1773,Z1773⟩,⟨(R u121 Z2956 121),Z7220,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4268 u26 26) u90 90)⟩,⟨⟨(R u4 Z973 4),(R Z5285 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2159,Z5852,Z2159,Z2159⟩,⟨Z3231,(R (R Z7413 u28 28) u80 80),Z3231,Z3231⟩,(R (R Z4733 u76 76) u84 84)⟩,⟨⟨(R u120 Z1228 120),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6536 u28 28),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3658,Z7584,Z3658,Z3658⟩,(R (R Z4874 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4919 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1372,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1372,Z1372⟩,⟨Z2461,Z6912,Z2461,Z2461⟩,⟨Z3759,Z7662,Z3759,Z3759⟩⟩,⟨⟨(R u65 Z431 65),Z5050,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1604 u79 79),(R Z5583 u117 117),(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2745,Z7103,Z2745,Z2745⟩,(R (R Z4020 u76 76) u109 109)⟩,⟨⟨Z771,(R (R Z5189 u84 84) u117 117),Z771,Z771⟩,⟨(R u116 Z1850 116),(R Z5760 u107 107),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u57 Z3029 57),Z7267,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4334 u107 107)⟩,⟨⟨Z1086,(R (R Z5321 u26 26) u90 90),Z1086,Z1086⟩,⟨Z2207,(R Z6176 u80 80),Z2207,Z2207⟩,⟨Z3353,(R Z7454 u80 80),Z3353,Z3353⟩,(R (R (R Z4785 u26 26) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1393,Z5448,Z1393,Z1393⟩,⟨(R u121 Z2541 121),Z6955,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3805,(R Z7736 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨(R u1 Z1672 1),(R Z5618 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2860 120),(R Z7155 u111 111),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4108 u117 117)⟩,⟨⟨(R u65 Z856 65),Z5212,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u38 Z1937 38),(R (R Z5798 u107 107) u117 117),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7303 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4486⟩,⟨⟨Z1123,(R (R Z5342 u26 26) u90 90),Z1123,Z1123⟩,⟨Z2254,Z6260,Z2254,Z2254⟩,⟨Z3517,Z7489,Z3517,Z3517⟩,(R Z4812 u76 76)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4994 u109 109),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1485,Z5488,Z1485,Z1485⟩,⟨Z2611,Z7037,Z2611,Z2611⟩,⟨Z3863,(R Z7755 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z5115 u84 84),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u38 Z1729 38),Z5652,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u57 Z2941 57),(R Z7196 u80 80),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4200⟩,⟨⟨Z921,(R Z5254 u117 117),Z921,Z921⟩,⟨(R u120 Z2075 120),(R (R Z5828 u109 109) u117 117),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z7359 u28 28) u111 111),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R Z4614 u107 107)⟩,⟨⟨Z1182,(R (R Z5361 u26 26) u90 90),Z1182,Z1182⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6362 u28 28),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3595,(R (R Z7528 u28 28) u111 111),Z3595,Z3595⟩,(R (R Z4845 u76 76) u117 117)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5025 u107 107) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u15 Z1556 15),Z5531,(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7071 u80 80),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3885,Z7808,Z3885,Z3885⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5158 u84 84) u107 107),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1814,Z5687,Z1814,Z1814⟩,⟨(R u121 Z2960 121),(R Z7224 u111 111),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R Z4282 u26 26) u90 90) u109 109)⟩,⟨⟨Z1023,(R Z5290 u109 109),Z1023,Z1023⟩,⟨Z2166,Z5862,Z2166,Z2166⟩,⟨(R (R Z3258 u111 111) u128 128),(R (R Z7420 u80 80) u111 111),(R (R Z3258 u111 111) u128 128),(R (R Z3258 u111 111) u128 128)⟩,(R (R Z4743 u76 76) u109 109)⟩,⟨⟨(R u121 Z1274 121),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u62 Z2364 62),(R Z6592 u111 111),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3707,(R Z7591 u28 28),Z3707,Z3707⟩,(R Z4884 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27787 ok27787)
