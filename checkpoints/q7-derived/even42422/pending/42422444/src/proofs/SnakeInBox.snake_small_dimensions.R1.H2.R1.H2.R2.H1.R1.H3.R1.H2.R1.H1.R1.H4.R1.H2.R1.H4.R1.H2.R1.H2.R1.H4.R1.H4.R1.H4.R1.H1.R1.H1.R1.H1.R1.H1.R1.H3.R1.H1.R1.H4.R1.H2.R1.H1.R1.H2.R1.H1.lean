import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1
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
private def s25599 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1053928081825431576) (lf 90117) (lf 90117)) (node (lf 26941055131685) (lf 128655746220096) (lf 26941055131685) (lf 26941055131685)) (node (lf 12618104422856248672326) (lf 114360350015526) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3293453)) (node (node (lf 1695883) (lf 864776894657396764) (lf 1695883) (lf 1695883)) (node (lf 864788446912544912) (lf 15704342614) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709958062288) (lf 972867688861040652) (lf 123709958062288) (lf 123709958062288)) (lf 3227975)) (node (node (lf 1269787) (lf 9150611967044938924060) (lf 1269787) (lf 1269787)) (node (lf 106115691323553) (lf 9372063002007264231514) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407546245291) (lf 855785095276511268) (lf 131407546245291) (lf 131407546245291)) (lf 3375485)) (node (node (lf 87046201075363972919820304) (lf 8633941012189639344172) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1053962173398212746) (lf 14496661516) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 2023635) (lf 900825487650652224))) (node (node (node (lf 1597603) (lf 1116987273641295896) (lf 1597603) (lf 1597603)) (node (lf 97318390292621) (lf 8486529200181396406336) (lf 97318390292621) (lf 97318390292621)) (node (lf 104576584825608357357961242) (lf 13557497930) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3522841)) (node (node (lf 11879456909) (lf 8264916049926136627228) (lf 11879456909) (lf 11879456909)) (node (lf 135252279607446) (lf 136354743648356) (lf 135252279607446) (lf 135252279607446)) (node (lf 15772442787) (lf 7674539170375017906196) (lf 15772442787) (lf 15772442787)) (lf 3359063)) (node (node (lf 51129505521677) (lf 12885426216) (lf 51129505521677) (lf 51129505521677)) (node (lf 13624729795) (lf 9933119508) (lf 13624729795) (lf 13624729795)) (node (lf 15906726061) (lf 8191246171619522560036) (lf 15906726061) (lf 15906726061)) (lf 9060024331)) (node (node (lf 2885984291) (lf 128654404042796) (lf 2885984291) (lf 2885984291)) (node (lf 14966989007) (lf 84672461881366) (lf 14966989007) (lf 14966989007)) (lf 2089207) (lf 1144024265575612488))) (node (node (node (lf 1237127) (lf 15033171992) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 8486457146985404858440) (lf 3288719399) (lf 3288719399)) (node (lf 6241820701) (lf 14497136710) (lf 6241820701) (lf 6241820701)) (lf 3309863)) (node (node (lf 14161191059) (lf 8043681221830785957916) (lf 14161191059) (lf 14161191059)) (node (lf 12953559213) (lf 8634085149367948017748) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 828752501456273430) (lf 1892455) (lf 1892455)) (lf 3391845)) (node (node (lf 846764701413228684) (lf 16643981352) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 47833655337027) (lf 16443621486) (lf 47833655337027) (lf 47833655337027)) (node (lf 17114718439) (lf 972886382974910512) (lf 17114718439) (lf 17114718439)) (lf 139647037456408)) (node (node (lf 3020201989) (lf 8265123224305089069100) (lf 3020201989) (lf 3020201989)) (node (lf 15101206673) (lf 91269800181786) (lf 15101206673) (lf 15101206673)) (lf 893021) (lf 1144030862645379156))) (node (node (node (lf 95118293082253) (lf 136347495612440) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819226791) (lf 9150620998433449492552) (lf 12819226791) (lf 12819226791)) (node (lf 140202699612319) (lf 828747003226963980) (lf 140202699612319) (lf 140202699612319)) (lf 3375413)) (node (node (lf 954848892909928580) (lf 8634031075386093895708) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1564831) (lf 1053967664244621398) (lf 1564831) (lf 1564831)) (node (lf 2040039) (lf 972867690203217952) (lf 2040039) (lf 2040039)) (lf 3260783)) (node (node (lf 14966595743) (lf 1026943867054456872) (lf 14966595743) (lf 14966595743)) (node (lf 180325276262468) (lf 134705074077790) (lf 180325276262468) (lf 180325276262468)) (lf 130857723101360) (lf 9060401192)) (node (node (lf 1035923583015338118) (lf 9371981911925203976236) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132995510293) (lf 14496825376) (lf 51132995510293) (lf 51132995510293)) (lf 140204243271870) (lf 1144037459715145824)))) (node (node (node (node (lf 1138821) (lf 105557411561496) (lf 1138821) (lf 1138821)) (node (lf 59926403964941) (lf 981890277923536960) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709622493385) (lf 107763548586026) (lf 123709622493385) (lf 123709622493385)) (lf 3244303)) (node (node (lf 1433759) (lf 85767678656540) (lf 1433759) (lf 1433759)) (node (lf 169328146415636) (lf 125358956118106) (lf 169328146415636) (lf 169328146415636)) (node (lf 123709555343520) (lf 828759097855049740) (lf 123709555343520) (lf 123709555343520)) (lf 3490121)) (node (node (lf 10671595675) (lf 9371999917527620468764) (lf 10671595675) (lf 10671595675)) (node (lf 106115288670369) (lf 9371981940512506298464) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407411765419) (lf 118759605174308) (lf 131407411765419) (lf 131407411765419)) (lf 3473789)) (node (node (lf 123708011454623) (lf 7822320301741961707564) (lf 123708011454623) (lf 123708011454623)) (node (lf 5436465227) (lf 90169885884436) (lf 5436465227) (lf 5436465227)) (lf 2007269) (lf 1026926277217255488))) (node (node (node (lf 4630618117) (lf 1026926274868150296) (lf 4630618117) (lf 4630618117)) (node (lf 97318390243469) (lf 8634112159970596012096) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610245066907) (lf 15973417070) (lf 122610245066907) (lf 122610245066907)) (lf 3326235)) (node (node (lf 14027202705) (lf 9371720694350722990108) (lf 14027202705) (lf 14027202705)) (node (lf 12819341483) (lf 139653412798566) (lf 12819341483) (lf 12819341483)) (node (lf 1603340847750594628) (lf 7231844334202947633172) (lf 1603340847750594628) (lf 1603340847750594628)) (lf 3359067)) (node (node (lf 10478164980977407000588) (lf 1026926274868150312) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15235375299) (lf 16443015204) (lf 15235375299) (lf 15235375299)) (node (lf 1957999) (lf 999917875538673700) (lf 1957999) (lf 1957999)) (lf 9060024344)) (node (node (lf 11208532131) (lf 8043735273822407524396) (lf 11208532131) (lf 11208532131)) (node (lf 16040714443) (lf 93468555034646) (lf 16040714443) (lf 16040714443)) (lf 25233924214) (lf 15033491552))) (node (node (node (lf 221195) (lf 16643981336) (lf 221195) (lf 221195)) (node (lf 4228243499) (lf 1026930672914841672) (lf 4228243499) (lf 4228243499)) (node (lf 69825498701915) (lf 14497218640) (lf 69825498701915) (lf 69825498701915)) (lf 3522857)) (node (node (lf 1220629) (lf 116558702215196) (lf 1220629) (lf 1220629)) (node (lf 69823350956079) (lf 9150611997831264501844) (lf 69823350956079) (lf 69823350956079)) (node (lf 13208400242012121219142) (lf 972870988067061782) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3539301)) (node (node (lf 2214846487) (lf 1008922871206674472) (lf 2214846487) (lf 2214846487)) (node (lf 56630687948871) (lf 738671711003901972) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114718383) (lf 891820490707484740) (lf 17114718383) (lf 17114718383)) (lf 85770967367708)) (node (node (lf 125905692565637) (lf 9150566939844758159404) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107603027) (lf 111061009776666) (lf 6107603027) (lf 6107603027)) (lf 1941693) (lf 126452897726550))) (node (node (node (lf 774698310208405636) (lf 1053962166686400536) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416605737) (lf 14227783764) (lf 35737416605737) (lf 35737416605737)) (node (lf 1144037465621381278) (lf 7674539165976971395084) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3506485)) (node (node (lf 116558702747780) (lf 1116978477548617756) (lf 116558702747780) (lf 116558702747780)) (node (lf 17114325167) (lf 1144050653250650198) (lf 17114325167) (lf 17114325167)) (node (lf 1876169) (lf 118759605141536) (lf 1876169) (lf 1876169)) (lf 3482023)) (node (node (lf 12819095703) (lf 1035953265466703912) (lf 12819095703) (lf 12819095703)) (node (lf 14564270279) (lf 130856380227694) (lf 14564270279) (lf 14564270279)) (lf 974899) (lf 126452897726504)) (node (node (lf 162730942472228) (lf 109964048269376) (lf 162730942472228) (lf 162730942472228)) (node (lf 12544200348022960848916) (lf 96768029491236) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3187075) (lf 1144042956669141003)))) (node (node (node (node (lf 1204359) (lf 125351036780568) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 8265123235300205346880) (lf 59926403915789) (lf 59926403915789)) (node (lf 123159866671304) (lf 107763951239216) (lf 123159866671304) (lf 123159866671304)) (lf 3195157)) (node (node (lf 1187857) (lf 1053928081825529884) (lf 1187857) (lf 1187857)) (node (lf 16577454265) (lf 139652607492186) (lf 16577454265) (lf 16577454265)) (node (lf 7181492323) (lf 118759604977676) (lf 7181492323) (lf 7181492323)) (lf 3211601)) (node (node (lf 14698143899) (lf 954857684640038952) (lf 14698143899) (lf 14698143899)) (node (lf 869299194036617376) (lf 9371981942711529554020) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1071986469458493610) (lf 972881984123027492) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3383707)) (node (node (lf 123708011454609) (lf 8633977040986658373676) (lf 123708011454609) (lf 123708011454609)) (node (lf 5302214727) (lf 104463537258516) (lf 5302214727) (lf 5302214727)) (lf 8121147495) (lf 954873081225707592))) (node (node (node (lf 13221601413) (lf 13422362648) (lf 13221601413) (lf 13221601413)) (node (lf 6936768500368374268044) (lf 13422477384) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 122060489244826) (lf 14497071166) (lf 122060489244826) (lf 122060489244826)) (lf 3522845)) (node (node (lf 1812111379) (lf 8043645193033766928412) (lf 1812111379) (lf 1812111379)) (node (lf 12752224426) (lf 1026937269984608340) (lf 12752224426) (lf 12752224426)) (node (lf 1603340847750348836) (lf 828752501322055700) (lf 1603340847750348836) (lf 1603340847750348836)) (lf 3162463)) (node (node (lf 86322065875085) (lf 1144024264971190312) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377215173) (lf 2007224) (lf 125908377215173) (lf 125908377215173)) (node (lf 13503516619794991923246) (lf 7305703380186586021930) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 109955994812427)) (node (node (lf 15235080355) (lf 9150539918246993887276) (lf 15235080355) (lf 15235080355)) (node (lf 1712209) (lf 107762206408726) (lf 1712209) (lf 1712209)) (lf 16712130745) (lf 15704342535))) (node (node (node (lf 1269899) (lf 1026937269984591896) (lf 1269899) (lf 1269899)) (node (lf 7449600047) (lf 8412697192288196706376) (lf 7449600047) (lf 7449600047)) (node (lf 69825364418639) (lf 15973679214) (lf 69825364418639) (lf 69825364418639)) (lf 3326251)) (node (node (lf 46731190542357) (lf 125354795368476) (lf 46731190542357) (lf 46731190542357)) (node (lf 1432213954964602910) (lf 9372062998708729348180) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 15504007335) (lf 7305631313796454940698) (lf 15504007335) (lf 15504007335)) (lf 3457383)) (node (node (lf 4228112411) (lf 125351037157416) (lf 4228112411) (lf 4228112411)) (node (lf 8486430125394151096454) (lf 118757591572506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1958125) (lf 999907981276201030) (lf 1958125) (lf 1958125)) (lf 1144000076319801372)) (node (node (lf 125355399856260) (lf 9150593961442522431532) (lf 125355399856260) (lf 125355399856260)) (node (lf 14295916739) (lf 90170691190816) (lf 14295916739) (lf 14295916739)) (lf 14093884496544902529118) (lf 139646433148939))) (node (node (node (lf 81605370723245044590002182) (lf 1144037459110920216) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 126458065109076) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1585320401457348688) (lf 7305631306099873546252) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3326271)) (node (node (lf 10256524826167014998022) (lf 8634058096983858167836) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 175926223028272) (lf 8486529214475047567450) (lf 175926223028272) (lf 175926223028272)) (node (lf 1925227) (lf 8191102056431446442020) (lf 1925227) (lf 1925227)) (lf 3408249)) (node (node (lf 35736342749213) (lf 1144040757645852712) (lf 35736342749213) (lf 35736342749213)) (node (lf 972891882211819716) (lf 87970325725196) (lf 972891882211819716) (lf 972891882211819716)) (lf 811091) (lf 11543085067)) (node (node (lf 11745468587) (lf 8633977051981774651456) (lf 11745468587) (lf 11745468587)) (node (lf 119311307415701) (lf 108862657576996) (lf 119311307415701) (lf 119311307415701)) (lf 3318163) (lf 864776894657298456)))) (node (node (node (node (lf 1335435) (lf 94563771711512) (lf 1335435) (lf 1335435)) (node (lf 11068532857727317475340) (lf 9150566950839874437184) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1117015867454554312) (lf 14496956464) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3277079)) (node (node (lf 3288604689) (lf 94568469331996) (lf 3288604689) (lf 3288604689)) (node (lf 16577257623) (lf 136354475212896) (lf 16577257623) (lf 16577257623)) (node (lf 15369789603) (lf 8191029990041315360788) (lf 15369789603) (lf 15369789603)) (lf 3424597)) (node (node (lf 18143888236565) (lf 1053936877918584872) (lf 18143888236565) (lf 18143888236565)) (node (lf 13356277955) (lf 9372063010803357253738) (lf 13356277955) (lf 13356277955)) (node (lf 7315742765) (lf 972885282657959972) (lf 7315742765) (lf 7315742765)) (lf 3506559)) (node (node (lf 1008911880453079184) (lf 119858310889516) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7449731143) (lf 114359142055956) (lf 7449731143) (lf 7449731143)) (lf 7986798679) (lf 1026930675263766600))) (node (node (node (lf 1105927) (lf 1144024264971190296) (lf 1105927) (lf 1105927)) (node (lf 8707709974640019669132) (lf 126457259802696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6241869909) (lf 122058944790596) (lf 6241869909) (lf 6241869909)) (lf 3277089)) (node (node (lf 3422740499) (lf 9150449837458353291292) (lf 3422740499) (lf 3422740499)) (node (lf 12752076954) (lf 8634058127770183745620) (lf 12752076954) (lf 12752076954)) (node (lf 15906676901) (lf 118759605043220) (lf 15906676901) (lf 15906676901)) (lf 3490145)) (node (node (lf 103914654638229) (lf 15033172008) (lf 103914654638229) (lf 103914654638229)) (node (lf 1026930679425286276) (lf 16443326538) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040943847) (lf 8781541985277836836906) (lf 16040943847) (lf 16040943847)) (lf 9060401176)) (node (node (lf 3020202019) (lf 1026915279752052780) (lf 3020202019) (lf 3020202019)) (node (lf 14027448521) (lf 14496743446) (lf 14027448521) (lf 14027448521)) (lf 1007723) (lf 16643981323))) (node (node (node (lf 80999653353768227677749252) (lf 1144030862041055256) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 8634085142770878251080) (lf 16040468655) (lf 16040468655)) (node (lf 123710025195679) (lf 828744804203675660) (lf 123710025195679) (lf 123710025195679)) (lf 3457325)) (node (node (lf 83418980732527781374738436) (lf 139648446742556) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 17114341567) (lf 1117012562409111638) (lf 17114341567) (lf 17114341567)) (node (lf 131407143297191) (lf 972867689800564762) (lf 131407143297191) (lf 131407143297191)) (lf 3457387)) (node (node (lf 6375858207) (lf 1008926169741606952) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 1103503965503078436) (lf 1646665) (lf 1646665)) (node (lf 1941713) (lf 8781560015069509140550) (lf 1941713) (lf 1941713)) (lf 109960223064104)) (node (node (lf 10846892702916925472774) (lf 9150611975841031946284) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 981901281160872082) (lf 107762877497376) (lf 981901281160872082) (lf 981901281160872082)) (lf 140204310388959) (lf 1117012563415990362))) (node (node (node (lf 1433745) (lf 1117021358502264856) (lf 1433745) (lf 1433745)) (node (lf 106114751766673) (lf 14630469718) (lf 106114751766673) (lf 106114751766673)) (node (lf 123710025179345) (lf 6272631652368769122316) (lf 123710025179345) (lf 123710025179345)) (lf 3440961)) (node (node (lf 86871553228934) (lf 9150593952646429409308) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691421881) (lf 8634112174264247173210) (lf 106115691421881) (lf 106115691421881)) (node (lf 109412288176133265261609002) (lf 972870989006585892) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3506553)) (node (node (lf 53330676293661) (lf 7379562415175108132908) (lf 53330676293661) (lf 53330676293661)) (node (lf 129207314800843) (lf 96766418878476) (lf 129207314800843) (lf 129207314800843)) (lf 2023669) (lf 1008900880973791243)) (node (node (lf 15772016811) (lf 119859653066816) (lf 15772016811) (lf 15772016811)) (node (lf 1098997070629994644) (lf 122056797306916) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3383707) (lf 85767678558232))))) (node (node (node (node (node (lf 548883) (lf 1116978477548142616) (lf 548883) (lf 548883)) (node (lf 26941055131661) (lf 136352327729216) (lf 26941055131661) (lf 26941055131661)) (node (lf 12618104422856248672278) (lf 14496874534) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3326221)) (node (node (lf 1302663) (lf 900805692213231644) (lf 1302663) (lf 1302663)) (node (lf 417811) (lf 16643981398) (lf 417811) (lf 417811)) (node (lf 123709958062240) (lf 8781388846397831544844) (lf 123709958062240) (lf 123709958062240)) (lf 3293511)) (node (node (lf 10404098780955983101962) (lf 9371972895929856196636) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115557171377) (lf 8486529217773582450784) (lf 106115557171377) (lf 106115557171377)) (node (lf 130307900137643) (lf 882806693040783396) (lf 130307900137643) (lf 130307900137643)) (lf 3391869)) (node (node (lf 87046201075363972919787536) (lf 9150449846254446313516) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1053962173196812426) (lf 82473304375316) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 1859795) (lf 12885426187))) (node (node (node (lf 7158066364012550996100) (lf 1144008871808172056) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 103915460059301) (lf 8634103152771341254720) (lf 103915460059301) (lf 103915460059301)) (node (lf 104576584825608357357895706) (lf 13960151120) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3195163)) (node (node (lf 14026940557) (lf 8412490002516081475612) (lf 14026940557) (lf 14026940557)) (node (lf 135252682260630) (lf 139653278580836) (lf 135252682260630) (lf 135252682260630)) (node (lf 8634112179769926238370) (lf 972862191839690772) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408215)) (node (node (lf 10477894764999764770828) (lf 954868679756480552) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 14161600707) (lf 16442900502) (lf 14161600707) (lf 14161600707)) (node (lf 1941733) (lf 972888581192892452) (lf 1941733) (lf 1941733)) (lf 9060401163)) (node (node (lf 2886000675) (lf 136350985551916) (lf 2886000675) (lf 2886000675)) (node (lf 16040730831) (lf 87970996813846) (lf 16040730831) (lf 16040730831)) (lf 2023655) (lf 14227767307))) (node (node (node (lf 1368199) (lf 15301640216) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 8634031099575349706824) (lf 4228259887) (lf 4228259887)) (node (lf 1826911) (lf 122059079008326) (lf 1826911) (lf 1826911)) (lf 3326247)) (node (node (lf 10403111059) (lf 8633977032190565351452) (lf 10403111059) (lf 10403111059)) (node (lf 12953559197) (lf 9150593983432754987092) (lf 12953559197) (lf 12953559197)) (node (lf 56631493189671) (lf 7231862349700968775702) (lf 56631493189671) (lf 56631493189671)) (lf 3424613)) (node (node (lf 846763051944411276) (lf 17046683688) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 56629748359235) (lf 1103492968776024076) (lf 56629748359235) (lf 56629748359235)) (node (lf 16040911055) (lf 8781541988576371720240) (lf 16040911055) (lf 16040911055)) (lf 900805696441352220)) (node (node (lf 6778363941) (lf 8412697176895033917484) (lf 6778363941) (lf 6778363941)) (node (lf 1008921229322158224) (lf 12349292570) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 208915397443676) (lf 119855827861590))) (node (node (node (lf 95118293049477) (lf 139646433148952) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040452263) (lf 9371981927318366765128) (lf 16040452263) (lf 16040452263)) (node (lf 1144037465621479630) (lf 7231817308207136849932) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3391797)) (node (node (lf 116558702747794) (lf 9150539909450900865052) (lf 116558702747794) (lf 116558702747794)) (node (lf 2089151) (lf 1117018059967332438) (lf 2089151) (lf 2089151)) (node (lf 1892553) (lf 8191093047033168429088) (lf 1892553) (lf 1892553)) (lf 3285391)) (node (node (lf 10671579287) (lf 1035951066443415592) (lf 10671579287) (lf 10671579287)) (node (lf 119310502125765) (lf 118760007491646) (lf 119310502125765) (lf 119310502125765)) (lf 1007735) (lf 123154362794024)) (node (node (lf 26940786663461) (lf 9150638997438796218412) (lf 26940786663461) (lf 26940786663461)) (node (lf 1531274456545771588) (lf 122056528871456) (lf 1531274456545771588) (lf 1531274456545771588)) (lf 140204243140798) (lf 1053967664244621323)))) (node (node (node (node (lf 1204357) (lf 327704) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 1008911876090413120) (lf 26941055082509) (lf 26941055082509)) (node (lf 136904298930389) (lf 108863060230186) (lf 136904298930389) (lf 136904298930389)) (lf 3260687)) (node (node (lf 1695903) (lf 981870486713860124) (lf 1695903) (lf 1695903)) (node (lf 20669825044) (lf 126458467762266) (lf 20669825044) (lf 20669825044)) (node (lf 1859683) (lf 972874285930905612) (lf 1859683) (lf 1859683)) (lf 3195211)) (node (node (lf 120407194837147) (lf 9372062967922403770396) (lf 120407194837147) (lf 120407194837147)) (node (lf 869299194305118384) (lf 9371999954911015813216) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 129207851638955) (lf 999900283352629284) (lf 129207851638955) (lf 129207851638955)) (lf 3506557)) (node (node (lf 106113677893777) (lf 8043681230626878980140) (lf 106113677893777) (lf 106113677893777)) (node (lf 5436465223) (lf 91269397528596) (lf 5436465223) (lf 5436465223)) (lf 2007253) (lf 1035933476472012864))) (node (node (node (lf 2483200005) (lf 1053947873035026456) (lf 2483200005) (lf 2483200005)) (node (lf 103915728511117) (lf 9371999937318829768768) (lf 103915728511117) (lf 103915728511117)) (node (lf 122610245001371) (lf 107764890763326) (lf 122610245001371) (lf 122610245001371)) (lf 3391773)) (node (node (lf 936845490254913676) (lf 7379562406379015110684) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 12819341467) (lf 136355146301546) (lf 12819341467) (lf 12819341467)) (node (lf 1603340847750594596) (lf 7305631310497920057364) (lf 1603340847750594596) (lf 1603340847750594596)) (lf 3391835)) (node (node (lf 10478164982626875768844) (lf 1144019866924613672) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 1613893) (lf 16443031590) (lf 1613893) (lf 1613893)) (node (lf 69826438324327) (lf 8781650068370359042084) (lf 69826438324327) (lf 69826438324327)) (lf 2684551179)) (node (node (lf 11476967587) (lf 8412670155297269645356) (lf 11476967587) (lf 11476967587)) (node (lf 14966972615) (lf 96767089967126) (lf 14966972615) (lf 14966972615)) (lf 25233924214) (lf 15301640203))) (node (node (node (lf 352267) (lf 17046683672) (lf 352267) (lf 352267)) (node (lf 7449468971) (lf 1035937872303800392) (lf 7449468971) (lf 7449468971)) (node (lf 69825498701911) (lf 122059750096976) (lf 69825498701911) (lf 69825498701911)) (lf 3162411)) (node (node (lf 1677893651) (lf 10469687324) (lf 1677893651) (lf 1677893651)) (node (lf 69823350956063) (lf 9371972926716181774420) (lf 69823350956063) (lf 69823350956063)) (node (lf 13208400242012121219110) (lf 972881983183503382) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359079)) (node (node (lf 4228128799) (lf 1026937269984591912) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 134702523645972) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203773485263) (lf 909835988728627270) (lf 140203773485263) (lf 140203773485263)) (lf 981870489734168604)) (node (node (lf 94569074278532) (lf 9371927868729675431980) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107619411) (lf 114359544709146) (lf 6107619411) (lf 6107619411)) (lf 16376496316) (lf 136348502523990))) (node (node (node (lf 774704907479523466) (lf 1117012562409111576) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941055115281) (lf 119860995244116) (lf 26941055115281) (lf 26941055115281)) (node (lf 1144036915530023070) (lf 972862191302819852) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3522869)) (node (node (lf 1237015) (lf 1144000075715493916) (lf 1237015) (lf 1237015)) (node (lf 17114325151) (lf 8412724223781565628506) (lf 17114325151) (lf 17114325151)) (node (lf 16711983305) (lf 999900283084193824) (lf 16711983305) (lf 16711983305)) (lf 3359091)) (node (node (lf 14966579351) (lf 1053967664244621352) (lf 14966579351) (lf 14966579351)) (node (lf 14027399365) (lf 81373255860236) (lf 14027399365) (lf 14027399365)) (lf 1007715) (lf 136348502523944)) (node (node (lf 1400875) (lf 900825484362317888) (lf 1400875) (lf 1400875)) (node (lf 1531274456545656852) (lf 12349374500) (lf 1531274456545656852) (lf 1531274456545656852)) (lf 3195139) (lf 1144050653854679160)))) (node (node (node (node (lf 1335431) (lf 139646432772120) (lf 1335431) (lf 1335431)) (node (lf 11068262641749675245580) (lf 8412697187890150195264) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 136354476007636) (lf 108863462883376) (lf 136354476007636) (lf 136354476007636)) (lf 3227925)) (node (node (lf 2214731789) (lf 1116978477548240924) (lf 2214731789) (lf 2214731789)) (node (lf 12416508055) (lf 125359358771296) (lf 12416508055) (lf 12416508055)) (node (lf 15504023779) (lf 999900281742016524) (lf 15504023779) (lf 15504023779)) (lf 3342673)) (node (node (lf 14698111123) (lf 94563771711528) (lf 14698111123) (lf 14698111123)) (node (lf 4765294659) (lf 9150639028225121796196) (lf 4765294659) (lf 4765294659)) (node (lf 1062978719843958954) (lf 8191210142822503530532) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3408255)) (node (node (lf 864779649745649808) (lf 9371846803936382615596) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 6375989323) (lf 107762072190996) (lf 6375989323) (lf 6375989323)) (lf 8121147479) (lf 109960223178824))) (node (node (node (lf 11074183301) (lf 109956934729752) (lf 11074183301) (lf 11074183301)) (node (lf 8707709976289488486564) (lf 119860189937736) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122060489179290) (lf 111063828348996) (lf 122060489179290) (lf 122060489179290)) (lf 3178785)) (node (node (lf 3422724115) (lf 8412580074508629049372) (lf 3422724115) (lf 3422724115)) (node (lf 12752224410) (lf 1117009263874195540) (lf 12752224410) (lf 12752224410)) (node (lf 15369789637) (lf 7231862348601457147924) (lf 15369789637) (lf 15369789637)) (lf 3318163)) (node (node (lf 103914386186389) (lf 14227767336) (lf 103914386186389) (lf 103914386186389)) (node (lf 125908377182341) (lf 16443228222) (lf 125908377182341) (lf 125908377182341)) (node (lf 13503584176538449985582) (lf 972874287944171562) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 1105944)) (node (node (lf 15235113123) (lf 9371900847131911159852) (lf 15235113123) (lf 15235113123)) (node (lf 1513254010252492816) (lf 108861718052886) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 16711884985) (lf 15704342539))) (node (node (node (lf 1400971) (lf 1035944469373550616) (lf 1400971) (lf 1400971)) (node (lf 11879702699) (lf 8634058121173113978952) (lf 11879702699) (lf 11879702699)) (node (lf 105785658228184424395685918) (lf 828743704692031500) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3375405)) (node (node (lf 5704458261) (lf 126454307012636) (lf 5704458261) (lf 5704458261)) (node (lf 1581247) (lf 1026940568519524438) (lf 1581247) (lf 1581247)) (node (lf 16040911047) (lf 7674566195271317061658) (lf 16040911047) (lf 16040911047)) (lf 3359083)) (node (node (lf 6375596059) (lf 128649974693928) (lf 6375596059) (lf 6375596059)) (node (lf 1035937878814244998) (lf 118757994225696) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040960177) (lf 130856380727406) (lf 16040960177) (lf 16040960177)) (lf 94560953106443)) (node (node (lf 1026915284114751620) (lf 9371954890327439704108) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295916691) (lf 91270202834976) (lf 14295916691) (lf 14295916691)) (lf 14093884496544902529086) (lf 1026940571136852058))) (node (node (node (lf 1187979) (lf 1035953265466703896) (lf 1187979) (lf 1187979)) (node (lf 106114751783085) (lf 128657088397396) (lf 106114751783085) (lf 106114751783085)) (node (lf 1585320401457348640) (lf 7674566187574735667212) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3350935)) (node (node (lf 84023517438318590189256710) (lf 9150566931048665137180) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 175926223028256) (lf 8634103167064992415834) (lf 175926223028256) (lf 175926223028256)) (node (lf 61030211084363) (lf 828755800930730020) (lf 61030211084363) (lf 61030211084363)) (lf 3424633)) (node (node (lf 53328528793625) (lf 1117021358502264872) (lf 53328528793625) (lf 53328528793625)) (node (lf 1663051) (lf 90169349013516) (lf 1663051) (lf 1663051)) (lf 811059) (lf 94567060389932)) (node (node (lf 129204361732267) (lf 9150485886046581620800) (lf 129204361732267) (lf 129204361732267)) (node (lf 1098997070630109380) (lf 111061680865316) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3416479) (lf 900805692213133336)))) (node (node (node (node (lf 1597579) (lf 1008900880973791256) (lf 1597579) (lf 1597579)) (node (lf 11068532859376786243596) (lf 8412724209487914467392) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1794139) (lf 12752191550) (lf 1794139) (lf 1794139)) (lf 3408153)) (node (node (lf 5436088337) (lf 7822194192156302082076) (lf 5436088337) (lf 5436088337)) (node (lf 104465954029718) (lf 139653010145376) (lf 104465954029718) (lf 104465954029718)) (node (lf 15772475619) (lf 828747003763834900) (lf 15772475619) (lf 15772475619)) (lf 3473749)) (node (node (lf 18143888236557) (lf 1116987273641295912) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 16443441275) (lf 13624713411) (lf 13624713411)) (node (lf 7315693613) (lf 8191237164420267802660) (lf 7315693613) (lf 7315693613)) (lf 3539327)) (node (node (lf 1008911880453062800) (lf 123156845821996) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 7449862223) (lf 14496727060) (lf 7449862223) (lf 7449862223)) (lf 17114800375) (lf 1035937874518523976))) (node (node (node (lf 188423) (lf 14227767320) (lf 188423) (lf 188423)) (node (lf 8707709976289488437388) (lf 128656283091016) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6241869853) (lf 130855037943876) (lf 6241869853) (lf 6241869853)) (lf 3326241)) (node (node (lf 5570224147) (lf 9371810766343270563868) (lf 5570224147) (lf 5570224147)) (node (lf 1581245) (lf 9150566961834990714964) (lf 1581245) (lf 1581245)) (node (lf 15369543845) (lf 999900282278887444) (lf 15369543845) (lf 15369543845)) (lf 3514795)) (node (node (lf 103914386137229) (lf 15301640232) (lf 103914386137229) (lf 103914386137229)) (node (lf 8412670170696942895236) (lf 16443375696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 17114718443) (lf 891813893100847152) (lf 17114718443) (lf 17114718443)) (lf 119855827861528)) (node (node (lf 3020234789) (lf 1053936877918928940) (lf 3020234789) (lf 3020234789)) (node (lf 15101206735) (lf 122055857782806) (lf 15101206735) (lf 15101206735)) (lf 1007707) (lf 17046757502))) (node (node (node (lf 9887580933094851559428) (lf 123151745466392) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11745452199) (lf 9150593976835685220424) (lf 11745452199) (lf 11745452199)) (node (lf 140202833862863) (lf 6051225687487578062860) (lf 140202833862863) (lf 140202833862863)) (lf 3522861)) (node (node (lf 117108525670547) (lf 8043735265026314502172) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953575583) (lf 1144034160575987798) (lf 12953575583) (lf 12953575583)) (node (lf 9076870067985174806694) (lf 118759605092378) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3506539)) (node (node (lf 10805829787) (lf 1026940568519524392) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453701) (lf 118758396878886) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941681) (lf 8781650087062056714310) (lf 1941681) (lf 1941681)) (lf 1105960)) (node (node (lf 88859811084653856798556166) (lf 9371972904725949218860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1744981) (lf 108862389141536) (lf 1744981) (lf 1744981)) (lf 140204310257855) (lf 1144034161180262490))) (node (node (node (lf 1695889) (lf 1144042956669141016) (lf 1695889) (lf 1695889)) (node (lf 12953460909) (lf 15033172054) (lf 12953460909) (lf 12953460909)) (node (lf 123710025179297) (lf 7231862344203410636812) (lf 123710025179297) (lf 123710025179297)) (lf 3506497)) (node (node (lf 18143619768341) (lf 9371954881531346681884) (lf 18143619768341) (lf 18143619768341)) (node (lf 106115691421873) (lf 9150621008329054142554) (lf 106115691421873) (lf 106115691421873)) (node (lf 109412288176133265261412394) (lf 828759099465662500) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3539321)) (node (node (lf 53328528744465) (lf 105564659515436) (lf 53328528744465) (lf 53328528744465)) (node (lf 129207314768067) (lf 12349177868) (lf 129207314768067) (lf 129207314768067)) (lf 2007267) (lf 1026915282100977708)) (node (node (lf 15771984035) (lf 123158187999296) (lf 15771984035) (lf 15771984035)) (node (lf 47834326425623) (lf 12349390886) (lf 47834326425623) (lf 47834326425623)) (lf 3178765) (lf 981870486713761816))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144000075715018776) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 59926672416811) (lf 139650862661696) (lf 59926672416811) (lf 59926672416811)) (node (lf 12618104422856248573974) (lf 96768432144426) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3162383)) (node (node (lf 1433735) (lf 10469310492) (lf 1433735) (lf 1433735)) (node (lf 20669939748) (lf 17046683734) (lf 20669939748) (lf 20669939748)) (node (lf 123709957996704) (lf 828755799320117260) (lf 123709957996704) (lf 123709957996704)) (lf 3342663)) (node (node (lf 85232590831888008332066826) (lf 9371981903129110954012) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557171361) (lf 9150612004428334268512) (lf 106115557171361) (lf 106115557171361)) (node (lf 131407411962059) (lf 891813892295540772) (lf 131407411962059) (lf 131407411962059)) (lf 3416479)) (node (node (lf 87046201075363972785569808) (lf 9371810775139363586092) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 8634058124478159274122) (lf 84672327663636) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 135256306630866) (lf 105562176667712))) (node (node (node (lf 1409392645) (lf 954868679756480536) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 9150611986836148224064) (lf 95119232770189) (lf 95119232770189)) (node (lf 104576584816600607743361050) (lf 1769656) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3277083)) (node (node (lf 11879587985) (lf 8486276978811053899804) (lf 11879587985) (lf 11879587985)) (node (lf 16711688377) (lf 128658296356966) (lf 16711688377) (lf 16711688377)) (node (lf 1876069) (lf 6051252713483388846100) (lf 1876069) (lf 1876069)) (lf 3424599)) (node (node (lf 10478164982626875818004) (lf 981890277923356712) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15235342531) (lf 16442933274) (lf 15235342531) (lf 15235342531)) (node (lf 1941677) (lf 972891879727824932) (lf 1941677) (lf 1941677)) (lf 85770966892568)) (node (node (lf 3422871587) (lf 139649520484396) (lf 3422871587) (lf 3422871587)) (node (lf 13893198023) (lf 90170020102166) (lf 13893198023) (lf 13893198023)) (lf 2039929) (lf 1106006))) (node (node (node (lf 1630343) (lf 15435874328) (lf 1630343) (lf 1630343)) (node (lf 7449485359) (lf 9150539933640156676168) (lf 7449485359) (lf 7449485359)) (node (lf 53332690034775) (lf 130855172161606) (lf 53332690034775) (lf 53332690034775)) (lf 3408169)) (node (node (lf 14161207443) (lf 9150485866255372320796) (lf 14161207443) (lf 14161207443)) (node (lf 12684992669) (lf 8486529211176512684116) (lf 12684992669) (lf 12684992669)) (node (lf 61029808136231) (lf 972867689532129302) (lf 61029808136231) (lf 61029808136231)) (lf 3457381)) (node (node (lf 846764701413179532) (lf 116554004594728) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 47834058006599) (lf 720657312494387220) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911023) (lf 1071975470382039088) (lf 16040911023) (lf 16040911023)) (lf 10469212171)) (node (node (lf 6778298373) (lf 8486484153190006341676) (lf 6778298373) (lf 6778298373)) (node (lf 1728595) (lf 104463939911706) (lf 1728595) (lf 1728595)) (lf 2007277) (lf 123154362794070))) (node (node (node (lf 6346382602072256233604) (lf 1008926169741606936) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 9150639012831959007304) (lf 16040583343) (lf 16040583343)) (node (lf 1008928926708908190) (lf 7305604284502109274124) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3424565)) (node (node (lf 116558232961156) (lf 9371900838335818137628) (lf 116558232961156) (lf 116558232961156)) (node (lf 17114325167) (lf 1144039658134208598) (lf 17114325167) (lf 17114325167)) (node (lf 16711999689) (lf 8781388857392947822624) (lf 16711999689) (lf 16711999689)) (lf 3309935)) (node (node (lf 12819095707) (lf 1117015860944044072) (lf 12819095707) (lf 12819095707)) (node (lf 13490512069) (lf 118760410144836) (lf 13490512069) (lf 13490512069)) (lf 974947) (lf 125351036780555)) (node (node (lf 162730472685604) (lf 9371999926323713490988) (lf 162730472685604) (lf 162730472685604)) (node (lf 1531274456545771540) (lf 91270471270436) (lf 1531274456545771540) (lf 1531274456545771540)) (lf 140203706269886) (lf 1117018060974129252)))) (node (node (node (node (lf 1335429) (lf 116553870016536) (lf 1335429) (lf 1335429)) (node (lf 59926672416805) (lf 1053947873035206720) (lf 59926672416805) (lf 59926672416805)) (node (lf 136904298930377) (lf 14496907306) (lf 136904298930377) (lf 136904298930377)) (lf 3293455)) (node (node (lf 1695919) (lf 1008892084880736284) (lf 1695919) (lf 1695919)) (node (lf 12819308711) (lf 128657491050586) (lf 12819308711) (lf 12819308711)) (node (lf 6913040483) (lf 891813890684928012) (lf 6913040483) (lf 6913040483)) (lf 3293515)) (node (node (lf 10537361555) (lf 864785690750451752) (lf 10537361555) (lf 10537361555)) (node (lf 869299194305118368) (lf 9372063005305799114848) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1071986469458690250) (lf 1071957877390688292) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3539325)) (node (node (lf 123705863938193) (lf 8265042159511796252716) (lf 123705863938193) (lf 123705863938193)) (node (lf 6376005711) (lf 96766955749396) (lf 6376005711) (lf 6376005711)) (lf 2023543) (lf 1116998269764829248))) (node (node (node (lf 10000375941) (lf 1116998268757737496) (lf 10000375941) (lf 10000375941)) (node (lf 103915460010125) (lf 9372062987713613070400) (lf 103915460010125) (lf 103915460010125)) (node (lf 120410684874907) (lf 108864402407486) (lf 120410684874907) (lf 120410684874907)) (lf 3440925)) (node (node (lf 1204243) (lf 105563585773596) (lf 1204243) (lf 1204243)) (node (lf 12684976283) (lf 139653681234026) (lf 12684976283) (lf 12684976283)) (node (lf 1603336999258325028) (lf 7674566191972782178324) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3440987)) (node (node (lf 88521223397525) (lf 13422362664) (lf 88521223397525) (lf 88521223397525)) (node (lf 55531042054213) (lf 16443064362) (lf 55531042054213) (lf 55531042054213)) (node (lf 61030076833871) (lf 118759605190694) (lf 61030076833871) (lf 61030076833871)) (lf 94560952975371)) (node (node (lf 15235063971) (lf 8486457131592242069548) (lf 15235063971) (lf 15235063971)) (node (lf 16040714439) (lf 12349259798) (lf 16040714439) (lf 16040714439)) (lf 3080313) (lf 15436144742))) (node (node (node (lf 614411) (lf 116554004594712) (lf 614411) (lf 614411)) (node (lf 4228243495) (lf 1053952271081717832) (lf 4228243495) (lf 4228243495)) (node (lf 69825498701855) (lf 130855843250256) (lf 69825498701855) (lf 69825498701855)) (lf 3195179)) (node (node (lf 5704425491) (lf 119857237147676) (lf 5704425491) (lf 5704425491)) (node (lf 1432179870104141854) (lf 9150621005030519259220) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 13208400238163494748198) (lf 828750302701420570) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3408231)) (node (node (lf 6375612447) (lf 1117009263874179112) (lf 6375612447) (lf 6375612447)) (node (lf 98531217821735768159698950) (lf 134704671129620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773485231) (lf 936857586492899398) (lf 140203773485231) (lf 140203773485231)) (lf 1008892087498440732)) (node (node (lf 125355869642914) (lf 8412724198492798189612) (lf 125355869642914) (lf 125355869642914)) (node (lf 5839151171) (lf 14496776218) (lf 5839151171) (lf 5839151171)) (lf 2089087) (lf 136348770959446))) (node (node (node (lf 774704907278172292) (lf 1026943867054456856) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 91880723694654925561987088) (lf 123159530176596) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1843297) (lf 828750301761896460) (lf 1843297) (lf 1843297)) (lf 3277119)) (node (node (lf 47830433718291) (lf 8412697168098940895260) (lf 47830433718291) (lf 47830433718291)) (node (lf 1581121) (lf 8634085152666482901082) (lf 1581121) (lf 1581121)) (node (lf 2040009) (lf 828753601907441700) (lf 2040009) (lf 2040009)) (lf 3252619)) (node (node (lf 14966841503) (lf 1117018059967332392) (lf 14966841503) (lf 14966841503)) (node (lf 14564270277) (lf 82472767504396) (lf 14564270277) (lf 14564270277)) (lf 1007699) (lf 136348770959400)) (node (node (lf 10994466657705893576714) (lf 8265042170506912530496) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 119311307530437) (lf 104464611000356) (lf 119311307530437) (lf 119311307530437)) (lf 3227907) (lf 85764591550488)))) (node (node (node (node (lf 1597575) (lf 11543085080) (lf 1597575) (lf 1597575)) (node (lf 11068532859376786292772) (lf 8486484164185122619456) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 136354006204616) (lf 111062486171696) (lf 136354006204616) (lf 136354006204616)) (lf 3211543)) (node (node (lf 3288473613) (lf 1144000075715117084) (lf 3288473613) (lf 3288473613)) (node (lf 16577405095) (lf 126458870415456) (lf 16577405095) (lf 16577405095)) (node (lf 15772459235) (lf 972886380558991372) (lf 15772459235) (lf 15772459235)) (lf 3375445)) (node (node (lf 8043492070650799079562) (lf 981879282806915112) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 5033746499) (lf 9371999957110039068772) (lf 5033746499) (lf 5033746499)) (node (lf 1941613) (lf 7305793448880598712356) (lf 1941613) (lf 1941613)) (lf 3441023)) (node (node (lf 1008894837821505680) (lf 116559775957036) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7449731147) (lf 108861583835156) (lf 7449731147) (lf 7449731147)) (lf 8523800679) (lf 981894678989979720))) (node (node (node (lf 13221666949) (lf 1053952271081603096) (lf 13221666949) (lf 13221666949)) (node (lf 8707655931444491223180) (lf 123158724870216) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 120410617757850) (lf 114362363281476) (lf 120410617757850) (lf 120410617757850)) (lf 3211553)) (node (node (lf 5570207763) (lf 8486367050803601473564) (lf 5570207763) (lf 5570207763)) (node (lf 104466222497946) (lf 8412697198885266473044) (lf 104466222497946) (lf 104466222497946)) (node (lf 15369789605) (lf 972867689397911572) (lf 15369789605) (lf 15369789605)) (lf 3408225)) (node (node (lf 103914386186381) (lf 704552) (lf 103914386186381) (lf 103914386186381)) (node (lf 1026937276696404162) (lf 16443277380) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 13503584176538181550126) (lf 891813892698193962) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1138712)) (node (node (lf 1017906985415508131) (lf 981879282807259180) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 1513262256791076880) (lf 111060741341206) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 1121531563521802424) (lf 16643981319))) (node (node (node (lf 1663115) (lf 1053958868151468056) (lf 1663115) (lf 1663115)) (node (lf 11879702695) (lf 9150566955237920948296) (lf 11879702695) (lf 11879702695)) (node (lf 123710025195727) (lf 7305577262904345001996) (lf 123710025195727) (lf 123710025195727)) (lf 3391789)) (node (node (lf 1946329093) (lf 128653330300956) (lf 1946329093) (lf 1946329093)) (node (lf 12953575599) (lf 1035947767908483158) (lf 12953575599) (lf 12953575599)) (node (lf 16040911015) (lf 972865490777276442) (lf 16040911015) (lf 16040911015)) (lf 3391851)) (node (node (lf 4228112407) (lf 136347495612456) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177416278150) (lf 134702523777060) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1958097) (lf 7674755370644922777670) (lf 1958097) (lf 1958097)) (lf 94567328481320)) (node (node (lf 125355869642884) (lf 8486529189186280128556) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698569923) (lf 96767761055776) (lf 14698569923) (lf 14698569923)) (lf 14093884496544902398014) (lf 1035947770123173978))) (node (node (node (lf 1187975) (lf 1053967664244621336) (lf 1187975) (lf 1187975)) (node (lf 11879702701) (lf 136353669906516) (lf 11879702701) (lf 11879702701)) (node (lf 1585320401457250336) (lf 972865489837752332) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3375425)) (node (node (lf 10256777031044682629126) (lf 8412724189696705167388) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1441187619047604256) (lf 9150612001129799385178) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61030076604459) (lf 7231889378995314442276) (lf 61030076604459) (lf 61030076604459)) (lf 3449251)) (node (node (lf 35736342732825) (lf 1144042956669141032) (lf 35736342732825) (lf 35736342732825)) (node (lf 12175256455500754599946) (lf 91268860657676) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 679987) (lf 94563771711499)) (node (node (lf 11611234467) (lf 116561118134336) (lf 11611234467) (lf 11611234467)) (node (lf 1098997070630109332) (lf 114360215797796) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3449251) (lf 10469212184)))) (node (node (node (node (lf 1335443) (lf 1026915279751708696) (lf 1335443) (lf 1335443)) (node (lf 97318390292645) (lf 9150593972437638709312) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232909840411) (lf 13154844740) (lf 52232909840411) (lf 52232909840411)) (lf 3424537)) (node (node (lf 5436219409) (lf 774704903586414620) (lf 5436219409) (lf 5436219409)) (node (lf 135252682408102) (lf 126459138850916) (lf 135252682408102) (lf 135252682408102)) (node (lf 15504007363) (lf 7231817312605183361044) (lf 15504007363) (lf 15504007363)) (lf 3490133)) (node (node (lf 15944730714125) (lf 1144008871808172072) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 16442818572) (lf 14161584323) (lf 14161584323)) (node (lf 1941739) (lf 8781532974780047196196) (lf 1941739) (lf 1941739)) (lf 9059893259)) (node (node (lf 1335331) (lf 125355869110316) (lf 1335331) (lf 1335331)) (node (lf 14027448523) (lf 122055723565076) (lf 14027448523) (lf 14027448523)) (lf 2040055) (lf 1117002667811340360))) (node (node (node (lf 319495) (lf 704536) (lf 319495) (lf 319495)) (node (lf 1433647) (lf 136352864600136) (lf 1433647) (lf 1433647)) (node (lf 6510321749) (lf 111063962566726) (lf 6510321749) (lf 6510321749)) (lf 3211559)) (node (node (lf 10134659219) (lf 109961632350236) (lf 10134659219) (lf 10134659219)) (node (lf 1548461) (lf 9371927890719907987540) (lf 1548461) (lf 1548461)) (node (lf 130307497435301) (lf 972885281584218132) (lf 130307497435301) (lf 130307497435301)) (lf 3539297)) (node (node (lf 720662262378037388) (lf 15435874344) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1026937276495052932) (lf 2007256) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943823) (lf 936849889374634032) (lf 16040943823) (lf 16040943823)) (lf 126452897726488)) (node (node (lf 55528357437477) (lf 1116987273641639980) (lf 55528357437477) (lf 55528357437477)) (node (lf 15101206729) (lf 87971265249306) (lf 15101206729) (lf 15101206729)) (lf 1007725) (lf 17046683659))) (node (node (node (lf 9887652990688889487364) (lf 125351037157400) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12819226795) (lf 8634103157169387765832) (lf 12819226795) (lf 12819226795)) (node (lf 140202833862815) (lf 6125012663782550487052) (lf 140202833862815) (lf 140202833862815)) (lf 3211569)) (node (node (lf 117108525670533) (lf 8412670146501176623132) (lf 117108525670533) (lf 117108525670533)) (node (lf 17114341567) (lf 1026943867054456918) (lf 17114341567) (lf 17114341567)) (node (lf 1892581) (lf 828752502127362080) (lf 1892581) (lf 1892581)) (lf 3211631)) (node (node (lf 10805829783) (lf 1053962166686400552) (lf 10805829783) (lf 10805829783)) (node (lf 180324806475844) (lf 134703463465030) (lf 180324806475844) (lf 180324806475844)) (node (lf 15906513073) (lf 8191291228506517274698) (lf 15906513073) (lf 15906513073)) (lf 327691)) (node (node (lf 10847144907794593103878) (lf 8634112148975479734316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 51132995625029) (lf 111061412429856) (lf 51132995625029) (lf 51132995625029)) (lf 140203773386943) (lf 1035951068658057312))) (node (node (node (lf 1302667) (lf 1144050653250650136) (lf 1302667) (lf 1302667)) (node (lf 11879686289) (lf 15301640278) (lf 11879686289) (lf 11879686289)) (node (lf 123710025113761) (lf 7305649320498383061004) (lf 123710025113761) (lf 123710025113761)) (lf 3522881)) (node (node (lf 153933775577110) (lf 8486529180390187106332) (lf 153933775577110) (lf 153933775577110)) (node (lf 106115691389105) (lf 9150639022727563657306) (lf 106115691389105) (lf 106115691389105)) (node (lf 109412288167125515646877738) (lf 7231916400593078714404) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3187075)) (node (node (lf 53330676293657) (lf 8043645201829859950636) (lf 53330676293657) (lf 53330676293657)) (node (lf 981897982089117834) (lf 108861046964236) (lf 981897982089117834) (lf 981897982089117834)) (lf 2007251) (lf 1026915279751708683)) (node (node (lf 8633859947400709554314) (lf 125357211287616) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 52232641372183) (lf 107763280150566) (lf 52232641372183) (lf 52232641372183)) (lf 3195149) (lf 1026906483658555416))))) (node (node (node (node (node (lf 1106053) (lf 94560953106456) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 8634031095177303195712) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038389123694614) (lf 12349423658) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 3211535)) (node (node (lf 1695879) (lf 954848888546983964) (lf 1695879) (lf 1695879)) (node (lf 20669939732) (lf 123159932829786) (lf 20669939732) (lf 20669939732)) (node (lf 1013431976446263456) (lf 972870987395973132) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3457353)) (node (node (lf 10404368998033136959498) (lf 9150638988642703196188) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115557105825) (lf 9150621011627589025888) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407411962027) (lf 909828290805055524) (lf 131407411962027) (lf 131407411962027)) (lf 3441021)) (node (node (lf 123705863954589) (lf 109962706092076) (lf 123705863954589) (lf 123705863954589)) (node (lf 1695823) (lf 87970862596116) (lf 1695823) (lf 1695823)) (lf 2040053) (lf 981890281211904064))) (node (node (node (lf 2483134469) (lf 981890277923356696) (lf 2483134469) (lf 2483134469)) (node (lf 103915728511141) (lf 9371972915721065496640) (lf 103915728511141) (lf 103915728511141)) (node (lf 122610245066955) (lf 14899675230) (lf 122610245066955) (lf 122610245066955)) (lf 3293467)) (node (node (lf 14027071633) (lf 9150359765465805717532) (lf 14027071633) (lf 14027071633)) (node (lf 16644571321) (lf 136354877866086) (lf 16644571321) (lf 16644571321)) (node (lf 59930162274341) (lf 828750302298767380) (lf 59930162274341) (lf 59930162274341)) (lf 3490135)) (node (node (lf 10478164982626875817996) (lf 1008911876090232872) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14161633475) (lf 16442982432) (lf 14161633475) (lf 14161633475)) (node (lf 15906676909) (lf 8781587017975575740452) (lf 15906676909) (lf 15906676909)) (lf 85771235328024)) (node (node (lf 6644097059) (lf 954857684774584364) (lf 6644097059) (lf 6644097059)) (node (lf 14966972619) (lf 91269531746326) (lf 14966972619) (lf 14966972619)) (lf 25233924214) (lf 14630469643))) (node (node (node (lf 106507) (lf 15704342552) (lf 106507) (lf 106507)) (node (lf 3154468903) (lf 9371900862525073948744) (lf 3154468903) (lf 3154468903)) (node (lf 53332690034767) (lf 14497169482) (lf 53332690034767) (lf 53332690034767)) (lf 3457321)) (node (node (lf 14161240211) (lf 9371846795140289593372) (lf 14161240211) (lf 14161240211)) (node (lf 1564735) (lf 8634103163766457532500) (lf 1564735) (lf 1564735)) (node (lf 65427854647335) (lf 828755799991205910) (lf 65427854647335) (lf 65427854647335)) (lf 3506533)) (node (node (lf 2214846491) (lf 981901273039798312) (lf 2214846491) (lf 2214846491)) (node (lf 56630687899719) (lf 1103472078591655956) (lf 56630687899719) (lf 56630687899719)) (node (lf 17114718415) (lf 118760007991358) (lf 17114718415) (lf 17114718415)) (lf 954848891969896476)) (node (node (lf 125905692565667) (lf 8634058105779951190060) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839167571) (lf 108861986488346) (lf 5839167571) (lf 5839167571)) (lf 2007229) (lf 125351037157387))) (node (node (node (lf 702640716170477700) (lf 1026940568519524376) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1450033) (lf 9372062992111659581512) (lf 1450033) (lf 1450033)) (node (lf 1144037465621479582) (lf 7453178237092054122508) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3473717)) (node (node (lf 954848892909928580) (lf 981870486714236956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 17114325151) (lf 1144042956669141078) (lf 17114325151) (lf 17114325151)) (node (lf 2040037) (lf 891813892027105312) (lf 2040037) (lf 2040037)) (lf 3342703)) (node (node (lf 14966579355) (lf 1144037459110920232) (lf 14966579355) (lf 14966579355)) (node (lf 14027399367) (lf 118760544362566) (lf 14027399367) (lf 14027399367)) (lf 974931) (lf 125353654517800)) (node (node (lf 162730942472230) (lf 9372062976718496792620) (lf 162730942472230) (lf 162730942472230)) (node (lf 1531270608053633044) (lf 93469494558756) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 1148553160883421374) (lf 1117019160754192486)))) (node (node (node (node (lf 1597573) (lf 123151745089560) (lf 1597573) (lf 1597573)) (node (lf 59926672416781) (lf 1116998268757917760) (lf 59926672416781) (lf 59926672416781)) (node (lf 1117015867454554312) (lf 12349472816) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3326223)) (node (node (lf 7600842271574581133446) (lf 1026906483658653724) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819308695) (lf 136354072559706) (lf 12819308695) (lf 12819308695)) (node (lf 7181475939) (lf 936849886958714892) (lf 7181475939) (lf 7181475939)) (lf 3178833)) (node (node (lf 14698127515) (lf 11543085096) (lf 14698127515) (lf 14698127515)) (node (lf 869299194305052832) (lf 9150621013826612281444) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1071986469458690218) (lf 7674701308757696561188) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3359103)) (node (node (lf 123708011454621) (lf 8412616112101741101100) (lf 123708011454621) (lf 123708011454621)) (node (lf 7449747535) (lf 12349243412) (lf 7449747535) (lf 7449747535)) (lf 8523817079) (lf 1144019867529101376))) (node (node (node (lf 11074117765) (lf 1144019866924613656) (lf 11074117765) (lf 11074117765)) (node (lf 130303739076749) (lf 116561655005256) (lf 130303739076749) (lf 130303739076749)) (node (lf 122060489244874) (lf 114361960628286) (lf 122060489244874) (lf 122060489244874)) (lf 3490077)) (node (node (lf 1543675923) (lf 7822284264148849655836) (lf 1543675923) (lf 1543675923)) (node (lf 12819194011) (lf 139654620758136) (lf 12819194011) (lf 12819194011)) (node (lf 13134568224772871192612) (lf 972865490374623252) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3490139)) (node (node (lf 88521223397517) (lf 1117002666804314152) (lf 88521223397517) (lf 88521223397517)) (node (lf 125908377182403) (lf 16443113520) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076833839) (lf 828759099868315690) (lf 61030076833839) (lf 61030076833839)) (lf 109960223064088)) (node (node (lf 11476983971) (lf 8634031084182186917932) (lf 11476983971) (lf 11476983971)) (node (lf 16040845519) (lf 104463671476246) (lf 16040845519) (lf 16040845519)) (lf 16712130777) (lf 15435874315))) (node (node (node (lf 1155211) (lf 981901273039798296) (lf 1155211) (lf 1155211)) (node (lf 7449468967) (lf 1144024264971305032) (lf 7449468967) (lf 7449468967)) (node (lf 69825364451415) (lf 14899937374) (lf 69825364451415) (lf 69825364451415)) (lf 3309867)) (node (node (lf 1946361877) (lf 123155772080156) (lf 1946361877) (lf 1946361877)) (node (lf 11732696719620923834398) (lf 9371999948313946046548) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 13208400242012120989734) (lf 7231844337501482516506) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3424615)) (node (node (lf 2080595991) (lf 1144030862041055272) (lf 2080595991) (lf 2080595991)) (node (lf 927851487757353094) (lf 118757188919316) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9372022478413690945710) (lf 118760544862278) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 1053928081825431563)) (node (node (lf 1026915284114751620) (lf 8486511174787770613804) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14698586323) (lf 122056126218266) (lf 14698586323) (lf 14698586323)) (lf 69826438225983) (lf 139647037456470))) (node (node (node (lf 385055) (lf 1117015860944044056) (lf 385055) (lf 385055)) (node (lf 11215841098488869093392) (lf 125358553464916) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332689952801) (lf 7231844329804901122060) (lf 53332689952801) (lf 53332689952801)) (lf 3309887)) (node (node (lf 47830836387863) (lf 8486484144393913319452) (lf 47830836387863) (lf 47830836387863)) (node (lf 35738356162593) (lf 9150593986731289870426) (lf 35738356162593) (lf 35738356162593)) (node (lf 136354878750920) (lf 7453232293481722200100) (lf 136354878750920) (lf 136354878750920)) (lf 3375481)) (node (node (lf 1318945) (lf 1144039658134208552) (lf 1318945) (lf 1318945)) (node (lf 14564335817) (lf 84671790792716) (lf 14564335817) (lf 14564335817)) (lf 1007667) (lf 900814492534374444)) (node (node (lf 90068884478223274941366282) (lf 8412616123096857378880) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117112149942421) (lf 107763145932836) (lf 117112149942421) (lf 117112149942421)) (lf 3293443) (lf 774704900767711256)))) (node (node (node (node (lf 1204363) (lf 954857684640038936) (lf 1204363) (lf 1204363)) (node (lf 11068532859376786292748) (lf 8634058116775067467840) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 136354476007624) (lf 114361021104176) (lf 136354476007624) (lf 136354476007624)) (lf 3227927)) (node (node (lf 5435957261) (lf 7379472334386467536924) (lf 5435957261) (lf 5435957261)) (node (lf 16577454247) (lf 128657893703776) (lf 16577454247) (lf 16577454247)) (node (lf 15369789635) (lf 828744804740546580) (lf 15369789635) (lf 15369789635)) (lf 3391829)) (node (node (lf 1286173) (lf 1008900880973791272) (lf 1286173) (lf 1286173)) (node (lf 5570617411) (lf 9372063007504822370404) (lf 5570617411) (lf 5570617411)) (node (lf 7315742821) (lf 7674728330355460833316) (lf 7315742821) (lf 7315742821)) (lf 3473791)) (node (node (lf 1008911880453079196) (lf 11543429164) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 6375989319) (lf 111060607123476) (lf 6375989319) (lf 6375989319)) (lf 8523800663) (lf 1008916276754251848))) (node (node (node (lf 13221798021) (lf 1117002666804314136) (lf 13221798021) (lf 13221798021)) (node (lf 8707709976289488486540) (lf 125357748158536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6510321755) (lf 14497120324) (lf 6510321755) (lf 6510321755)) (lf 3244321)) (node (node (lf 1812127763) (lf 8633941003393546321948) (lf 1812127763) (lf 1812127763)) (node (lf 12617859226) (lf 8486484175180238897236) (lf 12617859226) (lf 12617859226)) (node (lf 15906676933) (lf 891813891221798932) (lf 15906676933) (lf 15906676933)) (lf 3440993)) (node (node (lf 88521223348365) (lf 14630469672) (lf 88521223348365) (lf 88521223348365)) (node (lf 954873085387358340) (lf 16443293766) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 110621361574202983892762670) (lf 936849888971980842) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 116557292929048)) (node (node (lf 1351717) (lf 1008900880974135340) (lf 1351717) (lf 1351717)) (node (lf 12396644407632502259728) (lf 114359276273686) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 1040507) (lf 16644104312))) (node (node (node (lf 1155085) (lf 1117009263874179096) (lf 1155085) (lf 1155085)) (node (lf 12819243183) (lf 8412724213885960978504) (lf 12819243183) (lf 12819243183)) (node (lf 140202833862875) (lf 972858892767887372) (lf 140202833862875) (lf 140202833862875)) (lf 3440941)) (node (node (lf 5704491029) (lf 136349911810076) (lf 5704491029) (lf 5704491029)) (node (lf 12953575583) (lf 1053962166686400598) (lf 12953575583) (lf 12953575583)) (node (lf 15503777959) (lf 7453223280784909303834) (lf 15503777959) (lf 15503777959)) (lf 3441003)) (node (node (lf 6375596055) (lf 139646433148968) (lf 6375596055) (lf 6375596055)) (node (lf 1035941177349128326) (lf 1103490771363348516) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958065) (lf 8191264204709729747014) (lf 1958065) (lf 1958065)) (lf 105562176487464)) (node (node (lf 1368103) (lf 8634103141776224976940) (lf 1368103) (lf 1368103)) (node (lf 14698569875) (lf 12349341728) (lf 14698569875) (lf 14698569875)) (lf 14093884496544365527102) (lf 1053962168632688730))) (node (node (node (lf 1302673) (lf 1144039658134208536) (lf 1302673) (lf 1302673)) (node (lf 12953460911) (lf 139652204838996) (lf 12953460911) (lf 12953460911)) (node (lf 1585320401323032608) (lf 6125057699778824273932) (lf 1585320401323032608) (lf 1585320401323032608)) (lf 3408193)) (node (node (lf 10671546515) (lf 8486511165991677591580) (lf 10671546515) (lf 10671546515)) (node (lf 175926222913568) (lf 9371972930014716657754) (lf 175926222913568) (lf 175926222913568)) (node (lf 109412288176133265261609034) (lf 7453250307880231714852) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3473785)) (node (node (lf 53328528777241) (lf 1144050653250650152) (lf 53328528777241) (lf 53328528777241)) (node (lf 12175328513094792527882) (lf 93467883945996) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 13651140118577370775602) (lf 1008900883591462956)) (node (node (lf 15772000427) (lf 12885606464) (lf 15772000427) (lf 15772000427)) (node (lf 1098995421161226388) (lf 14496858148) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3514795) (lf 954848888546885656)))) (node (node (node (node (lf 1597587) (lf 1053936877918584856) (lf 1597587) (lf 1597587)) (node (lf 103915728511147) (lf 9371954901322555981888) (lf 103915728511147) (lf 103915728511147)) (node (lf 104576584825608357357961290) (lf 13289062470) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3490073)) (node (node (lf 10805715085) (lf 8043555121041219354652) (lf 10805715085) (lf 10805715085)) (node (lf 135252682408086) (lf 128658162139236) (lf 135252682408086) (lf 135252682408086)) (node (lf 15772442819) (lf 7305604288900155785236) (lf 15772442819) (lf 15772442819)) (lf 3539285)) (node (node (lf 18143888187405) (lf 900825483422728232) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235326147) (lf 16442884116) (lf 15235326147) (lf 15235326147)) (node (lf 15906726117) (lf 972886382169604132) (lf 15906726117) (lf 15906726117)) (lf 85770966892555)) (node (node (lf 2617548835) (lf 126455380754476) (lf 2617548835) (lf 2617548835)) (node (lf 14027448519) (lf 130851816718356) (lf 14027448519) (lf 14027448519)) (lf 17114783975) (lf 1117002668079775816))) (node (node (node (lf 581639) (lf 14630469656) (lf 581639) (lf 581639)) (node (lf 3288719403) (lf 139651399532616) (lf 3288719403) (lf 3288719403)) (node (lf 6510321693) (lf 114362497499206) (lf 6510321693) (lf 6510321693)) (lf 3227943)) (node (node (lf 10403094675) (lf 900805693153017884) (lf 10403094675) (lf 10403094675)) (node (lf 1548445) (lf 8412724220483030745172) (lf 1548445) (lf 1548445)) (node (lf 9003074083391570215076) (lf 8191237155624174780436) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375461)) (node (node (lf 846764701413228692) (lf 15704342568) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1026937276696404100) (lf 16443490398) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 16040943791) (lf 118759605272624) (lf 16040943791) (lf 16040943791)) (lf 136348502523928)) (node (node (lf 6778331173) (lf 1144008871808516140) (lf 6778331173) (lf 6778331173)) (node (lf 14027399313) (lf 90170288537626) (lf 14027399313) (lf 14027399313)) (lf 1007709) (lf 116557292945492))) (node (node (node (lf 86321394720901) (lf 128649974693912) (lf 86321394720901) (lf 86321394720901)) (node (lf 16040452267) (lf 9150611991234194735176) (lf 16040452267) (lf 16040452267)) (node (lf 140202699612367) (lf 6272586616372495335436) (lf 140202699612367) (lf 140202699612367)) (lf 3309873)) (node (node (lf 85771907383428) (lf 8486457122796149047324) (lf 85771907383428) (lf 85771907383428)) (node (lf 1564847) (lf 1053965465221333078) (lf 1564847) (lf 1564847)) (node (lf 16711999717) (lf 7010501426313609642016) (lf 16711999717) (lf 16711999717)) (lf 3244399)) (node (node (lf 12819112095) (lf 1117012562409111592) (lf 12819112095) (lf 12819112095)) (node (lf 180325276262470) (lf 16443441336) (lf 180325276262470) (lf 180325276262470)) (lf 1712305) (lf 1138728)) (node (node (lf 11745419427) (lf 9150620983040286703660) (lf 11745419427) (lf 11745419427)) (node (lf 51132995624981) (lf 114359947362336) (lf 51132995624981) (lf 51132995624981)) (lf 140204243271902) (lf 1053965465221333003))) (node (node (node (lf 1433739) (lf 774704900767809564) (lf 1433739) (lf 1433739)) (node (lf 12953460881) (lf 15435874390) (lf 12953460881) (lf 12953460881)) (node (lf 123709622460577) (lf 7453223273088327909388) (lf 123709622460577) (lf 123709622460577)) (lf 3547567)) (node (node (lf 153933775577108) (lf 8634103132980131954716) (lf 153933775577108) (lf 153933775577108)) (node (lf 106115691389089) (lf 9371999951612480929882) (lf 106115691389089) (lf 106115691389089)) (node (lf 109412288176132714901618730) (lf 972874287541518372) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3219847)) (node (node (lf 87046200935750735069642768) (lf 8412580083304722071596) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1053955576127045770) (lf 114358605185036) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 2023651) (lf 1053936877918584839)) (node (node (lf 1417261) (lf 126456722931776) (lf 1417261) (lf 1417261)) (node (lf 65426780905495) (lf 108862791794726) (lf 65426780905495) (lf 65426780905495)) (lf 3260685) (lf 1035913683047514136))))))
set_option maxRecDepth 524288 in
private def p25599 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x166023805886ef01341bb434d807e0d320eec03d03b9076e01e81da81e700ec07940f1807603c21bac04d06e9016e023805a8ba316dc2e844258b761092210c5bb08411b8e2dd8d6c8ba716dc2e945d78b6e175a367c6f50d9d1a9637a86a48c3b1bd430e46c38dea1b0a35dc7050e05195638286548c571c1431540058dda0012309c6ed0c2519fe37e8e2e8cfb19fc33e466b8cfe19aa32dc67f0cb5192633f86488c6319fc31846218cfe188235cc6bb0d711abe35d86ae8d4f1aec353469d8d761a72344c6bb0d1118be35d862e8db31ba436c46d18dd21b42343c6e90d0d1b1637486c48aef1c442bb46d38e221b4a365c7110d9519ce33986e68d2719cc34946b38d661b9231cc6e30c7117ae37f85ea8b871c342e147078e16170a381c7030b851bae38485c28bdb1c1c2e145778dd615da002c5ed000917ae2f580049c2b16ec70a45d58b6e17526d2c0531b4936860298da086fb01541be406d809e01b21bfc05506fd0e0e02a838283c3010c0f041fd80a607f21fac58b07e90d46022835080cb013c032406b809e01aa07cc04101f112fe2c484be87f3162c1fc43f38b160fca1fbc58b07ed16d62c385b4818f0144063411580a204521a9c04506a50d5602283549aff0c846bf4e67893e008a32cc6e90cb13996160823280cf013c04f80669cc71a3c1da4e6182c211ec0ca4357808a0d5a72fc16108d539762d984169cb711ec0b084689cb314ec2f2466f8d6619ba72bc44b1369190602380950416009c02c45ef800a17bc3204e55815e03ec0784e53803e0cf2728c0bf0045393e0df8d729c9b06a471ec263008638f2725c15d011d3926010833c9c8f01dc722c07b08d5390e12f854e9c830224235460b87421582038c60b00e137d66fa805c9c7f023c00b80f89c7b13540f04e3b822e064a1c0c055070138e657f8aed08962b5a345c6ff0d1538de0298253011d09f613e808e8cbf01c432f80f2870b01541c2460d82a201243064e35874211aa719c3af08d5183605b80f487030e741c0460580e2183435986e50a6917a603885e90c09183e30780709c63173c1684e2f8c0a01c2716c1d503b538ae01980de9c5309ec18742cf8b9e0b3a336c6e30cd937b600280711bda17aa327c6b30c9d389e05e8e25808205ac07c462782a201243134e1f808202f470f4e23835608da710c0411c3f057407c46858ce61a12313c2cd020619bc35986269beb37d40384e1d805e089470dc1ab0395181e30380709c3316941534e17854e0a7a70ac4370796111421041ed809607b2709c26905ed384626e81d09c1f16cc1534e0d8d2619cc301434f808a0e7c18c834e9c171bcc33c4e098de237fa42ac855019e034c470485590aa035c40045ef8d6617ba703c5a91c0b170c37887050e05191e37486469bc7378c0c04e03879210e42fb4e019b3a11ca6ffc58f0b511aae38286aa8d6f1adc23946f38dea1bca6fec60d00e137ee1de84888d2f1c1434b4df9831e0c3a2eac597089617522f9c5f30b851c3e388870f1ba1192e37e864a8c7f1bb431f40f5807601c432f80f48cbb01541c0464d9b9e16a2034c04f00d109be326865d04dd17f637f85fc8bf317e42ea4df78dfe19326fac6050dfa17ea304c60900e11a0637686808d071904359868284db016413685fd0cbb1bfc32e4df380aa37c61ce808e8c33186403846178dda185a32fc6170dda182230cc60b0c3203c22f8c5f10cbd189637186249bdf013c03346238dfe188a6f6c6ff0c0d378e0388de30c6537ae03b82809bd318d4308c6ff0c21379e2f886409bcb1c4c36ac7050da9075632080710be218320e6c1cd001a07526f1c6fd0c0937860218261035207826efcd690b4d3776022831906a5376e0078021039517e638785f90e031c042e14d6b8b1e35aa6ecc5410bc1375e0d885848bef0f9434e85ab0bee1be26eac43f02ee11ca6e9c5910b4d37462c78db89b9f1bc4331c7050cc51ade35b85f58bea1bcc2d34dcd8de617d433c82f09b97099c17845e98bd21a3c1d94dc98b320d1c2004dc7811a11a26e2c59d0b0e0a942da4dc3835600bc0e74dc18cea36fe0be82f29b7b14742e54dbb82f20bca6dcc5b70ba91a6637a86989b6f166c2f04db58cd236ce07f861f8bee187a6d8c6950d531c443544daf814a0a02350c7110d4136b66d385848ccb1bd43324dab861e09de13f8277011d36a62a885ca9b4f007400f84a29b4b06cc12f81fc9b470b0c2e54da184b607f26cfc5a708e2367637986f50d6d366e1e383e29b33002c00f83369b2f00d419f4d9585660adc02981ab04ba07f26c9c2d90565364602a83a506420e126c7c0df003a07426c6c2bd056d362e03b807b08c9362616085ca9b0f01ec04581949b0b01141a746198dc618626c1c081010e008a6c0c5c30d861bd438341ad835a16126bfc045074a0d3a6bec3af011d0f6606083d89af7058423246b187120ed20cdc6fd0d61065e0cd8077032d35e62c3859b0b69119e02a831b1af1118e233808b08c535e61ce837c8be71c1c2fa86650e0617cc3788d609aef0b142e54d758b861aa438887009ae716a42558d718de21b0638286c09adf08542e186590dd21c226b6c437084135ae2d485d31ad31bbc6b3c7110e1d35962c985aa818f031c08a4d6387a20f4c0114d618b5615a41424d5f886e16ec22283cb083d) (q (ReplayFast.packedGroup 6 0x3f56043807507853f4e0698f2a8deb090437a4fd18b0606d27e7c1fd1f9b0af41594fcb82c603e27e4c24f03b53f1e1d683509f8b022c03d81989f8701ec03c85dd0a9d3dee18d837c8d6716842f0468d86ee14c4359868c9c631074083465182b2094471846438076055c6fe426b865216120f7c03f098a013427a81a303de076c7bd864283df09ac0f786511ef719cc298426b84d63dec2984fc1866600cc25f4fbf82fa3bb677685ac9f7b0ea4282832906fd3eee77584849f731bac36c84f69f6f03e41514fb585760aca797c2bb1e5d3ece7d987fd01a623727d9c0cf01ae21427d8cdfb06711cde39280d70e6d1d1e06780d30e8d38fe0208e3e9f5f010c0f08019011d3eb637886c109513eae247849115393ea62a88db69f4f0aec2e54fa58a82167c2ef4f1d865a3c741f385710aea12bc7bf82869e3b1a6c34f86c50cd63c727d1c32d1f43123c2544f718ace15a47b84f9f8b423e7616e85e29bf317246fc40e9887a03a27cdc49503e6143a7ccc4370892107a729c00b1ca53e5e018806c9f2b10fc7034f938d42100a7c8c44101a23caa6ecc59f1bb13e3e1058c849f1b06f42584f3d9e7a11ca7c5cd751c293e262c98e069d2f147474b4f878d3a0f8a653c04f002e00240288c9b81ca050a629cca71936046c629464d8c9a0a1a7c2c04f0012014c00c8f8383a208e27c0c4ab1eff1b143334f7d8192050a7bdc6b31bf904a609485c29ef3123c2554f7780aa014422b84329eeb0f241f24f7380aa01447b44f7187ca3dbe1438f6d8cd61a7a7b5c04f00a205027b4c3cf08693d9e37586c509513d96004801903a13a5e02a80531d2d3d8e224842098d3047c08c8c689e2f3c5c1f14f618a76158263ac11d18e9096e12d81af03c13d7e12a8f549ebb15942b884009eb7198c35d821105153d660d985849eaf16140d982b69eab06a40f04f539ada0b146f74f51814a0c241404f4f814208840344f4d8b2a174a7a5c15f011d3d2621884669e8f02940b0808e9e8b0eb41aa4f438a3a14327a0c2f30cee19e433186f31ac11c3e38786ee9e7f123c6b94d719ae216a279dc48f095d053e79d808f00a20ada014c2030051040e01980e4816f053c05b81029e7b1ae43834f3b80a60974047465f8076197a79cc1a1040e07b224ec49d1e6f168c2c24f1f874a3c7a79ac4f91e670b1c0f582b09e63199433c4f2f85a60ac26b4cd691b713cb624684aa9e570f1c1f240e9878e03a2794c6b90e3103a62ea83e50d321c52071c0e90016038a793c2c70ba93c9622a837e9e470f3c1f94f2188163c4278fc32106a104a631881289e3b0a242b984ae9e37148c2e54f198b0e0cfe16285250b950cd619a800f067d3c5e34e87069e2b1124789c43708e53c461e783f49e1f145c76b4f0d879e0fda785c7010da613ea784c44b08e53c1e37586d909f9194e36986529e0b15d41434f0383ee3632780c4950a193bfe16382b29dfb18bc3834efb821e10c2211c44908453be60be84769def3bdc14344978932125c0114ecd887e3b3277bc5690b553bd61e7842e84fb09d413e4ef3857a172a761c4391d853bc62a48547011e3bac1e084849ddf15240474eed9c160bca775c18d030e023a774c0d702513b9e16382f29dcb07dc2874ee38b86158c2d54ee183ee0ac276fc2d91db53b7613d85609db714ec2f04ed9835607f276bc04d00963b1276ac6f30dad3b4e2fa862c9da305bc1874ecf8bb60aca766c049008e049e0bc81269d973854764c5f50d593b1e1d083c1011d3b1624784fc9d870f242124ec1809e027c0474ebf8016072a1b1c31906c6361275ec0311bdd3aee01981d09d7316240e84eb78936143275acdfd0cde0b32758c0951d6100a604a80290df910a621480c69d6712ec19c833d06da0fd2758c02900b93abe01880689d5b057c0cc4e678aa6172a6aec16901f112862508e669aaf0e842344d559aae0e341cb8d549aaf35741c58d56845708ac2e54eab864a0c8c2c24ea9860e172a753c39f06a13a962a385de9d471b9c750c01d01bd3a7e18185ca9d3b156c2e54e9b89ce0a9a73ec51d1cf93a6628e8e978a76144274ac2bf056d392e0208e4a9d2702240c94e918aba172a747c48d095d3a360af81929d170b1429282389d130b5c0474d7d82da35f2743c53d011d3a1601b83369d0703e400f8d849d03016c2fe86349afb09946be4e7f87560d5273ec4950a2539ee1d58d849cf30ce401081d09cef134c1ab422f8ab2172a116c22f045a172a73ac4e7039939ce0e98e7180420ce2737c5870b9539b600981ca9cd700bc6f74e69835a074a72ec3ad06320d4211ac67d0b8508c611a85c90461395604f80689c5f00740e9426f847e09ba716c02f1beb028c6f74d8f897607326b6c0a300d135ae016806c8e23148411b470d8b8619f4179470b863e0c742c2426f84de07ba136c24103c60254013820b04d91c2605383c28e0b02f407c470386b2397237fc0bd1c55019e016813700cd1a0e341834a84db011c13646fd808e37d237ac03d1c5917e62db85f88c1b093430646ed8066363a374c1491ca91b9e01981ca8dcb16dc6b544ff8b7213fa27dc5b909f513f62dc84fc89f316e427c44f78b7213da211c5bb0845107e2dd841e8207012408141d9807a076202ec04700b907be02581ee820b012408241078092041a1a5c03f0695) (ReplayFast.packedGroup 6 0x183a809c2af17852ff60228c1f00822eb41fe83970d0a0d342628555185112c600180451ff22ff45ca903902de110c1178484827712c409d4bfd8006110c0b78ebb17f940460208bb106b62eda5fec1a71ff2000c5fe85caa007400c5cc4ff98022001c2c580e5163d3aee2ac8484980301045918bb106b608bc5db4bfd80822ff45c18ebb0b6640aa5fecbfd0b8e172400380130b66072c6c482a697fb0ff4221816f090a01d40038f5302de12143b9855f20722e323b9cbfd057a1dca5fec2bf1d762e241058b6a8eef15dc02280430022001c5ff8b8b17fa0d6c600877700862cac1174ebb8022001c06f41398272172a373c5b300260a9c6c486e68ed31bdc2d6460587fa1ce22bbc1a70c0a16cc1ac8417000e005419b83f10aee000c221804117060ff43b48ebb09093fae020814d02ae2e8a115c08500ea3a7c11582809d7705bc39c87cb01fe188437d85ac9cc71a4c1da4de7825e37ba2bbc1a70aee01145ca4c718106004415f8114973f19ac14547c588fe3f52302c1a70aee2e3a0d3c0030086010400986050f8a2e6c0d38397183231245dc8c03013a09041ad83fd186e1c8c75d864317ee379c0cf81e303b11f163e287c986b23f523e2c0031736110c3e29035045d1f1609c84828ed3010c5c58045172a0054003855506722e7c26e87c48c0b2e6c00184430ed21f2424081390c0a069a3e4c44306b2021c03a813909060f0a3e2c4c50f911da659e8e9c8c0b01045f08c49177211bc1fe87c48963004400382c501bd0dd628d81c305163dfc25841efa026172a001c1ef1fee000c022837518820d64624835b0c0a30da387c70f1bfd18162448c7102730044003813901bd0dd67fb800303de313c043847d010601140218041007200546208b3d1772300c5f0814901722e0402380930ed230dc189855f0aaa30647fc8c5104820e64303860f0c0a1a2c33985cd0a6213c4235837f08360dd4623476986b2010c6018015000e004c19c8ebb0abe155426e8bf718323fe43b440b980ea001c05c413b80ea001c09d4c3b802a001c2c58589067507be7fb800303de11e46138b3f1c1e156481b41ef80063fac0f78c4b06b615dc61c41ef80063fdc7f5835908f640441ad81ee986719fc73141ef986607bc2bb8c1c9867010c2bb8bfc83df07bc81a8011000e172c2d9902c83df0e2c020903b17622f640a481ee98130e2c0f7d03d1812091c2a890210ab630ec61981ef182140f604280130a4a14740fe503b87e2131a81ac011000e40d281cc011000e1dda81ac58b01c940460018011000e2cec61185b3206a000c7fb8c230b66404422b85c90022001c06f87b70f7637fc3778d671ba20b1c08782b29ebb3d742644f7588723dd2808d01d010e020c2354feb808a000c60f8ff70b660a9c0228b370022001c06f82c31723172c2ad82d31bf11dde15f80de8aef0fc47f544c7802a001c19b44c3858a1dda1fdd011034f011462040bb8ad20a1a001c04500062e5205ccf53045d000e5ce8359000616bc20b8b9a8007010c5c5804117062e3c043803920722e1c0a48b9b08f22e64801838b06b6026c2d98003068e0fec1ff80b9034e02ec0268049172e2e142158f7a834f010c5c5824f04822e7c2ab8b8c817705246fe8de703b902e65cd8b8f0b662c840218b8b033e069c05c8b890d7e1bbc25d84ad0b4e1f9205cc1a7034a15da001cb2100862e2c0208b8300721c8c3e5903d1722093430480f50d02000c05c80bb069a131c261903a97232e445cf503d898a093c3048681069a000c07a503b8b4e15dc377503988f62e6a5c8cb910dca17743e750378022001c2e582c301bd40d681685caa067037c0e886e7097235da818c48f0a2e12aa1b0c3610d131a2437c502f8ab6172c18182a6a05b037c815c2c3054d40a624684a89d7712ec75d50278cc60a2a7ebc08300ea066209dc13b00c9334625d8fd698e300540038f1b067131966328cd1023a31c2632c11f02323192812c5750ad2100278dc5891e35408e2c785d0a043021c00a900ca03f0c541ba4ff7a022313c7fb901d8b423f72302c043180600e46288ff9049e181280dc6f12033198c14247ad8f4a0d1c3d64b7196e22e1c5b5811b17092dc680c8b71023a2ef280cc11f02322dba80bc1c30a3612c280ac015000e404e25b8338a0230d642d78416a01f020c03a81991fdd403628e837ea0171c8c32f4797849e09046148557181d16be3cb85af0b66402602180410541401e34b86b5200b10f42394fe1857e3f827c6c51b1f19400e0228b9506b62e4a800c0410f2e16cc02182d305353ffe0e88fdf8a4e172a3eec0d307d51e5e3ee808300ea37140cc8be109da1e5a3eecdc506b2011462087dd09c21cf23eec08300ea06645f0804518823f7c1a38fff09c21f727ffc17d09c21e2a3c4c1bf0f113ff60f18c189ff73dfc1424ff9808a31442628c409fef021c04184689feb157c60c4ff3858e0a8a3b4c1e30ed13fc627687929fdf2f5c5c780411fdb03ec5d64feb8022001c0724fe9810601d40cc82c303293f9e0208bbb17c603ec5ce4fe581a61efa7f1c2f10cfa1c6a7f0c10f027d1e5e3cb872f02fa1e027efc7c502fa1e123a3c2bb061d1cde3a387368ef706ec0df877a9fbb010c02082e305453f6e0228c1e8e7b1cf439783470e713f661a3832d1a913f5e003801303a1))) (q (q (ReplayFast.packedGroup 6 0x3a745d5804100862e9c1ac8015000e0ce425d8ba503c61d8a001c02b000202e41ac808700ea000c19583c32021000e0158fe9008200041ac808700ea2e8c5d8800307862eda001c001008203cc00181dd19a22e9405a8bab02762db409a860d17420b1408c874c82770774001811f0416130c25840b58b8e1724020822b03462db4162811f0e9900ae0158041000202e459180b50b9605540bf8b6d0082000401580b908fe11e45dd8feb072e2e8c00180250126047c09d41db883a2ed209dc04100862e9c01c855f1756090430385fd0c7e01645d281ff07f502d61ac85c9202a3002015c001008202e4808802b19a22e92015c04100022edc1ac80f30172404461d85b3000640bc5d5809d0716010c5d380390056067c0f187290ed61c843b08241068e0d042c986f503b6169c31e86ef0df217ac350861f016a03f40a684028003154c000800301e602e406483ff01f604ec381460586b6312a09dc5b306b210542c583f7079e181409d847b0c1e0d6c3048c388c1f11ec625860987fa1e92302c087002a11fc23c8be307fa1f0c30785cb18e22ef420e837d17b90ffe00080f307fe16cc39f43ff8aa6000405c800301920d6402280430b4a1ce439e841507fa0ffc1fb85a70b02160c37784db1ace14a42e885410e8115de6ef85d08aa702e41ac8015000e0ce426e87ac8a03398c31d44c78856045204cc1490132197a1a2c1cb097d05fe0248047009605545b782ad16ed055603a80071ea503c608f811918d5000605c817f00020d1439c400182fe000c0008be10e3a052405780390c0a186404d80991fea3122000c17f01e602e400183590a0231241ad838b186e18142bb800102aa131c6184001815e00e407886190c2a011c00086110aa62e022bbcb3d012e02745c085771831131e07982911fba0d6405c850118920d6c61b80030192021c0418157189e131c788846a8c0b010c6018241049e30642ab8c508a0305fc05c8359010e01d41e1847d0c0a313a0bfc0b9000603241ac808300ea03ec5f0817f186e0d6c6248501033211f41fc8c4f07fa3f92280c0c91faa0fe430b42478b020a8a0bfc359000603cc07d8be1167a0054003817f060a07ba0bfc359000603ec5f0808300ea064c15f9015167a172a079cc2500822eb400180c901e63fbc05c8359010601d43d283fd184e11ec0cc9001082d03ce1ac800300822eb405786e7184602e41c5835b183a091c0ab83fd0a02303c07986150c2205fc598808300ea0054003833706720f6c25b84bb1d522fac0158e3b01b114060208bad00862fec120809d2015091e0bf8247184903ce0bf80b9184a000c0208bad015e03cc123cc2708f63fda0bfc6e7184602e41c5800300822eb401c8bd70e3a026c0ee850100822eb40a4804317f600e431b860902fe093412381191836404c60346e786b2021c03a83c300822eb405c8739184a0ff423c8c2681e7055c1fe80f28d130afc2e54685858e0a6a2a9c075002a001c6f78337022e154a31fc20b00b1185e0c787368c1b01d400380688aef156c115455387b60362280c6170dd1077623681dc896307743a6413580ea001c09a82bd00c90fee0038e6c8347021403a80f59d3e0a0205cc0450006010459b8c1f176602bc0d180f517b603ec0a480f30c2e18dc1fd84b1187e140404980b88a0311b402280411766052407d8b3702fe047c05cc0b916f912c6236804500822ecc0a480af01f603cc30b863700ea001c04d84b083bb11bc7fb405b823e024c02d40f5808a31040208bb3015e0d6404380750a0203d41e18c3e81eb3f5c022804117660bfc616815500862ffc1848c130482077404e855301ea18340238bc7025e2df22a9cfe9008a2cdc1c48c3d2042172a280c045188201045d985b3015e07740c782a683bb010c0228bff00822ecc04180751cc2064c0ca8c43061211fc0ab8c13187e090404e838d0e4603d20d1c045188201142bb8c3f07f6000c0208bb3015e307c59b873301f603bc5ed847b188616cc34285cb0a4a0e34021804517fe07740d18241049e304c2a98c4483471a24021804517fe021401c801300e21824312866d0c7e068c60581fd0a06140461e8c451c6219445e382af18591a2604280450026012c0268c0b187a140c0fe41dd80ea0114003809700d22df20d1c1a3048e0d640ee84c10a4613ba342c305054d15de001804507f61a145ed846d0abe15dc6094685808a11fc6204577808a01045d980750072001c07d814901321ba430b8637096305fc08b811f1bde2df21a6c58307ed019e2d3868906b9000e1ac808700ea000c1e18577008a019c0d3cc1f183a0d6c611413b808a04e65ec8bdf06b62f6a033c1a70e06000e2bb81a700060114020803908da1ddc25887971ff204ec5ed8bb3172a11fc09c8157187e019c1c68b7d008e025c2ad8c13048230ca09dcff9008204ec5c98bb117b2055c23f8139181230d209dc34d08fe04ec2af8bd4827701041a6847f17460ff45c38ff90c1e172c373813b0ee5183e2218eba869b0c4c1ad83971ff200e4801901117be055c1fe813900ce2dfc2ad8c170c1e1a141a684c50aa23132307c047048202543074797896215dc0d38045183e30745eb835b08fe308a258c7770aee000c022814d09622cc460f8c1d072e0d6c1898c2317fa1e5c05c8b7a8f2f00e402380930f2e) (ReplayFast.packedGroup 6 0x29dc779858914de3db47624f83857a39bc22088d511b2235c779858f0b1223441ff8ec482530af47379045025229cc0948a751de616242dc8a7714de145c5b74129a08a04a266ac05519aa0dfc00a808f04fa0f0411b8ec1090904a65fe812911aa3dc606b8b7f1555384606b8b7e82532ff409485b91de6162482a8b6d11ad04a62dc82bd200e01547088ef3056e1624080811101ae2dfc82b85c3025218c402b8125046e3e0c0b7904c96ff3dc45bf504d890a0e7413e4e119c222a6406b904d1535384615e900717fa028c82d9060814709ec6228233046e0dfc01780211bde01e40518edd1c22153a830c8d711b2163c2d586ef1ace0af415882c70baa232a82dd00720b6280c82fc0d7209a281282ec58f0b72381a82dc0d71b1a0bd4080869f170e0f94316857517b10bd6318867d02f20af46c682b102020b1c09382f500ae099c11b50598a2e2a4a82bc5171541415628b88d0a0a714ac7dc44a38652128a828c2f30a520b1c2f2504f8dae1bcc6e9504d8b1e2dfa803d02b200d412e0bc85f4988b0e74622504987ae044c2185047837e3cb2514c39d06fd00ae0158a28a08b0b8c820c5a10bc53c1678283e8a00f07ac1b9900714de2df45395007857a39bc820477381ae2a4c53e8aa302f2112c8038772a08307ac5fe83732082410e5be88d501ae2aac81ccf710b561bc43318f05207141060f58bfd06e640f681e80d711a140f681e8aa0a07f2b8460388fea07b3dc42d586f114fa0f1c81c503b88963cf2190c321074a0dfa81cc69707ca035c46a86d51d8a23425fec10f17f940be08a82b69b430cb46d0502d8a2e1aea815c5891de53e0e00380131f05406e0df90138b72123c28b8d819b0212aa7dcc5b9091e145c7dc50118aaa177a62ec049008e1ebc12d84c518b9402e0c98484a00b05e40ba886ca00738ec2d544fd8ae613f2800c0551ac60fcc1fa831b01b6008a7fcc58b1de5356e2958d5a9fef165c22785f88e53015401180df0e512e965d288b2900305e44004e5180aa0fcc1fa831b1ca13fd62258ad29fdf003c18d8fe89fd71b5c3618fa09fd30fdc7f2c0bf01bd3f76000879c8f0300043c04fd7803e003c0724fd590f6034c7ea4ec9802a3b22701c0d31c053f567b88e029f97164c5724ec58a2e3b12795c2a716a925760df895c9d93021c1c24bdd9aea3b0a37ecec91c610b2616486fc8db716542958c150db61b641638bdc8db7305436d86af1e563b0a7e4c163018604525bfc5ab0de2198c34b8b7e9f5b15d41f24c01858e30042d54fa3a03616b2769ced3170d3e6e58c8afd0b6e3c027b6c58f07fd3d4e37885ac9e771aec2f686f10cca3bda795c1011f993ca62278ade9e1705e40954efd9dfa04aa783c0d705153c066ba8e309daf16cc5eb4d5b889e356a76ac1e309953aee2c38eb38b3a16126adc3471ab53a76332828a9cdb035c06988049cc70b1c7e64e3ba04e1bc2718c3c91f31377e1e48f990b1e3b226d8c59b1d4936861e48da11d8536966b385d49b4336c41f14d9d81ae23c266acc4b1d493346295817e98eb035c06987f098e30b9c62645f58bea0bda603c3c7180d31ae00781d0989b178c625c5790b9531161d48560987f0f1c5f94235846a0bd261ec089033130ee6ce85ac986b0d1c2644c15892214ac27f4c0b8baa3ca48024c09881a1202603c0d717e530067058dba97fb10c42be8ef297e7164c2fb45f58bea19e25efcddf0ba92f7638b85d28393072425f4bdb8b862ed43358573050d2f663328286977b056c0474bb58b723c1a5d8ced50b592e9e2c78d72974b05dc414474380021d0a5d1c3eb17273db4145479180021e425c3c17902492e062cd85e296fb16e428b8b7c96ff3c141f24b7d891e3c1a094c0d702512dee2db8b6f8b1e381a5b6ce050b591a362dc8f0a872b0e54346487f806e3aca05cc52101711f2621e8fd28f8b145c7d14423886e108a263c167098d016e012805a8f5b14847cd47978a2e3cea3bbc0c31f951dce21e8f2a8ec7028c7a947618576364a268c51f1e0102d626880b48853059c21445078a0e36923a9c5250a3a1d343a9807b00d601a4373800f07051d4e292851d0e9a19741bf86e7001e01b23a6c63d0e3a01a239ec65d06fe0f3c394c31b07ed1c8632e837f064e3bea38ec00d001e1c0e0fe808d06fd1bd62ef85e50b020abc21846e9821e10ca373c5c90c7f043c15b463d80f201ec0fe802106fd18ee1d7825f011d18665f981e318290d8e1d583628c2f070c10c461587ee1846064828a8c1f1024240460d831e1212304c10f0345181e29187ab0a4a1454023804b0ee214740e187b30432194c76b45eb837e1d4a2bbc40b0b69154e36184aa89870b7435941bd837a146c79641e583ca3cb436086448963007400581d087ff3b542d543fb861204d2120c0a300d508ae01980e683df10e422088cc81e303c463a8cd483bb0cb449641af833e09340ec41a3879e10c20bfc58f0aed05560d78da0827704ec0dd81bf114504ee43f81c3111d04d60528193067e0a02079c05500820a646eb85850652008a05cc1f7046502d62bf857b0b06375c12a81e080cb00c4032402b8b2212347d685a8800713147e440018002000c0208bb88007010400080b906b20054003800300562c8c5d187c503de4042015c00100822c8c001802b01721f248088bb703ba)) (q (ReplayFast.packedGroup 6 0xe0c046808b0042007c08a8c9b03fa154c15d82b69937028c1c1831b0652007c32e808b0882045c1b982bd205e07ac5be8c9b188a087425f8c4d09c21c7454486db1539326e1b981170cba0e0c00f808b057a40bc0f5831b0652311410e84bf0b4a11045be811720791c765be8aa28deb040415b40a3a08a1c7453980a30a4a326c38e88c91b62028c38e852314de1bd42928a751b9641bc4fa4dcb891e24cc0e1851504d2372c36484aa9b631c7405185230a2a1bd45378a770b1e1c860e18f3e8deb14944ca46e78dce1c841d486f48c7b408429285c900aa179415883a90a9218f40474d838b3636c42ef837f1f7a0c9c2c2471da08a028c2928c9b0e3a235429185250a2a110454f80d71f0626821f5cf6f07d51c7638e80a30a4a326c6c183731eda41b427088d6a0db148c46881c311b2163c29188d1091e14546b94f6d8a46234428a88d3209a1b5c36181bd1109360e38e80a30a4614546c18f6d0386035c22085b9173d3db622085b906e61bac36c83211c223db26c1c5230a4a035c2208d828e3b1c740518525193641b481085c90b8a145444c80d7088216e4824837316fa1c1c0f5862f056e0404092842d12f605d440a471d8e3a028a836c37320da1c72837cf2f05a616741528155053941b6292899f134a226429584411f711c762918525133910b62d180550ee63cbc216871d1eb212740114c9b99361b9a67ec55b19f941ae1a3906a85cf044417384310b02178a835c5ab0dee1b442645069891a16446b94da5856616ac1638da50ddd13f633186d509fa0a1a61ac4910a5630d26e5c67d0cb619ac17b9069043513ee1638dca89ef14642c785ab0de21bec36a867d05ee099c2b0852909ee13ec2b982011f4541a608f828aa0cf3dfc1455065889617e2831c5a30541418633e8e12981719e430e80fe949f112c6054797814a3a4c14043e18b561bc436086630f2e0f84145483985163c743348839149e1a747e9505b9ede3f4a803c10105713b4613b8ed09d8b161c7d34eb3858e0ac25d3c59b0bbd2b361a290068147411405149ad8d8a3e820d9c0d708822dfa051c0a320b626b405181b3159a29dc4ca8a73174e3acc53a4ba794de070c24785c1174d2b3682d863f0882236446a8acd11ae3ace2c38fa70aa60dfc19383291d652b3622088d10b1e110444c81c3091e17046b949ad9d8a29cc76280a306e616e44d684dd09ce29dc4ca85190d761bac37886d9064237fc56649ad9d8a028c4d64ac5876214a42b049b1805e01b24d6d06320c20dcc26d85b90dd61b6419089ad20722b242708ac4935b26c427089aca0c71c0c830c9b3159640e60e190129d8b06cc31f8ec511aa028c81c905b868a0dfc2c48fa70aa5413646c832111a540e60d9863f1d8a40e42dc90550dd61b641b988d711b20c8427088d2a07318fc2dc8f71a0aa2db231fc2bf0c7d3b16762903909ce3dc281cc0a31d8a40e2135c32704d540e606b900b93421a3454f8f83955a070c2db8b9f973e170a762c0a31d8a139c26e83731c223e0a4efc9e70642277a7c1c5b913462abc55385190dd61b641904ec581463b12604c3bd18113b167088ec501ae3e0a803c55306fd3e0e2dc84db0dd61b642e1866b06e6360c1908bdb1edb2a842708a9c9b0716e426d85c30cd6360a762c5b909b61bac36c8373134a268c19084e1133d360e5518bdb83860a2a381c5b916de136e28b84da868b008400783448aa7023403d8cd48643124429584f68367028c1b981eb0e0606cc1908bdb0aa5326e381871d0e9a326a2a9c5c114e62654537848f1d8a070c2a986d697b7028c1908d8308823db45ed8bfd11a9360e2c38fa71b053db646b8bfd857e043c218857d0b952f6e1b981eb01461d3438e870303660c842208bdb1d8a1b5c3a6871d0e06326c3798665088222640e18d6097b7326c46843218642028c38181b314e607ac1b98b7d14dd0c861908f6d17b6028c38181b317fa23527b6c10f1f4e15f42184bfd83d60dcc7d3857d0862043c5fe4bdb8642028c38181b31c222f6c15d8e6f15552f6e0f583730b72035c5be84db17b51dce15d82d305651a3654f851b1341136e28c899c8643028c38181b302aa07ac19083731b061dcc7b68aab20ae2df45da868d1202122c2488529021e136c5874c9b857e043c64d4f6d8ee6028c6c1870303661d340f583731f063db482188fe9f070afc087814301922dfa7b6c37303d62ff65be88d089b7136c2c084308ee7028c6c18bfd1406028c5fe8d830e0606cc3b98aaa9b0718f46c1837f064e39bc15684309b07023466ac28118891dce08b863d03d60dcc6268e6f055a10c43b9832706fe022c638c39d201531365be8aa08ee70dcc5be877297fb0dcc05181eb0e0606cc08b80d720711c0e00e801f0e0506ce38e81b300420d16194831b068906ce1bf8d83036606ac094c4bf09d20cda051c129057a2ff40518c4d18e23bcc172857d08620abc66a8e6b9cd6232421f8a6c9cd710f422088ce81472ff415e81291cde0dcc7b680a31f0629cc53a89f511920af42e0843f14da29dc7798589056229bc163848f1cd637fa7c1c2bd1cde170421e8441119e235446c88d7115a3bcc2c7858905622344163848f0b5639ae37886fb0daa19f427b82f10a52099c2b08233046e0f047354f6d97fa04a41b981eb057a39bc7c18a7314ea) (ReplayFast.packedGroup 6 0x171424e43ff8b1e145c1ff83208ea70334537471d8a2e35c47d046fd8146033437e8a6e8e070f2c55946fd94d61bd480981bf12651bd621b8a6c87c70cb41f1469f865a1f147c386c6819b4114066465f8a4a3bca0d0cef31599055e0e181bf121903360518d91034214542e485250c0e1d4c291865d070602340458387073a0ea4010801f001e0c6c0e981fd0d3e1bd460480e501f21bf43818a9f12ba03340e189c7103e26ec069844f197d03366598cf51a36345463d8cc31a2e347406680d30496025c0ab83fd0cbd1c0e8218373134a2a8c0e187030202050c73688388e072a446d08a3e8dfb028c0d0869f0dea0e0c007801f0cba13846048525011a00840fe852303a60c6c04587530b9214541b9871d10f2039481781430202240437e81c3087228cc41f832d0e052406480898388722a22480c5b90e0e1c0435786d31d860c84578487986e6028c0d085c90a4a148c32e808d01160e0c00f80210dea138438e81fd207d1c76821871c8deb068405185250706003c291801f0ea6172428a83730dea2dbc2db890110f207bc42a8f83134121e62db887901ca10e40a1810117b924065798b1308722dea381c0d319651bd605181a10b921494291869f0cba0e74242816f011a0e0c01081fd0dea10e40f78a8f13322a2430681c313f23acc7a046f58146068428a85c90a4a1d4c32e808d070600840fe800f003e022c1b986f50dfb16e481780e50286040437e87071f061abc0698ec3107d1bf62dc8bdd13311bd605181a10a2a172429287530a4619742dc808d070600840fe800f003e022c1b987070d5e40bc072814302023b0c544469f8342028c28a83730d3e2ab42db86dd152e3c04546469f814606841c1865d0d3e1384292808d004207f429185c90a2a0dcc48086fd0dba1c0c37a85b90dba3c0454a49018a4617241c1865d0dba007c04583730e3b1c74548469f8146068436e85230a4a14541b9869f155a260c5128a968d3f0dcc05181a10a2a172429285230d3e1b744808adf151e35d47188a9895bf1b7482e49019b621b745bd469f8cba02340458383003e00840fe8d61022e40ba0d0c0a315be0e040d08c9b0d3e3dbc30688d48d3f240434f4adf8d3e139c05181a10d3e0e0c18d84ed155a2a3454f895d1872113c2248ade92bb0cb451d469f814608d434f490381a60f9243cc9c715e62bf40e1858f10d2034c801469f814606844818b6f12ba0f2421c80a307023e6c242816f10f2034c1f2869f0c4203fa7cdc58f1c06211a4aecb6f15e62bf42c7886901a616ac378866312ba0a2a5b7caff163210e47ea49838b6e260c4e38af315fa146c5b74ddf93062bfc4f28b190b76146c0e185f2944b377c7cd4903814606844814983887210f4576490386e62a3454b8aad1bbe2aaa0d0c1a11936028c1b989831f5a28941c08f6f0576183432e838309b6023401084e103fa04ec481848f09561afc369904c9207240c47686f511f928961b9865d07061b7404685530042138415d81fd144a40e44d2903f93321bd44cf4a2585761bf455146f58a56165437a87131d66174a4c1c1a11203161c7794703a0a62a2a37eca8915262a7422486f50e26402a0d0c0a3034208d68158fac8343028c0d0838119361bf411a44f7914e40e4480423586e619741c1808d188a00840fe903f046a10e40f7848513322a3c0b7818f09ee27e211ac267207e1c0c11a860d11ad08d626d85b911ae0afc242816f05620b1c11a8a252072260a37ec0a30dfa41b233cc6c30cf141c624781bf09551bf61b9865d0706022c00f86fd0b8210e454789371512163c0df8f3e8dfb0af48388a8f20ae16e438386fd189941c62c78b7b0a2e2a247018842a0db028c81fd03f208710e4548503f955e1b6c81ec5b916d91c7636d85b90e3a1c1c37ec1eb0d5e40bc37e8ec28db7145c55141a18146068436d8fac9abf146438346f58d561b5476186f518291b6e0d08d5f0db62a64051837309ba2a3c71884490d5e1c64553900b8a5616542e846dba07a028c1b984dd150e0af454a86db0a56402a81ec2bd01460dcc6ef84dd1bfe1bc436a8a8b0a563054805cf330dc9357e0d08d5f155d3dc61e48f169abf2a6c7b8837309ba2aa46e986f10d56357c5424f7181462a426fbc1010ee535d628b85b91ae936c657a84391b61372e0fe8f2e935b40e44e543e3935a1a6c1f141a18342326c05183730cba0e0c046802103fa35846e586dd09b616e438086a91c623b0c08082b7057e233a6e5c6dd09b62dec5474d618cba02341c1802103fa1b7426d85b906e62a4438086a9155e3b0c6e586fd82023a520d0c0a303420dcc36e86fd1532415c2dc8f01151d1bf636e86fd20b22dea37ec58f0dfa2a2428b8b7a8dbb10e421e8a868343028c1b9865d070e2abc54d81a1154514d60698b7e834307fc28b843d0b722df42f68fb90cca1bcc1258dd30a6a1b746fb81ed034235826e5c5b903de3dc264dc0a31b96326c7d6c3450705326e6e58c9b01ae11048054f838a36070c2f686650d323eb41444f6f8aa619726e5c11701460af432e83830116007c194831b205e372c25f821d1889372e051838319360ca41938dcb1edb3aec5554dcb86e6028c64d8441022e197415e8383003e022c81781eb0b4a410c81f46f583d61bd26d8c5b9160a276457a85191e01326e08b80a30cba)))) (q (q (ReplayFast.packedGroup 6 0x18c631686310cca170c2b7828881ab2dec556402b8146182411a858b01aa068432f8aab152e23543468fa5079e10c40808a2301921cf41fb83a91d4a0cac2f2858d180200aa0d0c5230341035611a80a30efe2aac1e784310c12235454b81ff140210fc0808a25019e21ec3d880d4944b10fc43c8ed317b218b23bfc2350efe2aaa511c43f13be21e450049df8c5a18c433285c30ade0a1a3bfc0a3046a0f3c304843102022a5c3bf89df116d1dfe1e7843102021dfc50049df91aa1dfe21f877f15590d16291839d06fe0d1415e822e8057288c4c0851b005521e621f8b868eff163c0bc8b7b0b561bc437d862b0cfa049c17b820f0efe0352251d0270e25107e1e5841e846b128c51282348e5311247fa46db886e2a22251c23509c208d427680a3046a18241e784310db63fbc27384a306711b6e1e784e71fd2128e00684a31d7510b60e189a48593070c0df8916846b028c2c582c91d9208d41ffc381090a0e0c010801f001e0c9c18d872907ee0afc09685cb0a4a13f211ad04505920ffc36c838306360c9c00780211d92028c1b98235085a40041fb849d20ae1b6c0f589df16fa2ed42488b0e8db70af429281d1047204c474a46d9951e10dc54c449d89d2105a216c2c90cba08d415e8383003e022c1ff837310f240bc0f58c4d059219741d4839d046a022c1c1801f057a40bc292831b06521b6a11ac2c907fe028c2168383064e033482b865d011a0dcc11a8aa10b16127436c4235864e008415f81fd0b160dcc11a49df89c6105a11ac49d046910b616483830cba008404681fd1e5e10b236cc5b90dd61b6481c89de846b3acc6048437161a08d45834c0995f608d4580491b838606fc48d487990f22bbc21d88f890f310dc21f88f28db712fc10e85608c7b055415844fd856e0acc12e81fc87ff0b2443c83fe889b2a6c21b8a9087ff4114164838306360c9c010865d073a0234051858b07fe121463883f7025a0afc2e5852503fa3a521ffc2c907060c6c19483270c7a028c1b986db089a0fdc06485170b72162c05d84fd07fe10dc54889990b1e273e0e1900287ff2a6c2c783ff2006070c24e89ce889b145c25285b9089a02ea36dc2c90c7a028c36d8c0892c727ec21b89f88db70e0c18d832707ee032419485b906e6258c05d8d1b0db6163c66184dd15451b6e28a85ab20061bc40db86630d5612fc14386db151215d47cc4d1b8a2a2a6c82c858f1ac212fa4b1c31b064e0fdc06483290b160dcc4b184fd8a4a13f42c6858489fb0fdc06482bf09fa400c0f581b71b2208e24b1c37312c610dc0668a8892c717044b18a9298130e0c18d8327003e197404585b901460dcc21682bd205e07ac6048d1b176a15947034d1b857a0dcc82a88d909ba234c68d8dd2981330242c784fc9b9b163c6e64e31838624526e6c59315b534562ba8d149b9710dc44544fd8b820fdc06485ab09fa1bc26c8c2bf07ee04c415b40bb8bda19941fb80c90176381a31ec2c90c7931c60458c708c7b0e0c00f8117064e003c0108ec90e52028a216c3830042197404681fd003e022c03d902f0b923352164c63d01460f3c21881110592162c7d384f706e62abc2168d9116fa07ac7974db18bda345633286c3051234542574d918b163e9c2918aa0885b162c7d385232042149428a90490c120dcc65f8d91154228f45418db1085a2a9a6d8c597091e14ac19083470dae1b3c264463d8c7a0b226d0c3cf07e63c446bac31b161300d419c463d81460f3c21881110b163e9c27b852320421494824842d0a2a3eac6618b091aea2a7431e899e9b230ef43074d758a2a0dcc82783209613330c7d58aa3134a18f60e18d7289ef0b6431e42c9814613dc1644acd8a462b324b3ca1d087e22e24b1c4dd12c61bc42d5858f1611258e26e86630daa0a2c4b38321139e06ec4b1496793a606ec4b34bd98ad22f626b0c5ab036e38ea68dc52b0de21bbc36a8d67182a3ccc7a64b098b222c22661c58f1967164455444f78a462b342918ff88593028c1e784310222412430482c909ee345c65f44f78146182466182c909ee0b2450180a3079e182482484310222345c68d82c906e62a6428b83cf086204042dc8cb302f21aec7dc867720a1346e55082c99986028c1e784310222412430482c91a353476248906a98f706ec4b042c9879e345c164844d9936123c2e088cb0b2631ea164cc9b087e266c0e1884114f6033c71d8d6481ab05e42c785ab0de21be437d862b0d7219f45c3812708e611dc6dd80d5071a113404b82c89a37330c26d903c9a2f31c41bf8021002a003c3944c7180f631c268ac32b01920fda67acf810515330e2928ff9014532fe46b843f153132ce82b85b90d7619dc38386b90c5e05e45c380cf08e621f42258ae31f72173c1794c9b952610fc4684c7b9c9e2212604ca9b087e23625eec3cf0d5b00dc01983f688471124356871508462dbe6e88adf82023bfa066c5230689028e06680a314e508d629583211bca3d32051c0a3046a28961c1832706523aea37ac6f514d525762c3865e9203145c8384235846a028c43cc65d070602341ce83a90042372c41cc5251db908d682282348ea7311437ec2671b9a16a211ac0a30dfa148c11a46fd819a27d40668a750ea6028c37e80cd07020dcc32e8383064e29dc2c783ff14e212140b785ab0df619f417b8267188a) (q (ReplayFast.packedGroup 6 0x413458b8b0515922c4c4ec8519087a0afc35d87131ec62bd456f8ae29ec70afc08782b3058e17545714e5582aa04246044b198e522a6439489e31fc6413415f8e551632279c4e48adf13792c6639489e31fc64134843843d0e021aa42e1866b0d761c4c72a82bf21122c6457e84491ec604048105089a10e10f481c4e55821e0afc27e800d05660b1c3948fe3210e2abc72a80c901d22a0a6f2c6550ced278e28d851713c513e66f284f8a10f1ca453a4d5f9aea2a4a2f3c10103d6357c38086af0da610842f384f8a10b10f45b650758a3641c60e18ee28ed31b143b44feb9fd641fa2f3c4430a52179a7f1cfd51f4b0afc53dc10f139d282e32c81eb042926b635086ee92c7152413b8d61011d1ca63948d7515261ca44b18a968c7b18f414e4963a0de26b428b872920a2289416389631536282c4cd8a7b0386165c1e5844f1b721c4c38a871b0cc61a9433e8f711081282e4d68729150d258e4b18a0a9ee30bcc14580fb080538c615f801d1ee1282e50f8a111fee282a6c9cb8120f211924d6c10f057e3e946c989ac8e5341bc3944b87837e38c255ec43d086e2af24d6c2bf021e3e041e7883da0e213f2394cfa51aea20f436d905115461ca426d8a7d0b2e2e1c2fc483d9aea41447d2883d13593cee0e18269042920f626d8f3b086e3f8c2248a2309b61aec389907510792b7e21b87010d521aec38985d515be385241ed08510793f8e51190869e770afc5028449086e27dc2cb85f915be3cea4d6d0511f4a27e44d68a791332289416389370baa09a47f149ad889a26b457f5087886e2a14425844520e9159e224843705620adc16381010bf2159c3715085970e1752841c43d01a62e7a840c32b095d0a260e182889caf112472b4d1b8892346a83fc48f09f1195e0e1865704313e968288fa51f013d5e7ab84fc8147028c2194f81821e0afc77d8435176a3e02832cacb1562165c8324fa5879e3e9255ac43d086e2ad283ec5bb0b722bca83dc28b0cc6186a83ccdb7075e2e0280bc3a708c93da60878f6893bb405c254848d13b9136e26d868ca0e3003400e90709abf16e46af4ecb8b263b2a830c17d20c2170a83bc3a70cb941d60be8f3ca0e7003400e80e4a0e3039472a506d8b7616e45464fa5821e0afc7d241438062050a835c3e513be3cf282dc15520b30a3415850579f0210d2829c0d320b53e961eb84fd001a3e92828c2e31449413e35d87130ba141362db85b9163140fe1d3837ea05f395400684fca043278c15982c71b7215a414281bb12e53fa615f8fe89ff3110c2f14fd5857e3f5237ac17d05ed1b7636e86f49feb29cc28c89949fd3273c084810d1fd1395609f8e5502853fbe0068021066d3fa679781550b4230227eac9cf02120b8c82286b31e6f151c2324f218b12124c79b4a238b72288a771cee30cd63c841424fb98886402a7dbca8d0a3226627b1c3c91ec53eb654b851913353eae2dd85b915712bbe21e843915dd3e960728f7c85e309a41784fa180021cba7cdc43715753e66028801909f93e1e07c829a9f07105c1f94f81874e11a27bec2bf1e6a0acc0af813e9ed701cc03e81991ed53dc608684fc9dbb0afc4e7810d057e273c76e810901f13dbe4e48e1513793db616c830c9e7716ec38086a91c2a27da79ac13f0286027c0cc4f338b7616e457e4ee38df63b8a790c56f0ad2381a780c25303f93bfe0b38bb49de7097c2f04edd85c6168431e82a28a0f0ac428385849da70c6c1bf4ec98b1212642c24eb3955a14644d24e9d8b723e226c8c4910a563cd47a64d83955614644d14d75857e3c6a6b0c18b061d346e2258a089a2f148c7374c7182020aca626cfe30ba530261698fb6980306ec1424bd9889e408a5dac16d05652e1e1638a24961f112c0bf4b0d835a072a583c101084928962ce87b1857e1ec232bce9d0cad288e2db85bb15fd1d363a68142851317b437586650cb20a2410c80571ef9277e064816f027d273e17182b290f30b8c158485f8b763dc2423c67705ed04ae0bc89df02551ec615982b1021204340aa8fb68eff10f421b8ab88ea7112c6ea464d84160a2a211c43f11a90ffe79d82358ac615bc32640bb9bfe35cc3788573203100ae051858b00563b241ff802b07060ca419382351eda00ac32e83a9073a02ec41c8525046a2a5c2118ea50bca163416387531401108e11a802b151a08d45568373057a37fc379842289ef03241a2ce3b0b5902ee015823501760e0c19383291ed902ee11a802b0706033405d80a281ab16ec70340bb8d1a0e0c18d832707ee032454b80d5017616ec2b189c7139e2bca06ac437151900ae051858b079e00ac06a840b1e4212041f983bd068a35d206ac0a30b16197c1e784310222182411a80d51f4e13dc46a89a10b163e9c2918a9f03862ab455588470b1e1cf6067900281ab028c01583cf0862044482486091a2d00ae051858b0056197c83780d4834305dc09240d58146162c015865f1b06182411a81a1079e10c4080868d152e035446a463193ca146c58a40d5887e03542db87070c5e18c439e80cf10551cf621f812502ee20aa318c43f0b6e1c1c317817910f23cf4067844b10bd035621f8a2b13ca2c540e180d50c6221e206ac0cf10f500ae051823500562a5c555860901aa2352308c6111e2103561e784310222162c7d384f7087e162c7d3851501a9) (ReplayFast.packedGroup 6 0x3a4205816f058e246c4f18aab14060bcc33a86768d4b1a946dc49a78c123c9421a491181d2028c20580c912360a2c33386c51556278c7bc486b857e40ba3b4c4810912116c775472999e6343427a8d06829f0eec1e0814e8e07283450b83c9145511360a2802f07c305146b680691c8a12121e4c5970ed103a60748edd07c229cc39483c9089a18c621c8a8c889b136c5bd43c98c620f2438143e19dba03a428b886b0e5211341f0843916f626921f0c5171396163c5bd8b8707c121ae24785171dba03a4226886b13651136074848f0a2e070c226487d85c6376242fc1c3107b3e8c2b9844c8e9b0b8c3594703a0e22792373c4e113b90f8e70683b4851309a467f40e98512136c1f182bf01d21ca4547904d155e1c0c54140e9a09a0afc5598ad10e521b9c0748aba8e530afc087883c87c741bc1f14699877612221f1c4db057e1ca40878a2307c62a345398aad0e062a021f1c729021e136c34c83e314d210e442f832d09da28c21f1c729021e288c15f83e30e06113c2cb8a25058e36e44ca81c30d490f8e1e58729021e29dc82184ed07c628fa34cc2bf1cde29ac0e684ed066a1a644cc89f9126e2e1c1348cfc8e530afc41e4707857e04245da4703887203a21e4caff08722b3a144c28907924144373ca8f087229d2357c32d1479179e17285490bc1167e22d85e48793136c1e4859b13460a242cd8f330b3e2a9c37586c5037a25021e4d05113461abc82883c90b76136c15f8aab091e273c43c82e30bcd1abe144899920722a3234cc32d14651a3677885de87930f24381456785ca3bcc15842898146115c37486e717f903a622786ae8147028c6af80a31aea03a41448437087a2bcc55e8ac6851335d405180e915c235d439480a301d22c4c2c98289157a41f43468e06851335d439480a301d22c4c7f18b150b1e2b1c15f8ae1078e112c144869915e50a2607480a31aea2b1c57083c71fc62c543948b13057e043c15982c7149e277c5f940e99fc621f40518d75057e03a42e0843705122af457b8ad30b1e16ac37886ef0daa359c6c885d515e20b1c2d187b0851310f40518d75057e2ad45658ab1021e163c6d240e99fc621f40518d75057e03a455e85670a32276c4dc89c31cae163c144456790fa16e40518d751f1229f2074cfe310fa16e40518d75057e03a42b385191356276c4dc89c3078e163c72b86988acf381c5bd8fca81d335d40518fe3057e043c15982c70ace14644d589db137203a44ef8a4e8acf0afc08782b3058e3f8c7c083c5056e35d405185b90e0e419434e83e5019204fc3a6816f0ace1ba243ecd7501461ca4550486b8b1e393c488477f8162189a051c0a3152e1dfc435858f0a2e123c72780a3127121ae0518edd15351dfe051872915311a9628b87130ceb1b047bc42918b2e0f2c163828d052236e43b487150cc219d43528f708d5f0f2c3838ff70d5e0b1c63884208ed31a846b383cb089e100c6dc80eb1fe51c8622789b68e0300dc739428987961a62051c70101460a246ba84370b7641d44dd868d1f111c0605182890e421c0234cc6990b551c8628b843716f51c0605182890a2e10dc2dd82bf0e421c0421b89cf02023b2c48981bf1dc51c8628b90708e033e244df46998de21bbc3558d6716de1082226c7690955028e05182891c621a642c58abd13921134797877302aa042460485a30e02271c57c81c320d11c062c78f3f03861c8234cc0a3051238c434c85f91e5e1dcc0aa81091812168c380877f138e146c5bd47018b1e1c04390ce5719a22712380c5170e4117e6087877281470a24226858f01462af42fc89c70a2e123c38045f98386146c22682890b1e02ea051c289089a163c2db80a30bf2271c4d48517087a381a2fcc6dd0a36381a051c289057e043c15982c7014617e421e8b7b0a2e26ec225870e8bf3163c5ef89a68147043c2c782bf0a36070c051843d0bf2281c2478e4f124517e67a089df2005028e28d810f0b1e17e422180a28e03393c48a444d8d322af47db82891dba288c56d8593089a381a371cf930ddd1b6606490028acf110c79e44f98d8619941458285019215cc84083f6851313e421b85bb08362b2439489e31c620a247f48f2f0ee605540808109181216042b384490e0e1abc7b786e3038615c42ba8db08acf10dc2dd8f8b15d10a2627c84370b76106c564872913c60afc2f687010d521b64224856703d60a240808f6f0dc6070c1e285711a290a262dd86bb0e260afc15982c71fee36e44de856905111b6639484f9086e16ec4f186d902021ca421b85bb0836278c38086a91c2a3f5457446d9857e273c1598a2d058e170c33e8dbf10f913e636c8ac90e52278c7188abd15fa2b64247886b08961dcc0848f2f03d6055460485a315f614ac27c900a90d71ca45648abd1fd22c0236cc6d9021e21aa36ccadf15921ca44f182bf056628641638ad90896165c36c85f88c7b0b8c2d0863c95bf2b243948edd16022af60878a19857e0acc2c583cf0c123e042ed8f56939314547d3486b8e52272450c8f3313c6257c43586d920c118c628b86308d332b247f187290d32288c55e8ddf0a2e421255ecabd136640e4567469995923f8c6ba8a77087a1a644f2863120e11a667f18a77087a0afc08782b703d616e428b85ed16fa1a641b984350dd20f14221906a95932c643948d751fc6))) (q (q (ReplayFast.packedGroup 6 0x6560ca8c2487cb16bc39f4195810e020c23487a90c4e1c7c39186271bfe1bc434b87a908e2021c041846900ea010462786a51e221efc21e87390ce6034c0ca83e5022e0f1423b47238c4e021c04184690e461f2c0008ff08e471ea438fc44b189d189e23887cf0f52020c03a80410e8219cc0b78199054a1fac6b286f10df21a5c35c87c90f823c443528f130fb511c6008800708e203922f4c43d16fd11c623886a5010e020c2348c4e88e3021c0418469079e00440038efb01bd00e62d0803882e716040878efb057e3b3a01cc17300722fe4043808308d216bc23887a900ea1cfc0cc817d054e33aa238c5af0f1900e60b980390f0a05cc01c84710f52112c2d0878e807311c401c85a10d4900e62388581088600e43d4817d02f23bec392403988e2110c3d48039087e17a42c084768bd31ea4238844b08861684313875088ef3bec3a440398b1a1ea42d586fb0cfa0bdc37c86b908ee027401c82f3048605641c6858108861bc4315871f000217a238fcecd0e3d189e2c08efa88e311c404181730b4a010c008870f058e1132238c17300ea020c0cc87a9010e16843c784690e8205f45f14403821e05ee15f82b280070e640cf800282e71ea43ce85a1122205cc3e787db1bee3b2a0b9c91117f21ea43ce82ed0b1a00e420187230f861ce421b85ab0e1e05fc37c82510d7211cc238817302f60e3c75a44038e76168c6b286f90d723754387817f04a20bb42c6857908061f543a5852b058636f43eb44039aca1be435c8dd50dde1a841e58ecb080603b4313473b8e761c3c76582c702023ed2488c5a112221eea662c50906fd244604380830b4211a42c0842f17f21e742bc801512220aec158837f0a063e9a38fcefb0e3d2fe63d485a10f4a112c3dd47e5898a05fa371c6e31ac91a963d486a5089611243e1479d8b3a1dac000879d0f52021c0418007002613a43f281d1037e16842348bf919671fac22587ca9917010c020857f0541321e5fd84c5183d2bde15e8ee0869b0d3425f4a078a423b922f7c4d90e0506be0cf85ef035d211e2218a068d07147457b464d8a2e41fa05cc2bd0171000e2628683000509e613c820f8b7a083c7ad884684f31aec2f686770cca193417b427384f209cc04740e1806a36640704c818a8e3bba638c45b1d49311e1858c3d84b23d1a607c4570909303615d8f6c97e705e421f847284db34fc6848c9104da34b2585c05100aa10d257fc41d203d2b9e5738b0b088a2bfa5efc05100a63a525d5c0fb17552ed62bf829e97230b0c0c7814496fb28bc21e8a3487870e741e149ab9356008a5b7c079187905060a28141017e040a58cc52320552c5e29f82530ac12c565eb8fed171d2bf66f480d895f70d1c5744af9865e0f441fb4af78a72143a57ac44913352b8e28c8a008aa7154c7694ae18b9e340256fc05100a60ada56dca75087a2a62506c52314192b66527856095a334bc7c78cf28daf1b5c54d4a2b80aa28aa565cacb1a66322c1038cfe95972b2c100820b190d2b2e640820319f12b2621e89f4958f01cc03f8280957b03341bf4a4f811a293a129c25304b2143a55dce1313492ad66848c91041634fa144c1bb05112ace0448dea9563155c2684a4f80f60a02516c01d1d7d28ae18d8022944b0c6c622837c941b003401081288ce728345cd46718a6619cc3384a19819a0df250bc27b047528365dc80fb17c1281e1c98d5493cb155424449df864e0df24eec3f70b020f4c6b181a913970a846ae829c8eff09243bf49c584c207824ddc2650a9d0eae1d58350936f0dec26849b3a07e10d2085c10b086126ae06d810d1ef9128e25185d28d631ac45f549a98542269e06285849223163c6ff82c71ad121ae03c807b0a9d218e4e989cb088a26fa358c6b1181d1f861d083c28eb300043ac470384c60782373c3cf086a04c4788413f827e3cd236bc43d14ed1ac60f18bfa8d4b1f843ed84450f9d19d61e5844f1b9118a66b1802301b60fd227ccd471a7e0bbc67444f5888a218a257c16b0535123e0608584827f058409f444d854e3e1a1f0c5a91bfe32ca1c1c52120550a462908d76830f0b54744414f800e0054022833d06e103a60e18cf480bf028c15f80e90b162e4407484db00be3b74148814f10be26820a7c5ad0dde359c37886d50d820afc7bc81c3134a163c6c8899f0b461ec41638db91332113c4cb40bb838602ea09bc0010edd02de087843480bf3b7407480a3052238c426d805f07c205bc0c380f9089a2aac247891b016e0fd41fc858106561ec425782c70d9219f41798a02816f028c0c3846d057e045c09b812d1b2a0acc27e8cd91902331416f8013004202dc0a783830c5234946918693012e1ac2226cedd00be03a42c5829107c205bc26d82bf0b9611341fa83f910d616041e8832b0b6a0e0c2a88a25058e0abc14684f50dce1afc364867d05e61c0a27acc4718a213d4606444d85220f8415f812d1b2a2fdc0e181bf121d0f86051848309121c1c1dd846a8523028c15f83cf021e13f401089a680bf3b7407480a3057e102c4f18aab1236017c3d885810b4613e436b8715155e3644553405f81d2028c488886b055e0b7c16382bf1dba102c0878aab123604247cc84091fba053c33a814507c21134242805f088611ac1d38d7d0e52280c55786a515060a4442446a595b2165c35246758146) (ReplayFast.packedGroup 6 0x1b0480c85730959067e0cf81a505090b261648c7b139908a611481cc8bf715cc14245f1806e39240e845078a36217a280c1f71e5d114e00d8452897b034c47144538b12162c004833c87c715f40408b0b08c90e7e2d182a286c7056c3b0434f85b241e45c08db705760d3a1b0c4290a0d0d3e6238c0c864f018411d42d58b1635da138c327084e0e12124c29d054205a44d480f883b7003473841d3837e20f20cdc3af187902ee2c7851b0175061e2c585ca830b112481141838b1e1c720c0cd710f89047e01a83f280b3126c3414025823e009402c41498a723ada08fc11f00b1051e1cf8354820b1204053848281b3110435d40cb8196047408c8c6e8197318c08f8cce80b7016c62a409398ae328c08d8cae80df327408d8ca880b732ac08d8c9e80b331b408c8c60804b0474666400585da11b42c58093030e00141f88c25004a0b0c2e5805917ee016c17e8c190c82082c2ff86010c7217c40c0806f04e1016e00283f1004a05bc2c582c3091230943e4830e80b305bc01a8525097a074c0108fb0804b00141f88025030e0bb4236858b00b607fc6c4852700b21bb45fb40598126009c02c85fb0bfe192c31c818100de052c0a38149179a3ce466482af1995016e02d816f000a0fc4244858b01b1016e02d816f000a0fc424481871832032c5fb820b06d6225a065c0cb0009016e0b7800507e2009424481870b16016c06cc2bb1d21016e60c835901260bb42368fa700b62fdc32085ff0c7206040a48bb8819700d475140b383c20a546eb405b806a12f473c402582de00141f88e27090500160b780b3000a122424183110ce500160cd8093030e00941ed846d05da060c023800508f20d8c02d877701962f1c5e18bcb007e0e2c1478293178a2f040a5824d1bc5016e049846d176e2ecc1c583e300b500161f68409033602cc0498187004a0f6c23682ed030605bc023858b090a0d3c0028bbb17662c540a6803f072e060431a86330c4617f433f805901b22e840828ba9055e2ebc12187c90f5104161248203175e0bf43d440d9977604040828f4903b50016204816f090a0d3c1f6819b0126061c012846d05da1ddc7a480050197051c1b0400581261ddc0cd80b3004a061c02382ed08da162c5e78bc71792053401f8315030218dc31a85fd00b207fc0658005033a06e45df81d3097a3e9a059c093030e015c5c8819b004a0f6c23682ed08a61fe40c288030c6e18d430985fd01b2016405982d50fd9114e2058dc485ab164c2d38dcf1801066e049818702de066c244848506c60bb42368b99172a0e2c22982d51705114e3bb877285ab052428081808337015c5c8818703360b521b0ce8103010b560b787d709062e7420483ed069e22fc5ca83fd17061ddc5c281a31e921eec460419b876205bc04980571722061c176832b08da1f0c3bb87cf081611e43ec82d5030218cc5c18b9d03360e5c1fe845311d2163c1b085aa8fb30d641a78b948f870d641a78b9505da024c0c3846d170a051c0c086350d161f0c3ebc47917351f0e0d18b9d08ce0e5c57f8b968f7710745cb431188f205ac1fa83d301f10b560a681491931061e3dd87c305aa0c4408d811f030e2e123eac41b0229061e000805107760f040c342d58622046c3e183590f7605bc2c583f1090605b47d382d5202a2f340288ec68f9f120c21483f486231eec0b787cf0abe0c423e7c16f0b161eec3e487468f970ce400f80de8f930c0c74847c38f860fc401a81171fca046c5e647c38b163e9c3dd87c307ea11e420487c90a2a04845bd8f9f147d1f0e0b7811f0236045c1f687c309051f2608f811b022e05bc51e840b09060fd43e1c42919451efe1b9842e8f77162c0b7848908120fc47d385c9090a047c08d811700ae2e143df816f09120fc42c5840b0f763e9c08f84b71542246c0e68b888f77162c7d387c302de12241f88409090a047c090811b022e015c59087c9181e11745c2811500221eea3e4c51506561f242b285690b260a1c33386c5096e12a457247c98a2a381a3c2c00b0f091eee22d845d181e172408a82d90f7e007415887c900a23c043dd47c9803e002c28f83388f8704842c589c916f51efe0b380510a4e1f0c19c8015003e1efa3e1c16700a2001c00587bf822a115413987bb8156061c18747a997562e323d2c03700460cbc0e9479d8096012462f4183815e060a3c2c01f0671060e0a480fb023e009457e81828eab0b142908e6e8ea323dc3ff817d11691d2e3a58a1f105e05dc45d474b8e9623ec0ba88708e9705f40bc88048e9302d47af84be8e770c6c81f44718a3e11c239cc5251cc91c9622b843083a700dc0e945d18b2214ac2e843298b0610c421a8329207d1c8e1d3837c8e3f311429e850c8d4b0b0471446278a4a3e9a2d7c15b00a2029c6f8447780a6013c1188754820b02c40a3810488e3125428743e58a76143a1e4c2c71ff10bfe2768780832b407401cc039032a1e9417f85a50106010c0088c09054d0bfe3d487bb1aca1bbc6b3804300821a142ea41998936281a0cac1950b5e1f2a0cac3c907ca0654043808308d200e43d48471196606647f380430082402417f82a28333020c03a81991fcd11c623885b3201d11c615290088793004400383e501ca037c043808308d200e43d485af0fd6020c02180410022182460487d90f1a0a8c1e482c71b81)) (q (ReplayFast.packedGroup 6 0x2c542c7816f0b561bec33e8ee705351e2e3c08fdd0002010c0208bfb1fb60a6c831901d058e1e6c3d084c50dc91e260208b151f411e06021804117d2322c75d4757881a0652342c0430d610bfe3c082ff09c61e2a17fc2ff008a010c342878d0eae341467684c51a191d5e3c084e90f121d5a3c6c0070026332c3c0468580820bfc02186850a5240743c686e50f1d1e363c084ed0f190bfe17f82a6991f07ec15b4143806a050a644c3cf018d31ce06181631811319e12d829c977b33ec2d98cfe876b17045d1424b85c63b6a08ec24b023a046c656424b96d60464639424580a22ef204bc097191e02746444097812a025c69e405d80ba0ed211fc23f1a86092c698423f847e091469c49df808e01346334427884e0e9c4ef4ccb89d2074202ece0d00b90f5e6b183f687ab0f5c1ea8022871f232446b88cb03de3e221c4c38b071e0e246ac422b818208aa664c48902c212021ecc3ef07b109962f1848304ca1202404c22b101212fa50fca1f0752281a662c02f03a132ce1e0856099570a542c24711857a07dc3884ca98752331231dc0530c75328e51c8a71065a2a7264fc2d905760ac264ec02b1de9326653a844111ad2c4e1bc84550865278e4f189d90a322c4a63dc07b0116064a637c595089236e2636c663024d31962f186b90d6b110c5f941278d6a19dc0be8dbf079211ca02bc057024d318e1d4837c91cb0bcc7058dfe8d2339b434880cf11c9318600b80de98bf120c0ae885698af09d42b0426196ba09845f44857820a064c24144bd90ae033c25e485790ae035c4014c559ace3d32629c5171559314646c81b314ed31263c283f6988f3ef421744018796113c20049ad8b260f2c22285a7135a1002132c0a704c90b3e0ac82ce978b16545e24c3d8586358238fc51d0e3d017e252805e986f11047744127887e049a45bc57b116d08961128dc28e7309ec39c43e380fa0f8a1f2c51d07c9285e2928a16829314740a4479d808e1e72094c5230251185e28d86168caf146c32b4c0fa06a40da58bc51d162d285e1608a16981b145c7f542e788c20b9a46fc31911bd027e04f8ebc980b027c6f34b5f88562d7a5fcc0df01c600d47914bed80620c6c19c42cf84a20b3a17dc2fb0b952fa62c082a097cf102c24048b78afe2e72400c80102ee05f445b4801900220aa5f1cc3b1ba90b5629282d497ab15042614bd39c023592185c347061503be20583f4818b102c07c80bd018a0fd2076c0ef01da37b25e8c5891fbd2f3e163904084cb0e8c1324bcd8882034461f4bcb85d21aca5e4c429016508465ee8e68841308241088cf2978f145c28d8980978b124429584ca9783104c1de8414977f0fc46cb4bbb83f606d2488c29f054209841b3419b83363e72375c51f122117ee0df85c38dd6170c362866b0bf52ede28d81c30d82198c2fdc5fb095503f601d80fc8e371c6c6dc48af857e0512365c277124d13e60e681d10a4a388a136c4f904d90c3606780d3115d0c2e2cc86a10d963d720cdc30d0616066c2f041dd83ba24ea429c0791d2507760ee89328fb31f6406b80cf10a52ece04f806a975f14ec261456b873a0df2254c5ed0ad612a25d5c2c115dd2ea605f8114974300b46fa4b9d9d560d4a5ccc3a91ef52dfe0df8b7f05152e5e5e88bd503c62f4a11cc52103ee0af411c4b958ee63cbc16980c304b60a8a0ccc53903312e1629f8e8695ab15ac6b9458d9b9a2b542c68b8385c617825bfcf7f09592b5656a8dcc96ef05541cf4ad58b2616442a08ad496c3007c00780de91b7034c06788da96bf059c80b4b5d8b020a7a590c7030a1d133e1a384ce9617313c62885cf1861205e40b8c4095ff167457ec777053d2bbe2928186958705b42344a1f8a4207dc2894a0d95de3e6c56149cd857e061a4e4c57f053926a614d8777057109961328f4a924f0b0c18744d389a63d121b3cdd703c10c961b38f1f1d4e0c942ac850c9223125425f48fb874e10ac1be48f7874211e423248e39f9a055415c434b898a0d2a46fc32307ed23060528e4a90bf11ec055413582be04d21bfc25f075214241bf80210cbe07f2138c1f700560e9c138482f85e23cc4600460b811e32043058ea4902f30dc1ad8c48901f146c4d24025804a314a3edc2bd0fb51a4673688588bdf17bc06780d3113517be40b80d70fdd06c601081b1141a0cf226cc27b0fd50ece1c583b286af0eb42f784d900420d5a345c41316bd0dde1d986910d160dda404c03501cd20162c38f2a8fff161c1538b4a8fdb203406b87ec8ff32d741fe8b608fd7161c1538b308fb736340b282b08fb31ffc06988de8f9f1f3c3ebc7d702fa05dc44047d7924e05d444647cf901e20240bc87ec8f93078415147c582ae24a23e1c00d00420cea3ddc44114e11ea606b8ef681e3014c02882b8812703c4049471d881237ea341c04f00a63a2a31ac40907e9189615d8ade840705d40678ca480b7319402d41078c4a041a100c63504062dcc1008b788407080c1038be88c97014c028864185c60ae231cc01b00120ce231bc1bf17d90ad6029805105760ad231acb7717ce082c6024633837e38ec6ff46238a4a39ba309c2c31e35088615e822104ae0adc0b2808e8c0317040e9452780a6015473e41c98a4e0ccc0e445ff83ee0af405c8239014237ba05ac25b016a143a2fec43f0d7508a62c48228834b) (ReplayFast.packedGroup 6 0x2df451b8a3105ce0afc15e8a3d117a041c11a42e796fa010451e8f8901ca041c0fb8878832b1684171904508063cdc2f0413f827e035c2208a37106228c40ca82e5837e24b209fca37027e0b9405b88bf0fe6034c0ca81bf11050b962c3824f82e628da11ac0410d7617b437886650f5105ce15f833f1b7a017a09fc13f016e05cc41b87f301ae30fc4194173846a04fe15f8ca702e620c451e813f0a6905ce000845702e60b9c3464235947a22f45e68a30832b2e4c7e9415180021da209fc439146504b62708107130e17b43618a39037a077481441078a36261a072c517147502de22088bc816300042d085e305d61a32043c53b08ae053c05b8e590b020f9415787248107146c28b899080e33a6404383e4808301042db8a3e80db0ccc7e083f680d301b47cb802f0dd5010602085b900d2290c2df856f149a414c41a406980d2166c1254069a08a039422b84430b7201a4532804114860b9406b80c90106230c0b78fe080d301c424a80410b7e16e42b185b700d214ec26e83e509a2103c6bf8b6916ce0e6412d8b5b049e131429b8a611496290436f85a70d021bc41a586970626366a034c071092a01a2038c041025a103c03880c9066a2d9411a8a450d5e297a038c12d008204fc2078b4f163636f40388dd905520162038c53b16d23a5c072846108be39fc5b380711d3210ac320407180020e6401f85bb03f20ab4154808f16a22d8c048804902a202c4128810700e104fe072853b0bca177c2c0857908620aac6de412d81ca01a405bc4570b0615fc2178505029d01a607284570a7614742f283e5029e0aa4625404181ca162c1e780b707ee01a40058333008204fc2cd82e7025a03e41718ebb05462ed424d80b2827f039405b8f11082e0a040724069860a010407280b70b420652020c5b9106a039405b806907f60bfc2cd8041019e230c15f810f027e18221fdc0e5016e3c4420582fe860b03941e7858b060a03942c583cf016e0fdc788833906360c7c77a8457082e166c2c2437f892a0f921a7c44319390bfe2dc8a5d14ca162c2df85bd0cbe41c44c8419580020f3c1fb8f730b162be41998ec9004616140898328816f039405b81950b360324034883113d216fc2b782870cc6049c51a404180d216fc2dc856f13e220d40208a58832b166c2058194816f039405b828188ae411205bc001016e03941e7858b082e0fcc01a82ff057e043c304828120010bfe07283cf082e02dc2c580690b72065c5a982ff1b420c1624a85a10b0902de07283cf1dea02dc21a84570226105c5fc43038002128217fc80114b10b962df85b90b7a0ffc532428185660adc2ed8f58832b000422b8f7704ca053e22b85de826b2d7c28640e58b420392096c2e50a9a1782072c5bb0b72092c5294087893e1c8a034c00100d2021c22b85bb0b72294c22d845d05b20ad415d8c9f03f2023c0c88daa810f16ec04385b914a601a4072857f0bb21d845af8f4281cb16ec04385b91dbe294a043c06905b20ad415d845f08c2021c00082770a76147418787090ac1021e000806908c2117c22182d9056a0aec2df85b90ac629640438a651da21ada043c00105b20ad4152834e810716fc2dc8a5917a6293203aca2f01ae22f2034c2d9008a16e42dd8e5914a501167ce85790b020b642f282bb05620dfc217404388ae120a020cc6d050d00e60ad812d032500561808134800f269c07c40018072001c1528c2500020654003840b0eae011439740038626000a009c5630ada17da003c75b00d23f7480e800680230b045e84007829e01a4072819500021e843c98d650de2198c043808300860104140829b002a11ac2018013000200e400880070e86037c067828b0c6601d40dd879906062f443b740158072004c2c580010022001c00a8795089e0bfc3a180df019e3f9c184807485ff00e4161818f090a172c2ae8926802b00e42c58087002a3bd48068fa685030b4c01c40e58f22000401c84150f26359437886971f221d0c072818f032903960208011000e0394339414f80d23e82042c1e31655004e0038013010a072a09bcdbd014503ee290850e80d3065401c804300820ef403482c104f614940c38085181e362403a85790e6e0a8c0c7860d058e0b745cb844301f604da03ac04317122e2c0f18b8c80d301a403a80070022037c00981cb007213a42ad877b029e1cdc5a38e9f1961053e01c858b1d521c7203ac007002201a406f801303960ef401c808701061a14274877b17121cdc2c5871d08123c44307830508d6172c2a884c280d300e403a8011000e063c38e80e500d22e4207dc041164603ec58f41378e7e1c3c3a0408580720b0400380131d723ffa022c79100021e4c01c8075008a0104008800701ca06543c48c2501a6063c730878a807300e470781370eb200e404280830fd62fdc3c68c1907f6053a09bc013026e001c0e8803909d60a9a0a7c195026e157c274871d029d04de3f58137067e1e3a09bc75905fe021403a8281026e09a460c476b88360df23acc79b0ed613b43ac478f9f42020c03a80410022001c3c7479b9c3200e23c7c19301be19ca3c6c04303c6300a3c0c48d16fd1cce1fe8c1e80731ccc3c080388f17325c65b83fd19751e06003801107b603940698b8e807340743c087b70f160bfc3c68c25081200e23c6c0430082004400380e50f82))))) (q (q (q (ReplayFast.packedGroup 6 0x5a224cc523093212fa532cc2d06b630ba530c7770535181661c86051885297e287851100aa0c0a52ecc031ffa2fda52dc1910aa1296619a881694af2fc45fa835b17dd25de608835b1825257e4aa8977089e257a526ce7f1e8a2e9a322c64503d1292e76b8be08f37183c526879b1496295c61a843b11b1292e5258a788f371e6c4694a57952228cc61a8a8a94a728144fb89e9186a27fa4e4c9c91191294644c843b133129362c9858d149710ec4654a2b8b82384c1348a2a94930f3c4d9831b0869233e21d88ce911b223421d89588ae3164c68e44a98b521bc437986c109510fa62b883e8948b14645b646838a4a3e12193c68304fa0c9c047498b8b82262a1a6c5c9069914b62dc852c948316e481649b3879e26cc0d14a2f8a322052515c1210376086a4f8c17513df033c07f48258b5a0c3637b864704d206ec0f440db98ea0c3441240d981ba036c24b40d18a2e40f2009c0d10882004c06c49df90a60f924d5c4410fe914b628c85fc869312442968349099123d64d588cc8c8323d48028ba514350c8e19183f288030b8432043d98b2e10021b0c56313dd06c60d481b0863b0c741ec40ed8092277a01dc03b01d90abe1578360854b0a9457f470d8b6e1c320d7c03d035d0bd621f82f48443013c11049ef8b7a2b520d8c00d036117fe29085fe93db146c79d479d98ba1e724f5c15b07c923d645987fd02fa23d24f2cb6d00263eaa36dc6db15252776196883a8847108c54b47698ed224ca3dfc7bf11a1262e0f7898b139310ec53549a7934e22124d5c437119d269e21d89368f771eec469498f91aa1104539498b8b7e0e3a088c1110869258e4c18a6e9107220c537492791b2110453b48c393ea110445648bf927210fc44248838882234241ac93308822212419c519127d20060bc8e12829f15fc0a747f3930e146451d47c19c8e12123dfc43b1511121e28c88d488af31ec243414f8b06115c623814e8f6f0b145e8454b88e239f42a5837c84e709cc0c882c1061d1ea6017803302890ba617485490d651e5619084430f7d05a62bf85830b12244405e80f9011205a43ca47a59d5212123d0c45909091e6e21d8a8a8f33096c5904795893207844e44793952a17047ca88d28f2340fc015478f88962fca3c6c5a110f2055436f459f8b420bac2cf478b8a521aca1e4cbf3079236ea3c4c25b1eaa08ca3bdcb5d06cd1dbe2c1842e8eb705543ad4769887a24e23acc2d301461d623adc773022230223acc7731e5e3f245bb43b985d60ba41dc47578b160f3c2c247439e5238e21dcc3b9077e023a3a0c2df05c2023a22fc11f08bd1cfe234816708691cf614e873795fa238a11bc233198a08da397c4d9156503960728a36823f047c1fa47259b5e1222391c58f086e11246cf4211879e0842384c16d011d1c1e7cf83af09851b7e1719045054611743bb80f9057200747e746cb8882301a361c2bf0d6f273c17186af8eee0a8a108c58b04211a360bc868188962f4a307c60f117902de05b8a2e8bcf011451f424f831e249a096c9e51b6d0116022859b025a179c17190451bb23b6c12782b50c820b8c2cd858b1b260f3c75d8da701f20a8c059829e8c8305ac0b388e305450ad6171859b0b16102c22e8d79018a0a8c5e488e2849f3ea44e642359f920a8a09ac58b0cbd049e16c82bb0b423e7c1b084c2810714ec28e8edb1cb215fc09a82b2808b020c096858b05760b640938045026e16847cf84c306c21dca022c2d9056a0aec2c585cb008a1d8412782351bf2031c08a8ba91891093e16c82bb08ba0d8c2f28e67061d049e0968bab0105045e2c58fa6810720c412786410106297c52d843f14b627cc02085a105c6049c76d851714c9020e320824f022e182c1278641010627b40bb86ae8107093c0ba8641025a168417190451db6110c35b868d0d020af404146b794ae2f4c52446af93da27ac5e9844320891a363408515030d1906127812d0c8210ec346808714a91a36096858b0cbe093c320843b010e29444c5858d0d19021e043868588ae3272320c12d049e162c320865f147a1a144f589790b261a360e1873c8d0b041c340c04102ea1aec38686f1058e35946e98dd914951906096824f0b1601044f78a5f149205d42c98d651c0e17d43788663019e0a2c32f820d131d04de2c582d5057e04da31dc2c71f7d093e45e812d0b16093a314c6bf0da61932132c2650bbd183e21d8a328c1722f421f8a34840f31646608207198d167e22e85e2824f1aec09344618b3609945d343d780620ce213fc2d9056a0aec3838460846b09fc11a42e7808a16843b98f9f172a117408a423584ee15442cf404588ae0112096c12d145d04fe2708a38825b04fc11a8a3716fa0104096804105ce03942fd892c800300041eb4609800218ea122c00104890f5600083d484cb0004132419b8002066a2fbc0011f75176e00086ca8bb300045c245af800237ca2b7c0010c1508860008220892f000424b456d80021e92139c00104e5157600085ae8aa30004640454d800226aa29bc0011455141600089dc89430004314449f80021a32230c00112c5117e0008e5087f7000471b427d800209f21f2c0011d810d2e0008eea862700047634305800235f213bc00104ed023e000808e8047000401142ff8002358a173c53b140e07dc2bf8e991b1a2d7c2ef4235827e) (q (ReplayFast.packedGroup 6 0x169c19885a5064216fc01e8027082e309201ec6f10cc601a45f4849500261bac28f833110de2e542338905144a025c294851304b60ab435880ed12862fec0bf86e5007a09340cf81d9108e05640ea402780d2046c07b811b01e6004c375833106662fa419085bf00ba1254293832f1986169c37b868700d2147c01187990226412422c8027015a155c2aa85d910be2ad2056c6eb0656149c28f847103f20aa4189829b0ac202f46d788c6804f11642218113162602b42d386ef0d421bc432a851f02fe1c3c2948251058e11c414d81eb03f203ac05e83111c7e10143718f110ac2024401f83990f3a0c5c23d8267004a085410b802703da0b2c0dc8dec83db27a41a388b4823703cc5f4801306421254375832f0666330c2d386f90c3e1bdc3688331033a261c08d8bbb03f6075c2388529099e267a08dc4950a4e147c01187990226412422c811a833b208c4c289f11151046e2218cc30b4e1bbc35080690a4e147c0bf870f040a14a416381f905360c4c07580bd0ac22fec2028daf0fca009445240f380261bac197833306420174034899701e603de0fd84710aae0802079c4950a4e265c66185a70de21954034851f00461e640899049150a110c28f817f0e1e14a41638471053607ac05e83111e22158423d8267004a08540dd888880bb125400986eb065e330c2d386f90c3e1bbc3508d670662147c5f483210b7e017400e83d30f3203cc07b811b0226412421a819d074e11a456184ae833b41240898069092a149c28f8459033a11c45b282090aae1554055847b1921046e3758be9172a2414358852912862f6449b40f797d2125400985270dd60cbc66185a70df2187c19085a50b7e03cc28f805d003a1e641e983310dde1a846b3806910de07b40899049086a110c10282a919520a6c08d80f7033908166b38471135214a416385d70615067600e879903f20aa465483130536158407580bd033a1c920f6c6eb17d22e5448286b10a5224745ec8914833b110c23d8405004a22f41a388d281e727dc079889d13e22062079c825126901765f48013092a149c375832f0666330c2d383210b4a1be430f80690a3e0cc443785890046037c0ce8bbb03f6144c238853d0aae15547bd83cf06da1d5c079846d052e0ae4263848502de0814103806908e215542ab80970a52004c3758331092a330c2d386f70d0e2fa428f886f06560d7477685f5048607b46428d371a6a33cc013838b00b907b666185a70df619f42788be9009607b4137864f15762eb40bf84510c8508164fb85f50ba2081456845d1913a27bc40c42078412081c64683fd192516fe28f81868833144c5cc847086432fa470c426d8b420af41718c6710f107be140898a81c3384446a401380260af42c48fdf002703842d280131cd6104c20c8b6d01c616e442a8b4e802703842d28419002616fc4c787bb131616b414086f10dee1bbc49386d50da2359c2958bc50642174437281d706e6110c16381ef08661604357401381c210645bd8b6d04da16b42dc82810de22424567801310f510662e08ff50a6a38443fa426d93ca2db42dd85b91b3a3eaa070cbe90b4a03842748163854e106461240e189d201a407082df05c20b8c16386eb1fde1254293851f17d21694153879902c61c7c358808f078232cc055852902de1b94776892a82c7147c2c4855708e20aa42e540e197d216943758d991fde038403484950a3e0a9c3cc829b1f0e2acc0ae8163082a024c1364ba9868e1d463a88bf081b3160c06c83f695fb160c488473b886a1cec218439f82aa31cc1cf416995fa05a41a648eb8fe62ea2185c9bf13c20c2c4c948c796e223ac46348339066243a5f4c52317a316247d3472983761ca252dc18914b52f362b08489199206460c885d8964341b459086ba9793033c40a4bb58dd62eae2ff803104712ea6020860b16d92e960b3808e8e4b157c1298724972b155c482411b882e046a11ac2351f992e4612d905883df37fc3778d670b1e2dec0f7898f0f763ee42174b8d878e22221aec9ff13ee0d744f4490589a2147c2338561149e3dea475c8eb120a0d761a3835c9577236455d8a0502ea212a55dcabb1409119e2aa846709a12e2e28d890e970b155440b46e38b261b8a23bc04f14ba2b2c23b45e58f9e2f82243c48711310e8e1d183a10bc91d465ff81e31825046e0cb8d2d19d232446a98d4f19b6046c262875096fb08546f282f08c5318a481847db8fb604525bbc43d13290c9e292832696d714747b04b6991ae10ec547497792ee305a57dc8a7087e2742533cafb14cd1e563ca900a8a97168414f8e250bc5032e2a5831b1cf901be065806f16d52d9e808848486db3c34788836d082d27262ff802d047107be70381ef1391298653082b296cb1764287480f901e2a8a50ec51b1131206e2b28d80824b05d409247ef903610fc3f748f98a36266a416ca1d105a05f447c486b90d632ca580c5b70b762c0245cc51b12f520b64168a1d11712d8e04481fd0562059415b486f9e3e3974286480390de200a5aec0ab011d2d6e7e28e5a96a716dc8274b5194de146c4ca4107820e28da5a3c51b108528760bb8175143921be437817910592c8621d8b1b887e2a1a281c503056d2bfe82b843095fb148c25f4af9897613ba56ac3f101c129965328c2a952b3c7c7e384d08677007c19d44938926) (ReplayFast.packedGroup 6 0x381c2c98934804f2ab42d08a81004e35920a7c0d10b16020c00981d9037207b428381ef0b42053c8368b6d0cbe29420f7ca0511b22a144258d650df2187c4f841b983b203440f7824d0a0e06e42d0814f01ab265c2c980d483df004c12682c283b303442c5801303b207b4283813516f6180448741ed8cbe136a0eccdff0df2187c068808303b209340f68507102a2f240ba80fe83db141c4bd41d9849a0a52068c1ed1cd60764068824b11a907660ec809718a107660f68e6b03b107b62d2823903da07bc49341ed847207b42d282cb11b2235414085b90a2e0e3a165c2cb03a60ffc06b89328597145c125ca730d962a0211cc1ed0472170412542399bfe1bc434b866316f6145c53982db11a907b60f68507017209ba0f6c01303b202e416182950a0e0ffc06b8994817308e42ff8f0315ee02e40f6800b02ca045450f845506f21dba161c097101d076604180130b1e2dec6ff851b0df619f416182cb05ce076408d42e795ee13ec05c42db81ae0a2c2538f04859727d406b863312410b0e04188ad11322bdc05c82c70df9053e2c583cf029e1612157c4a90aca158c7b340d58a0e294406a8998852b141c44c427f935620ea139c9dd106109be4ca8441113109761fa811f0f960fca127c5990691088621b88ce841f0ab4157420980e609ca103c5c1041d049e093877283e31684361401584ae00520f6c0a1044105a62f7851b1f65020e0b48083033b1c1c261827f1f3d05ee0e98507121d020e0b480830e72285c16c81f10d4a0d8c1f28547074620e2041c17b033a05a400982bb05b2020c26d81d3117e141c4898e9d123106760b4801302f63e7c26185a10b4a0aec7978773055e162c0718fb308262d320bdc16905b237641734169840e05a44a180131546314c0e94169849e05ec1048525033a09ec6ff86ef1ace1bc4360858f02d204dc05c825d03da2a34480893684bb1b0412e88411c062a1a12ecac112022522127c20902f614940ce827b1bfe1bbc6b3801302d204dc12781ed1511093e2c78abf15d6380c436424d83ee17fc5d589c900163c343ed8f02841308240bd8739142e07c416987730d4a361c4f5420982f61ce41048a168497074c41a8b7a841309ec29281f105a61dcc3528c0502b60f940058c45022a197c22a857d085d081e0bd827b0171081677f846883db06145628722833b1ce413d82c1049e0b1c12e82db0e1e0c9c22183bb0c1905ee009817b033a203c28381d3123906d61b0881b1c0d06760bd8013036a02ec2c5890f057606740e941b582f6004c05d81b50c02074c0098b510a6a20520eccb510c66035c44c417b802605ec551406b9f2e09045d98d6b00d63c343e0417b802605ec2d181ed002608142c582c31b7a07620f6c99d0b4637fc37886ab0cc6163c2db81ed040e381c3df87571e5e1dcc089849b0eb5081e2d185c109b6046c24d814906e630042ba87570ee62c1c54441ed83da24ea0eccf2f0ee6043472a417b80262674103817b0412076409b417b802626741038dff0de2198c2c785b70412092c0bd8e07081224ec3df81bb0c21092e08d88d103760a2c10bc0cf1085082600981d4840f004c49d81ed040b08145bd85f912c508162e08b510a6a210a0f6cdff0de2198c2c785b71106381c5a888d103763c1a0ecc18f0e3907562d284ee8373141c4d241b5927602ec487419d9b7a136a0bdcc9b0d7505a60878bfd08861c3c163817a82a33ecc0e185ee82372e2c49d4111968e205207bca890a362662079c2bf0c79032e15f88788027137400940ad9b16182204bc5a10495004e6ba801280cf127c189815080bb387c712848280471abc15940138046025c00985a509d202b40338417079e3c44791811f03aa037a011c5ad0df619f437c86b9012e008c2d08be90b4a02b4013851900ba0a9c136405d81da017444c40ad8046025c5f485a505d2168417186df054e1cda04bc0230b42004c2c485270dd6125419985850eae0bfc0fd80ca80cf41b42d68b6d015a1bc202ec3c91f59009e37d867d0df21ae454b8a0107922352011c01309d2169402e8023150a009c1958a9b155228fc1a389ad01e62a42013ccc3150a2aa451f834700cd008e009805d1986169c37b86d109d2148c0138be90b12169432f81871d66025c0118a23155a1e6c7034023804e004c19787910666148c0c385890cbe017466185a70df2187c5f48f73079e26cc0ea8c9d02220ab424b802308aa06d43ab81df05320a547d7854f10d636bc0ce80df162a21ec3948812812f0a9c0b4405d96322fa401384e9012e0172079c4171e45025e2bf85890b4a03cc1948777012d03ce66185a70dde1a8437b86d101e607645bd40f38fe6046c07b405d97d2009c2748cc30b4e1bdc36886f101e616dc37d867d0caa06e447581ed16f6108c45f8793186a01744cb41ed9f5a20cc08d89a1100223520dcc01309d2148c25f833317d2009c66185a70dee1b4437786f101e61bec33e86a10caa16942a982a703722dec0ec83cf14923bd40ea877701be0fd423d8b15102a1fd4515880a83b31e6c07b860e83ab044c52441b98b4e1bdc36887f3023624fc41289a0823714644cb8c35133d03de5528a8d0cea2a02079ccc314a62802076cae312f502b659088f4812f0a9c57e4027976a009a02eca2b119500f624a851f0831009e00986eb1986))) (q (q (ReplayFast.packedGroup 6 0xfc4153842b027a00942ff8c1e8aa7155c23885531c35109e558852309ce1254129855f0aae281c6d78725090a109c03684148c671254291837d1ef603342a984be85af0b5c3a346258d622502309c00b003e28b40944611954e25541a3892e8ba31d0415c442d885a25bc0dd89da869f0d3c2e8460d82760b240bc8156856f171c15b4603852e0d9a098c92f0e1e24c205fc1791dda16b41638c650df100b601680bf0262037a2ffc8e9068e23122fcc5f9068e20dc0ba89f28bf321840ba8a0e87f7293c55983fa8beb321c61445db86ca37722e8c81d037620422aec16711f617642684533875e17744dd450b8e7e118a1c2c41b0709030e0618e208183038c06f80c107e512a630d80fe861719e40de427184e21da40dd8271061614cc3b486dd1cd6170415f810f08060adc16381eb09510c2e36e85f91cd509c6735850b06162b6c36e8fa508061b5c163870f08863bec13886e88a7b043c7814533959227ea298c16b1aad142e1858f191cd5140632481e883e3007c3c28f0d06f9055644380cf1019032e17185a1019607c476d815484e309c431f43e98d3a0fa2237c61309dd0ed606983b51e390e9652c8044873713a426e854f070f1fcc70242ff854e32e2167c9410376268a166c3a10e1107be0068ea08317106c231414b8ac21574187411784a20e6c32885cf0ce104262ff8f2f0a7a1424285850117d207345d7851d03f207ec0f586250ee60b4c15d814309e20bb42fc8109022e062c1c3871f074a0e9c1ce82670106183458085e5141a1744166814b1a56349c0f78ce4859b337c6898d0f03df11bc4e881ef1609052e12882ff0dc219b416682cf0296338a17fc2510a6614c42e784c11a420bfc2628cf08ba33d445aa8fa68317176c0c5808e8a7b18943b982d30bfe04242e8853d0bb209dc61e45d185763cbc0fd814905fe0b4c2fa851d0a1a15fc2e845ff857614045f481cd0a3a050c0c380e3010612f42f28b888beb0b4c15d8a608bcb246c4b681bb13b1175e04189408b7f198c34b85be85b7110416d45d1857615da2dfc2870aea240a2bbcb910045078e5b98b7903c62dd22b1c4e709d2158c2b2c0131479158e27484e7147a12d425d81b709d2140c6ba84dd0a46153c3788663163203343c8828b0746032407a8f0d00e9153e2d48dff0b22298a1d4c2a7034d03d6066856b06fa153c1d4807b011a148c2c480f50ac1153e2918d7505363f242a782b28aa7155c10e84708a9f01ec04682bb19a9152e2ce82a68a07140c2d08eda8a6b29744a045038b1200ac1d3865f1579098e13184d501650ece30186930765055e0ab87c5037625fa0bdc2d50a06129426d817a8a07162c27ec2bf1b7910766108c27083a2f0a27dc6530c99133e0e18e8e898f08740e644af8b4211aa1d9c35b076512a61348b7c894f09ac514449f9b161f8222bce7f06aa051c22b446994ba179219dc00b06750de61bc892888ab2d8c08a84fc88a3325468f820b1a81095e12b8db6887700fc60f42498b020922211c5090a9d04760a383551e8a2b62037c06f00b60d6c08e8cd3023a31a46504419938a1c0c6db42ff84b62714158411b8892046a0e4c58303920bfa1ccc5a10b1212cc1cc44099566293c23541b18a461d240d881e087cb16742bb43c9879e162c5ee8b0c81b312cc06c43a383521e621ccc3ed0b0909b643e826c871f259421f88928717070c841437992460cb448f436d837e0db21b9c9cb1bc23d5414f808901f10db60e1891886c716742c3877b05350d762db903a869f070c0df880686932d8446f4331803a152a190c8a7019e2082152c0071b4e03e20a1c2d3054a1dca06ec0dd02860fda124c58304910c4628d8310862f0f1c34f431183863602185cb77133509362d0824c85cf0b8c57b42cb95060d1c55342c3879e2bfa110c8f504422c6a157c5a105c61cf214ac0890116153a126c2e30539092e0108c6a8477043c2818f688473129410bc1cd010506262248189084107be28d81c31add07b6434875315ad07660df88908373223421f8dca8323064421b843b114106464e0843f113d062608c8f14829f2e1c41e411b8896239a06ac189032102e67968c550d7d021e1fb803300af38bc06f40278106004c01389fd11a2021c54981791936015c5518a7d17a63bb42218bce80af020c009802713fa23440438a931936163c5bd904b0a2a015c4ce82691275021e01380130172220c3df8087004e004c05c88830f7e020c2d2858f1bfe1bbc6b380d5029e2a7a06ac0b90026009c04189fd11a237fc37d867d0de21954173899d145624ea05cc013004e234405c821707fd02e6009802711a202e408d858b03d902e628a8013004e02e455188d10236061c15e80d48237384453740b98026009c4688b7b1bfe1bc43318a7d0d9629bc2c581ed017226740dc828b0376046a0dcc013042d053e1a7900b1b722a7416385a3054e1cf2043c087154503562e682c281a322b482f89f4804f03440a7802703a6035445f81d3055e0ffc19580c91e1a41b40dc40d5829e141c01380d1049a0a544cd843f055e0ffc19580c91e1a0352013c14f0106004c28a851703b2136c54b8a0111aa009c02bc179057a163c6ff88e520961bc416382670c563f3411d810100ad0766068851b0b82020c0a78013049a0b0c14a88b911f205e434089968373) (ReplayFast.packedGroup 6 0x13743088399052e35d4533806f03760c8204dcf1714e9020658c84e717d20204221809b140603d42ee8a8f00222a0c6c185230b120f2c4a089a3059e09a43448b6911ae04c414580cf109104c633386610cb21aa410a842103d6401a07ac74d013700440408d8317d2026c2218523081235d45b484dd12822a9c04f80b5052a158423c8d45140609a45a989e6816b38cc71a85608103004429184dd17d202d4204808101ea1582040c011016a391c0098081077638d404481671db2174205ac01117d2137400985a50102148c22d845d016e0ba40478f5502623f0c05a8560826328b422640f5852a38ca040c08100fa0144235876109d2139c26e800900322c6456381cb01a9026e04d808100fa192c23540d580fe00640f0801b0102361400987e70f9a1db45d4879e813704a429480d5016a2fa4273852301ea137455384e9002241dc0178e7f0262122404d84c517f61d2412a83990361026e294852309ba2a9c01780110b1211b46a68ce71a960e245018689009a026c55587b511ae14bc0b88c32826303545f48b19081104a65f48e9a81eb157c06a40b589d2004c2918589016a089c2e540b5816a293c55984af170611aa05ac4dd0026376c1d580f5002612ec2af85890a46368c0088e9f016903d622d845d04ed03562c4865f0a52148c2b080b70776390429485231966139c2b0847907761374008808f059a059c15c80691db2119a05bc45d05d20c4a017c52317a200ba05ac1a70fe6183c5bd8a3e805f00bc23f84e701e900f6461826f1c2620d2017c03d0a4602d42b08e4d09ce00bc153824c805f148c05a856109ba00ba059cd7509d202ca05ac03d1e36089c6ba8796816702dc1cd8a3c807b139c01e40ab8b2a313204fc5950b322ba201ec09f007a35d458c8796813f00f41838f1a80df2b84685403d97d2148c2c486890a4600f42b083bb196613744298193048a057c0ae82a7053601a612d82b8807b004c29185890d1213740178549054e00f424c81e10c4900f626e802f007a0a9c03b806908f63092034c4e910ae0e6420a403d89ba00bc2cf8192805f00442918d7510d60a540c94011892a149c05a871f002201a4017803d00de027c58b87a116b9027e0088069007a0f040378bdd09ce35d4019802f001e002c2748527082a120c2ae8e2516e219cc3fa406f80d2004401e8bdd0b1236f40668d75006601bc2aa847f08fa11c41548b0b0d222e6a037c069002200f45ee852309ce02d427485270ac2035420a80f4807b148c24a801100d2139c06680b509ba0e8c1c1800f001613a438f852706fa13442aa803d1cbe03542408415054e388404f829a807b12540088069006e003c05a871f06fa13442aa83830166033426e8033005e06dc27483550a4e02ac2ec82d7090a155405585291aea149c221855d060a05fc037803d132501be4bb813900de299417788ba816712540088069006e139c05a84dd005e13a438f83550a4e02cc09485550156176416b83a9147904a6059801109ce01a46ba8033005e16242388dbd11ae0ab45b840cd8b120dfc29d84d10a060aa46de40b3802201a401b803309ce35d4059847f07f212f45cd40b38a46125403484e7016a13a426e871f06aa149c2b080d505f628f2034c01109ce003405a84e909ba12542918013097e1e6419984150a6900f6496854f0dee191c4f4826903d100461c1801109ce13a424a8523007a158c2898e1b0ac900f61c184e7016a00f46ba80690a46158400884950e3e13a429380b30c2620240668415090103365b583050156396c06a807505fd02ce16384e7016a2dac6ba80690a46158424a8b1709ba1c7c27485270b12027c221816d060a11ac05583cf1cb6035479182a7026212ec30186b0813f148c0c380b5092a1c7c15482ab1cfa068c50c403d8706004424a85230aaa11c42688e1b0ac6033409482a9030d00460fc809f08f2004405a84e909ba125438f835509ce2fa417d401189ce02d40fc809f08f235d4291856108f6137424a8527002612fc0088b1900d202ac2ec8459007a096c312401189ce02d426e8013154e125429184bf03f2027c23c8d75162e11ec274871f06aa149c2c4841515aa0cbc1f680b31d36004403480ab0aba2dc4061c8930bfe1d4204fc1f909ce02d427484dd092a1c7c1aa85270a46094c2aa8d75090a035420a82fb002612fc04f83ed066e10c421780c30a120a9c1188c2704022eb439989bc866f125429184bf002614ec26e803d04b60a9c61386b112bd0bee25d83a884a716246de80b5092a1c7c291847109a2158412985891b7a11c417d82231c350bee4db84950b1236f42388129055a068a0fcc337016a125438f85270b1236f421381050902155423881f9048a0bec4db843103460f540d5812885f7155426882fb08e107e621384810aaa07e42384427866e139c05a85270a4611f45e680f4866f02d426e84890aaa11c412d83c10906139c24a871f0a4e148c19b8459011e1eb421384bb08cf004c29a4427892a386c25f43378aaa134423885891b7a0bee24a852304a7119c1be84bf0446033207ac2a7184902d62748253156209ec29385230b1213742af8557016a0bec3d280f5074e116413b4253956235fc24a852304a6109c27384dd0abe155c2388f4f0aa6004c25f8aa706360cdc0c3821f1b5e293c39284850c66)) (q (ReplayFast.packedGroup 6 0x11c02587af005231e463f8c5b04b631dc0158c83098a31f42768f1e80571424107802a805309dc0e6829504a60124026804b0536090466b8cf7005a00a412d820319de1cac12b8618848309dc12a829504820a6214dc4ed0f710a66023804b17da3c7c52b8731146e033c32b429789ce1ee214ac2550e8909de4ae87b884cb094c3c1425584aa1ee212cc59d0aed095e05083fa84ab0afc2c3825484a7094c3dc42558c0e172a129c6071d89091e0be8f14848b074c48b423f86820e5211dc3cf1f0100260048c6084631ab40e8422d8a1e318c289422b905a200a113c28d1849086e5a585ca842b0b241a78177027508261b28e7a823f10a408f8fe507e908067bf902883f306ec4ce412f897204ba0f1c17701fd06060df81808397139c19a41038962040a0e3cbb9189e0ff462041b1869236120d0c55f0461061600081cc830306ec4dc40ad8b420af44e782e310f241140b380ad0bc1046e11081811bfe1bc408d818516f614643a141858e4227020c0ca2310c62914573411b8236112c2248e570a5a2b5a0b8c25904ad057e19683b4825f14940e64029805204bc63d4155891a0c42012c155004a145c2788a2f004e210c39a87f5038e37fc0d986ef1076359c0e48f21108a14ac80581850886327441f4155804a145c0aa4025a0ba10f421b802502be37fc3778d6708da17340b8810f08060b1c17082c30baa21320b8c17b109d057e704815f02e220746ba8e0902be05c423685b90fde1aea0b8c5b91086004c0db87b70fea10fc2f9415f8a5a1fd45db81559aea210a012c58f0b7200920a6c30b05e1030606083f8828f257440a41398b0e189a098c1bf05162dfc1f486688253034c0aa41219f660d641968273019e2322089c6b11015037e01a8b6101be2c24259848e80cf138408989a700ce250c276893d126e24b449a83cb089e372435186a700021c6449d900b176e24fc3aa890e80cf1d7c205859b04ca117417480668227102c1e78121094a044c276825c8227044c1e7840b1e46043c39d4121800224ea089c9cd057e08ea07ad06701e900a60ad802881eb146c26740d58afe035205ec5930301017605e805c81c3014c23b40d98b421b7a06ac57b15f9031e1628326818701dc10440b382121d6204fc43f04160834095409b819e10fc0d040818aaa127c2ef407f9aca28c2037c2711c2229b2011d05b004501ae27b8f0c808706dc013403d837e09a45db8644805f2e4c1f34029825e277a012cf950fe9004615382ae800b0af46c84001805e000427384e9000a010c0128414800b001427384e9147a001427384dd059600142738aaf002200142738aab0b12197c26e800509ce2a9c04f84910a56132436887170d9a1b5400080290022360c3ca4029800200142738583079e00a429184bf00222c646ba8d83065632641e2904d013500a600083cf1aea16241158029045a26c2014c00109ce13a41e78415005e00142738d75090610a45b888d6800b35d42c4865f09ba00a400285b9002216940008be9050202cc0358cc3002613742dc81b70b4e1bc437b86fb0caa1b4433e803d124e1aea01ec5b91c0e20d413788c3007a1eec134821b186a0484465406b802200a400285191fea016e0d988988053004c0008bdd079e004401483f716c2037c08989b2805312ec0094025800200443424005800200440028685000200141e78013036e137425d8cc30db20fda002c011002606dc2c4898f0cbe3b8c0708ff480030204017848309d2139c20a84dd09ce13a4040802f0022148c2c48485028e0ec42aa855f0002061c0028c1f004a01bc1fb80290b021ddc1538b6708de3624035805b00fe2a9c462890711e6242c6ad88e880ff330c2d388bd0dee1a1c1af406f8976004c036c751128100a603783f6804b001426e8081005e121427481470002157c27380d50ea2175c15340058a461374040802f090a13a40a380010906157c2aa80110702139c2c4825b047e35d400283f1174203d46468d4b0876339c6a88d351a7635241c9814d00510016273802f010213746ba8523090a13a40008187090604a40028013097600941fb4005828e1624002834d109212cc1f68b1505321612002c4bb1eaa38b41fb8089018e016c46b400189ce04c4017808109ba01b400280011986004c0db85a70de2198c30a80258b020f4c1b9400189ce00bc04084dd000235d42918485030e00142748aa70bfe212403f8b15069a1ddc716802480ff148c2c48493097e3f040d4865f039501b62d08b6680030014040802f090a157c26e84e9028e139c2918589000200240368013097e2a9c30880d901862e5c7d385f880db000427385230b1212d403680f5049100060028081005e12141e083bb09ce148c2c480010272006400b807d00fe38fc0c3903307ee0924037c06f048d04e600080050b1204a42828d7501be197c51641318a46162407acfa7054d035627385230b120a9c6ba8e2b1b1228b2000c005010200bc242855f09ba139c27485230026035424c84bf0c22125c000857f0d6202f40c382a300df0be41534005810200bc242855f09ba13a427384bb0666004c55386111e361d8c0378b971aea235c2fc800503c501be1998081005e121426e84e909ce12ec0098aa71e361d8c2af848307e20fb425985550b12096c1188cab171e161461484e70976) (ReplayFast.packedGroup 6 0x2c6451b40e5947a04842d686f1094a010407286bb04e204dc3054121947a04840c281090b5a1bcc020819b0bda069408381990329069608388bd146a28f42d686fb0a3a07dc17a89e8833728f451b86011259061651e8121008a06142d686ef1ace261c2f38a3515ee066429e82c7147231bc5194045946e011441841858b5a1bc45db8a36824328f42d686fb0cfa04840008d75125a22f451a8be9100227a2090c0cd1aea000451e8b19131a264c44b843f17d225e43468a30817f038c6818121196101be0c282710b5a1bc4331869700de02fc0cd80d705b60ffa0cdc185015a01bc04b8271034a16e40ec819a834b0614056806f012e16b437882710d76145c46a40bf80de025c2d686f1015a061413880bf14822382037c06f03432c64040406f812e16b437880ad030a09c403740bf804606142d080bf14d901be03788ff0b72415435d406f804606142d0806f036602fe05f89f4833b16b437882710d76066e2de8ee2815b025c0cd8185058a29ec056419b814606160c285ad0de2066c174859f0b4231c400082c5018e0cfc34184d90696023c3d4806109f1066e0ce86c100020a0404b84db033641b435d419b8c62260c0cd9030833b00041408b51033a1aec2dd8a6a833b258c5db8994830b009c0c2864b0a4a0ba42d08c710b3e0a0413e808f196615040138f5505c608d20cdc96308722e1a0c8cc3b08e503c6258808280470b6407882bb0b4206442f081091e5e1adc01181f51c7906462d0819a830f09c45cf416584be3114211406d85aa01b20b1c1c30321049e17485a1011e15bc3838a4e8103000406685890146049c03684e90002139c0b1406d89d2061c27385a117d20334291800109ba0474036819d079202042b08165082e2e120b2c165139a08820cec52300da139c00084bf0b063e0a036c0cd17d22b3429184dd023a139c0c385a100022be40098aa7033a06847cb8eaf0dce01b46c582270bc5068626e8523023a2be40098a3d154e268c541834708a101b60098a3d00da26f44aa8289141d01b61a3806c833b139c0008416830f16845f480cd0a4600042ab8acd149e2acc2f085df08ca0f3c0c382ab0869059651880410fe63e2451e414b8b2610120a4c5a302121dcc169839f1e5d01d6168866f00e900ee0e68026805300a401d410b805206ba04cc029013101fe014867e80eb00a46fe404585ca0684022858b1b7a0524378807e808b042c28380451bfe1bc40ce902701a601d44c4829102122012022c4a5008a291c06983448293409c06782bf1179042e08584a503a9042e0db84a50342147402c81490a7206ac12581cd03a2088c0f9821d00662bbc2b08cb30ad616bc2e584590afa042c218807502ca052c3ff41a19ea606763609031176e409c4c880d3057a2bbc5214195800213ba0c8c51b0b8501360c885b3009a2e1c25281cd17d506460268b87094a05de0e68bf6827304e40bb8175142104e6413817910c902de0b281671701014e2d981a6809b014c2e68139009a00b425284e106b229342d981350749014e2e6802d094a0d6402980718aaa2e9a029c49f016e014c0278f65034101366bc804d0aaa36dc5d3816d11ed013603884e105d60132038c587032214ec5b58ba700e2087c6de4191894a06442e6802d06b2129419a84e1149a29e45358fd9151506462e6802d09c20d642cd8d790b0e102c16a82a5149a065c0d383590f0a037c08a8b8f162a2f5c5e181190ff5053e2d98c4081870a2c2e086670d8a411a016ca91005a030c022812389da2a3a061c4e909ce2952016c0c317d200b40ce8a890b420b741748baf17aa048c160827b046a14943c441238a0e064448a901b138d030e0618a3309d2025c26d814f1511030e2d282a704d901362cd833108320a72025c0d30b7d01261d08ba4805b167c26182dd1f3e1c1c2d082bb1e5e04242b3860901861e32015caf703ee0b1c17a871a805300a401686f10b5216443d784dd005600a401686f10b52164c28387c6805700a401686f10b52164c3ba802b05ce00a401686f11bfe16a42c987d0808f12ec035402d805a1aac331865500920134023804b0406069409181b705160a1406485751e1a1dc410c81950f4d048e10180290caa011c0258122834b080c0148655008e012c0d281238026048c3d541a5865606dc0d284bb0f55080e015802d057a14840c3402d805a1e8a0cac5c1084900b6016804d00921aac761862b0056011c3d38c370a7a1d12016c195005a1dc40db86550406011c025821304d21d720cac7ab0caa011c02581238c2e1dc2015c7b3005600a45d88f0e805700a4101812300561fa46ff86f10c561f8c00087df1d9a35d43a7412380522ec401581230f5e13743d54123809a012c60a87bc80570b8c107887d0f5e00ac37886d50052080c2d0800120821acc2008529032a048c3a780bf0fbd048e026804b0245083e43e87af00561bc436a804d00961f8c24882e30f1613fa101c78317d2080c026804702123cbc11281cd04961e445a186268407020c0144123892213fa016c013005100ae2d6802984ca00a414a827700561de476681790c5a18744f7872c805700a413b872d005209dc000877d052a01240238175019e048c31686650bd60a2a014c7b909ce00a40e181bb0ec900a63dc829709c209dc0e687b90b3a161c12a8049009a)))) (q (q (q (ReplayFast.packedGroup 6 0x18ac2fe867b01363c2c10382f30202398c4e140bd810a02cc273804d11da2bac43380cf03c6188435e86b52089021604280b3804a27e2042ca87151e0214059803f152216b43778d67017a23b4283889f15ee3c9c47340bd8b5a1bec33e86f90d7210fc0bc8dbb058e2bdc7848ad30a0e26d2059c085019a2a446ff86f90d72088446681791e1229e2042c0b3119a2a3425285ad0de214b404240b3807e02cc2e0843f017902ce51185ad0de21aec54880b30a2e23c40bc8e39032102ce2d686f90d7223b40bc8f0915a500960128a87016613c404a8143151e009c15d8f2f035628b422a40b3812a050c54780231522000408489c701762bca04ac0030c4d00960118a91004a112c53c4025804a050c54785ad0df21ae40118a910e1e05fc16385290d4a20e40b783b108e900962368143151e16b437c86b90dde359c0118a910212046c0598095004a402c5f188ee817b23b40e981b8816b06fc0af409591e207b457640058a2e0012042c99900ff2c645444049943a234201fc06f012e0b8c82086b30b4210042a38027007e1194001865f042100fe1718dd905d2025c7aa80d8800715e4001803f009215542f04049820e000a01fc03f01e2000c1de83e307420ee45614003800600fc07285c50afa1584024843500fe17740b68e3280ff01fc07285c7061e1faa03fc57d0006012421a803f01ca17142b083af01e201fc05e85890b0e162c0b08d7b1cbe11ec2ee837108a6296c04240498b0e162c02480950502104c59e409581ca17142b080f10006138c0b282b6810b394c226404980aa00fc07285c50ac215e403f80491c8e38cc0b583050545012601f80e50b8a158400185c70bba0aca001c03f000610ac1d3816701e203942e28b5f016a0ef45b5865c8007012401f816700a202f407883590af6171459b8b3907220c5400184f10a1a176404883bf06ee2cea001c07f03d603c4271803f01ca16242c585c500060cac1b585610a520ebc721806f012a17c404240958b12161c4b98c0d12d9000e0788587017a01fc2718359007e162c59a8095010a000c5a083af1c8601bc4a0409581e202f459b80e5165e162470e81cd163a07fc04a8eb107662cec1b78b3c809300fc078857b09c6171c2e28513009214cc1584049807e059c02880f101ca17142b083bf00922f2c07880e50b8a15841de8d57007d041e07883bd007e0e842e3820480ff03c403f83bd077e00fc072857b0af2171c2e2811909c6096c287810704660f8c093808902da17840904127824e355a090c0f100fe0ef401f83a10afa07840108a290a1504662aa807f81e200fc22180e50b8e17142b084e31c9a14a412d8233165216242c3858b0bca01bc03f40bd81e20da459e407f82fe10b201fc03f0b0e162c5e08b3c807f03940788359017a161c2c58b2f16762cfc5918b3d02320e341b48b37007e104c3bb8b3108da2c9414783b702a62ccc347824300fd03c62c3858b01e102f607285c50ac202f47268121027e161c541413f81d614a42c5806f027e1b94542413f8af23fca090c0e50b8a15842c480bd049604840a08b3e82430eb473b40bd81ca17142b085290b12171c2c3858b024202f404284d504b60d5c119813f0bca01bc216817f02830ff459b413f96b20ff45ab40bd8b0e25042c480eb017a161c27780270b1601bc07285c50ac214a409f8939161e250a09fc587090212140c78369054e1fe205ec0e50b8a158429485890b0e162c29c85410a86138c2a284d5008202f43b3896d129625bc58781b312c217dc44740bd8b0e162c05e894d0eda25cc18b8271088217dc44940bd8af2162c15182c70dca253c05e8974824303942e285610b12161c2c581210a72150427184d5008202144a88955128a254c4ab832d0305048649a80e50b8a171c042825b04662ca42c481808233039404e8b2e810b04640428b2882330394597410781ca16242e385c50352041a001cb35166e2ca40018b2a820f08dc0e640f1882a2cf2072c0e50b8e2b7a072c5890af2171c2c3858b0b8a039408380e302320484184830104360a7c25e80f101f10466052872f0325041e07287eb0b0e162c184813e81cb039408c8b2901ca161c2c481070232161c5988083054d04662e3858b04520502072c1850b16038c2c485790b0e2cc415382ed05fa0a8c3bb8b1f164e2ccc59281190efe2cb40728b2909b204ea0c2c58b01c6161c0c284bd163d06160eb858b01c6099c2d686f70c8e079c4058129163d04fe0c7868a8243022c044857906120c04460829e820f13642f240e58b12131a022c51b0715010602284e1008228e2031c5b319b9010603182bd0081018e02280631cdd010602284e701ca28dc020892d020e17ea086c5c1208e06fc7fd40e581ca01142c3865f130d0396496804509ce28dc0de86c90cb619f40318ec51cde0afc072803d1155039603180451d8a28ac4f440638b92011403184a50bce03944f480450a3a28ec086852b027d04362e4851d147604344c381c3125a09a40908569189a0b1c15881eb09f627b2090c2690b9214544178285058e199c50582b0821b1724311804481cb050c02240639a2e28da030c06100c62bdc3a08f03143e04341814045947a0394022800101cb039451b81210f6e182c0c2412182420614051860a830b28f4090818500820e1c2d6418581ca) (ReplayFast.packedGroup 6 0x6dc2d686f10df2198c35586b90366400c14289330aea01ac0c4802480d7017c00981b70192376c1e7887f00d501c6274804080b7016c02fc02d1275016e0008938805b02f411c802c80af10bc012404983460092016c02d0a0e012402b85c10489015e1388437087e009444c8fa504750126252850700ae016c02f85ad0df21ae401f8049134a04443a9899680bf00b4283899a80b700b4283899b00ae1294088805700b600942d686fb0cfa1be435c861f11723be47df86f502fa091c04e8243032203f40ac844700e9016e01684a5080623e445c863b0221015e01685ad0de2141c5bd86bb036a16ec0db8025004e3e94201882313a618ec4c2402d805a0afc056805e805b016c03883cf094a009c5ee802d00ae18d2038c0250b76141c2d686f10cc612940138a51036e1aec1458111019e0122029c6ef0d42359c37886ab17b2113c02982511ba1016e2d686f1176e009c0db8361094a09bc02d8b5116d9014e1e583d91b9208fc20f401f804a2bd4431401b803609e4095401b8b82081c785862d0c5e199433d828b013e0bda007c079081a010403880e100a601e42058115081a39ec7eb800f0042117422d8e831cfe006c23d80bd0b66137c26b8b15039e044a00dc0e1022a01c403c840d0082014c00f801b1cf5007e0b8811508ba116c04780a101c201e423d8071081a010420580531cf6007c7eb80b7027a01e42058115081a0384038804100a639ec7eb8e7f017a16cc26f8b8f039a02fa08ac079081a102c0e58079174e01c420680410b66134c0d340bf82a202fa070c079081a102c0e5407180e201e2062c4b300d901e6070859f0b3601e406280f9000e002c00f84b3067901e608a82e31b6e2e046bc807909aa046412d8429057101e61718db70aae01e40948a5c822b01e41718db70b3e04a40968557031a29746db907909aa0452096c2e3025901e61718db71af20384140859b101601e4339831d02320a8a03cc4e705c636dc07084ed027201e40c68db717020384270853b056a0cd209cc59f0c72154208ac41903be3eba070c4ed008204a46bc859b0b3e0ba42708c71149a04945c2855f078236dc047828d01c102de14080b7115e0452094c0bd1ce9049e09487ec824b205c1b8804080e311e4038412381062c2207ac1c301e9048620180248007000c14841198006098a083c0031b510406001824881ff000c25340f7800636b2078c00305490396001836681b3000c13540bb80062e7200ac0030029001e0018006816b000c0b940b380060cfa058c003122102b60018dbc8137000c34440918006375a043c0031d550216001822e8107000c385407f800606b2036c0030b09011600185ca808715542b584d0805b0f3c0138701010d00a60d38040804b00a40a1802500da01040148925104e0114021802d004a01b40208a15005228241a385b3188201361a985db0645011605a89f4808700940368041104e00b450a8029008628441f289f51412034c1a38b8f1fae0d4c60f4043804a00a40218a91009a02ca021c46d0b9a346c2318c26805b13840144025805a20fc012846d0106010c2db80450a36021423685b704e241844a34025805a01fc01484e1107e010c041851b038600a404880250136057c06c409b956e06f44a340258006009435f86c91ace1b4c335828b01a62adc15f8d911b7a2ae2048c0290106070c25281ff081605da03fc083107e010c2db851b038601fc5368085826e009203fc3db01a6061a036c4ed0051010e0148a91009a00b603f8a88805300945478043152200b4056806d05aa026c2c880850fa6270c2d682e90de21bdc37786f30cc61b44350809701ee2bcc83e85ed09221b6c2cf80b108b6219c5698443011e0d1c2b88dc9049e0f3404884cd204a052c297819f050a0704014409b804a010c5488a8f015a05ec012804315222a3c056806d10fa2bc2042c02500862a44547817b0159010e547808301762a3c042808303fe13c4021802501460004509882512b5020e0418998810b02140018173004902160128d7515e6000c27e80248107000c19f80248087042454780430b5a1bc43608083036e40c45464043808601fe6ba802480872a3c03f821680670cb40204025907e233401285ad0de2198c0678043051500960128123008100960198a8f0136033c2c680e5004a05d42d58db30df1009604280250002284a072c0030136033c01285ad0de21be45db861f01fe05d432f897c817b000c32f409b9116000c01988f3004a22c4412865f113d00ce04d803311ce0094042835909c2115c4778347029e353a052ce2518bd00ce05e859d0136021400481ef00662a442cf804d05d231c4230800109c20c4c047895b0dda078424480a514b900ce04d808501ca01740128359006605d42e684e70dda24dc5258bf718f606fc0d88e5f038e2b4a019c0e5017a07bc012878701360d644928c250a96037c1f980c100662fdc0df81bb142607244be40df8006037a072c0e3017b033c04d8b9a816b02d4059c4e71425026e042840b01c6236c2d98b8e810b233441f80250272021405984e7019e026c5758959037e0a2c33486630c5e19dc1798e13058e27047e682210202049204dc085004a04e405980bd1522026c49b80cf037e41ec0f1409b819e16dc273809b01fd03662768040813710fc067861b0c3e)) (q (ReplayFast.packedGroup 6 0x16c320415f80b6215a0accbe70001055e02d8bc682ab016c429415380b61f3a0a5c05b02ad052602d87d6828f016c527414380b62aca0a0c05b1f8904fe2068000827316c400041358b3a0002098c05b13e904b602d89fe8257016c440412980b622ca08dc05b1435046602d8192822f016c0cb411580b620a2089c05b0fe1043e02d882a8213016c51040f58b660002077c5b5000103b602d897e81d3016c48640e180b6260205bc05b144d02b6572844915b9028e00788dc8143003c443409f80b62d6a04ec05b13ed020602d8eac80f3007c08780f280e3009404c83a71585018e0138942805704d4015405594960002015c00109ce00dc0158055003e097202ac00100b6102c0cb874b085a0734031402b8002007c01580ef05aa0202015c0011e32016c00080c9003e0204205802b07e601c41958055013a0dd42738a2680ab0004205801f07e60cac4a1805509ca13ac4f0878113b5015602d8001137e007c02a8c251882152c065807913c22fdc26f842c813b250c13489430376025614586670c8e07a2040c05b0102028a01cc05b18f60584057402b80b6120401c8482801f24cc000802b14da139c537805b013a003c4fa8175007a033c04a400f8002139c007885110b203a40a34095800206fc04a81468057000402d809d14d227d42368179006e038c0cb8411195e009c273869101c2165c1ae844b0a2e14540b4802b10a9027613f805b005a27d40ba80cf106a220c0df80959b6a0a2a047c033026101fe20e80ac80f328b403f856c80bf3aec000405b8286000202cc39d0709014e069804b095100fe01f84f510e100fe227803e808f1f0c01440438396000201fc44910b500ee2708000806f13b4000402d89ce0002009c0011b8a065c2344001817a017c02180130002009c01b805301ea017c023803f013a00ec3c786bd0cfa384c016405580a20152009c0b7017a014c009805901d2016a02fc02701ea016404a805f01da004a02fc4dd17d2017a02bc01f00ad017e084809500be01e4009809f012a023c24684ab0d9219ac02980f5014104460448dc682170a0c08540d1983a034460f410f96120fca083c15b0fa902860508bda81eb35d405b405580aa026206ec0d301e9025e2418699015d020615f8f6b0102007c04c8c8f01ba025c2a64075891a01d40aa40fd84e6210a079c01f07e900e623e80a700720122076c053006e03a62db816280830d0c02040d186b60102065c347008102be20d846a804b10c401240ad8866009204cc4350049025e1bd80248103043c0124061809e0182038c3190411016e013803680b3016c02c8071079e00ec2d1806d09360ca404f8777012e010c04082c71c2d025e02c80bd02910206067817518160bca03ac5c101d1016602c8001011e004c24680bd0b82014c01d81c309561b2433580ad17b501be5de8d051962330466e8d0b072e02bc1fe8098804f02f4065802680d707340cb8beb0c1a2f5a013c027017a020443e84ef208a0b8c0138097017a020417485a110fa004406885b3049a238c21480e4804f025c05e808110fa0044276808f004e004c03c80ed0d66130c80982c700de01ac0a6807481db02f404084ed00f2004c04b802705d2168443e85290c5207ac07682e3208a0ae4200842901ee039422640ed8576041a068c4ef1b8a065c0e680d117c1038607181970c823ecc65740d1842a2fda066c1cd177e02fe58a834f17d5008e03f82308023003c04b8023002102de05a8012815b033c04f40a1819e00ea00dc1790035004e0098aa0813f004c424409d802608aa047c013154d01e600985e480eb004c1c7407180262da2037c01315f501ae009896680bf004c4f1405b8026326202cc013197d014e00989a2808f004c54140438026280a01fc013153100ee00988d6806f004c557402d80262502013c0131555007e1e780248027007c15f80ad0025007e009801f057a02b200fc03b003e2fa401b800104e2009c6ed85a500260334016805b01a209a4038800106b22a54742840f1832157c09240378002007c02d81bb0b5a1bc4331828b0192169401f80271bb6004c01684e9152a010424a851f0b4a2fa41168e1b006e010c1d4401f8002009c0db8013005a03341f086f10cc60a2c2f781b7005a004c06683e10de2198c14580c91bb616942748a95003e00fe24e8f10803f13a402080cd1bb6125428f822d003e118c70d833300861812016c02d09ba004c28e81cd0136009a016c0130a42016405980450446009a009c02d17d2011c009806b005a2c6401f8fad0bd2035c243403f805a2c6402380130b5a00fc03580ed1fea13a4020805f1d663eb42e086f90d72046c0128bf300a6232a023cd750059004e0168d7500d600b400981b7033a3b8c023822080d70004016405f805a004c0db804680a71bbc6b386f10d56014c227841f09e62f62016c05f1bfe02f402d802d042e27f4186899c80bf00b4551803f804601bc01f82d50b4a0a9c079403f834200fa02dc05f00ea020403a805b08da01e4051806b12ea247444a852d1ea501e602f80cd00f201ac02d804100be13c46ba88950b5a2fa400986f70df21bec49581b709ba255c36886b90cfa3e8c6dd897119862fcc2b98347022e132203cc4e900bd01ae02f8b1900d501d658c805e80d7017c6ba88850b1e017c02d843f0026) (ReplayFast.packedGroup 6 0x4294802d039a00945fb84c10092010c0c040018a5200f428e80bd004a130402480430002011c26282c70032300a024c51d026a0c940438561028e0d4200cc01904b600bc3cc851105720afc2c1845f001a244a023c001186213140148c028087032c620403d808e14ac01280bd007a00b40e6804312d60db46884043839a18dc025403d809202f4023852b026a16dc016803d12d6246403a80cf0f62224201ec02d0b9e14ac05e8047026a16542db804b037e00f40ab80e103ca17ec5db81d7098a043435182a30aea03ac021404b839a012a01ec03d1341012629580bd021e202c40f802d007a21d2023c0bd004a14ac1638029127e011c01b84c1009a00b40e6804906da06ec4eb404997ca13145f84047806e00b405e81cd008e012c02480e101ba04c2025c02513ae06ec5fb4049891a053402489ae808f043c0238874809300cc0698b7e808f053440f40458b820f7c1ee8201050d010e203809c8003053c000403982e20002017cb91000100ae149800080530a34000402581ea0002011c28f00010076016801c8043045c01c8158803b000409c83ef16120c7c036401b801e226a006c01b0022008400e800d03fe038c0168037039a008c05089430b6e00a42208175004a00ac106820b1df900ae00080f5196900a6447813b00662e340174025888205d417b804b0ced008e0ff802d039a008400e800d01c62e2409d81751816384a00dc021003a00340718271022e00b400d802503fe0854011402583fe07340dd8ca4803707fc0e6827102922d14652813b00360b22011c11703fe07345a48ca502c2146c5cf4021806e008c405800d005a0082011c00f0fed00860dd828b0cce1b1401087fd00663e32010c441011e210a00ec00d026200744058113088200dc047802d02290076006813103fe00740958441006e00b40a581671745007600681bb006e0a2c334869d026202741e38f91005e00cc0168128801b036c01d87d9005a049c13481ff1f6605440de85010d91002e00080f50249000601380c1000204fc0b2802d00760084005801d171e00a407190731fae040c23c85590aaa0eec02280b317d630a4099842d00fe309c3b585cf004a306c4e2810080170004060813f005a059419a80c10002002c09f802d02ca077460e400b8002030409f803b026a002c3bb801d001a096c05d802908f215642aa83bb00fe036407f876b0a1e160c012400d801a007400080c1027e00ec01681650d6204bc12581cd06a6039c05985550bea1f6200ec001018204fc0b28042801b002c00080c1027e00ec01681650abe156c0068143023a03bc07c400d8002157c060813f007600b40b28135016609d43ec800d03c202ec023400d8002157c6118557018204fc01d801d01a222dc006401d8076176c2fa400b80760324005802101aa003400081650076030409f80b30fb21a4412d80430052155461480fb0a562152005c0210002030409f8165003a11fc00540218002030409f803b026a02ea00ec02d039a02fa006c135020201b2000c03b0001002e0218028800300dc0608001082200ac252800b0eee14c4024841d073a003407c870503e100360608001001614c43bb84110092107403b83c28017002c09a80b0801700340008559018210442c183d107a6007c080818b03c21e640058260801b00042aa85590182104409a800d003a00844e5809104b6077c00f8a5f010a062c00581630556016420e400b8eee03e420e808b070900060608411026a0004005801d00420d4c4e5802907da0392000c0c1082200ac2528135011202340b5811106aa00a45df83ed004600043bb80f101fa147429f8c5700b5000606084a500522efc11e80cd162a09d4000880a801704d40f082a103c2002c08080c1082200ac25281350eee015c07b851d1e06273402d40578eee03e4712808b00920d5401485370839002e09a800b139500ae0168037021200ac42e887700e221b2015c05715ca02dc54d817d0182104404f8c2700de00aa04fc0c1013e2f5a02bc10900ae027408d80718196112c6138e7f183d015e0608411026a015c0c58111003e039414e80710eee02c202bc0c10822042409a8c2700ae254456e80ad02fa007c02480550046056c5f5811702d60504063818080af032c03780571e3e307a084c0c114fe2c0c0848b1110e605f42258bd7013e309a07ecc2301a204f40128bed083903be19d802881bb00cc06e40e780523f1c2b04001837e0002060c13501dd02a6054802102e600340168177026e0ce406040a9815205cc016817702f60af415f813501de039c146817e8033007400c800d060607ec28740e7805a00ec0b9817702f60afc15e80a901ce01a40bf40e782e600b43e1817b057e04d4077801d001a039c15e81cd055a060c7e8829301f9060e0bd82bf005a0af40b98177026a02a4048817f839a004a0bdc07b004200ec1a8802d0f86021409240a980f6008401d83510152049401681da81fb19cc1a780fd1a3105e601681cd004e00fc1a78d2882ef0f042444173804201ec6c2802d014e076c092406f888a113c54d406b8076013202dc05b00d500060378000814b016c052414f829e00020b8c259000105b602d8e8c82d7016c5b7406780ce00020b4c05b07f5059e02d8378823b016c08e416587ca00020b1c3630001036e02d80da82c3))) (q (q (ReplayFast.packedGroup 5 0x2004c003108500060088003000a00041638009000607e2000c0010b2a02ac2e982690e261c5440e86630d9e034c143828b0ae63b52008c005000216540018011058e00b40a5811501a6128a008c02d0006052c002811501a6002614586690d3a3dd409040058006001c0168a6e8007001c2528011002600540018b51208e1afc6b386d300120afc04d8d910a3a29ca001c0070022000c00788c88007001c008813100260004001851714e62bdc0308711058e099c0554003800e00440098015208e1afc0018d670da600145394015800e004449940138022001c0138a768023004c01380d31096005400085b7002206fc04d85150172170c16384390241005600980d701a61fd2009c011002600dc0474013837e030a008c80b01a6004c2e08037006640a4363869d002215d41f340139016009c4a1803701a600042ca848d00661f7434d86950d8a1b446b384ad0992132c0e2804107d6042c2e9401180660f9c02283ea801711040ba80528013001c006801a800f00dc0128027002a004c00380a7003203cc010818d026d001e0128015002602a403b80070022002400583f3026e00a2004c0150026001c01280a9001204d41f780350106128401e4007804a0054009807b00ee009c09a80f307ea025c0578583000e19cc01f8c4e802b009403540138026273400a8017003a1564005401d826a12dc0914017857e2734012813507f2051404184b707ad005600989cd0a2a0afc0138025026a05bc01d8039005e04bc16382df0102005400b83f9010612dc0ed8339017a14740188a5d03fa250c0338acb0e1a03a200bc9cd004a156400c4013826a005c0f78013007605b408c815502ba1f22009c017004a0074011802b00ba1ddc37f82b91f9a05a4009401d802e032400e801f0086002c02a832b07de00b40a9816100be122c5bf4043803a007c00b81ef007a00a62c183d3191238ac2af80250076156400980290f32238a01ec135004a037c1f9401f804e00940af8097023e007c01e8098803b005c0f7813501120b84151803b03c1005e01280f3002e00740ad8777023e010c33980bd02f1007600b82e1026a007401d815d00d20a8a00ec02507f2005c1708fcd1b1e0194004808b0ba205a41fa83d3003a00ac0528093005a04ec6708a5d02a500761708135054600ec0344017804a0fd41e980f3004e03e408c8673012e00fc0c58c4e801300940288017009e01cc03e8bdf01f2002408c867301261c9a008c011004a01dc03d8105015e007c00e83f2808700941fa83d301e6047c0838482807b007c01283f3026a0c6c0628078803300ec026801d0015000601b80bd007a) (ReplayFast.packedGroup 2 0x26000803b11a500160008005007623f2002c001000a00ec4394005800e028c0058001007604b2001c0251979000605e80070002000c01680a3000a228c076800b10390016003800d0003001c001800100c6009c01689db10ee29bc05b842d01a609a404a400180060004016893a800300b4002800901a6)) (q (ReplayFast.packedGroup 1 0xc059800110e6034c4b481cd13aa06ec5c4800917de001c6514009800e365a002c00714e1000e0038005066a038c004800f0066001c00780d70005) (ReplayFast.packedGroup 0 0x6e00b401d8001000a001c05a8002800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25599 : (runProg 6 (evenMask 217) (s25599,get4 s25599 0) p25599).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h38 h44 h64 h68 h76 h84 h90 h91 h93 h102 h107 h110 h116 h120 h128
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s25599 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4747 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1077,(R (R Z5604 u38 38) u102 102),Z1077,Z1077⟩,⟨(R Z2210 u44 44),(R (R Z6813 u4 4) u68 68),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3378⟩,⟨⟨(R u71 Z326 71),(R Z4908 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5721 u38 38) u102 102) u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2501 u110 110) u128 128),(R Z6955 u44 44),(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3645⟩,⟨⟨Z599,Z5045,Z599,Z599⟩,⟨Z1640,Z5837,Z1640,Z1640⟩,⟨Z2749,(R Z7522 u28 28),Z2749,Z2749⟩,Z3873⟩,⟨⟨Z782,Z5243,Z782,Z782⟩,⟨(R Z1921 u102 102),(R (R (R Z6727 u4 4) u44 44) u68 68),(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u121 Z2956 121),Z4422⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4782 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1105,Z5638,Z1105,Z1105⟩,⟨Z2318,(R (R (R Z6842 u4 4) u28 28) u68 68),Z2318,Z2318⟩,Z3439⟩,⟨⟨(R u71 Z363 71),Z4930,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R (R Z5741 u38 38) u102 102),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R u121 Z2551 121),Z7063,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3716⟩,⟨⟨Z667,(R (R (R Z5116 u38 38) u84 84) u102 102),Z667,Z667⟩,⟨(R u65 Z1698 65),(R (R Z5959 u4 4) u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2807 126),Z7549,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u1 Z817 1),(R (R Z5264 u38 38) u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2012 71),(R (R Z6748 u4 4) u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 (R u91 Z3057 91) 121),Z4510⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4852 u38 38) u76 76) u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),Z5667,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u62 Z2367 62),(R (R (R Z6865 u4 4) u44 44) u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3505⟩,⟨⟨(R u65 Z422 65),Z4994,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),Z5770,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2613,(R Z7205 u28 28),Z2613,Z2613⟩,Z3776⟩,⟨⟨(R Z702 u110 110),(R (R (R Z5146 u38 38) u84 84) u102 102),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1767,(R (R Z6026 u4 4) u68 68),Z1767,Z1767⟩,⟨(R u120 Z2856 120),(R Z7714 u44 44),(R u120 Z2856 120),(R u120 Z2856 120)⟩,(R Z4046 u76 76)⟩,⟨⟨(R u26 Z881 26),Z5285,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u120 Z2076 120),(R (R Z6766 u4 4) u68 68),(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u62 Z3191 62),Z4586⟩⟩,⟨⟨⟨Z287,(R (R Z4874 u76 76) u107 107),Z287,Z287⟩,⟨(R u71 Z1172 71),Z5700,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2443,(R Z6922 u28 28),Z2443,Z2443⟩,Z3563⟩,⟨⟨(R Z488 u76 76),Z5017,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5803 u107 107),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7407 u44 44),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3822⟩,⟨⟨(R u71 Z740 71),(R Z5172 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R (R Z1844 u4 4) u44 44) u52 52),(R Z6558 u28 28),(R (R (R Z1844 u4 4) u44 44) u52 52),(R (R (R Z1844 u4 4) u44 44) u52 52)⟩,(R (R u120 Z2928 120) u128 128),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R Z966 u84 84),Z5306,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2154,(R (R (R Z6789 u4 4) u44 44) u68 68),Z2154,Z2154⟩,(R (R Z3259 u125 125) u128 128),Z4670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4755 u76 76) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1086,(R Z5617 u107 107),Z1086,Z1086⟩,⟨Z2279,(R (R Z6821 u4 4) u68 68),Z2279,Z2279⟩,Z3385⟩,⟨⟨(R u71 Z330 71),(R (R Z4912 u84 84) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5726 u38 38) u102 102),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z6982 u28 28),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3658⟩,⟨⟨(R u93 Z628 93),Z5053,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1649,Z5846,Z1649,Z1649⟩,⟨Z2761,(R (R Z7527 u28 28) u44 44),Z2761,Z2761⟩,Z3877⟩,⟨⟨Z794,Z5248,Z794,Z794⟩,⟨(R u7 Z1981 7),(R (R Z6734 u4 4) u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 (R u121 Z2996 121) 126),Z4446⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4832 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1114,Z5643,Z1114,Z1114⟩,⟨Z2334,(R (R (R Z6847 u4 4) u28 28) u68 68),Z2334,Z2334⟩,Z3449⟩,⟨⟨(R u71 Z370 71),Z4936,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u93 Z1475 93),(R (R Z5746 u38 38) u102 102),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R (R Z2581 u52 52) u58 58),Z7074,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,Z3733⟩,⟨⟨(R Z677 u30 30),(R Z5121 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1704 65),(R (R Z5974 u4 4) u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2825,(R Z7561 u44 44),Z2825,Z2825⟩,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R u65 Z840 65),Z5269,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2019 71),(R (R Z6752 u4 4) u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z4526 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4857 u38 38) u76 76) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5674 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2404,(R (R (R Z6874 u4 4) u44 44) u68 68),Z2404,Z2404⟩,Z3515⟩,⟨⟨Z440,(R (R Z5002 u38 38) u102 102),Z440,Z440⟩,⟨Z1562,Z5777,Z1562,Z1562⟩,⟨(R Z2634 u52 52),(R Z7234 u44 44),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3783⟩,⟨⟨(R u7 Z710 7),(R Z5150 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1782,Z6115,Z1782,Z1782⟩,⟨(R u120 Z2860 120),(R Z7741 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4086 u107 107)⟩,⟨⟨Z909,Z5290,Z909,Z909⟩,⟨(R u57 Z2089 57),(R (R Z6773 u4 4) u68 68),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3208 126),(R Z4602 u107 107)⟩⟩,⟨⟨⟨(R Z296 u102 102),(R Z4879 u76 76),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1193,(R (R (R Z5708 u38 38) u102 102) u107 107),Z1193,Z1193⟩,⟨(R Z2452 u107 107),Z6927,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3569⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z5027 u107 107),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u91 Z1597 91),(R Z5816 u107 107),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z7449 u28 28) u44 44),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3830⟩,⟨⟨(R u71 Z748 71),(R Z5178 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u116 Z1852 116),(R Z6699 u44 44),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u57 Z2941 57),(R Z4170 u84 84)⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R (R Z5587 u38 38) u102 102),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R Z2161 u58 58),(R (R Z6795 u4 4) u68 68),(R Z2161 u58 58),(R Z2161 u58 58)⟩,Z3318,Z4719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4762 u76 76) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1095,Z5625,Z1095,Z1095⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z6831 u4 4) u68 68),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3413⟩,⟨⟨Z334,(R Z4917 u84 84),Z334,Z334⟩,⟨(R u91 Z1374 91),(R (R Z5731 u38 38) u102 102),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u57 Z2518 57),(R (R Z6997 u28 28) u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3690⟩,⟨⟨(R u93 Z641 93),(R Z5063 u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1657 u128 128),Z5856,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2769 u125 125),(R Z7535 u44 44),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3881⟩,⟨⟨Z804,Z5254,Z804,Z804⟩,⟨(R u7 Z1990 7),(R (R Z6739 u4 4) u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z3020 57),Z4474⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4838 u38 38) u76 76) u102 102),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1123,(R (R (R Z5654 u38 38) u102 102) u107 107),Z1123,Z1123⟩,⟨(R (R Z2344 u110 110) u125 125),(R (R (R Z6852 u4 4) u44 44) u68 68),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3458⟩,⟨⟨(R u1 Z392 1),Z4983,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),(R Z5755 u107 107),(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z7085 u28 28),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,Z3750⟩,⟨⟨Z683,(R Z5137 u84 84),Z683,Z683⟩,⟨Z1752,(R (R (R Z5990 u4 4) u28 28) u68 68),Z1752,Z1752⟩,⟨(R Z2848 u56 56),Z7636,(R Z2848 u56 56),(R Z2848 u56 56)⟩,(R Z4003 u76 76)⟩,⟨⟨(R u65 Z853 65),Z5275,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2030,(R (R Z6756 u4 4) u68 68),Z2030,Z2030⟩,(R u116 Z3106 116),(R (R Z4537 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4862 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1149 7),Z5681,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2418,(R (R (R Z6880 u4 4) u44 44) u68 68),Z2418,Z2418⟩,Z3525⟩,⟨⟨Z453,(R (R Z5006 u38 38) u102 102),Z453,Z453⟩,⟨(R (R Z1579 u27 27) u29 29),Z5788,(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨(R u116 Z2643 116),Z7300,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3789⟩,⟨⟨(R u7 Z719 7),(R (R Z5159 u84 84) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1814,(R Z6279 u44 44),Z1814,Z1814⟩,⟨(R u120 (R u116 Z2905 116) 120),(R Z7751 u28 28),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩,Z4118⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5296,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),(R (R Z6779 u4 4) u68 68),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R Z3232 u64 64),(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4888 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1206 u56 56),(R (R Z5712 u38 38) u102 102),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R Z2475 u44 44) u64 64),Z6939,(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,Z3612⟩,⟨⟨(R Z514 u27 27),Z5032,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5823,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2719,Z7498,Z2719,Z2719⟩,Z3859⟩,⟨⟨Z761,(R Z5186 u84 84),Z761,Z761⟩,⟨(R Z1866 u68 68),(R (R Z6716 u4 4) u68 68),(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R u57 Z2945 57),(R (R Z4211 u38 38) u102 102)⟩,⟨⟨(R u93 Z1051 93),Z5594,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2177,(R (R Z6799 u4 4) u68 68),Z2177,Z2177⟩,Z3326,(R Z4738 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4775 u76 76) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1101 u30 30),Z5630,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2294 u76 76),(R (R (R Z6835 u4 4) u44 44) u68 68),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3427⟩,⟨⟨(R u7 Z342 7),(R (R Z4926 u38 38) u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 Z1387 91),(R (R Z5736 u38 38) u102 102),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u121 Z2542 121),Z7050,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3710⟩,⟨⟨Z653,(R Z5069 u84 84),Z653,Z653⟩,⟨(R u65 Z1689 65),Z5871,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2781 62),(R Z7542 u44 44),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3885⟩,⟨⟨(R Z809 u76 76),(R (R Z5260 u38 38) u102 102),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1996 7),(R (R Z6743 u4 4) u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3032 57),Z4490⟩⟩,⟨⟨⟨Z88,(R Z4848 u76 76),Z88,Z88⟩,⟨Z1127,(R (R Z5658 u38 38) u102 102),Z1127,Z1127⟩,⟨(R u62 Z2354 62),(R (R Z6860 u4 4) u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3472⟩,⟨⟨(R u1 Z401 1),Z4989,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),Z5764,(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u116 Z2599 116),(R (R Z7133 u28 28) u44 44),(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z3762⟩,⟨⟨Z690,(R (R (R Z5141 u38 38) u84 84) u102 102),Z690,Z690⟩,⟨(R Z1761 u102 102),(R (R Z6006 u4 4) u68 68),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u120 Z2852 120),Z7672,(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R u26 Z869 26),(R Z5279 u107 107),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R u120 Z2062 120),(R (R (R Z6760 u4 4) u44 44) u68 68),(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4547 u38 38) u102 102)⟩⟩,⟨⟨⟨Z268,(R Z4867 u76 76),Z268,Z268⟩,⟨(R u71 Z1165 71),Z5689,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2431,(R Z6907 u28 28),Z2431,Z2431⟩,Z3531⟩,⟨⟨Z462,(R (R Z5011 u38 38) u102 102),Z462,Z462⟩,⟨(R u93 Z1583 93),(R Z5794 u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2658,(R Z7316 u44 44),Z2658,Z2658⟩,Z3806⟩,⟨⟨(R u7 Z725 7),(R Z5165 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,Z6390,Z1818,Z1818⟩,⟨(R u120 (R u116 Z2916 116) 120),Z7822,(R u120 (R u116 Z2916 116) 120),(R u120 (R u116 Z2916 116) 120)⟩,(R Z4142 u84 84)⟩,⟨⟨(R Z938 u27 27),Z5301,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R Z2131 u107 107),(R (R Z6785 u4 4) u68 68),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3254,Z4642⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z4899 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1222,(R (R (R Z5717 u38 38) u102 102) u107 107),Z1222,Z1222⟩,⟨Z2485,Z6947,Z2485,Z2485⟩,Z3616⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5040,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1633,Z5828,Z1633,Z1633⟩,⟨Z2741,(R Z7508 u44 44),Z2741,Z2741⟩,Z3863⟩,⟨⟨Z774,Z5235,Z774,Z774⟩,⟨Z1911,(R (R Z6720 u4 4) u68 68),Z1911,Z1911⟩,(R u121 Z2949 121),Z4227⟩,⟨⟨(R u93 Z1064 93),(R (R Z5600 u38 38) u102 102),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z2188 u110 110),(R (R Z6803 u4 4) u68 68),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3341,(R (R Z4742 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z4749 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1079,(R (R Z5606 u38 38) u102 102),Z1079,Z1079⟩,⟨(R Z2212 u44 44),(R (R (R Z6814 u4 4) u44 44) u68 68),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3380⟩,⟨⟨(R u71 Z327 71),(R Z4909 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R (R Z5723 u38 38) u102 102) u107 107),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6958,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3649⟩,⟨⟨(R Z620 u29 29),Z5046,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1643,Z5838,Z1643,Z1643⟩,⟨Z2755,(R Z7523 u28 28),Z2755,Z2755⟩,Z3874⟩,⟨⟨Z783,Z5245,Z783,Z783⟩,⟨(R Z1922 u102 102),(R (R Z6731 u4 4) u68 68),(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u121 Z2961 121),(R (R Z4427 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4783 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1107,Z5639,Z1107,Z1107⟩,⟨Z2319,(R (R (R Z6843 u4 4) u28 28) u68 68),Z2319,Z2319⟩,Z3443⟩,⟨⟨(R u71 Z364 71),Z4931,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R (R Z5742 u38 38) u102 102),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2556,(R Z7064 u44 44),Z2556,Z2556⟩,Z3718⟩,⟨⟨(R Z673 u30 30),(R Z5117 u84 84),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1700 65),(R (R Z5962 u4 4) u68 68),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z7553 u44 44),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,(R Z3939 u107 107)⟩,⟨⟨(R u1 Z823 1),(R (R Z5266 u38 38) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2013 71),(R (R Z6749 u4 4) u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 (R u91 Z3059 91) 121),(R (R Z4515 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4853 u38 38) u76 76) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),Z5668,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2401,(R (R Z6866 u4 4) u68 68),Z2401,Z2401⟩,Z3506⟩,⟨⟨(R u65 Z424 65),Z4998,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1542 126),Z5772,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2629,Z7207,Z2629,Z2629⟩,Z3778⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5147 u38 38) u84 84) u102 102),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1768,Z6078,Z1768,Z1768⟩,⟨(R u120 Z2857 120),Z7717,(R u120 Z2857 120),(R u120 Z2857 120)⟩,Z4074⟩,⟨⟨(R u26 Z882 26),Z5286,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z2078 u102 102),(R (R (R Z6769 u4 4) u28 28) u68 68),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z4590 u107 107)⟩⟩,⟨⟨⟨Z290,(R (R Z4875 u76 76) u107 107),Z290,Z290⟩,⟨(R u71 Z1174 71),Z5701,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2448 u107 107),Z6924,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3564⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z5019,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u93 (R u91 Z1592 91) 93),(R Z5805 u107 107),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7408,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3823⟩,⟨⟨(R u71 Z742 71),(R Z5173 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1846,(R Z6587 u44 44),Z1846,Z1846⟩,(R u57 Z2938 57),(R Z4162 u84 84)⟩,⟨⟨Z971,Z5308,Z971,Z971⟩,⟨(R (R Z2157 u44 44) u58 58),(R (R Z6790 u4 4) u68 68),(R (R Z2157 u44 44) u58 58),(R (R Z2157 u44 44) u58 58)⟩,(R (R Z3260 u125 125) u128 128),Z4679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z4757 u38 38) u76 76) u84 84) u102 102),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R Z5618 u107 107),Z1088,Z1088⟩,⟨Z2280,(R (R Z6822 u4 4) u68 68),Z2280,Z2280⟩,Z3386⟩,⟨⟨(R u71 Z331 71),(R Z4913 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5727 u38 38) u102 102),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2507,(R Z6988 u44 44),Z2507,Z2507⟩,Z3663⟩,⟨⟨Z629,Z5056,Z629,Z629⟩,⟨(R Z1654 u128 128),Z5849,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2764,(R Z7528 u28 28),Z2764,Z2764⟩,Z3878⟩,⟨⟨Z798,Z5250,Z798,Z798⟩,⟨(R u7 Z1984 7),(R (R Z6735 u4 4) u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2997 121) 126),Z4450⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4834 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1116,Z5649,Z1116,Z1116⟩,⟨Z2336,(R (R Z6848 u4 4) u68 68),Z2336,Z2336⟩,Z3452⟩,⟨⟨(R Z386 u68 68),Z4979,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R u93 Z1476 93),(R (R Z5748 u38 38) u102 102),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R (R Z2582 u52 52) u58 58),Z7075,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,Z3735⟩,⟨⟨(R Z678 u30 30),(R Z5126 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1712,(R (R Z5978 u4 4) u68 68),Z1712,Z1712⟩,⟨Z2836,Z7565,Z2836,Z2836⟩,(R (R Z3979 u76 76) u84 84)⟩,⟨⟨(R u65 Z843 65),Z5271,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2021 71),(R (R Z6753 u4 4) u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z4531 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4858 u38 38) u76 76) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5675 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2407,(R (R Z6875 u4 4) u68 68),Z2407,Z2407⟩,Z3517⟩,⟨⟨(R u26 Z443 26),(R (R (R Z5003 u38 38) u102 102) u107 107),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨Z1563,Z5778,Z1563,Z1563⟩,⟨(R Z2635 u52 52),(R Z7261 u44 44),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3784⟩,⟨⟨(R u7 Z713 7),(R Z5151 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,(R Z6130 u28 28),Z1788,Z1788⟩,⟨Z2865,(R Z7748 u28 28),Z2865,Z2865⟩,Z4090⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5291,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),(R (R Z6774 u4 4) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z4614 u107 107)⟩⟩,⟨⟨⟨(R Z297 u102 102),(R Z4881 u76 76),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨Z1194,(R (R Z5709 u38 38) u102 102),Z1194,Z1194⟩,⟨(R Z2453 u107 107),(R Z6928 u44 44),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3570⟩,⟨⟨Z493,(R Z5028 u107 107),Z493,Z493⟩,⟨(R u91 Z1598 91),Z5817,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 Z2706 116),(R Z7450 u28 28),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3833⟩,⟨⟨(R u71 Z749 71),(R Z5179 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u116 Z1856 116),(R (R Z6713 u4 4) u68 68),(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u57 Z2942 57),(R Z4182 u84 84)⟩,⟨⟨Z1023,(R Z5589 u107 107),Z1023,Z1023⟩,⟨(R (R Z2162 u44 44) u58 58),(R (R (R Z6796 u4 4) u28 28) u68 68),(R (R Z2162 u44 44) u58 58),(R (R Z2162 u44 44) u58 58)⟩,Z3319,Z4730⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4767 u76 76) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1097 u30 30),Z5626,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z6832 u4 4) u68 68),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3415⟩,⟨⟨(R u7 Z336 7),(R Z4919 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1375 91),(R (R Z5732 u38 38) u102 102),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u121 Z2535 121),(R Z6998 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3696⟩,⟨⟨(R u93 Z644 93),(R (R Z5064 u84 84) u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u1 Z1663 1),Z5858,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2770 u125 125),Z7536,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3882⟩,⟨⟨(R Z805 u76 76),Z5257,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u7 Z1992 7),(R (R Z6740 u4 4) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z3021 57),(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4840 u76 76) u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1124,(R (R Z5655 u38 38) u102 102),Z1124,Z1124⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z6857 u4 4) u68 68),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3469⟩,⟨⟨(R u1 Z395 1),Z4985,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),(R Z5759 u107 107),(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,⟨(R u116 Z2589 116),Z7087,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3756⟩,⟨⟨Z684,(R (R (R Z5138 u38 38) u84 84) u102 102),Z684,Z684⟩,⟨Z1758,(R (R Z5994 u4 4) u68 68),Z1758,Z1758⟩,⟨(R Z2849 u56 56),(R Z7639 u44 44),(R Z2849 u56 56),(R Z2849 u56 56)⟩,(R (R (R Z4006 u38 38) u76 76) u102 102)⟩,⟨⟨(R u65 Z856 65),Z5276,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z2053 u38 38) u56 56),(R (R Z6757 u4 4) u68 68),(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R u116 Z3117 116),(R (R Z4539 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4863 u76 76),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1158 71),Z5683,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2426,(R Z6891 u28 28),Z2426,Z2426⟩,Z3527⟩,⟨⟨(R u26 Z456 26),(R (R Z5007 u38 38) u102 102),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R Z5790 u107 107),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u116 Z2645 116),Z7302,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3801⟩,⟨⟨(R u7 Z720 7),(R (R Z5161 u84 84) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1815 u107 107),(R Z6335 u44 44),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 Z2908 120),(R (R Z7765 u28 28) u44 44),(R u120 Z2908 120),(R u120 Z2908 120)⟩,(R Z4123 u84 84)⟩,⟨⟨(R Z915 u90 90),Z5297,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 Z2119 121),(R (R Z6780 u4 4) u68 68),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R Z3233 u64 64),Z4628⟩⟩,⟨⟨⟨(R u71 Z318 71),(R Z4889 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1210,(R (R Z5713 u38 38) u102 102),Z1210,Z1210⟩,⟨(R (R Z2477 u44 44) u64 64),Z6941,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3613⟩,⟨⟨Z515,Z5034,Z515,Z515⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5824,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2722,(R Z7502 u28 28),Z2722,Z2722⟩,Z3860⟩,⟨⟨Z765,(R Z5188 u84 84),Z765,Z765⟩,⟨Z1871,(R (R Z6717 u4 4) u68 68),Z1871,Z1871⟩,(R u57 Z2946 57),(R Z4218 u107 107)⟩,⟨⟨Z1053,Z5596,Z1053,Z1053⟩,⟨(R Z2183 u110 110),(R (R Z6800 u4 4) u68 68),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3331,(R Z4739 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4777 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1102 u30 30),Z5632,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2295,(R (R (R Z6839 u4 4) u28 28) u68 68),Z2295,Z2295⟩,Z3433⟩,⟨⟨(R u7 Z343 7),Z4927,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R Z5737 u38 38) u102 102),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R u121 Z2544 121),(R Z7058 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3712⟩,⟨⟨Z654,(R Z5071 u84 84),Z654,Z654⟩,⟨(R u65 Z1692 65),(R Z5939 u44 44),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2790 62),Z7543,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3886⟩,⟨⟨(R Z810 u76 76),(R (R Z5261 u38 38) u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u7 Z1997 7),(R (R (R Z6744 u4 4) u44 44) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z3045 121),Z4494⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4849 u38 38) u76 76) u102 102),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1128,(R (R Z5659 u38 38) u102 102),Z1128,Z1128⟩,⟨(R u62 Z2358 62),(R (R Z6862 u4 4) u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3475⟩,⟨⟨(R u1 Z402 1),Z4990,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5766,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u116 Z2602 116),(R Z7134 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3763⟩,⟨⟨Z695,(R (R (R Z5142 u38 38) u84 84) u102 102),Z695,Z695⟩,⟨Z1762,(R (R Z6010 u4 4) u68 68),Z1762,Z1762⟩,⟨(R u120 Z2853 120),(R Z7690 u28 28),(R u120 Z2853 120),(R u120 Z2853 120)⟩,(R Z4018 u76 76)⟩,⟨⟨(R u26 Z875 26),(R Z5281 u107 107),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u120 Z2064 120),(R (R Z6761 u4 4) u68 68),(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4550 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R Z4869 u76 76) u107 107),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u71 Z1167 71),Z5691,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2435,Z6918,Z2435,Z2435⟩,Z3534⟩,⟨⟨Z473,Z5013,Z473,Z473⟩,⟨(R u91 Z1585 91),(R Z5795 u107 107),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2665,(R (R Z7358 u28 28) u44 44),Z2665,Z2665⟩,Z3808⟩,⟨⟨(R u71 Z733 71),(R Z5166 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1819,(R Z6435 u44 44),Z1819,Z1819⟩,⟨(R u120 (R u116 Z2917 116) 120),Z7831,(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩,(R (R (R Z4146 u38 38) u84 84) u102 102)⟩,⟨⟨Z940,Z5302,Z940,Z940⟩,⟨Z2136,(R (R Z6786 u4 4) u68 68),Z2136,Z2136⟩,Z3256,Z4646⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z4900 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1223 120),(R (R (R Z5718 u38 38) u102 102) u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2487,Z6951,Z2487,Z2487⟩,Z3618⟩,⟨⟨Z547,Z5041,Z547,Z547⟩,⟨Z1634,Z5830,Z1634,Z1634⟩,⟨Z2743,(R Z7512 u28 28),Z2743,Z2743⟩,Z3864⟩,⟨⟨Z776,(R (R Z5236 u38 38) u102 102),Z776,Z776⟩,⟨Z1914,(R (R (R Z6721 u4 4) u28 28) u68 68),Z1914,Z1914⟩,(R u121 Z2951 121),Z4230⟩,⟨⟨(R u93 Z1067 93),(R (R Z5601 u38 38) u102 102),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2204,(R (R (R Z6808 u4 4) u28 28) u68 68),Z2204,Z2204⟩,Z3372,(R Z4743 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4750 u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1080,(R (R Z5607 u38 38) u102 102),Z1080,Z1080⟩,⟨(R Z2214 u44 44),(R (R Z6818 u4 4) u68 68),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3382⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4910 u38 38) u84 84) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R Z5724 u38 38) u102 102) u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6972 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3651⟩,⟨⟨Z621,Z5050,Z621,Z621⟩,⟨Z1644,Z5841,Z1644,Z1644⟩,⟨Z2757,(R Z7524 u28 28),Z2757,Z2757⟩,Z3875⟩,⟨⟨Z784,Z5246,Z784,Z784⟩,⟨Z1923,(R (R Z6732 u4 4) u68 68),Z1923,Z1923⟩,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4828 u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,Z5641,Z1108,Z1108⟩,⟨Z2320,(R (R (R (R Z6844 u4 4) u28 28) u44 44) u68 68),Z2320,Z2320⟩,Z3446⟩,⟨⟨(R u71 Z368 71),Z4932,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u91 Z1427 91),(R (R Z5743 u38 38) u102 102),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2560,Z7068,Z2560,Z2560⟩,Z3719⟩,⟨⟨(R Z675 u30 30),(R Z5119 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1701 65),(R (R Z5966 u4 4) u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z7557 u44 44),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,(R Z3974 u76 76)⟩,⟨⟨(R u1 Z825 1),(R (R Z5267 u38 38) u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2016 71),(R (R Z6750 u4 4) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3071,(R (R (R Z4518 u38 38) u102 102) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4854 u38 38) u76 76) u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1139 7),Z5670,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2402,(R (R Z6868 u4 4) u68 68),Z2402,Z2402⟩,Z3509⟩,⟨⟨(R u65 Z428 65),Z5000,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u126 Z1546 126),Z5774,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2632,(R Z7211 u44 44),Z2632,Z2632⟩,Z3780⟩,⟨⟨(R Z704 u110 110),(R (R Z5148 u84 84) u107 107),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1770,Z6111,Z1770,Z1770⟩,⟨(R u120 Z2858 120),(R Z7729 u44 44),(R u120 Z2858 120),(R u120 Z2858 120)⟩,(R (R Z4079 u38 38) u102 102)⟩,⟨⟨(R u26 Z884 26),Z5287,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z2083,(R (R Z6770 u4 4) u68 68),Z2083,Z2083⟩,(R u126 Z3204 126),(R Z4594 u107 107)⟩⟩,⟨⟨⟨Z294,(R Z4876 u76 76),Z294,Z294⟩,⟨(R u71 Z1175 71),Z5703,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2449 u107 107),Z6925,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3566⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5020,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u93 Z1594 93),(R Z5806 u107 107),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u116 Z2700 116),Z7410,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3824⟩,⟨⟨(R u71 Z745 71),(R Z5176 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 Z1847 116),(R Z6615 u44 44),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u57 Z2939 57),(R Z4167 u84 84)⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),Z5309,(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,⟨(R (R Z2159 u44 44) u58 58),(R (R Z6793 u4 4) u68 68),(R (R Z2159 u44 44) u58 58),(R (R Z2159 u44 44) u58 58)⟩,(R (R Z3261 u125 125) u128 128),Z4686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4758 u76 76) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1089,(R Z5621 u107 107),Z1089,Z1089⟩,⟨Z2285,(R (R (R Z6825 u4 4) u44 44) u68 68),Z2285,Z2285⟩,Z3388⟩,⟨⟨(R u71 Z332 71),(R Z4914 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1372 91),(R (R Z5728 u38 38) u102 102),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u57 Z2509 57),(R Z6994 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3668⟩,⟨⟨(R u93 Z631 93),(R Z5060 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1655 u128 128),Z5852,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2766 u125 125),(R Z7530 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3879⟩,⟨⟨Z799,Z5251,Z799,Z799⟩,⟨(R u7 Z1986 7),(R (R Z6737 u4 4) u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3018,Z4462⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4836 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1119,Z5652,Z1119,Z1119⟩,⟨Z2339,(R (R Z6849 u4 4) u68 68),Z2339,Z2339⟩,Z3454⟩,⟨⟨Z387,(R (R Z4980 u38 38) u102 102),Z387,Z387⟩,⟨(R u93 Z1481 93),(R (R Z5749 u38 38) u102 102),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7077,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3737⟩,⟨⟨Z679,(R (R (R Z5127 u38 38) u84 84) u102 102),Z679,Z679⟩,⟨Z1726,(R (R Z5982 u4 4) u68 68),Z1726,Z1726⟩,⟨Z2837,(R (R Z7593 u28 28) u44 44),Z2837,Z2837⟩,(R Z3983 u76 76)⟩,⟨⟨(R u65 Z847 65),Z5272,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2022 71),(R (R (R Z6754 u4 4) u28 28) u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R Z4534 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4859 u76 76) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5676 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2411,(R (R Z6877 u4 4) u68 68),Z2411,Z2411⟩,Z3519⟩,⟨⟨(R u26 Z450 26),(R (R Z5004 u38 38) u102 102),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R Z1574 u27 27) u29 29),Z5781,(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R Z2637 u52 52),(R Z7297 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3786⟩,⟨⟨(R u7 Z714 7),(R Z5155 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1791,(R Z6154 u44 44),Z1791,Z1791⟩,⟨Z2866,(R Z7749 u28 28),Z2866,Z2866⟩,Z4094⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5292,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2097 57),(R (R (R Z6775 u4 4) u44 44) u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3211,(R Z4616 u107 107)⟩⟩,⟨⟨⟨(R Z298 u102 102),(R Z4883 u76 76),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1203,(R (R Z5710 u38 38) u102 102),Z1203,Z1203⟩,⟨Z2454,(R Z6936 u28 28),Z2454,Z2454⟩,Z3610⟩,⟨⟨Z497,Z5030,Z497,Z497⟩,⟨Z1606,Z5819,Z1606,Z1606⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7491 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3854⟩,⟨⟨(R u71 Z751 71),(R Z5181 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u116 Z1858 116),(R (R Z6714 u4 4) u68 68),(R u116 Z1858 116),(R u116 Z1858 116)⟩,(R u57 Z2943 57),(R Z4184 u84 84)⟩,⟨⟨(R Z1044 u29 29),Z5591,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z2164,(R (R Z6797 u4 4) u68 68),Z2164,Z2164⟩,Z3321,(R (R Z4733 u76 76) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z4773 u38 38) u76 76) u102 102),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1098 u30 30),Z5627,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z6833 u4 4) u68 68),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3424⟩,⟨⟨(R u7 Z337 7),(R Z4920 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1376 91),(R (R Z5733 u38 38) u102 102),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u121 Z2538 121),(R Z7018 u44 44),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3707⟩,⟨⟨Z647,(R Z5065 u84 84),Z647,Z647⟩,⟨(R u1 Z1672 1),Z5859,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2772,Z7539,Z2772,Z2772⟩,Z3883⟩,⟨⟨(R Z806 u76 76),(R (R Z5258 u38 38) u102 102),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u7 Z1993 7),(R (R Z6741 u4 4) u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3029 57),Z4482⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4845 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1125,(R (R Z5656 u38 38) u102 102),Z1125,Z1125⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6858 u4 4) u68 68),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3470⟩,⟨⟨(R u1 Z396 1),Z4986,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5762,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u116 Z2590 116),(R Z7091 u44 44),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3759⟩,⟨⟨Z686,(R (R (R (R Z5139 u38 38) u84 84) u102 102) u107 107),Z686,Z686⟩,⟨(R Z1759 u102 102),(R (R Z5998 u4 4) u68 68),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2850 u56 56),(R Z7645 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,(R (R (R Z4008 u38 38) u76 76) u102 102)⟩,⟨⟨(R Z859 u89 89),(R Z5277 u107 107),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R (R Z2054 u38 38) u56 56),(R (R Z6758 u4 4) u68 68),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,(R Z3120 u128 128),(R (R Z4545 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4864 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1161 71),Z5685,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2429,Z6894,Z2429,Z2429⟩,Z3528⟩,⟨⟨(R u26 Z457 26),(R (R Z5008 u38 38) u102 102),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u93 Z1581 93),(R Z5791 u107 107),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u116 Z2646 116),(R Z7303 u44 44),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3803⟩,⟨⟨(R u7 Z722 7),(R (R Z5163 u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1816 u107 107),(R Z6362 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 (R u116 Z2910 116) 120),Z7818,(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,(R Z4124 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5298,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2126 121),(R (R Z6782 u4 4) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R Z3234 u64 64),Z4630⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z4890 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1212 120),(R (R Z5715 u38 38) u102 102),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2479 u44 44) u64 64),(R Z6942 u44 44),(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,Z3614⟩,⟨⟨(R Z519 u27 27),Z5036,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5826,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2735,Z7504,Z2735,Z2735⟩,Z3861⟩,⟨⟨Z770,(R Z5189 u84 84),Z770,Z770⟩,⟨(R Z1893 u38 38),(R (R Z6718 u4 4) u68 68),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u57 Z2947 57),(R Z4219 u107 107)⟩,⟨⟨(R u93 Z1054 93),(R (R Z5598 u38 38) u102 102),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2185 u110 110),(R (R Z6801 u4 4) u68 68),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3333,(R (R (R Z4740 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4778 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1103,Z5636,Z1103,Z1103⟩,⟨Z2310,(R (R (R Z6840 u4 4) u28 28) u68 68),Z2310,Z2310⟩,Z3434⟩,⟨⟨(R u7 Z344 7),(R Z4928 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R (R Z5738 u38 38) u102 102),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R u121 Z2547 121),Z7060,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3713⟩,⟨⟨Z657,(R Z5072 u84 84),Z657,Z657⟩,⟨(R u65 Z1694 65),(R (R Z5954 u4 4) u68 68),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 (R u120 Z2800 120) 126),Z7545,(R u126 (R u120 Z2800 120) 126),(R u126 (R u120 Z2800 120) 126)⟩,(R Z3895 u76 76)⟩,⟨⟨Z811,(R (R Z5262 u38 38) u102 102),Z811,Z811⟩,⟨(R u71 Z2007 71),(R (R Z6745 u4 4) u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 (R u91 Z3048 91) 121),Z4506⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R (R Z4850 u38 38) u76 76) u102 102) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1129,(R (R Z5661 u38 38) u102 102),Z1129,Z1129⟩,⟨(R u62 Z2360 62),(R (R Z6863 u4 4) u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3500⟩,⟨⟨(R u65 Z415 65),(R (R Z4991 u38 38) u102 102),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5767,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2605,(R Z7148 u44 44),Z2605,Z2605⟩,Z3764⟩,⟨⟨(R Z700 u110 110),(R (R (R Z5143 u38 38) u84 84) u102 102),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1763 u102 102),(R (R (R Z6014 u4 4) u44 44) u68 68),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u120 Z2854 120),(R Z7692 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩,(R Z4030 u76 76)⟩,⟨⟨Z877,(R Z5283 u107 107),Z877,Z877⟩,⟨(R u120 Z2073 120),(R (R Z6764 u4 4) u68 68),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u62 Z3181 62),(R (R Z4551 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z4870 u76 76) u107 107),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u71 Z1169 71),Z5694,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2437,Z6919,Z2437,Z2437⟩,Z3546⟩,⟨⟨Z484,Z5015,Z484,Z484⟩,⟨(R u91 Z1586 91),(R Z5796 u107 107),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7401 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3820⟩,⟨⟨(R u71 Z736 71),(R Z5168 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1842 u4 4) u44 44) u52 52),(R Z6542 u28 28),(R (R (R Z1842 u4 4) u44 44) u52 52),(R (R (R Z1842 u4 4) u44 44) u52 52)⟩,⟨(R u120 Z2920 120),Z7834,(R u120 Z2920 120),(R u120 Z2920 120)⟩,(R (R (R Z4147 u38 38) u84 84) u102 102)⟩,⟨⟨(R Z943 u27 27),Z5303,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z2141,(R (R Z6787 u4 4) u68 68),Z2141,Z2141⟩,Z3257,Z4654⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z4903 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1224 120),(R (R (R Z5719 u38 38) u102 102) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2489,Z6952,Z2489,Z2489⟩,Z3619⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),Z5042,(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z571 u4 4) u28 28) u44 44)⟩,⟨Z1637,Z5833,Z1637,Z1637⟩,⟨Z2744,Z7514,Z2744,Z2744⟩,Z3866⟩,⟨⟨Z777,Z5239,Z777,Z777⟩,⟨(R Z1919 u102 102),(R (R Z6724 u4 4) u68 68),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u121 Z2952 121),Z4231⟩,⟨⟨Z1072,(R (R Z5602 u38 38) u102 102),Z1072,Z1072⟩,⟨Z2207,(R (R Z6810 u4 4) u68 68),Z2207,Z2207⟩,Z3373,(R Z4745 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4751 u76 76) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1082,Z5613,Z1082,Z1082⟩,⟨Z2215,(R (R (R Z6819 u4 4) u28 28) u68 68),Z2215,Z2215⟩,Z3384⟩,⟨⟨(R u71 Z329 71),(R Z4911 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5725 u38 38) u102 102),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R Z2505 u128 128),(R Z6978 u44 44),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3656⟩,⟨⟨(R Z625 u29 29),Z5052,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1646,Z5845,Z1646,Z1646⟩,⟨Z2758,(R Z7525 u28 28),Z2758,Z2758⟩,Z3876⟩,⟨⟨Z788,(R (R Z5247 u38 38) u102 102),Z788,Z788⟩,⟨Z1977,(R (R Z6733 u4 4) u68 68),Z1977,Z1977⟩,(R u126 (R u121 Z2992 121) 126),Z4440⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4830 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1113,Z5642,Z1113,Z1113⟩,⟨Z2332,(R (R (R Z6845 u4 4) u28 28) u68 68),Z2332,Z2332⟩,Z3447⟩,⟨⟨(R u71 Z369 71),Z4935,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5745 u38 38) u102 102),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2579,(R Z7072 u28 28),Z2579,Z2579⟩,Z3722⟩,⟨⟨(R Z676 u30 30),(R Z5120 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1703 65),(R (R Z5970 u4 4) u68 68),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2816 126),Z7560,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u1 Z827 1),(R Z5268 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2018 71),(R (R Z6751 u4 4) u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R Z4523 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4855 u38 38) u76 76) u102 102),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1141 7),Z5671,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2403,(R (R (R Z6870 u4 4) u44 44) u68 68),Z2403,Z2403⟩,Z3512⟩,⟨⟨(R u65 Z431 65),Z5001,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1553,Z5775,Z1553,Z1553⟩,⟨Z2633,(R Z7228 u28 28),Z2633,Z2633⟩,Z3782⟩,⟨⟨(R u7 Z707 7),(R Z5149 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1773,Z6114,Z1773,Z1773⟩,⟨(R u120 Z2859 120),(R (R Z7737 u28 28) u44 44),(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z4082⟩,⟨⟨Z897,Z5288,Z897,Z897⟩,⟨(R u57 Z2086 57),(R (R Z6772 u4 4) u68 68),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3206 126),(R Z4599 u107 107)⟩⟩,⟨⟨⟨(R Z295 u102 102),(R Z4877 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1182,Z5707,Z1182,Z1182⟩,⟨(R Z2450 u107 107),Z6926,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3568⟩,⟨⟨(R Z491 u90 90),(R Z5021 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 Z1595 93),(R Z5813 u107 107),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7446 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3825⟩,⟨⟨(R u71 Z746 71),(R Z5177 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 Z1850 116),(R Z6639 u44 44),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u57 Z2940 57),(R Z4168 u84 84)⟩,⟨⟨(R (R (R Z995 u4 4) u28 28) u52 52),Z5312,(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,⟨(R (R Z2160 u44 44) u58 58),(R (R Z6794 u4 4) u68 68),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,(R Z3263 u125 125),Z4704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4761 u76 76) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1092,(R Z5623 u107 107),Z1092,Z1092⟩,⟨(R Z2289 u107 107),(R (R (R Z6829 u4 4) u28 28) u68 68),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3390⟩,⟨⟨(R u71 Z333 71),(R Z4915 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1373 91),(R (R Z5730 u38 38) u102 102),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u57 Z2512 57),(R Z6996 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3689⟩,⟨⟨(R u93 Z635 93),(R (R (R Z5062 u38 38) u84 84) u102 102),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1656 u128 128),Z5855,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2767 u125 125),Z7534,(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3880⟩,⟨⟨Z800,Z5252,Z800,Z800⟩,⟨(R u7 Z1987 7),(R (R (R Z6738 u4 4) u28 28) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z3019 57),Z4466⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4837 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1121,(R (R Z5653 u38 38) u102 102),Z1121,Z1121⟩,⟨(R (R Z2342 u110 110) u125 125),(R (R Z6851 u4 4) u68 68),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3456⟩,⟨⟨(R u1 Z389 1),Z4981,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1487 93),(R (R Z5752 u38 38) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2585 u58 58),(R Z7078 u44 44),(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3739⟩,⟨⟨Z680,(R Z5136 u84 84),Z680,Z680⟩,⟨Z1746,(R (R Z5986 u4 4) u68 68),Z1746,Z1746⟩,⟨Z2838,(R Z7633 u28 28),Z2838,Z2838⟩,(R Z4002 u76 76)⟩,⟨⟨(R u65 Z849 65),Z5273,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2023 71),(R (R Z6755 u4 4) u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u116 Z3105 116),(R (R Z4535 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4860 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1148 7),(R Z5679 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2413,(R (R (R Z6878 u4 4) u44 44) u68 68),Z2413,Z2413⟩,Z3524⟩,⟨⟨(R u26 Z452 26),(R (R Z5005 u38 38) u102 102),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R Z1578 u27 27),Z5785,(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R Z2638 u52 52),Z7299,(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3787⟩,⟨⟨(R u7 Z716 7),(R Z5156 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1813 u107 107),(R Z6155 u44 44),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2877,(R (R Z7750 u28 28) u44 44),Z2877,Z2877⟩,Z4107⟩,⟨⟨(R Z913 u84 84),Z5293,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2115 121),(R (R Z6776 u4 4) u68 68),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3231,(R Z4618 u107 107)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z4887 u76 76),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1205 u56 56),(R (R Z5711 u38 38) u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2463,Z6938,Z2463,Z2463⟩,Z3611⟩,⟨⟨Z500,Z5031,Z500,Z500⟩,⟨Z1614,Z5821,Z1614,Z1614⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7495,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3858⟩,⟨⟨Z758,(R Z5182 u84 84),Z758,Z758⟩,⟨(R u116 Z1861 116),(R (R Z6715 u4 4) u68 68),(R u116 Z1861 116),(R u116 Z1861 116)⟩,(R u57 Z2944 57),Z4206⟩,⟨⟨Z1046,Z5592,Z1046,Z1046⟩,⟨Z2171,(R (R Z6798 u4 4) u68 68),Z2171,Z2171⟩,Z3325,(R Z4734 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4774 u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1100 u30 30),Z5628,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z6834 u4 4) u68 68),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3425⟩,⟨⟨(R u7 Z338 7),Z4925,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1385 91),(R (R Z5734 u38 38) u102 102),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u121 Z2541 121),(R Z7043 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3708⟩,⟨⟨Z652,(R Z5066 u84 84),Z652,Z652⟩,⟨(R u1 Z1674 1),Z5862,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u62 Z2777 62),Z7541,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3884⟩,⟨⟨(R Z807 u76 76),(R (R (R Z5259 u38 38) u102 102) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u7 Z1995 7),(R (R Z6742 u4 4) u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3030 57),Z4486⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4847 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1126,(R (R Z5657 u38 38) u102 102),Z1126,Z1126⟩,⟨(R u62 Z2351 62),(R (R (R Z6859 u4 4) u44 44) u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3471⟩,⟨⟨(R u1 Z398 1),Z4987,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),Z5763,(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,⟨(R u116 Z2598 116),(R Z7130 u28 28),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3760⟩,⟨⟨Z689,(R (R (R Z5140 u38 38) u84 84) u102 102),Z689,Z689⟩,⟨(R Z1760 u102 102),(R (R Z6002 u4 4) u68 68),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2851,(R Z7647 u28 28),Z2851,Z2851⟩,(R Z4010 u76 76)⟩,⟨⟨Z864,(R Z5278 u107 107),Z864,Z864⟩,⟨(R Z2055 u56 56),(R (R Z6759 u4 4) u68 68),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4546 u38 38) u102 102)⟩⟩,⟨⟨⟨Z247,(R Z4866 u76 76),Z247,Z247⟩,⟨(R u71 Z1163 71),Z5687,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2430,(R Z6897 u44 44),Z2430,Z2430⟩,Z3530⟩,⟨⟨(R u26 Z459 26),(R (R Z5010 u38 38) u102 102),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u93 Z1582 93),(R Z5792 u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u116 Z2649 116),Z7314,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3805⟩,⟨⟨(R u7 Z723 7),(R (R Z5164 u84 84) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1817 u107 107),Z6374,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7820,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,(R Z4138 u84 84)⟩,⟨⟨Z917,Z5299,Z917,Z917⟩,⟨(R u121 Z2128 121),(R (R (R Z6783 u4 4) u28 28) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3235 u64 64),Z4634⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z4893 u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1217 120),(R (R Z5716 u38 38) u102 102),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6946,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,Z3615⟩,⟨⟨(R u91 Z531 91),Z5037,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5827,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2740,Z7506,Z2740,Z2740⟩,Z3862⟩,⟨⟨Z771,(R Z5192 u84 84),Z771,Z771⟩,⟨(R Z1894 u38 38),(R (R Z6719 u4 4) u68 68),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R (R u57 Z2948 57) u58 58),Z4226⟩,⟨⟨(R u93 Z1058 93),(R (R (R Z5599 u38 38) u102 102) u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z2187 u110 110),(R (R (R Z6802 u4 4) u44 44) u68 68),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3337,(R Z4741 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4780 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1104,Z5637,Z1104,Z1104⟩,⟨Z2316,(R (R (R Z6841 u4 4) u28 28) u68 68),Z2316,Z2316⟩,Z3437⟩,⟨⟨(R u71 Z362 71),Z4929,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R Z5739 u38 38) u102 102),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R u121 Z2550 121),Z7061,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3715⟩,⟨⟨Z663,(R Z5115 u84 84),Z663,Z663⟩,⟨(R u65 Z1695 65),(R (R Z5958 u4 4) u68 68),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2803 126),(R Z7548 u44 44),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3899⟩,⟨⟨(R u1 Z814 1),(R (R Z5263 u38 38) u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2010 71),(R (R Z6747 u4 4) u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z3055 121),Z4508⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4851 u38 38) u76 76) u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5662 u38 38) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u62 Z2364 62),(R (R Z6864 u4 4) u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3501⟩,⟨⟨(R u65 Z418 65),(R Z4993 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5768,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2611,Z7149,Z2611,Z2611⟩,Z3775⟩,⟨⟨(R Z701 u110 110),(R (R (R Z5144 u38 38) u84 84) u102 102),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R Z1764 u102 102),(R (R Z6018 u4 4) u68 68),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u120 Z2855 120),(R (R Z7693 u28 28) u44 44),(R u120 Z2855 120),(R u120 Z2855 120)⟩,(R Z4042 u76 76)⟩,⟨⟨(R u26 Z879 26),(R Z5284 u107 107),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u120 Z2075 120),(R (R Z6765 u4 4) u68 68),(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u62 Z3182 62),(R Z4554 u107 107)⟩⟩,⟨⟨⟨Z284,(R (R Z4872 u76 76) u107 107),Z284,Z284⟩,⟨(R u71 Z1171 71),Z5696,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2441,Z6920,Z2441,Z2441⟩,Z3550⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5016,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5798 u107 107),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u116 Z2694 116),Z7402,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3821⟩,⟨⟨(R u71 Z739 71),(R Z5170 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R Z6554 u28 28) u44 44),(R (R (R Z1843 u4 4) u44 44) u52 52),(R (R (R Z1843 u4 4) u44 44) u52 52)⟩,(R u120 (R u116 Z2923 116) 120),(R (R (R Z4148 u38 38) u84 84) u102 102)⟩,⟨⟨(R u91 Z954 91),Z5305,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z2143,(R (R Z6788 u4 4) u68 68),Z2143,Z2143⟩,(R (R Z3258 u125 125) u128 128),Z4659⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z4904 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1228 120),(R (R (R Z5720 u38 38) u102 102) u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2498,Z6953,Z2498,Z2498⟩,Z3620⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),Z5043,(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1638,Z5834,Z1638,Z1638⟩,⟨Z2745,(R Z7518 u44 44),Z2745,Z2745⟩,Z3868⟩,⟨⟨Z780,Z5241,Z780,Z780⟩,⟨(R Z1920 u102 102),(R (R Z6726 u4 4) u68 68),(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u121 Z2955 121),Z4237⟩,⟨⟨Z1076,(R (R Z5603 u38 38) u102 102),Z1076,Z1076⟩,⟨Z2209,(R (R Z6811 u4 4) u68 68),Z2209,Z2209⟩,Z3376,(R Z4746 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25599 ok25599)
