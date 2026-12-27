import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s38562 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 8560289124092278980616) (lf 90117)) (node (lf 29139809902627) (lf 112158642372632) (lf 118753161953348) (lf 29139809902627)) (node (lf 44535388921869) (lf 123151745499194) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 1130514567479771162) (lf 7315693613) (lf 7315693613))) (node (node (lf 109960357789828) (lf 85767946993675) (lf 8191029990041315360788) (lf 109960357789828)) (node (lf 130303739125901) (lf 8486421093999130017820) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933972254741) (lf 13690945612) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264583272) (lf 1130525563669954602) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 11879456909) (lf 125351036928007) (lf 7453250302382673575962) (lf 11879456909)) (node (lf 12819308711) (lf 1117009263874179112) (lf 12819308711) (lf 12819308711)) (node (lf 6241869853) (lf 16643981418) (lf 6241869853) (lf 6241869853)) (node (lf 3244303) (lf 138004682096708) (lf 3244303) (lf 3244303))) (node (node (lf 86871821664394) (lf 126452897923174) (lf 999890383050162214) (lf 86871821664394)) (node (lf 124258908455107) (lf 105557411708980) (lf 124258908455107) (lf 124258908455107)) (node (lf 61029942616135) (lf 1130500272888872972) (lf 61029942616135) (lf 61029942616135)) (node (lf 3408193) (lf 8191029983444245594120) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1138823) (lf 3187075) (lf 8559955859918876213260) (lf 1138823)) (node (lf 1368103) (lf 123153758814232) (lf 1044949469739221062) (lf 1368103)) (node (lf 5436465227) (lf 1032250) (lf 5436465227) (lf 5436465227)) (node (lf 16040706222) (lf 1130507971080994852) (lf 16040706222) (lf 16040706222))) (node (node (lf 81000834017453136398098442) (lf 126453166161960) (lf 999900282278887444) (lf 81000834017453136398098442)) (node (lf 3288719399) (lf 8412724189696705167388) (lf 3288719399) (lf 3288719399)) (node (lf 7986733127) (lf 1008922871206723668) (lf 7986733127) (lf 7986733127)) (node (lf 1007709) (lf 1103500667773452336) (lf 1007709) (lf 1007709))) (node (node (lf 12013707411) (lf 12886040640) (lf 792723699068698660) (lf 12013707411)) (node (lf 32439015923739) (lf 8456585256) (lf 32439015923739) (lf 32439015923739)) (node (lf 105785658228184424664121374) (lf 138004682154094) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277083) (lf 1130525566220091472) (lf 3277083) (lf 3277083))) (node (node (lf 1302559) (lf 85767946993688) (lf 8781695107665167712298) (lf 1302559)) (node (lf 48933166964805) (lf 1117004865827602484) (lf 48933166964805) (lf 48933166964805)) (node (lf 135805324288167) (lf 1103472078591655956) (lf 135805324288167) (lf 135805324288167)) (node (lf 3195211) (lf 828753600028393480) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 9060024331) (lf 765688907030675468) (lf 1409392645)) (node (lf 57727649128485) (lf 85770363011100) (lf 57727649128485) (lf 57727649128485)) (node (lf 1071978771065200842) (lf 12885934144) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2007251) (lf 1103478676869480486) (lf 2007251) (lf 2007251))) (node (node (lf 253963) (lf 94565113888779) (lf 6125057705276382412822) (lf 253963)) (node (lf 12819226791) (lf 1008900880973791272) (lf 12819226791) (lf 12819226791)) (node (lf 53332287332425) (lf 123152416637018) (lf 53332287332425) (lf 53332287332425)) (node (lf 14093884496544902529118) (lf 118759604838488) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 117108525670547) (lf 1008922873824018516) (lf 1044925280483311652) (lf 117108525670547)) (node (lf 11732696719620923834398) (lf 94565114003500) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101321433) (lf 134702523547656) (lf 15101321433) (lf 15101321433)) (node (lf 3457321) (lf 5460866824533992112136) (lf 3457321) (lf 3457321))) (node (node (lf 14966841503) (lf 954857684640038936) (lf 8191291214212866113584) (lf 14966841503)) (node (lf 48933703852041) (lf 123153758814260) (lf 48933703852041) (lf 48933703852041)) (node (lf 66527500738601) (lf 1130531059751780372) (lf 66527500738601) (lf 66527500738601)) (node (lf 3359067) (lf 792708305905909768) (lf 3359067) (lf 3359067)))) (node (node (node (lf 581639) (lf 123154362794008) (lf 1071933684510654476) (lf 581639)) (node (lf 94569476931722) (lf 918820090991296540) (lf 94569476931722) (lf 94569476931722)) (node (lf 1008921229322158224) (lf 125357748158536) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 958549) (lf 1103509463195516966) (lf 958549) (lf 958549))) (node (node (lf 1302663) (lf 1105972) (lf 101165136658454) (lf 1302663)) (node (lf 864788446912544912) (lf 7114014760) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136354006204616) (lf 9150612004428334268512) (lf 136354006204616) (lf 136354006204616)) (node (lf 3350935) (lf 1130525565012131902) (lf 3350935) (lf 3350935))) (node (node (lf 48929945329673) (lf 9329164378) (lf 7969786164642314584102) (lf 48929945329673)) (node (lf 17248559295) (lf 1035922479141044268) (lf 17248559295) (lf 17248559295)) (node (lf 1876069) (lf 1103509461182251016) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 666607516205088776) (lf 3424565) (lf 3424565))) (node (node (lf 2886000675) (lf 8456192024) (lf 127555697705030) (lf 2886000675)) (node (lf 58829979623499) (lf 109957203165242) (lf 58829979623499) (lf 58829979623499)) (node (lf 61030211084363) (lf 137998776188950) (lf 61030211084363) (lf 61030211084363)) (node (lf 3424613) (lf 999873890375729160) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548871) (lf 3391859) (lf 6051198665889813790732) (lf 548871)) (node (lf 55528357437477) (lf 14227767320) (lf 999913472794427460) (lf 55528357437477)) (node (lf 44535388872717) (lf 737338) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 1130531060154433562) (lf 15906480301) (lf 15906480301))) (node (node (lf 221195) (lf 94560953106439) (lf 6493992585651732906004) (lf 221195)) (node (lf 103915728511117) (lf 954848888949997596) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762974726246480931749908) (lf 123158993305676) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303956054201) (lf 1130534359763107882) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14026940553) (lf 9329000506) (lf 972862187813519386) (lf 14026940553)) (node (lf 12819161239) (lf 7114276904) (lf 12819161239) (lf 12819161239)) (node (lf 6241820749) (lf 134699302215688) (lf 6241820749) (lf 6241820749)) (node (lf 3195157) (lf 134704670638150) (lf 3195157) (lf 3195157))) (node (node (lf 1279072873654468628) (lf 1138794) (lf 7969930279830390702118) (lf 1279072873654468628)) (node (lf 55530505183301) (lf 475188) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029808365607) (lf 1130507969470382092) (lf 61029808365607) (lf 61029808365607)) (node (lf 3547567) (lf 6125057697579801018376) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1204363) (lf 3416479) (lf 6493929530858903093260) (lf 1204363)) (node (lf 10847144907794593103878) (lf 126452293746712) (lf 1071975465952673862) (lf 10847144907794593103878)) (node (lf 5302214727) (lf 8486421113790339317824) (lf 5302214727) (lf 5302214727)) (node (lf 974947) (lf 1103492970386636836) (lf 974947) (lf 974947))) (node (node (lf 95118293049477) (lf 1138728) (lf 1044916484390289428) (lf 95118293049477)) (node (lf 4228243499) (lf 1008892086894460956) (lf 4228243499) (lf 4228243499)) (node (lf 12618104422856315781142) (lf 8486511196778003169364) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 2056429) (lf 1103509463866605616) (lf 2056429) (lf 2056429))) (node (node (lf 14161207443) (lf 109960223211592) (lf 8191147092427720228900) (lf 14161207443)) (node (lf 11585104749883086422042) (lf 864785690750517292) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123160269275294) (lf 1130484879457419272) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440925) (lf 1130534362313244752) (lf 3440925) (lf 3440925))) (node (node (lf 4228112407) (lf 10469212184) (lf 972878686393663536) (lf 4228112407)) (node (lf 57729796874311) (lf 1026937269984591924) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870068535266394278) (lf 1130496974890811412) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178833) (lf 7969741112153366380552) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630814725) (lf 9060024344) (lf 7969759128750899150860) (lf 4630814725)) (node (lf 1400875) (lf 7822194192156302082076) (lf 1400875) (lf 1400875)) (node (lf 12396576851988690042896) (lf 112163608428616) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023635) (lf 1103486373450989606) (lf 2023635) (lf 2023635))) (node (node (lf 385055) (lf 11543863340) (lf 8191093041535610290198) (lf 385055)) (node (lf 35737416622125) (lf 1116987273641295912) (lf 35737416622125) (lf 35737416622125)) (node (lf 48933972287513) (lf 125351439925338) (lf 48933972287513) (lf 48933972287513)) (node (lf 17249018081) (lf 134705745166440) (lf 17249018081) (lf 17249018081))) (node (node (lf 116558702747794) (lf 1117009264881107028) (lf 1071946878650204196) (lf 116558702747794)) (node (lf 105565935485086) (lf 8412580083304722071596) (lf 105565935485086) (lf 105565935485086)) (node (lf 17248821457) (lf 134699301765128) (lf 17248821457) (lf 17248821457)) (node (lf 3260715) (lf 6272523563778688778248) (lf 3260715) (lf 3260715))) (node (node (lf 12953297041) (lf 1116987273641295896) (lf 936853188446388286) (lf 12953297041)) (node (lf 119311039013001) (lf 125352782102580) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282128667113555558440) (lf 1130493676490096662) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3490139) (lf 101164197117960) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122313) (lf 1105944) (lf 1071933684510670860) (lf 1122313)) (node (lf 26941055131661) (lf 1035913683047759900) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 136352864600136) (lf 6107603027) (lf 6107603027)) (node (lf 2007253) (lf 1130500274902138922) (lf 2007253) (lf 2007253))) (node (node (lf 1695903) (lf 136348770959412) (lf 82468070260758) (lf 1695903)) (node (lf 105564995960976) (lf 1026926274868150312) (lf 105564995960976) (lf 105564995960976)) (node (lf 51133398212635) (lf 136354475212896) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178761) (lf 16442245188) (lf 3178761) (lf 3178761))) (node (node (lf 50029725442067) (lf 15033171979) (lf 101166210400294) (lf 50029725442067)) (node (lf 12953526449) (lf 123156845821996) (lf 12953526449) (lf 12953526449)) (node (lf 107598678076773038304280612) (lf 666609718516678668) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3359035) (lf 8191020976244990836744) (lf 3359035) (lf 3359035))) (node (node (lf 6644129827) (lf 1008911876090232856) (lf 1071967774337515594) (lf 6644129827)) (node (lf 99740291179273090748661770) (lf 1008918473160097850) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076801067) (lf 1103500666028621846) (lf 61030076801067) (lf 61030076801067)) (node (lf 3408231) (lf 972852292208869384) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548883) (lf 3252619) (lf 828743704692031500) (lf 548883)) (node (lf 88255274378863047984037892) (lf 125351037190168) (lf 1071975465952673860) (lf 88255274378863047984037892)) (node (lf 130305886871693) (lf 15301640250) (lf 130305886871693) (lf 130305886871693)) (node (lf 69826438324303) (lf 1103475378200330276) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1269899) (lf 9328558120) (lf 828755799856988180) (lf 1269899)) (node (lf 6936768500368374268044) (lf 116558702215196) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1098997070630109332) (lf 1026932873683042380) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 9445854497302812229816) (lf 1130507971886301232) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1204243) (lf 136348502523962) (lf 7674593222366639472676) (lf 1204243)) (node (lf 1107986675349635222) (lf 15033172008) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510338139) (lf 134701181263908) (lf 6510338139) (lf 6510338139)) (node (lf 3227927) (lf 134706147213382) (lf 3227927) (lf 3227927))) (node (node (lf 10537361557) (lf 1032199) (lf 7969786166841337839658) (lf 10537361557)) (node (lf 97926681079912863791333380) (lf 12885426228) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808136231) (lf 1130517865075179532) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342661) (lf 7010501413119470108680) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1597587) (lf 3539325) (lf 7453223273088327909388) (lf 1597587)) (node (lf 1035923583015338118) (lf 1032216) (lf 8781650089261079969866) (lf 1035923583015338118)) (node (lf 7449731143) (lf 105560230543424) (lf 7449731143) (lf 7449731143)) (node (lf 1007667) (lf 1103503965503078436) (lf 1007667) (lf 1007667))) (node (node (lf 6346382602072256233604) (lf 9329164328) (lf 1044916484390305812) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 10469851164) (lf 7449600047) (lf 7449600047)) (node (lf 8120901717) (lf 125358553464916) (lf 8120901717) (lf 8120901717)) (node (lf 2105533) (lf 16443179076) (lf 2105533) (lf 2105533))) (node (node (lf 29139004497941) (lf 109960223506504) (lf 101166076182564) (lf 29139004497941)) (node (lf 1564735) (lf 94565113954348) (lf 1564735) (lf 1564735)) (node (lf 53332690051153) (lf 1103472077786349576) (lf 53332690051153) (lf 53332690051153)) (node (lf 3162407) (lf 1103512765085892696) (lf 3162407) (lf 3162407))) (node (node (lf 1302679) (lf 3489988632) (lf 855780690921766960) (lf 1302679)) (node (lf 57729259986953) (lf 123151745499188) (lf 57729259986953) (lf 57729259986953)) (node (lf 1108016365720846502) (lf 138001058529300) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375445) (lf 6494019600652427411464) (lf 3375445) (lf 3375445)))) (node (node (node (lf 10000375941) (lf 3892510731) (lf 8560081960708442816524) (lf 10000375941)) (node (lf 58827831894059) (lf 918820090991247388) (lf 58827831894059) (lf 58827831894059)) (node (lf 123709085573325) (lf 9150539933640156676168) (lf 123709085573325) (lf 123709085573325)) (node (lf 2056371) (lf 134701315047462) (lf 2056371) (lf 2056371))) (node (node (lf 1187979) (lf 9060171828) (lf 747680006213517334) (lf 1187979)) (node (lf 35737416605713) (lf 112155286732840) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526426767385) (lf 126452293746778) (lf 66526426767385) (lf 66526426767385)) (node (lf 3187075) (lf 138001460527166) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 9329000538) (lf 8781650068370359042084) (lf 1237015)) (node (lf 21475369008) (lf 7822338316140471222316) (lf 21475369008) (lf 21475369008)) (node (lf 7181492323) (lf 1103492968507588616) (lf 7181492323) (lf 7181492323)) (node (lf 3522861) (lf 630578719320277000) (lf 3522861) (lf 3522861))) (node (node (lf 105563720745104) (lf 125351036878872) (lf 111063023042628) (lf 105563720745104)) (node (lf 118761216090248) (lf 8456585268) (lf 118761216090248) (lf 118761216090248)) (node (lf 128108608659657) (lf 1103478675795738646) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342687) (lf 999900281473581064) (lf 3342687) (lf 3342687)))) (node (node (node (lf 79790579942186610048679940) (lf 9060728856) (lf 8781559983183671934988) (lf 79790579942186610048679940)) (node (lf 11068532859376786292748) (lf 7822284264148849655836) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107586579) (lf 8486457149184428113996) (lf 6107586579) (lf 6107586579)) (node (lf 8523800679) (lf 138000118349866) (lf 8523800679) (lf 8523800679))) (node (node (lf 1140957193) (lf 109955995090955) (lf 972859988790263830) (lf 1140957193)) (node (lf 3557187603) (lf 1008918473160097832) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825608357357961290) (lf 1035953267077333092) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326217) (lf 134704133701700) (lf 3326217) (lf 3326217))) (node (node (lf 50031738707987) (lf 15301959780) (lf 999900283486847014) (lf 50031738707987)) (node (lf 9445602264933595545776) (lf 1026915281496997932) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 128108474425509) (lf 1103464381473275916) (lf 128108474425509) (lf 128108474425509)) (node (lf 3506491) (lf 6124994647185017716744) (lf 3506491) (lf 3506491))) (node (node (lf 15235063971) (lf 109957203165208) (lf 999917876880851032) (lf 15235063971)) (node (lf 927853687049044106) (lf 13690830906) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 109412288176133265261609002) (lf 1130493676758532122) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3342697) (lf 7674755336560062316552) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1138821) (lf 3449251) (lf 7453151215494289850380) (lf 1138821)) (node (lf 125355869642914) (lf 8456454168) (lf 999910174259494982) (lf 125355869642914)) (node (lf 1062963875027697804) (lf 126452293746746) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 13503584176538181550126) (lf 1130500274499485732) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 42334217805837) (lf 105562444922920) (lf 101165002440724) (lf 42334217805837)) (node (lf 8707709974640019669132) (lf 1035913683048022044) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6376071191) (lf 112158642618444) (lf 6376071191) (lf 6376071191)) (node (lf 1040507) (lf 138000521019440) (lf 1040507) (lf 1040507))) (node (node (lf 3422773267) (lf 1026926277485690944) (lf 7969759141945038684196) (lf 3422773267)) (node (lf 16644571321) (lf 125352782102568) (lf 16644571321) (lf 16644571321)) (node (lf 8523604059) (lf 16845283398) (lf 8523604059) (lf 8523604059)) (node (lf 3424537) (lf 1130525565817438282) (lf 3424537) (lf 3424537))) (node (node (lf 10537312397) (lf 774704900767711256) (lf 936842186350706730) (lf 10537312397)) (node (lf 6912794691) (lf 112156226453556) (lf 6912794691) (lf 6912794691)) (node (lf 131407277777123) (lf 1130534357749841932) (lf 131407277777123) (lf 131407277777123)) (node (lf 3260743) (lf 7969732104954111623176) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 3441023) (lf 8781388846397831544844) (lf 872488965)) (node (lf 26940786663433) (lf 954848888546983964) (lf 8560289163674697580624) (lf 26940786663433)) (node (lf 16040730831) (lf 125357211287616) (lf 16040730831) (lf 16040730831)) (node (lf 111830139851395718072385586) (lf 1103512761596231716) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 7527046286980775231620) (lf 954857688062918700) (lf 8560262109091584475156) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 94561892663336) (lf 16040468655) (lf 16040468655)) (node (lf 6510288921) (lf 136353669906516) (lf 6510288921) (lf 6510288921)) (node (lf 1153058959936815292) (lf 138002266783818) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 46732801187861) (lf 112159515033676) (lf 1044936279626416164) (lf 46732801187861)) (node (lf 69823216705583) (lf 918828887084318764) (lf 69823216705583) (lf 69823216705583)) (node (lf 1585320401457348696) (lf 1103475376321282056) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309863) (lf 1130534363252768862) (lf 3309863) (lf 3309863))) (node (node (lf 12819095707) (lf 94561490010136) (lf 972874282441424944) (lf 12819095707)) (node (lf 57730333745221) (lf 8456454196) (lf 57730333745221) (lf 57730333745221)) (node (lf 66527500755017) (lf 1130514567077117972) (lf 66527500755017) (lf 66527500755017)) (node (lf 3539285) (lf 8191120055436793167880) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1105927) (lf 116557292929048) (lf 936849886958714892) (lf 1105927)) (node (lf 90068884532267570048622602) (lf 1026906483658752028) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 123709085524113) (lf 109959619231816) (lf 123709085524113) (lf 123709085524113)) (node (lf 9224480056518695862450) (lf 1130517866820010022) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695889) (lf 9060433972) (lf 828759098526138390) (lf 1695889)) (node (lf 11215908654132681342992) (lf 136347495333928) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136904298930377) (lf 1032282) (lf 136904298930377) (lf 136904298930377)) (node (lf 3252619) (lf 1103496270666399806) (lf 3252619) (lf 3252619))) (node (node (lf 86871553228934) (lf 1138778) (lf 8781415882289246978086) (lf 86871553228934)) (node (lf 106115691389105) (lf 918828890439909420) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369789635) (lf 1103500665089097736) (lf 15369789635) (lf 15369789635)) (node (lf 3309873) (lf 6124985639985762959368) (lf 3309873) (lf 3309873))) (node (node (lf 123158188490896) (lf 6040272920) (lf 127555697705028) (lf 123158188490896)) (node (lf 1044953874766045320) (lf 105559156588602) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 136355080093924) (lf 1130507970141470742) (lf 136355080093924) (lf 136355080093924)) (node (lf 3514795) (lf 74771488866312) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605869320014209030) (lf 85765799510027) (lf 6051207677487115059220) (lf 79791760605869320014209030)) (node (lf 97318390292621) (lf 900805693421453340) (lf 97318390292621) (lf 97318390292621)) (node (lf 1744981) (lf 1008918473160212556) (lf 1744981) (lf 1744981)) (node (lf 2040055) (lf 1130514568553513002) (lf 2040055) (lf 2040055))) (node (node (lf 5435957257) (lf 116553870163979) (lf 828753601236353050) (lf 5435957257)) (node (lf 1387172460461703188) (lf 116554273030184) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584825607806998102042) (lf 15435907174) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3293453) (lf 134705073340484) (lf 3293453) (lf 3293453))) (node (node (lf 85232590957989897410068490) (lf 15435874315) (lf 972868784883269670) (lf 85232590957989897410068490)) (node (lf 5033746499) (lf 94566456573996) (lf 5033746499) (lf 5033746499)) (node (lf 1099005867797004452) (lf 1103473177566429196) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3277119) (lf 675614715594063880) (lf 3277119) (lf 3277119))) (node (node (lf 12013887651) (lf 112156226453528) (lf 1071978769453793374) (lf 12013887651)) (node (lf 1679437) (lf 1008922871206674490) (lf 1679437) (lf 1679437)) (node (lf 7315742821) (lf 138001058578458) (lf 7315742821) (lf 7315742821)) (node (lf 3457387) (lf 8560226073697495678984) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 155653) (lf 3309935) (lf 8781650052977196253192) (lf 155653)) (node (lf 55528088969251) (lf 116554273030168) (lf 122052099489860) (lf 55528088969251)) (node (lf 51132458688581) (lf 125351037190202) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315497005) (lf 1130517866014703642) (lf 7315497005) (lf 7315497005))) (node (node (lf 109960827576454) (lf 10469212171) (lf 828747003763834900) (lf 109960827576454)) (node (lf 103915728511141) (lf 918820093004709916) (lf 103915728511141) (lf 103915728511141)) (node (lf 102762974726248130400632900) (lf 112158642487372) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693419988264583256) (lf 1103509463463952426) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 14026940557) (lf 125353654517818) (lf 7674611231267590848538) (lf 14026940557)) (node (lf 12819308695) (lf 116556688949288) (lf 12819308695) (lf 12819308695)) (node (lf 6510321749) (lf 1032298) (lf 6510321749) (lf 6510321749)) (node (lf 3260687) (lf 138002265882694) (lf 3260687) (lf 3260687))) (node (node (lf 1286173) (lf 126452293746699) (lf 1044926379994955814) (lf 1286173)) (node (lf 55530505150531) (lf 112155286782004) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029942616103) (lf 134702523580428) (lf 61029942616103) (lf 61029942616103)) (node (lf 3440961) (lf 6051225685288554807304) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1204359) (lf 3219847) (lf 8781316788803793485836) (lf 1204359)) (node (lf 10846892702916925472774) (lf 125351439925272) (lf 1071971067906097222) (lf 10846892702916925472774)) (node (lf 5436465223) (lf 136347898544186) (lf 5436465223) (lf 5436465223)) (node (lf 131407076245678) (lf 134701180813348) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 95118293082253) (lf 9329000488) (lf 1044936278552674324) (lf 95118293082253)) (node (lf 4228259887) (lf 1008892085552283676) (lf 4228259887) (lf 4228259887)) (node (lf 6375923735) (lf 116555346821204) (lf 6375923735) (lf 6375923735)) (node (lf 893021) (lf 1130522265537675312) (lf 893021) (lf 893021))) (node (node (lf 14161191059) (lf 918844280247222283) (lf 7453277329477995986980) (lf 14161191059)) (node (lf 11585104751532957909034) (lf 16643981352) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15034212558) (lf 1103458883646619656) (lf 15034212558) (lf 15034212558)) (node (lf 3293467) (lf 1103509466014089296) (lf 3293467) (lf 3293467))) (node (node (lf 2080595991) (lf 1008892084880637976) (lf 101166881488944) (lf 2080595991)) (node (lf 57729259987013) (lf 112158642372660) (lf 57729259987013) (lf 57729259987013)) (node (lf 131407143526567) (lf 1130493676355878932) (lf 131407143526567) (lf 131407143526567)) (node (lf 3244363) (lf 7010510420318724866056) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483134469) (lf 1138695) (lf 765688907164893196) (lf 2483134469)) (node (lf 57727112224777) (lf 774704901304713244) (lf 57727112224777) (lf 57727112224777)) (node (lf 1712209) (lf 7822338331533634011208) (lf 1712209) (lf 1712209)) (node (lf 2007219) (lf 1130500274633703462) (lf 2007219) (lf 2007219))) (node (node (lf 385035) (lf 94567328989228) (lf 6272631657866327261206) (lf 385035)) (node (lf 16040452263) (lf 1035922479140667432) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769429) (lf 15033172058) (lf 66526963769429) (lf 66526963769429)) (node (lf 14093884496544902529086) (lf 138003206307928) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 117108525670533) (lf 14228185172) (lf 1071946878650187812) (lf 117108525670533)) (node (lf 11732696719070832476190) (lf 11543199788) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 15101321425) (lf 138001058430984) (lf 15101321425) (lf 15101321425)) (node (lf 3162411) (lf 5534653800828964536328) (lf 3162411) (lf 3162411))) (node (node (lf 12953313437) (lf 1008900880973791256) (lf 8191327243009885143088) (lf 12953313437)) (node (lf 57729796874249) (lf 125351439925300) (lf 57729796874249) (lf 57729796874249)) (node (lf 57731139051561) (lf 1130534358286712852) (lf 57731139051561) (lf 57731139051561)) (node (lf 3391835) (lf 7674638242969750470664) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122439) (lf 7113736199) (lf 909804095509413900) (lf 1122439)) (node (lf 95668988559498) (lf 954848888547131420) (lf 95668988559498) (lf 95668988559498)) (node (lf 1008921229187940496) (lf 126457259802696) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958517) (lf 1103512761730449446) (lf 958517) (lf 958517))) (node (node (lf 1433735) (lf 425995) (lf 936849887629803542) (lf 1433735)) (node (lf 105564995961004) (lf 475176) (lf 105564995961004) (lf 105564995961004)) (node (lf 136354476007624) (lf 126458870415456) (lf 136354476007624) (lf 136354476007624)) (node (lf 3449251) (lf 1103509464806129726) (lf 3449251) (lf 3449251))) (node (node (lf 1261056275853262868) (lf 1026943869671735392) (lf 8560081975002093977638) (lf 1261056275853262868)) (node (lf 106115557171377) (lf 94565114265644) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731139018789) (lf 1130531058946473992) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473717) (lf 666607516339306504) (lf 3473717) (lf 3473717))) (node (node (lf 3422871587) (lf 900825483422728216) (lf 130854232637510) (lf 3422871587)) (node (lf 58829979639883) (lf 1035937872303685690) (lf 58829979639883) (lf 58829979639883)) (node (lf 61030211084331) (lf 1130514567211335702) (lf 61030211084331) (lf 61030211084331)) (node (lf 3457381) (lf 1044909887320522760) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286731) (lf 3424627) (lf 6124985642184786214924) (lf 286731)) (node (lf 55528894308389) (lf 1117009263874179096) (lf 1044949469739221060) (lf 55528894308389)) (node (lf 51132458639373) (lf 8456454202) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 1130534358689366042) (lf 1957999) (lf 1957999))) (node (node (lf 352267) (lf 94567060045864) (lf 828753600833699860) (lf 352267)) (node (lf 130304007577741) (lf 8412670146501176623132) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400518164) (lf 9150593979034708475980) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 136904835801273) (lf 134702523875376) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1450129) (lf 475143) (lf 8191327230915257237530) (lf 1450129)) (node (lf 855785096216887446) (lf 737320) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 6241820701) (lf 137998105485324) (lf 6241820701) (lf 6241820701)) (node (lf 3227925) (lf 134705073340486) (lf 3227925) (lf 3227925))) (node (node (lf 1279072873654468620) (lf 16644104312) (lf 8191327237512327004198) (lf 1279072873654468620)) (node (lf 55531042054213) (lf 918839882200645684) (lf 55531042054213) (lf 55531042054213)) (node (lf 56631493189671) (lf 134699570216972) (lf 56631493189671) (lf 56631493189671)) (node (lf 3178821) (lf 6272631650169745866760) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335435) (lf 3441021) (lf 8781325796003048243212) (lf 1335435)) (node (lf 11745419427) (lf 868376) (lf 1044957166320730182) (lf 11745419427)) (node (lf 6375989323) (lf 112163071557696) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 1130514568150859812) (lf 974931) (lf 974931))) (node (node (lf 112710479093893) (lf 136348502523944) (lf 936830091722801172) (lf 112710479093893)) (node (lf 7449468971) (lf 125354795368476) (lf 7449468971) (lf 7449468971)) (node (lf 1777753) (lf 123159530176596) (lf 1777753) (lf 1777753)) (node (lf 2056381) (lf 1103512762401538096) (lf 2056381) (lf 2056381))) (node (node (lf 7748434236364146507923) (lf 1008916276754251848) (lf 8560081973902582349860) (lf 7748434236364146507923)) (node (lf 12953559213) (lf 918828887084269612) (lf 12953559213) (lf 12953559213)) (node (lf 123160269275294) (lf 1103464381204840456) (lf 123160269275294) (lf 123160269275294)) (node (lf 3490077) (lf 1103503968992739416) (lf 3490077) (lf 3490077))) (node (node (lf 6375596055) (lf 1116978477548142616) (lf 999900284157935664) (lf 6375596055)) (node (lf 44535120453641) (lf 116555346772020) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071984270166999206) (lf 1103478675661520916) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3211601) (lf 8191102041038283653128) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 9328459800) (lf 8560054939110678544396) (lf 9463472261)) (node (lf 58827026571307) (lf 774704903854850076) (lf 58827026571307) (lf 58827026571307)) (node (lf 12396644407632502292496) (lf 9150503904843137646664) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023603) (lf 1130507971215212582) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 1116987274916986924) (lf 8781388851895389683734) (lf 647199)) (node (lf 35737416622121) (lf 94566456066088) (lf 35737416622121) (lf 35737416622121)) (node (lf 66526426865689) (lf 15301640282) (lf 66526426865689) (lf 66526426865689)) (node (lf 17249018049) (lf 134706147819630) (lf 17249018049) (lf 17249018049))) (node (node (lf 116558232961156) (lf 123154631229530) (lf 8191327236412815376420) (lf 116558232961156)) (node (lf 1581121) (lf 864785693569187884) (lf 1581121) (lf 1581121)) (node (lf 1153045214564909264) (lf 137997836648456) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3309867) (lf 6493884492663606050824) (lf 3309867) (lf 3309867))) (node (node (lf 15100780689) (lf 94566456066072) (lf 972881985465417790) (lf 15100780689)) (node (lf 128107132035209) (lf 15435874356) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807751456828358694338600) (lf 1103473178237517846) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3539291) (lf 101164197134344) (lf 3539291) (lf 3539291)))) (node (node (node (lf 22541666230281) (lf 196619) (lf 7674755338759085572108) (lf 22541666230281)) (node (lf 24741897609229) (lf 85769020981276) (lf 24741897609229) (lf 24741897609229)) (node (lf 745555) (lf 13422805064) (lf 745555) (lf 745555)) (node (lf 8523817079) (lf 138001058709546) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695919) (lf 9060728884) (lf 936831191234412566) (lf 1695919)) (node (lf 105564995944592) (lf 12885426216) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232909905947) (lf 15033417824) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211529) (lf 16844898372) (lf 3211529) (lf 3211529))) (node (node (lf 50031738724379) (lf 15033524320) (lf 909828290939273254) (lf 50031738724379)) (node (lf 141300197695665) (lf 9150593961442522431532) (lf 141300197695665) (lf 141300197695665)) (node (lf 107598678058756990325784612) (lf 1103463281961631756) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3391803) (lf 8559955857719852957704) (lf 3391803) (lf 3391803))) (node (node (lf 11208532131) (lf 105560230330392) (lf 972891881070067792) (lf 11208532131)) (node (lf 99740291233317385855918090) (lf 1026932871938015290) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076604459) (lf 1130525562327777302) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424615) (lf 999873890375745544) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548899) (lf 3375481) (lf 7010429357724455305228) (lf 548899)) (node (lf 125905692565667) (lf 7114276888) (lf 1071984262045827140) (lf 125905692565667)) (node (lf 130306155323533) (lf 125352782102586) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438291535) (lf 1130496975964553252) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1400971) (lf 3892641799) (lf 828759098391920660) (lf 1400971)) (node (lf 8707709976289488486564) (lf 9150539909450900865052) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 134154714497172) (lf 126457528238156) (lf 134154714497172) (lf 134154714497172)) (node (lf 9187586568371679461560) (lf 134701986119728) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1543675923) (lf 136348770959418) (lf 7969741127546529169444) (lf 1543675923)) (node (lf 1107989974287171734) (lf 1117015860944044072) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 69825498701915) (lf 137999850315814) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277079) (lf 138004682096710) (lf 3277079) (lf 3277079))) (node (node (lf 10537361549) (lf 1106046) (lf 8560081977201117233194) (lf 10537361549)) (node (lf 97926681115941660810297348) (lf 918844280247222324) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 65427854647335) (lf 1130525561656688652) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162439) (lf 738665110243147784) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 3359103) (lf 7969732107153134878732) (lf 1597603)) (node (lf 26940786663461) (lf 85765396955164) (lf 8781695125257353756746) (lf 26940786663461)) (node (lf 7449862223) (lf 12885639232) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 1130525563267301412) (lf 811091) (lf 811091))) (node (node (lf 7526974222789667537028) (lf 94561892663303) (lf 7969930269934786052116) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 85770363551772) (lf 11879702699) (lf 11879702699)) (node (lf 5973385241) (lf 9150611997831264501844) (lf 5973385241) (lf 5973385241)) (node (lf 2007277) (lf 16443179078) (lf 2007277) (lf 2007277))) (node (node (lf 46731190542357) (lf 112156226453515) (lf 936849888569327652) (lf 46731190542357)) (node (lf 35738356244511) (lf 11543150636) (lf 35738356244511) (lf 35738356244511)) (node (lf 53332690018385) (lf 1130493675550572552) (lf 53332690018385) (lf 53332690018385)) (node (lf 3211559) (lf 1130534362850115672) (lf 3211559) (lf 3211559))) (node (node (lf 1564831) (lf 116553870016536) (lf 96761721421872) (lf 1564831)) (node (lf 48933703852101) (lf 7114276916) (lf 48933703852101) (lf 48933703852101)) (node (lf 1908841) (lf 1130507970007253012) (lf 1908841) (lf 1908841)) (node (lf 3391829) (lf 7010528434717234380808) (lf 3391829) (lf 3391829)))) (node (node (node (lf 11074117765) (lf 109960223064088) (lf 8781442889593360089100) (lf 11074117765)) (node (lf 58827831861283) (lf 954848888547082268) (lf 58827831861283) (lf 58827831861283)) (node (lf 123709085573321) (lf 1008916274136957000) (lf 123709085573321) (lf 123709085573321)) (node (lf 1859795) (lf 137999849930790) (lf 1859795) (lf 1859795))) (node (node (lf 1187975) (lf 105562444922932) (lf 8191102048734865047574) (lf 1187975)) (node (lf 35737416572945) (lf 116553870114856) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709622493385) (lf 868442) (lf 123709622493385) (lf 123709622493385)) (node (lf 3195139) (lf 134702925660222) (lf 3195139) (lf 3195139))) (node (node (lf 2080579607) (lf 737287) (lf 8781695104366632828964) (lf 2080579607)) (node (lf 106115691421881) (lf 918828888023990316) (lf 106115691421881) (lf 106115691421881)) (node (lf 6913024067) (lf 1130514566271811592) (lf 6913024067) (lf 6913024067)) (node (lf 3178801) (lf 7453115184498247565320) (lf 3178801) (lf 3178801))) (node (node (lf 123155906789520) (lf 7113965592) (lf 114361557975108) (lf 123155906789520)) (node (lf 127557309112456) (lf 16643981364) (lf 127557309112456) (lf 127557309112456)) (node (lf 136904835915977) (lf 1130500273559961622) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408225) (lf 1044936277747367944) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79791760533807327459983364) (lf 85771235426332) (lf 8191291194421656813580) (lf 79791760533807327459983364)) (node (lf 11068532857727317475340) (lf 105563585773596) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14295916739) (lf 954875278302806092) (lf 14295916739) (lf 14295916739)) (node (lf 1040503) (lf 134701583482922) (lf 1040503) (lf 1040503))) (node (node (lf 3288473613) (lf 109960491499578) (lf 999881586957139990) (lf 3288473613)) (node (lf 1466531) (lf 112157300195368) (lf 1466531) (lf 1466531)) (node (lf 104576584825608357357961242) (lf 15301689444) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178765) (lf 138002668585028) (lf 3178765) (lf 3178765))) (node (node (lf 85231410240267290920763402) (lf 1117018061242564708) (lf 1044936279760633894) (lf 85231410240267290920763402)) (node (lf 1597507) (lf 126455380754476) (lf 1597507) (lf 1597507)) (node (lf 130307766132901) (lf 1130485979237498892) (lf 130307766132901) (lf 130307766132901)) (node (lf 3522875) (lf 6493929528659879837704) (lf 3522875) (lf 3522875))) (node (node (lf 11476983971) (lf 1008916274136809496) (lf 1044953873154637912) (lf 11476983971)) (node (lf 113263389532298) (lf 1117004865827602490) (lf 113263389532298) (lf 113263389532298)) (node (lf 109412288167125515646877738) (lf 1130494776270176282) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359083) (lf 8191264170624869285896) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1204357) (lf 3473785) (lf 7674512144379207122956) (lf 1204357)) (node (lf 1026915284114751620) (lf 123152416636952) (lf 1071967769371164742) (lf 1026915284114751620)) (node (lf 129756131049612) (lf 868410) (lf 129756131049612) (lf 129756131049612)) (node (lf 16040902862) (lf 134702523777060) (lf 16040902862) (lf 16040902862))) (node (node (lf 80999653353768227677749252) (lf 112159514787880) (lf 909828289731313684) (lf 80999653353768227677749252)) (node (lf 8707709976289488437388) (lf 10469720092) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5973270551) (lf 136353133035596) (lf 5973270551) (lf 5973270551)) (node (lf 1007723) (lf 1130514568956166192) (lf 1007723) (lf 1007723))) (node (node (lf 5570256915) (lf 1035933476740448320) (lf 8560054952304818077732) (lf 5570256915)) (node (lf 34638576115755) (lf 15435874344) (lf 34638576115755) (lf 34638576115755)) (node (lf 69825364451407) (lf 138002266234954) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490073) (lf 1103509465611436106) (lf 3490073) (lf 3490073))) (node (node (lf 12684861589) (lf 85765799510040) (lf 972870983906541610) (lf 12684861589)) (node (lf 98531217785703672605851654) (lf 1008918473160097844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643239) (lf 1103464382010146836) (lf 128108608643239) (lf 128108608643239)) (node (lf 3293511) (lf 8191093033839028895752) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 3506559) (lf 828753600296828940) (lf 1409359877)) (node (lf 57727649128487) (lf 85767947091996) (lf 8781695128555888640080) (lf 57727649128487)) (node (lf 14966972619) (lf 126456722931776) (lf 14966972619) (lf 14966972619)) (node (lf 2023669) (lf 1130534359360454692) (lf 2023669) (lf 2023669))) (node (node (lf 253969) (lf 94564040146955) (lf 8781623037976501747732) (lf 253969)) (node (lf 11745452199) (lf 864785690750451752) (lf 11745452199) (lf 11745452199)) (node (lf 8120901705) (lf 14228111444) (lf 8120901705) (lf 8120901705)) (node (lf 69826975227967) (lf 134704134553680) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 83418980732527781374738436) (lf 13690830859) (lf 90164651655204) (lf 83418980732527781374738436)) (node (lf 69823216705567) (lf 954857684640153644) (lf 69823216705567) (lf 69823216705567)) (node (lf 1585320401457348688) (lf 1130496974085505032) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326247) (lf 1071984262515638376) (lf 3326247) (lf 3326247))) (node (node (lf 14966579355) (lf 864785690750451736) (lf 999895880608301104) (lf 14966579355)) (node (lf 48933166948361) (lf 1026943867054456884) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500754985) (lf 1130517865612050452) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359063) (lf 828759097586614280) (lf 3359063) (lf 3359063)))) (node (node (node (lf 73735) (lf 6039994375) (lf 999900281742016524) (lf 73735)) (node (lf 90068884532267569981440010) (lf 85769020932124) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1008921229322191048) (lf 123158724870216) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2007157) (lf 1103500667102363686) (lf 2007157) (lf 2007157))) (node (node (lf 1302667) (lf 6040223755) (lf 792716002487304214) (lf 1302667)) (node (lf 11215908654132681310224) (lf 8456142888) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1117015867454554312) (lf 136347898544218) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3285391) (lf 1130517868430622782) (lf 3285391) (lf 3285391))) (node (node (lf 13745439023113) (lf 8456454151) (lf 828759099599880230) (lf 13745439023113)) (node (lf 12953575609) (lf 8265096202707324796972) (lf 12953575609) (lf 12953575609)) (node (lf 15369789603) (lf 1130522262853320712) (lf 15369789603) (lf 15369789603)) (node (lf 3326257) (lf 6272559592575707807752) (lf 3326257) (lf 3326257))) (node (node (lf 1335331) (lf 123151745237016) (lf 114361557975110) (lf 1335331)) (node (lf 1663051) (lf 105560230330426) (lf 1663051) (lf 1663051)) (node (lf 128108541542600) (lf 134700241289238) (lf 128108541542600) (lf 128108541542600)) (node (lf 3539297) (lf 909801896486141960) (lf 3539297) (lf 3539297)))) (node (node (node (lf 79174032212100) (lf 85771235573788) (lf 6124994653782087483412) (lf 79174032212100)) (node (lf 130304007577771) (lf 109961632350236) (lf 130304007577771) (lf 130304007577771)) (node (lf 51132995624981) (lf 1026932871938129996) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023655) (lf 1130517867088445482) (lf 2023655) (lf 2023655))) (node (node (lf 5436219409) (lf 9060433978) (lf 747682205236772890) (lf 5436219409)) (node (lf 11363716796102272647188) (lf 1008922871206674472) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321755) (lf 136354877866086) (lf 6510321755) (lf 6510321755)) (node (lf 3326221) (lf 138003608223812) (lf 3326221) (lf 3326221))) (node (node (lf 711654513434574986) (lf 15436177510) (lf 909818389160575014) (lf 711654513434574986)) (node (lf 5570617411) (lf 136350985551916) (lf 5570617411) (lf 5570617411)) (node (lf 1099008066820260004) (lf 1130494775330652172) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3309887) (lf 7453160220494521352200) (lf 3309887) (lf 3309887))) (node (node (lf 15235113123) (lf 1008918473160097816) (lf 972881979022803006) (lf 15235113123)) (node (lf 44535388921925) (lf 116555346772026) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315742797) (lf 1130507970409906202) (lf 7315742797) (lf 7315742797)) (node (lf 3539307) (lf 8191327221019652587528) (lf 3539307) (lf 3539307)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 5534689831825006821388) (lf 286725)) (node (lf 29140078338083) (lf 1026937269984591896) (lf 127550328717380) (lf 29140078338083)) (node (lf 42336231399437) (lf 126450683035706) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906676941) (lf 1130522264061280282) (lf 15906676941) (lf 15906676941))) (node (node (lf 1138699) (lf 10470121500) (lf 6125057704176870785044) (lf 1138699)) (node (lf 97318390243469) (lf 112160655638556) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400632852) (lf 8486511192379956658252) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988130267224) (lf 1130531061228175402) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1187977) (lf 126452897726522) (lf 7969759136447480545306) (lf 1187977)) (node (lf 12416508055) (lf 123151745499176) (lf 12416508055) (lf 12416508055)) (node (lf 6510321741) (lf 16644030584) (lf 6510321741) (lf 6510321741)) (node (lf 3293455) (lf 134704133701702) (lf 3293455) (lf 3293455))) (node (node (lf 15944730714125) (lf 126453166358630) (lf 1071947978161831974) (lf 15944730714125)) (node (lf 55531042021443) (lf 116553870164020) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273252903) (lf 138001058463756) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506497) (lf 6125012661583527231496) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335431) (lf 3375485) (lf 6051207673089068548108) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 15301640216) (lf 999917870841004102) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 7822320312737077985344) (lf 6376005711) (lf 6376005711)) (node (lf 131407076245678) (lf 134701180829732) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 112710479126669) (lf 1105960) (lf 81368558632980) (lf 112710479126669)) (node (lf 7449485359) (lf 123155772080156) (lf 7449485359) (lf 7449485359)) (node (lf 7986536471) (lf 14227816532) (lf 7986536471) (lf 7986536471)) (node (lf 1711434936395595868) (lf 1103503966308384816) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10403111059) (lf 954873081225707592) (lf 7674638258362913259556) (lf 10403111059)) (node (lf 11585104751532957909018) (lf 1032232) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123160269275294) (lf 1130480481410842632) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326235) (lf 1130531063778312272) (lf 3326235) (lf 3326235))) (node (node (lf 4228112411) (lf 1026906483658555416) (lf 909828291610361904) (lf 4228112411)) (node (lf 40136939708425) (lf 116554273030196) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805726941351) (lf 1103473178103300116) (lf 135805726941351) (lf 135805726941351)) (node (lf 3260747) (lf 747672309632122888) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630618117) (lf 85770966892568) (lf 7453250294686092181516) (lf 4630618117)) (node (lf 57727649128457) (lf 774704901707366428) (lf 57727649128457) (lf 57727649128457)) (node (lf 53331750395977) (lf 918844281186779208) (lf 53331750395977) (lf 53331750395977)) (node (lf 2056439) (lf 134702523793446) (lf 2056439) (lf 2056439))) (node (node (lf 647179) (lf 11543830572) (lf 6493992586751244533782) (lf 647179)) (node (lf 16040583343) (lf 94565113888808) (lf 16040583343) (lf 16040583343)) (node (lf 53332287332377) (lf 1117015860944044122) (lf 53332287332377) (lf 53332287332377)) (node (lf 14093884496544902398014) (lf 134705074077790) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 85771907383428) (lf 14227767307) (lf 936838887815823396) (lf 85771907383428)) (node (lf 12953575599) (lf 1116987273641410604) (lf 12953575599) (lf 12953575599)) (node (lf 15101272273) (lf 1103486371437723656) (lf 15101272273) (lf 15101272273)) (node (lf 3195179) (lf 6051162634893771505672) (lf 3195179) (lf 3195179))) (node (node (lf 15100797085) (lf 94565113888792) (lf 8781623053369664536624) (lf 15100797085)) (node (lf 57730333745161) (lf 15301640244) (lf 57730333745161) (lf 57730333745161)) (node (lf 66527500509225) (lf 1130488178931875862) (lf 66527500509225) (lf 66527500509225)) (node (lf 3440987) (lf 7969786148149640167432) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1237127) (lf 7113736203) (lf 936825693676290060) (lf 1237127)) (node (lf 1417261) (lf 85767947239452) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 13422641224) (lf 1728595) (lf 1728595)) (node (lf 2040053) (lf 1130534359494672422) (lf 2040053) (lf 2040053))) (node (node (lf 1695879) (lf 1138740) (lf 972878684648833046) (lf 1695879)) (node (lf 97318457409680) (lf 136347495383080) (lf 97318457409680) (lf 97318457409680)) (node (lf 1117015867454554312) (lf 1035951068054077536) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3514795) (lf 1130531062570352702) (lf 3514795) (lf 3514795))) (node (node (lf 1261056275853246472) (lf 15033171975) (lf 855785095410728998) (lf 1261056275853246472)) (node (lf 12953559225) (lf 11543461932) (lf 12953559225) (lf 12953559225)) (node (lf 59930162274341) (lf 1103512759717183496) (lf 59930162274341) (lf 59930162274341)) (node (lf 3506485) (lf 7674512142180183867400) (lf 3506485) (lf 3506485))) (node (node (lf 6644097059) (lf 918839882200645656) (lf 936859785516154954) (lf 6644097059)) (node (lf 58829979607107) (lf 13422362682) (lf 58829979607107) (lf 58829979607107)) (node (lf 59930564976683) (lf 1103496267982045206) (lf 59930564976683) (lf 59930564976683)) (node (lf 3506533) (lf 1071931485487398920) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548875) (lf 3473779) (lf 6272559594774731063308) (lf 548875)) (node (lf 55528894341157) (lf 116556688949272) (lf 999917870841004100) (lf 55528894341157)) (node (lf 130306155323595) (lf 15033172026) (lf 130306155323595) (lf 130306155323595)) (node (lf 69826438324327) (lf 1103473179177041956) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 614411) (lf 94560953106443) (lf 8191102047635353419796) (lf 614411)) (node (lf 103915460010125) (lf 8486457122796149047324) (lf 103915460010125) (lf 103915460010125)) (node (lf 119311307530389) (lf 1008918475173527628) (lf 119311307530389) (lf 119311307530389)) (node (lf 9445854497302812360920) (lf 138001058758704) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1712273) (lf 475147) (lf 6494001601647080685604) (lf 1712273)) (node (lf 1107989974287270054) (lf 8456454184) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 6241755165) (lf 137999045009434) (lf 6241755165) (lf 6241755165)) (node (lf 3326229) (lf 138003608223814) (lf 3326229) (lf 3326229))) (node (node (lf 10478164980977407000588) (lf 16643981323) (lf 8560289140584953397286) (lf 10478164980977407000588)) (node (lf 55531042086981) (lf 1026926274868150324) (lf 55531042086981) (lf 55531042086981)) (node (lf 65428391780423) (lf 137998105100300) (lf 65428391780423) (lf 65428391780423)) (node (lf 3195205) (lf 6493992579054663139336) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597579) (lf 3473789) (lf 7453178237092054122508) (lf 1597579)) (node (lf 15503515811) (lf 8456585240) (lf 1071978764487606342) (lf 15503515811)) (node (lf 7449731147) (lf 918839885556187200) (lf 7449731147) (lf 7449731147)) (node (lf 974899) (lf 1130517866685792292) (lf 974899) (lf 974899))) (node (node (lf 112711552835717) (lf 136348770959400) (lf 972858889278636052) (lf 112711552835717)) (node (lf 4228243495) (lf 1026906485403975708) (lf 4228243495) (lf 4228243495)) (node (lf 6510288981) (lf 9150593983432754987092) (lf 6510288981) (lf 6510288981)) (node (lf 2105589) (lf 1130534360165761072) (lf 2105589) (lf 2105589))) (node (node (lf 1220629) (lf 1026930672914726923) (lf 8781442902787499622436) (lf 1220629)) (node (lf 12953559197) (lf 954857684640104492) (lf 12953559197) (lf 12953559197)) (node (lf 14966964382) (lf 1130485978969063432) (lf 14966964382) (lf 14966964382)) (node (lf 3522845) (lf 1103509466550960216) (lf 3522845) (lf 3522845))) (node (node (lf 6375858207) (lf 85770362912792) (lf 1044936280431722544) (lf 6375858207)) (node (lf 57730333745223) (lf 14227767348) (lf 57730333745223) (lf 57730333745223)) (node (lf 1108013067185963174) (lf 1130500273425743892) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3244369) (lf 8560036922513145774088) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000343173) (lf 9060122648) (lf 7453277316283856453644) (lf 10000343173)) (node (lf 58826892337187) (lf 774704904928591900) (lf 58826892337187) (lf 58826892337187)) (node (lf 12396644407632502259728) (lf 8265096218100487585864) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056419) (lf 134701315031078) (lf 2056419) (lf 2056419))) (node (node (lf 647215) (lf 94567060717612) (lf 6494001593950499291158) (lf 647215)) (node (lf 35737416605737) (lf 105557411659816) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287234073) (lf 126450951569498) (lf 53332287234073) (lf 53332287234073)) (node (lf 17248821441) (lf 138004682702958) (lf 17248821441) (lf 17248821441))) (node (node (lf 954848892909928580) (lf 125351037190155) (lf 8560262117887677497380) (lf 954848892909928580)) (node (lf 175926223028272) (lf 105564659515436) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913040483) (lf 134699301781512) (lf 6913040483) (lf 6913040483)) (node (lf 3391789) (lf 7010393326728413020168) (lf 3391789) (lf 3391789))) (node (node (lf 15101075613) (lf 116553870114840) (lf 999903583229689918) (lf 15101075613)) (node (lf 128107668906121) (lf 868404) (lf 128107668906121) (lf 128107668906121)) (node (lf 13282196222757367775272) (lf 1130494776001740822) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3277151) (lf 936849886690279432) (lf 3277151) (lf 3277151)))) (node (node (node (lf 40134926016521) (lf 1138712) (lf 7969903243938975268876) (lf 40134926016521)) (node (lf 26941055082509) (lf 10469457948) (lf 26941055082509) (lf 26941055082509)) (node (lf 679955) (lf 954875277229064268) (lf 679955) (lf 679955)) (node (lf 8121147495) (lf 1130507971483648042) (lf 8121147495) (lf 8121147495))) (node (node (lf 7600842271574581133446) (lf 8456142859) (lf 972859988790247446) (lf 7600842271574581133446)) (node (lf 1466419) (lf 954873077803057192) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 1117015861346893920) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227913) (lf 134703730999364) (lf 3227913) (lf 3227913))) (node (node (lf 50029859659795) (lf 1117015861950873696) (lf 936849888703545382) (lf 50029859659795)) (node (lf 17248559289) (lf 125355869110316) (lf 17248559289) (lf 17248559289)) (node (lf 107598678076771388835266596) (lf 666609718919331852) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440955) (lf 5682272789415183171592) (lf 3440955) (lf 3440955))) (node (node (lf 11476967587) (lf 12885426200) (lf 999913478834339920) (lf 11476967587)) (node (lf 99740291233317385788735498) (lf 1035940071326974010) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 58830516477995) (lf 1103509462121775126) (lf 58830516477995) (lf 58830516477995)) (node (lf 3457383) (lf 1044909887320539144) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408249) (lf 666609715228344332) (lf 77978150488493595035746308)) (node (lf 125905692565637) (lf 737304) (lf 936859778536783942) (lf 125905692565637)) (node (lf 129756332400842) (lf 126450951569466) (lf 129756332400842) (lf 129756332400842)) (node (lf 13503516619794991923246) (lf 1103478676735262756) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1663115) (lf 9060171816) (lf 855785094202769428) (lf 1663115)) (node (lf 8707655931444491223180) (lf 954848891365916700) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 134154915848340) (lf 13691076684) (lf 134154915848340) (lf 134154915848340)) (node (lf 9445854496202495295672) (lf 138000521003056) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 1812111379) (lf 9060728890) (lf 8560036937906308562980) (lf 1812111379)) (node (lf 1107989973884518550) (lf 15301640232) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 8523620447) (lf 138000118751274) (lf 8523620447) (lf 8523620447)) (node (lf 3293463) (lf 1130517869235929162) (lf 3293463) (lf 3293463))) (node (node (lf 12684861595) (lf 1032203) (lf 972878685991010346) (lf 12684861595)) (node (lf 97926681115943860034904068) (lf 13422362676) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563847118798918) (lf 1103509461450686476) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211591) (lf 738665110377365512) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 8191093036038052151308) (lf 7158066364012550996100)) (node (lf 22542605918217) (lf 85765799608348) (lf 8191327260602071187536) (lf 22542605918217)) (node (lf 14027448523) (lf 123158187999296) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 1103509463061299236) (lf 811059) (lf 811059))) (node (node (lf 7527046280383705464964) (lf 94561892663307) (lf 8560226080294565445652) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 136349911810076) (lf 11879702695) (lf 11879702695)) (node (lf 6510288969) (lf 126458065109076) (lf 6510288969) (lf 6510288969)) (node (lf 2007229) (lf 16845832262) (lf 2007229) (lf 2007229))) (node (node (lf 29138736029701) (lf 112159514902604) (lf 972878685588357156) (lf 29138736029701)) (node (lf 69823350956091) (lf 1116987273641361452) (lf 69823350956091) (lf 69823350956091)) (node (lf 53332555800657) (lf 1103473177297993736) (lf 53332555800657) (lf 53332555800657)) (node (lf 3227943) (lf 1103509466953613406) (lf 3227943) (lf 3227943))) (node (node (lf 1826975) (lf 327704) (lf 972874282441408560) (lf 1826975)) (node (lf 57729796874309) (lf 737332) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755045) (lf 134700107071508) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424597) (lf 765686708007419912) (lf 3424597) (lf 3424597)))) (node (node (node (lf 11074183301) (lf 109955994812427) (lf 101164465553420) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 85767947190300) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123709085556937) (lf 109958277054536) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859763) (lf 1130514568285077542) (lf 1859763) (lf 1859763))) (node (node (lf 1302673) (lf 109960223064116) (lf 6494019608349008805910) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 123151745187880) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 136904298930389) (lf 8456585306) (lf 136904298930389) (lf 136904298930389)) (node (lf 3219847) (lf 138001460543550) (lf 3219847) (lf 3219847))) (node (node (lf 10256524826167014998022) (lf 1106010) (lf 828755801064947750) (lf 10256524826167014998022)) (node (lf 106115691421873) (lf 112161729380396) (lf 106115691421873) (lf 106115691421873)) (node (lf 6913024035) (lf 1103496267042521096) (lf 6913024035) (lf 6913024035)) (node (lf 3211569) (lf 7674476113383164837896) (lf 3211569) (lf 3211569))) (node (node (lf 123158188507292) (lf 426008) (lf 118759604551748) (lf 123158188507292)) (node (lf 127557845983368) (lf 1032244) (lf 127557845983368) (lf 127557845983368)) (node (lf 136904835899593) (lf 134702523662358) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440993) (lf 1071957875511640072) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79791760605864921497911300) (lf 774704906874748956) (lf 8781650055176219508748) (lf 79791760605864921497911300)) (node (lf 11068532859376786243596) (lf 864776898818342940) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14295916691) (lf 116561923440716) (lf 14295916691) (lf 14295916691)) (node (lf 974951) (lf 138000118366250) (lf 974951) (lf 974951))) (node (node (lf 5435957261) (lf 112159514787898) (lf 8191327228716233981974) (lf 5435957261)) (node (lf 1466515) (lf 13690830888) (lf 1466515) (lf 1466515)) (node (lf 104576584825608357357895706) (lf 136354743648356) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195149) (lf 134704670638148) (lf 3195149) (lf 3195149))) (node (node (lf 85232590831888008332066826) (lf 125353386295396) (lf 1071957877524906022) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 11543593004) (lf 4765294659) (lf 4765294659)) (node (lf 1099008067021611234) (lf 1130488178260787212) (lf 1099008067021611234) (lf 1099008067021611234)) (node (lf 3211583) (lf 828744803935240200) (lf 3211583) (lf 3211583))) (node (node (lf 12013854883) (lf 13422362648) (lf 1071975470918910040) (lf 12013854883)) (node (lf 112163810721930) (lf 112158642372666) (lf 112163810721930) (lf 112163810721930)) (node (lf 109412288176132714901618730) (lf 1130496975293464602) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3391851) (lf 7969930263337716285448) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1335429) (lf 3506553) (lf 7969660049559096819724) (lf 1335429)) (node (lf 125355399856260) (lf 15033171992) (lf 972891874627551302) (lf 125355399856260)) (node (lf 129756332400780) (lf 8456585274) (lf 129756332400780) (lf 129756332400780)) (node (lf 16040902830) (lf 138001058660388) (lf 16040902830) (lf 16040902830))) (node (node (lf 81000833945388945089052676) (lf 126452897726504) (lf 936849887495585812) (lf 81000833945388945089052676)) (node (lf 1433647) (lf 1116978477548650524) (lf 1433647) (lf 1433647)) (node (lf 6376022087) (lf 13691240524) (lf 6376022087) (lf 6376022087)) (node (lf 1007707) (lf 1103496269726875696) (lf 1007707) (lf 1007707))) (node (node (lf 10134659219) (lf 12886007872) (lf 828759099465662500) (lf 10134659219)) (node (lf 34638576115739) (lf 126452293746728) (lf 34638576115739) (lf 34638576115739)) (node (lf 69825364451359) (lf 138002668888144) (lf 69825364451359) (lf 69825364451359)) (node (lf 3522841) (lf 1130534361910591562) (lf 3522841) (lf 3522841))) (node (node (lf 12684861581) (lf 864776894657298456) (lf 1044928579018211370) (lf 12684861581)) (node (lf 1646665) (lf 112157300195380) (lf 1646665) (lf 1646665)) (node (lf 135805726957799) (lf 1130485979774369812) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342663) (lf 8560027915313891016712) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 3539327) (lf 747674508655378444) (lf 2483101701)) (node (lf 57727112241161) (lf 1008892084880736284) (lf 8781695136252470034526) (lf 57727112241161)) (node (lf 16040714443) (lf 12885770304) (lf 16040714443) (lf 16040714443)) (node (lf 2056437) (lf 1103475378334548006) (lf 2056437) (lf 2056437))) (node (node (lf 385041) (lf 1008900883859898412) (lf 8560289130689348747284) (lf 385041)) (node (lf 12819226795) (lf 954857684640038952) (lf 12819226795) (lf 12819226795)) (node (lf 5973286937) (lf 1026943867054456922) (lf 5973286937) (lf 5973286937)) (node (lf 69826975096895) (lf 138002669437008) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 83418980840614172431630340) (lf 13691347020) (lf 972867685371641892) (lf 83418980840614172431630340)) (node (lf 11732417495893935505438) (lf 94564040261676) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1585320401323098192) (lf 1103478674856214536) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3375401) (lf 1103512766159634536) (lf 3375401) (lf 3375401))) (node (node (lf 12819095703) (lf 900814488306286616) (lf 1044931877553094704) (lf 12819095703)) (node (lf 57729259970569) (lf 15033172020) (lf 57729259970569) (lf 57729259970569)) (node (lf 57731273269289) (lf 1130525562193559572) (lf 57731273269289) (lf 57731273269289)) (node (lf 3424599) (lf 7010555456314998652936) (lf 3424599) (lf 3424599)))) (node (node (node (lf 188423) (lf 6039994379) (lf 1044936278015803404) (lf 188423)) (node (lf 783720904639398026) (lf 10469408796) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 941365585509941392) (lf 9150593976835685220424) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 991349) (lf 1103503965637296166) (lf 991349) (lf 991349))) (node (node (lf 1433739) (lf 123154362794036) (lf 7969786155846221561878) (lf 1433739)) (node (lf 106114751783085) (lf 6040272936) (lf 106114751783085) (lf 106114751783085)) (node (lf 123159866671304) (lf 8486529217773582450784) (lf 123159866671304) (lf 123159866671304)) (node (lf 3293443) (lf 1103500668712976446) (lf 3293443) (lf 3293443))) (node (node (lf 48929945346069) (lf 9060728922) (lf 792724798580326438) (lf 48929945346069)) (node (lf 141300197744825) (lf 954857686116761644) (lf 141300197744825) (lf 141300197744825)) (node (lf 15504007363) (lf 1103503963624030216) (lf 15504007363) (lf 15504007363)) (node (lf 3375413) (lf 6493920521460625080328) (lf 3375413) (lf 3375413))) (node (node (lf 2617548835) (lf 7114014744) (lf 118759604551750) (lf 2617548835)) (node (lf 50033081294923) (lf 12885426234) (lf 50033081294923) (lf 50033081294923)) (node (lf 136355080093896) (lf 137998776172566) (lf 136355080093896) (lf 136355080093896)) (node (lf 3375461) (lf 936823494653018120) (lf 3375461) (lf 3375461)))) (node (node (node (lf 900799099506311300) (lf 900805696441352220) (lf 828744804740546580) (lf 900799099506311300)) (node (lf 95119232770189) (lf 918820091930968092) (lf 95119232770189) (lf 95119232770189)) (node (lf 46734814781461) (lf 1035940071327088716) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 1130522265135022122) (lf 2039929) (lf 2039929))) (node (node (lf 9731940489) (lf 6040272907) (lf 765696603612069914) (lf 9731940489)) (node (lf 1387172460461588500) (lf 1026937269984591912) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6241869909) (lf 15436071014) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 134705744511044) (lf 3162383) (lf 3162383))) (node (node (lf 86871888846986) (lf 1117019160485757030) (lf 936839987327451174) (lf 86871888846986)) (node (lf 14161633475) (lf 11543756844) (lf 14161633475) (lf 14161633475)) (node (lf 1099008067021611172) (lf 1130496974353940492) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 3350935) (lf 7674521149379438624776) (lf 3350935) (lf 3350935))) (node (node (lf 8338730055520019054755) (lf 112157300195352) (lf 7969930293024530235454) (lf 8338730055520019054755)) (node (lf 51132727140427) (lf 14227767354) (lf 51132727140427) (lf 51132727140427)) (node (lf 7315742765) (lf 137999044608026) (lf 7315742765) (lf 7315742765)) (node (lf 3162479) (lf 8560262102494514708488) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 5682263784414951669772) (lf 548869)) (node (lf 29140078370853) (lf 116555346771992) (lf 972891874627551300) (lf 29140078370853)) (node (lf 51132727140421) (lf 7114276922) (lf 51132727140421) (lf 51132727140421)) (node (lf 15906676909) (lf 1130525562596212762) (lf 15906676909) (lf 15906676909))) (node (node (lf 106507) (lf 85770362912779) (lf 6272631656766815633428) (lf 106507)) (node (lf 130304007577765) (lf 918820094346887196) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974708232082422267924) (lf 1008918473831350348) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141303956185273) (lf 1103512761998884906) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 11879456905) (lf 126453166161978) (lf 936849887898239002) (lf 11879456905)) (node (lf 12819259559) (lf 126450683035688) (lf 12819259559) (lf 12819259559)) (node (lf 6510321693) (lf 137997837049864) (lf 6510321693) (lf 6510321693)) (node (lf 3326223) (lf 138002668585030) (lf 3326223) (lf 3326223))) (node (node (lf 51129237069837) (lf 868363) (lf 8781559997477323096102) (lf 51129237069837)) (node (lf 46734412161093) (lf 7114014772) (lf 46734412161093) (lf 46734412161093)) (node (lf 61029808365639) (lf 1103486371706159116) (lf 61029808365639) (lf 61029808365639)) (node (lf 3522881) (lf 6272586614173472079880) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1597575) (lf 3391869) (lf 6272568601973985820684) (lf 1597575)) (node (lf 10847144907794660253702) (lf 15435874328) (lf 1044953867785797702) (lf 10847144907794660253702)) (node (lf 7449747535) (lf 109964048269376) (lf 7449747535) (lf 7449747535)) (node (lf 1007735) (lf 137999715713060) (lf 1007735) (lf 1007735))) (node (node (lf 112711552868493) (lf 327691) (lf 972858889278619668) (lf 112711552868493)) (node (lf 3154468903) (lf 9150593952646429409308) (lf 3154468903) (lf 3154468903)) (node (lf 12618104422856315781190) (lf 8412724220483030745172) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 2105595) (lf 1130525564072607792) (lf 2105595) (lf 2105595))) (node (node (lf 12013723795) (lf 954873077803057163) (lf 7969786163542802956324) (lf 12013723795)) (node (lf 11585104751532957843482) (lf 94561892728876) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 15034212510) (lf 1103463281693196296) (lf 15034212510) (lf 15034212510)) (node (lf 3375389) (lf 1103512764549021776) (lf 3375389) (lf 3375389))) (node (node (lf 6375596059) (lf 85769020735512) (lf 936849889374634032) (lf 6375596059)) (node (lf 48933703852103) (lf 1008922871206674484) (lf 48933703852103) (lf 48933703852103)) (node (lf 1108016365787996386) (lf 1130494775867523092) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3293515) (lf 7674593206973476683784) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630683653) (lf 85763786211339) (lf 7674611223571009454092) (lf 4630683653)) (node (lf 10920940892388331913224) (lf 7527046286976412385308) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 101553310987325458780586000) (lf 8265060189303468556360) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023651) (lf 138001058676774) (lf 2023651) (lf 2023651))) (node (node (lf 253959) (lf 11543085067) (lf 828752501456273430) (lf 253959)) (node (lf 1450033) (lf 11543085096) (lf 1450033) (lf 1450033)) (node (lf 66526426865737) (lf 123153758814298) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544365527102) (lf 138003608961118) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 954848892909928580) (lf 14228217940) (lf 1044925280483328036) (lf 954848892909928580)) (node (lf 12953575583) (lf 94566456180780) (lf 12953575583) (lf 12953575583)) (node (lf 17248821465) (lf 1130507969201946632) (lf 17248821465) (lf 17248821465)) (node (lf 3244331) (lf 6124949611188743929864) (lf 3244331) (lf 3244331))) (node (node (lf 15101075615) (lf 11543085080) (lf 8781695110963702595632) (lf 15101075615)) (node (lf 128107668971721) (lf 1117018059967332404) (lf 128107668971721) (lf 128107668971721)) (node (lf 13282196222757368004680) (lf 1103472078725873686) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3473755) (lf 8560081958509419560968) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1368199) (lf 9329000472) (lf 972854491232124940) (lf 1368199)) (node (lf 26941055131685) (lf 1008892084880883740) (lf 26941055131685) (lf 26941055131685)) (node (lf 696403) (lf 109959619362888) (lf 696403) (lf 696403)) (node (lf 2007269) (lf 1103478677137915946) (lf 2007269) (lf 2007269))) (node (node (lf 1433759) (lf 136348502523956) (lf 999900282413105174) (lf 1433759)) (node (lf 864788446912544912) (lf 8456192040) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 52233044189211) (lf 15033253984) (lf 52233044189211) (lf 52233044189211)) (node (lf 3383707) (lf 1130534361105285182) (lf 3383707) (lf 3383707))) (node (node (lf 1269787) (lf 15033491552) (lf 101166210383910) (lf 1269787)) (node (lf 12953559217) (lf 8412724198492798189612) (lf 12953559217) (lf 12953559217)) (node (lf 107598678076773038304280644) (lf 1130534357481406472) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522869) (lf 7969660047360073564168) (lf 3522869) (lf 3522869))) (node (node (lf 3422904355) (lf 954868679756480536) (lf 972888582535184458) (lf 3422904355)) (node (lf 99739700883462732043010058) (lf 112156226453562) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076801099) (lf 1130517865746268182) (lf 61030076801099) (lf 61030076801099)) (node (lf 3539301) (lf 936823494653034504) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 286739) (lf 3539315) (lf 6493920523659648335884) (lf 286739)) (node (lf 55528894275589) (lf 123151745499160) (lf 1044953867785797700) (lf 55528894275589)) (node (lf 114912724082829) (lf 1035953265466703930) (lf 114912724082829) (lf 114912724082829)) (node (lf 61030076833871) (lf 1130494776941264932) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1155211) (lf 94567328481320) (lf 6494019607249497178132) (lf 1155211)) (node (lf 130303739076749) (lf 954848890023739420) (lf 130303739076749) (lf 130303739076749)) (node (lf 134154915848402) (lf 125358016593996) (lf 134154915848402) (lf 134154915848402)) (node (lf 9445854497302812360888) (lf 1103486374122078256) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14027202705) (lf 1138746) (lf 828753601907441700) (lf 14027202705)) (node (lf 1107989974287270038) (lf 1026943867054456872) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1826911) (lf 137999716098084) (lf 1826911) (lf 1826911)) (node (lf 3162391) (lf 134705744511046) (lf 3162391) (lf 3162391))) (node (node (lf 1279072873654419468) (lf 16644137080) (lf 8781650069469870669862) (lf 1279072873654419468)) (node (lf 97926090784102505085681668) (lf 105560230330420) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65428391780391) (lf 1130514566540247052) (lf 65428391780391) (lf 65428391780391)) (node (lf 3227973) (lf 828752500516749320) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335443) (lf 3506557) (lf 6493992581253686394892) (lf 1335443)) (node (lf 15503581351) (lf 16643981336) (lf 8191291228506517274698) (lf 15503581351)) (node (lf 6375989319) (lf 116561118134336) (lf 6375989319) (lf 6375989319)) (node (lf 1007699) (lf 1103500666968145956) (lf 1007699) (lf 1007699))) (node (node (lf 112711552966797) (lf 9060728872) (lf 999880487445512212) (lf 112711552966797)) (node (lf 7449468967) (lf 126454307012636) (lf 7449468967) (lf 7449468967)) (node (lf 5973385289) (lf 1008922873220038740) (lf 5973385289) (lf 5973385289)) (node (lf 2105581) (lf 138001461477438) (lf 2105581) (lf 2105581))) (node (node (lf 29138736029715) (lf 13422878792) (lf 101166076166180) (lf 29138736029715)) (node (lf 12684992669) (lf 1008900880973856812) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 1130488177992351752) (lf 1843297) (lf 1843297)) (node (lf 3227941) (lf 1044953869060997208) (lf 3227941) (lf 3227941))) (node (node (lf 1302683) (lf 94560953106456) (lf 1071957878195994672) (lf 1302683)) (node (lf 48933166964745) (lf 1117009263874179124) (lf 48933166964745) (lf 48933166964745)) (node (lf 1108016365787996326) (lf 134702523645972) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3342673) (lf 8781397851398063046664) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074084997) (lf 9060171800) (lf 7969786150348663422988) (lf 11074084997)) (node (lf 58827831877675) (lf 864776894657495068) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912858317001) (lf 116561655005256) (lf 114912858317001) (lf 114912858317001)) (node (lf 2056403) (lf 137999849914406) (lf 2056403) (lf 2056403))) (node (node (lf 81605370723245044590002182) (lf 94566456066059) (lf 828753600967917590) (lf 81605370723245044590002182)) (node (lf 26941055115281) (lf 109955995041832) (lf 26941055115281) (lf 26941055115281)) (node (lf 66526963769369) (lf 15435874394) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162371) (lf 134702925643838) (lf 3162371) (lf 3162371))) (node (node (lf 116558702747780) (lf 7114276875) (lf 8781623046772594769956) (lf 116558702747780)) (node (lf 21475369022) (lf 109962706092076) (lf 21475369022) (lf 21475369022)) (node (lf 7181475939) (lf 137997836664840) (lf 7181475939) (lf 7181475939)) (node (lf 3457325) (lf 630578719186059272) (lf 3457325) (lf 3457325))) (node (node (lf 15101075601) (lf 6040223768) (lf 12348604484) (lf 15101075601)) (node (lf 127557846040777) (lf 136347495776308) (lf 127557846040777) (lf 127557846040777)) (node (lf 136904835916005) (lf 1130496975025029142) (lf 136904835916005) (lf 136904835916005)) (node (lf 3318163) (lf 972878683709308936) (lf 3318163) (lf 3318163)))) (node (node (node (lf 40134926082057) (lf 136348502523928) (lf 8191264172823892541452) (lf 40134926082057)) (node (lf 11068532859376786292772) (lf 85770363158556) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 6107586627) (lf 8265096220299510841420) (lf 6107586627) (lf 6107586627)) (node (lf 991351) (lf 134701583466538) (lf 991351) (lf 991351))) (node (node (lf 1187857) (lf 9329164340) (lf 936831191234428950) (lf 1187857)) (node (lf 3959857203) (lf 13422362664) (lf 3959857203) (lf 3959857203)) (node (lf 50033349713947) (lf 126459138850916) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293449) (lf 138002265882692) (lf 3293449) (lf 3293449))) (node (node (lf 50031738740763) (lf 15301640203) (lf 972878685722574886) (lf 50031738740763)) (node (lf 17248559281) (lf 9150611975841031946284) (lf 17248559281) (lf 17248559281)) (node (lf 107598678076773038304034852) (lf 1130484879725854732) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3473723) (lf 6051207670890045292552) (lf 3473723) (lf 3473723))) (node (node (lf 12013838499) (lf 954873077803057176) (lf 1044949475108126800) (lf 12013838499)) (node (lf 113813212455107) (lf 112157300195386) (lf 113813212455107) (lf 113813212455107)) (node (lf 109412288176133265261609034) (lf 1130534358420930582) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3309929) (lf 1071931485487415304) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1106053) (lf 3424633) (lf 666609715362562060) (lf 1106053)) (node (lf 94569074278532) (lf 136347495645208) (lf 972888576092618822) (lf 94569074278532)) (node (lf 114362968260748) (lf 15435874362) (lf 114362968260748) (lf 114362968260748)) (node (lf 13503584176538449985582) (lf 792723702625468452) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1155085) (lf 9328607272) (lf 101165002424340) (lf 1155085)) (node (lf 8707709976289488486540) (lf 1026906483659063324) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6376071239) (lf 1117004865827848268) (lf 6376071239) (lf 6376071239)) (node (lf 2056315) (lf 134701986136112) (lf 2056315) (lf 2056315))) (node (node (lf 1812127763) (lf 9329164346) (lf 6494019616045590200356) (lf 1812127763)) (node (lf 16711688377) (lf 1117018059967332392) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701855) (lf 138001460928574) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408153) (lf 1130522267282505802) (lf 3408153) (lf 3408153))) (node (node (lf 86322065875085) (lf 136348502573176) (lf 93463186538538) (lf 86322065875085)) (node (lf 6912811079) (lf 954875276826345524) (lf 6912811079) (lf 6912811079)) (node (lf 108203214782563847118798886) (lf 1103512759985618956) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3227975) (lf 7674584199774221926408) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 3408255) (lf 8560027917512914272268) (lf 1089541)) (node (lf 57727112241189) (lf 918820090991149084) (lf 8560262142076933308496) (lf 57727112241189)) (node (lf 14966989007) (lf 8486529200181396406336) (lf 14966989007) (lf 14966989007)) (node (lf 679987) (lf 1071946879120293924) (lf 679987) (lf 679987))) (node (node (lf 7527046286980976582794) (lf 94567328596012) (lf 8191327227616722354196) (lf 7527046286980976582794)) (node (lf 12819243183) (lf 10470015004) (lf 12819243183) (lf 12819243183)) (node (lf 8120967257) (lf 14227947604) (lf 8120967257) (lf 8120967257)) (node (lf 1941693) (lf 134703731900490) (lf 1941693) (lf 1941693))) (node (node (lf 46732801155093) (lf 1008918476045942860) (lf 999900283352629284) (lf 46732801155093)) (node (lf 69823350956063) (lf 94566456131628) (lf 69823350956063) (lf 69823350956063)) (node (lf 12986944728738600517712) (lf 1130494775062216712) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260711) (lf 1071978764957499486) (lf 3260711) (lf 3260711))) (node (node (lf 10671579287) (lf 136347495235608) (lf 936845484885590064) (lf 10671579287)) (node (lf 44535120437257) (lf 136347495645236) (lf 44535120437257) (lf 44535120437257)) (node (lf 57731273498665) (lf 137998641971220) (lf 57731273498665) (lf 57731273498665)) (node (lf 3490133) (lf 765686708141637640) (lf 3490133) (lf 3490133)))) (node (node (node (lf 738671712145571973) (lf 112159514787864) (lf 909828289194442764) (lf 738671712145571973)) (node (lf 90068884478223274941366282) (lf 1008892084880834588) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724066449) (lf 13422510152) (lf 114912724066449) (lf 114912724066449)) (node (lf 1728691) (lf 1103496269055787046) (lf 1728691) (lf 1728691))) (node (node (lf 1433745) (lf 116557292929076) (lf 8781415873493153955862) (lf 1433745)) (node (lf 11215841098488869093392) (lf 426024) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 136903762026697) (lf 16643981402) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227907) (lf 1130514569895690302) (lf 3227907) (lf 3227907))) (node (node (lf 10671546515) (lf 737291) (lf 765703200816054310) (lf 10671546515)) (node (lf 12953575613) (lf 9150503889449974857772) (lf 12953575613) (lf 12953575613)) (node (lf 15504023779) (lf 1130517864806744072) (lf 15504023779) (lf 15504023779)) (node (lf 3244337) (lf 6051198663690790535176) (lf 3244337) (lf 3244337))) (node (node (lf 123158188507280) (lf 136347495333912) (lf 122058139484228) (lf 123158188507280)) (node (lf 1044953874766045320) (lf 918839882200645690) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 1117020816129425608) (lf 138001058545686) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3490145) (lf 7969849198544423469064) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760605869319544422404) (lf 85770967089180) (lf 8781695091172493295628) (lf 79791760605869319544422404)) (node (lf 97318390292645) (lf 7527172387765978988572) (lf 97318390292645) (lf 97318390292645)) (node (lf 116562394103954) (lf 954875279644983372) (lf 116562394103954) (lf 116562394103954)) (node (lf 16712130791) (lf 1103492970789290026) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473609) (lf 116557292929082) (lf 6493992588950267789338) (lf 3288473609)) (node (lf 1387172460461703204) (lf 1117004865827602472) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 104576584816600607743361050) (lf 15301853284) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244301) (lf 138003205521476) (lf 3244301) (lf 3244301))) (node (node (lf 85232590957989897477251082) (lf 125353654730852) (lf 91264163282982) (lf 85232590957989897477251082)) (node (lf 5033730115) (lf 1116987273641803820) (lf 5033730115) (lf 5033730115)) (node (lf 9003074085041039229092) (lf 1130493675819008012) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244351) (lf 675614715459846152) (lf 3244351) (lf 3244351))) (node (node (lf 15235080355) (lf 1117002666804314136) (lf 1044957171689521246) (lf 15235080355)) (node (lf 113263322349706) (lf 116554273030202) (lf 113263322349706) (lf 113263322349706)) (node (lf 1941613) (lf 1130500273828397082) (lf 1941613) (lf 1941613)) (node (lf 3441003) (lf 8191291192222633558024) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1597573) (lf 3539321) (lf 8191020978444014092300) (lf 1597573)) (node (lf 125355869642884) (lf 1117015860944044056) (lf 999913472794427462) (lf 125355869642884)) (node (lf 1695823) (lf 16643981370) (lf 1695823) (lf 1695823)) (node (lf 131407076245678) (lf 1103486373316771876) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 81000834017446539126980612) (lf 126450682626059) (lf 972878684514615316) (lf 81000834017446539126980612)) (node (lf 3288719403) (lf 85770363420700) (lf 3288719403) (lf 3288719403)) (node (lf 5570617367) (lf 1117004866230616140) (lf 5570617367) (lf 5570617367)) (node (lf 1007675) (lf 1130517867491098672) (lf 1007675) (lf 1007675))) (node (node (lf 10403094675) (lf 12885426187) (lf 7010555471708161441828) (lf 10403094675)) (node (lf 34638576050203) (lf 868392) (lf 34638576050203) (lf 34638576050203)) (node (lf 8523603999) (lf 138003608412254) (lf 8523603999) (lf 8523603999)) (node (lf 3195163) (lf 1103500669920936016) (lf 3195163) (lf 3195163))) (node (node (lf 846763051944411276) (lf 900805692213133336) (lf 1071950177185087530) (lf 846763051944411276)) (node (lf 44535120453701) (lf 13690830900) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407277777063) (lf 1130488178797658132) (lf 131407277777063) (lf 131407277777063)) (node (lf 3162443) (lf 6494001586253917896712) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 9059893259) (lf 7453232280287582666764) (lf 4630585349)) (node (lf 26940786647049) (lf 10469310492) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040845519) (lf 136352327729216) (lf 16040845519) (lf 16040845519)) (node (lf 2007267) (lf 1130496976098770982) (lf 2007267) (lf 2007267))) (node (node (lf 647185) (lf 1026915282100977708) (lf 6272586621870053474326) (lf 647185)) (node (lf 16040452267) (lf 94564040146984) (lf 16040452267) (lf 16040452267)) (node (lf 8120901657) (lf 1035951066443415642) (lf 8120901657) (lf 8120901657)) (node (lf 69826438225983) (lf 134704671424600) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 83418980840616371454885892) (lf 116554273030155) (lf 999889283538518052) (lf 83418980840616371454885892)) (node (lf 96114251527134608856825886) (lf 1026915279751823404) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 123710025179345) (lf 1130500272620437512) (lf 123710025179345) (lf 123710025179345)) (node (lf 3408169) (lf 1130534363923857512) (lf 3408169) (lf 3408169))) (node (node (lf 14966579351) (lf 918828887084204056) (lf 7969930285327948841008) (lf 14966579351)) (node (lf 57730333810761) (lf 1117015860944044084) (lf 57730333810761) (lf 57730333810761)) (node (lf 66527500738633) (lf 1103509461987557396) (lf 66527500738633) (lf 66527500738633)) (node (lf 3490135) (lf 792708305771692040) (lf 3490135) (lf 3490135)))) (node (node (node (lf 319495) (lf 9328869400) (lf 76970512121868) (lf 319495)) (node (lf 95669055742090) (lf 1116978477548339228) (lf 95669055742090) (lf 95669055742090)) (node (lf 1008921229322190992) (lf 1008916276150272072) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 958565) (lf 1130525563401519142) (lf 958565) (lf 958565))) (node (node (lf 1695883) (lf 125351036878859) (lf 8191147084731138834454) (lf 1695883)) (node (lf 106114751766673) (lf 126450682773544) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354476007636) (lf 125359358771296) (lf 136354476007636) (lf 136354476007636)) (node (lf 3318163) (lf 999903578733396030) (lf 3318163) (lf 3318163))) (node (node (lf 48929945346057) (lf 8456454155) (lf 7674638259462424887334) (lf 48929945346057)) (node (lf 12953575601) (lf 116559775957036) (lf 12953575601) (lf 12953575601)) (node (lf 15504007331) (lf 1130525561388253192) (lf 15504007331) (lf 15504007331)) (node (lf 3391797) (lf 828743704423596040) (lf 3391797) (lf 3391797))) (node (node (lf 2885984291) (lf 475160) (lf 122058139484230) (lf 2885984291)) (node (lf 50032947060803) (lf 918844280247222330) (lf 50032947060803) (lf 50032947060803)) (node (lf 136355080077512) (lf 134700241305622) (lf 136355080077512) (lf 136355080077512)) (node (lf 3391845) (lf 972852292208853000) (lf 3391845) (lf 3391845)))) (node (node (node (lf 900799099506311300) (lf 954848891969896476) (lf 675621312663830548) (lf 900799099506311300)) (node (lf 130303739125925) (lf 8265060165114212745244) (lf 130303739125925) (lf 130303739125925)) (node (lf 51133264076869) (lf 112157300310092) (lf 51133264076869) (lf 51133264076869)) (node (lf 13872496543863466164312) (lf 1103503965905731626) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1187981) (lf 9328869434) (lf 765696603746287642) (lf 1187981)) (node (lf 12416606375) (lf 14227767336) (lf 12416606375) (lf 12416606375)) (node (lf 6241869901) (lf 1117019159881777254) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 134706147213380) (lf 3211535) (lf 3211535))) (node (node (lf 85772310036618) (lf 1117019160754192486) (lf 972868784883286054) (lf 85772310036618)) (node (lf 15235375299) (lf 1116987274044571692) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1103478675124649996) (lf 1892455) (lf 1892455)) (node (lf 3375425) (lf 7969669054559328321544) (lf 3375425) (lf 3375425))) (node (node (lf 1351717) (lf 13690830872) (lf 114354578571332) (lf 1351717)) (node (lf 59928820162635) (lf 116556688949306) (lf 59928820162635) (lf 59928820162635)) (node (lf 7315693645) (lf 137999044624410) (lf 7315693645) (lf 7315693645)) (node (lf 3244399) (lf 8781623031379431981064) (lf 3244399) (lf 3244399)))))))
set_option maxRecDepth 524288 in
private def p38562 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3ec07b8ebd1a86012c21a838125314d5e6fa81a31b9d4d4674693511c394bfe047819925fd4d461338e6a8e1f2084387534f86024d44025934ea6ab082c5995303a6061ba29a9c3011cd54d2e00e935126951c864008720a6a3019c18080ff00f64d3e70e934d9d1a08fc6a1534b8d561aa4160808f268e0a4c0638301045a4d2458f8e6b15bf093c573860d15bd4d265628acb0c1a2b0a9a3c1f304c54d161a592a2a687033c766c701070b1b6439a930e818f031c98e8eac818f0e1406386ab0d520b1c14982bd262e3b329a0c2a100be4cf606793378e021b6439a8222870b06cc1c2488d911a1cc2997c1a302a90e1699b80c7050a3ab499e8d6701ee016c13e8e89053e4cbc1c2834903a20b040cc8e651b8608e4987803b0e621b4437480711d9a056c1818deea67f064c98d533da66e014c940533b8ba20872951c2d52546088a99cc8210e614cde0639335a63a4cc2999c8230e3d4cc635586a9052e0a6c04982bd26554cbe06386ab0d52034406a80d706920b7c07f8297265b0a6c995c1ed04c54ca61fc840f1e263c04794839f26463ce4993c43b0a594c964108792a647108c03081a7019e1bf436887a90a22111a990c71f263f208c37f46db82ea1c7c39086d50db61bfc3d280cf00120f9a98ec1b3056e0d7c1a440c7818e3b3298dc09102f94c66328864500ca019c18840c7818e4c5e0d9835b06914c5607e807aa5db06e497740c781ae037410c8e89018e0adc75682671c7609a46cc805301620b0473280e7060637bc0298217005e4bbc0cc92eca6271c4c4008736a5db382c08b81a300be370c9408d6702b600ec11c80f725270554038870f111b2084374488b90461c22063c88b1d9a0d6475680c725da04fc71d823306023992445c1b30692031c97682c1056e39947568233027e38ea10cc09304311b1e20783f284a7025494942518dbe1ce2063cacb157e031c0e085191e71031e5628ab9111e0864744825104a64bb45b685f90a9e2224445888d157e2b2c0638331070a0d2406b82c1056e399475682230e6a1b6438086c7019e03cc07b8d991ace4c2e025807a8d8f1a5c97a83e30d8e17bc975c8370e1720a43fa438586b63b3210fc739019e1b7c3824219857a097a101d2691e71031e0638e0b03464baa09fc219003a087a063c1a1018e030405d92ed16da02440be81810322060c0c9801b005e04446e18d990082026c37986f50dee1b4436a86d90d9e1d54385930b043638ec1058203027e00541c28f00a617068406480bb26160d241a5835f05aa3ab2984c09126114c4606480c7261f0784111530b83420374075930b261b14b479c52eba5d637ba985c1ab034e37bc7059309824a0602983c2d5260b033c3a9930390421bf2980c0fb05aa1d4c36886fd019e108c78952ff80a202c297ac42f1e254bb6354864d0c7a15d497a92ed0d163b3297dc067058207ac11852f5a5ea4bec5bd52fd8d52193431e804f0af54bee198869725da12ac2d98b7d0cd61b0c97cd2490cfd4bde00f8033042d1b9e41986e7104b209435252f58d52193431e8574a5db4bac97652f38c9e18f424752f1820a01ea977c09103014bb67998def09363c4a925c66b24954bae1818ecca5d303a41a452c98cd2123a0fbd2c90ed107d60fa81f70cb14b9e33284d70ba61a32341c4850f6e1a0c372c6e510394b9633486b8a5c7141c29c52e1814a107296fc16b03114b763358760a5834b043b452db902a1d7e414875ea5b31b443d48448a5af19d41cb84a6a59b03ac295453b8d4a14ec9668826a5ab19e433286cb062e1a42969c7d70dca1e141a752d183de00d23bfc6e70efd4b3e3d992cd90521f4a3b0c6990d891b8e3b0834f0dc61e0a965c833259320d43ae52c785f207c635281f10ec14b1632e86829017202c31c47b590321ed23e0c7c1106a1c9a38dc6e50e354b0e41a87c0a58320d440947bb906a1eea95fc729257b20643b052bb8c9a18fc92f52b98576097295bc60508294ad633f92b38a6e118e40b88190fa9116e22d80d908c54ac6333848ea55f1984257846709054ab603192ab820e01ea040c063079a0202954c11d02891a563648694a54f0514017821ca54b0b5c951c73110421d4a950c32b0d714a7e06c80e903a54a76031810500f94a6e4008712a533037c07280348adf197c2b792978d4a1f840f8c819105507be0f781f10cb14a5604a8d5f252710ec1fb52918d161392947c063021a0f2403e528d820a06c40e8528b887e03b2840d0b72102126c8575289836a1492943c6cb0d294a1633b8692a50704140d881d2a503041493fc06300f50766934926c83ab076406a81d4a4fb018c1e5807ea4f7150c93cc43708c149de031810700fd49d6085927386d20ba2938c2b90c4515262a486b8a4df10dc23080d50a5149b66a984ed1abd49ae0da81d103a6149e36686b88a47149c0748522a4d306d4933c54324cb10dc29452638d4a0d3441388290f01498619786b8a4bf0cb435c525d89fe1a741f085fb24b713c492cc6a50f82495e41a8824a4ab0afc12f52538cba1a042b49251902a1f7e41487de8c83193c32086090d71493e34e851b09f210b4360524d88a61164076524b8d021b0c924c813248f20d441952458cba19bc25f8682a48712dc2588caaa48311cc23a8034a47f13ec34e851108d613c233fc65d0cfd) (ReplayFast.packedGroup 6 0x128c75a53e7887e18829f2c43901d94f8e14f82a11c7d4f5674084a31ce903161bc801481830b1c06080c527b54f262178e52a78f08fc70753c381fa4e8a9b5c2c50c414da608f92eca6af07ac10b42218cc608829a4c06300f603643105341891e052a94cc0e90c412b1620f862081830304062c2c5262d030606281a10182018c56292ef252b006c9784ac583424a049cf835b020a0742110c2ef27a9030606280c103420a8402f821904422d8c5628b4116f208e40b7851d1a7634bc0f092ef04ae00c4088811f0e8e4a5469488111aa61b5c6a58377008e0052110c0c5018202ec063821906064c5c06e80eb04424d5c69d823926d10886110864d0c8a17ac94c82390b624d2294cc1a11a5a354c0d183f71a5e00c497740c5858e0312618c155022e044c6cf474390421d0a36ad3e7278635f2040c04f01011b462d89298859f017c1529342818b4f6c06280c683b3024c15e826303b64d02062d3e506060a940d9931706b6035c06e80eb057a07440c180c5059e4cc4057933f07e61b4436a80f7269e34ec69781d90bd630c41698b088dab4d449e346d1a6a238046f18d53022e03dc36a40c5817e0314213842d086610c49b58d4f27c61b4437986d91e2a49a478c46d987e64f341fc803901390b3e98b82bd01d6037402f82a5059e0fdc9e7803125da4d4406787010db21cd49e482391a76353c9f5c1e10b2208a29e4c05f261e089c2c88e74859f4c5c15e805f054a0b3c6a98e7901ee08e404593429d1b204439a42cf83064c5c15e80eb03660c0c02f82a5011a4fcc99f8e8d0bd60b3c9e3d3eb047234b469781170da90b3e07b934f1a5e076458482cf16c51b5602f80cf27d61bfc11c86d51a5e14b438f926d02e93a366e78e8d278e4f229f9c08d030606cc02f82a527da033c37f87010daa1b643a287110e6a4fcc6e78e8d279206449f853f3811a017c15281e1261e17ac11c825704d234929f8cdcf1b5234ec9f7c15b02a94fb607b80f31a494fae9a8805f019e1c0436c8735261e373c74693c91cf14fa611982391a654f9e13682691c254f9603181b306b604140e8807b273e006c97746ed90221bb29f1c05f054a1bf439880cf0862353c11c93810c1e184c59053bf80be08e49df53db860636146e681b3262e03ac9ed53e180ba05529efc34b05b54f7621384331cb249a472f53db9ca64f66251852d1cbd4f5e07d80cea7ab0bdc0fb8324a7a720d43b453d1821a15140eb53cf81ee03cc9a786c71a494f3604a83f31b1a103c78353cb8cc60bdc96d8680a79302349ab8df5019e1bfc36a871f02ea13b42968e80a78f086407780fb01ee03cc73d8d3b1afa06cc1ad8063009601f404780b5278b11540eb5369843206e4977811f1b524c6c0c182a5267e35f4020809b0dea4da416b53c384ce35da9e0c04d25394efe01d8070a77b1944322931706214eee72a85911e054ee641186f4a60b4c1416b53b79cb21b1c6bd53b59be616446ff53b381f649a472c52578c721a9492b88068dcf1b9c36253b182064ebe02980b0a75b033c38086d90e6a089a9d5c8230e894ea602f9380a74f05bc60b52a59caa354c9c080f725494e9637e88210de54e8e047804b01614e866678c1702d62aba9cfc6ab009601340cf539d80721b7c03a82250dd2004c368879307351b1e21a86c6a73710b42188f02a6b31e74370c0cf0dc21c1a36fc7310e721b4436f86e90f364d629ccc6d9272f1c040675395a69e0a949a88df51cea34ec2188ccf182e05bc9c9c0cf0dfa1c0436886d90dd21e5c9acd35900e94e461ba938f819e0e6c380938d90221e5a9c5c27d04bd4e2639c87cf0f354e1e02f80611ca54e1604582a5270a109c67c8ccf182e093c16b87530da21bf439880cf270205bc6f953859cb23c1c9c084310e721b7c3cd839b06f24c9c78a538386063b1a9c0c1e104491b1e04786c6a6ff06640e8537d805e098a9bdc05f04464c3c0ed8e6926f30af4131537788623a629bac5eb06f213b41f6529996e64a645ba5373944e28c49b8c60d14554a663068b7c9b0b4a64998821906023614735536b884e10cc73d92691d013a36088811725da37d26c2ce8d018e4a641809331058206cc1a4830926d636129b7c0710006055293ec04f24f94db607d842726c14dae6eb82690556022c033936b03464db29b1d363084e355a9b6c05d01e609a41a582ab01164db49b780ed083e4d829b7c0d9039e14a47638b7d16ca144c5b4536d812a230c2f58eb8a6d70d2c0338df925de4c6c00d802f0306072403d82171c3a03cc021934d01360b5437a936990461d52746c3011d194d9e04a935f886a03b294cc30103664a629a5d33b019d4d1e38888110e014cee381929b02a94a6616080ff253207ac029808f268e019c063834901da0d2c184933f269609949a8823126be3a3432686450b4e0a9420f81eb00ce4cec6eb805d26ce03dc9b0536780ba107c6a79363086e4d962518d5ea6c70a949a79361819e1c1416c87598dbe1d629afcdd7034637e29aed35b1c0e06ac6e2535b8346069c6f55359800e0e6a99dd33b00fd4d46044808b1be94d3e07d80f71aad4d2e0f58053042d4a66160808f268e019c06386ab0d5219443278293269606cc1a4834b06020c2407f80ed267e4d3c97f812b26a239ac6eb8e8d1bf20aac0d18089083e193c326805d260e)) (q (ReplayFast.packedGroup 6 0x4d3695583148f1f20443c75341843a4c860f68296a5db0acc71f52ab823a4aa603281b102b11e763be879ca49f0d641744e1d811e09e412f4e1385721882704c199255138169d280ce9b47014c13e81ed042d367e37f80ce98cf0c7c067932102e52f3e1b48318978739a418f8e909767024ca184b8f812609dc1304b6380aa4d5a4e9c05b01e2274a5a5c15b1b61274e04d807311831bb437b483389f611ac28884f28ed7042c3b5481783721f0e15b83488ed706dc3288645263a50ac18a447181ce218a237c08b04a905f6247817d036e024435586510c8a1aa40d7933f266a11bc18742018cba506a0bec4710402387424781b7040211c46e48091035e05f40c88da302b6123c0d793fb1c26274c4e293f9178511c62478471042e06dc3288645005e07ac97683148d8b0b341a844718122006c0d7818088df0c54a18829702160ce61b4942a8403123c0488b1f03fe08040d792ef267e00bc5c38bd1040e2de2110c3350699080658f824304421974a0d881710321e0c11f81ff091e06dc0488069035e11c4977933f005e2e1c9fd8201040e0d445c793f906d239a2100c48f012207fc0d7933f25de00bc5c38b1f0486088432e941b102620d4419881510521f0c3b5866b007a016c34b8b3116c623045a0820105de0c94194833b0672095c237806b1389088658f823f03fe123c0db809100d21a5c0d792ef267e00bc23886c5040e2e1c5bc8b4116ee088418b8b4a970f1aac354829b05321da615982628d8b1a5c5e88bcf170e2ecc18b8b8f06a20cd43c0878710521e243b5883d064a18b436244718ca21914187931d2699088619a822088df1d1c3a2881110461b5c37f80cf249e11bc238801484430bbc1108325047e1da262ac837175720a43b5486381aa0ba2247c8631b3e123c697886580c60134978448f963e4aac6fb8df9091e08e46f983051b8a21942918e071437128c6ff4865963e219403792ab1bee37e44318d9f047e37c41228e090d160c6402a81cd0a82053c70384d318ce146462a4865a55637dc58f82391be637e46fe803f282a37ec1828dc503520a8c02d8a2d10ca284c28c8e07036a1504a10448fa55637dc58f823f1be2218c6cf8055047237cc6fc83051b8a50546fd863d0c9e3814247815f029e281c5d581cd095a286a955c8631b3e4d04031804d25554d0669793410efe4d043288645287250f61b4830ea8734d043288645287250de1b4830ca6832c7c9a0931d286e50e43288645061a37cc11e8e0928771a2c18c5439860a37e2a1bd31d285a5022a1ac10b05d150ce3d7877d0df54d0698e88631b3e2c7c31e864f021650ac6f99409046a04746f88055268150be080828505c150b6085942b856a0ba2a0ac301263a50b29d7c08f02020a149d74867a63a37da431cdf910ce37c44318d2f1863013c9404a23a8261e0a370c6e10f5d218e5118863170e2f445c789d3066a056ca0a8dfa944737e46188a231a5d30c64338863163e0c645e1815b02c2371470283050d1637cc11e8e0897871a5c51689dd13d60cd4110486790c62c7c4338df9144634bc11a8df306020c146fd8dc502b62eae51689dd066a27aa511c12d0c7a193c51184932855288e03186ab033e4e7c98a486790c62c7c5c38bd1171e274c6fc8335063237ec18083031be6371411b815d1c121a2c7024863963e37e418b942f1a5e218c4e98bcf10ce37c45e18e0906d2018c6fb8233144637ca431d42f1a5e018c6fc8b1f10c6219c6f883691bee08cc1208df31c12288e1828dc502ba041470283cd0105219ea178bab1a5d218ea178d2f10c637cc4338bab1be1219e0318b1f041608cc5118df725fa4aaa431c86513ba219c4318a2d285e34bc6fc812d163e0c141808dc51bf606a461883390e2620043a48bab1be2080410382571bea50c60f982bb04c52eae5d59280a85f37e458f8a2b02b637141828369285b37cc11c8df6975704b4355863d0c9e014c249819f14b750ac4e98bab0266296aa15d42b026204dc547542b940e04e44d354298a5e148a36ec74b002a1f3c36e54279bd61afc6f754258d02508e35288151052209a3a0c8050e8150862949269083e380c6ff80f907564c0e067930300e5507e3108dee8d07197423484cb09fa1a0a372c6e50f6d50762318538a83719ac340541983664c74976933f005e006c9988216a82f20a43e14bb38a322eca5e1c63d0c9a1aa42d985c10aee2f0aa0ac3031b89504e40c8816a8231c14067540f9bf606dc6ec4dd79bae50360db8df88f6720a43d9540b8cc60bbc17c54098ca2191418a477f86b237e23b4c34d0efe1da2a03c25b0e8e204439a9405a702500e2bf861aa80319cc28a86c4a7ff0bbc17b53fd9dae10b477353fb8122098412f802f01ce4bba9fcc24906d24cfc36a8d8104d638629fbc1af267d06de0db9308832f02440cb53f5812200e401d8d891b66065e08f819702fd4bfe07f92fea7e70b149a4c4390c41222641a883325b91c2638488230dd51b466fa85eb1c01030616380c11b0a031c32686450da1030606082c527e622247238233047238746a1804f269149b69368d2e911308640d986450ca20b1406093f306224c249a893e306920d2c5658ab9157e2224310841f087a10e421f851d260e03ec7908f1509da380a28ec16f0a3a381a9f9c2c501820c246eb93e71d8e) (q (ReplayFast.packedGroup 6 0xf450dc7010dda01d205ec0e701d206bc50d80f101f202f46ba8e030d8e1884a4c40bd943603e407880e901ce06cc0da80bd279a35cc3108d9d26ea3b8478c8f39063e507a9bacd9d1ae6286c07880f901d202f49e681b3295e301c60594bf0d7e4dd2a5fcd73295e302c07380e9143603e431081b11bde3ca424c85151e66151460054af836602f46ce831f1da936766ce80bd295d35ce05e80e9143603c407c93cd1e0602f40da84ed1e191b762a28460817b06d40d981b1143603e40788d9d1766518405e94b51ae60c7c6038c0b298217ac35f86dd297e37aaa60cf39094637ba6b9d4bb1dc102f6a3081b5036206cc50d80f901e203dc6ce8bb328fe35cca3b831f297e1b7427680bd1d4d52fe251949d9b261b1c790542f9b321b1c79446dd9e3a3c6435f949c817b36745d98a1b01e203e40da947f036651dc18f81b11ae6045ca3080bd035e4d44073837909da3ce46c985eb0dba38cc9d781c3285d51de7708edb1b1213b4a3b4d73a97a35cc3638de6a8ff3a046be8e7b09da1b1c73c46dd80b600f40ef86dd04b5286e0d78a1b28fe37faa43cdef290e3b9aa5ccde11cea3b54a43c117063e05e2a40c707019d51fe50d81af1b3a2ecc9a881a100b606cc0da8ed52972521c067870310021de4a30947e9a3f140418f86970bd613b427783e5183a096412d83e91a3e1aeca4054bd9bd613b46f1547f976639d418f8f1328fe3c32a5cd4af05523b52a57cbb31ce95246a2a94b8a90f03a40738621289e3c3250dc1af1b3a2ecc9a881a100b65184a488a1b1c1637d4a5782ab019d4dd62f58ed694374dd450d81b3290e52ee2518dd8a97339b41558ee6a8f70e94738537594365244a3081af1b3a2ecc9a881a100b605440de947b1cda3b9c15580cf0dfe208c3d094b926ea3b5aa5cc1af1b3a2ecc9a894910342016c50d94611dce39b415580cf01d2039c07080db296f0fdca498ed0a84f4d44a5b8c0b02f2045ca1354b7863e52d66e794b389463a0250dc0e714360cc40d886510c8a52c693a830ea95f5244a308d9d035e03a407380e101b652641fb94931bf952b61fc83f2a9570eac0ad8072a9530fe422354a781aa529607382e4a947016c067870310021de438088110f2e1bfc4118745074a0dd41cd857f0462076ca23c255288e0cf2a50c01d0461527e6f58dbd1b26045c0c28172a93b302c276949b8946378aa4ccd9d176606bca4bc17d292b1b4470543ed8bd60fb2a2ac2a928a9524e38088110f2e0dcc019805b074a51441cd5491a8c210c421781b51e71523e1fb8e78a90f06d40d98ee0a90750a4226546786023b1a50dca1b28ce3a62a40c1e903ce180c92b43e585520c7c008801302f20f9412d54679436519aa3fc6bf0685519e0d881b528a7374c2518ea6943703a4073862114354e4e12283b125eb016c9c94a1b9b3a3614a3f8a1b1b3a2ecc6c2947325ea520c0da8d9d1b0a2ecca398a1b25ea06bc9a881a100b6033c38188010ef2514c35f946728c63a02a29c1af1b3a2ecc9a88d8528e6068402d80cf0e0620043bc8a1b06814bd60d78d9d17664d440d0805b26ae06d479c92f5019e1c0c40087790679286e50d81b1036a37bc79c84a31e25286e02d81af1b3a36145d9947328fe4d440d09481290e17aca4180cf0e0220443cb9453291e519c0d88a1b1b89514ea4186bf0c1a06d407480db00b63c641fb8f0d06e6514aa41c4332905523e18f81af1b3a2ecc9a881a100b65236067948b8e0620043bc8342a913099c5a35481a6a2123ca409487836206d4a42d3d51b9d52060d0831f183a1afca40874510461bfc0679483886206d4786548184b20b34570547f836a3b840d88dd928fb128c76a539ba7363c4c2148f1ca8f73b840df8dd8a8f31bf406754778d8e3b5aa3ac3051d5d51cea2c82a31cd951c69a88df503c23772a37c42f1bfd51b62178ed4a8d751ac15782b11c9551ae73282ad1dcd514ea298efaa8cb39b473c86bf09da3342a22c59128a5510e35f831f0685507e2f58c069b3b06c4a369465035e068407380db00b637146e68deb011251aca218d9d1b9e098c0f68dc9046a51846f782af283e377407b80f1288a374aa0fc5911bc1377610f82249b3b519407480e7283e51946e682a728da37aca2181af1b8a039c6ce8de309da17ac66a86bf277a37626ced46b035e371404481a101d2036c02d83f307ee37841fc8031003e0dcc2c88ddd007e0e941cd87930f2a1e5c410882310221e2c3698701071e00540678479022a03c46ce8d730332051aa36c6510c8a07040df8314a8d7039c06d81db03c2098c6e754698bd639b2404c829101218e2a33c1b51c0d51960a880e70ca219149de8314a8c70c7c19e546181d2039c310545f8dda1d5aa2ec57f0c49516e7448b8f1c755166154829f1d21515e2f58f18832f00e401d8d7b032e369aa2ac2b11d11514e1d2839aa8a315fc118536f86960ba2949c59f0c491c5602d87150f9e1ce4111800f000a4a4a38ac05b0dde1c549b7544f88664bd2a26c6bf0681512e4008778a893039c17454478696099417054459c3a35caa21c42f1bc1510615b830ca63f0054067931f0da550fe382825528731f3c3a5542180ca05640de830ca8374c7473654159c3239a4995c09326554d5e9ab8e0a971f07b45c753f981d611829d2c065037e05629abc31f1d11) (ReplayFast.packedGroup 6 0x784a2180cf00b60d0c3bb881113c21cd40358222a8871afc18f81a729154cde010944f0112069c062829d00b613b41598e9b01ee0374a188f1d057a3b5c35f93bb09cf033c38287cf10061862062c4e7004213b478e944f034e022405e805b018a39e4155933729ce3b5ca0f80cf0e021c0c40888010e6a1de4a729442a83f03dca0f54e79cf20c7c35f8917122a501e08680eca66f00842768f1d018a39e4155944f034e022402d80d9266e033c07b8e9b05d20da475c5337804213b478e80c5266e39e22c4c0d905d1031601084ed1e3a513c0d38089018a03dc0788e9b1c3a363a273c02109da3c7427384eb289e069c0448f1501f2539c2c48e79280e3b5c16082b70c2f395474d858f84720b3a2c4d44f0112069c78a80f900b60a7406787050f9e200c06e8f1d1a361a5c15e943105663b5c72a8e9b0d7e08e430b8c210c324c1418e858f0b1217f492b54e789da3c5407c80211e3a513c0d3808900b6031473c82ab019e4cde38087031022200439a877928864cdc76b94e5a63a3612a21c2ab017a3954a218ed729c20d22a21c2ab034e510a062c05b01260312a71c3011d71538602d930f04723ae41ac8e9aa80f13b499bcf1d063e05b635f8c20818b50c41318e5503b607b41578e2b019e08d499b40218112016c01080c502da10f4a638f0d1d023bec01f83a5280e3c843638d9301e2533c14e82b905863a9c72f826903c208e412a80750dda1d1aa03c08900b603e42118621053a0ae416182c51d4e397c7708239034a286a0b6c0c50042022402d8f1902da10e4a70829d05720b0c16282bf1d4e397c7708e8101ee078411c81a529c60f8ca0354e38872016ca5e54e1a69205b2a6ec0f708524e4a0b6c0c51e32022402d8f2101f210840b680eb053a0ae416182c5057e3a9c72f8ee11d0208e40f081a5297905b60b68620a687108402d83792685534e02d934387560e6a0b6c0c51e323c8406f8f0d06f20eaca698ee102da3a049a19383a7064d6aa64d30f1ae61b7a9a1c3ab018a3c641bc842100b64d0ca6454db86b23b1a9a1cf19084203e4044805b0f2e204438080cf053e53420b6cf2101f2022402d943104c6397c0ed81ed1c6608d401e80750dd22084367801502da4d0aa69c0c51e1a0eac1bc80df084203e4044805b034a05c474082a9019e1c04408879729930e6c6b9c57f0c3905c602d943104c6397c0f682ad1ae638ca062c1710886031415f82c305720a7407580dd09da069c010808929a61b1c1fb837329b6537c02d861b0afe4e6472994c91d314e6602d842f27325372a6fc0f701e23602a6ec05b0f2e1cd41cd83a51c9e3a540f082390449536e0d3808900b651fc7348e751c7e39c40788039085e08e4a6d54d3857e0b0c15c829d01d6016c73c8e9b1caa03dca64c23903c2186c2bf8ddd0a3630820b8c0c5058a0a7407580dd09da05c476a8ed71db60fcc1fc949882e3031416182b9053a03ac06e84ed034e02240b894c907e60fe4a0194d2a9b70e9450dca1b019d534e0d3808929a6396474f8f071de608e407b842f29b30e9497a54d3834e022402d80f9084a52647298e9903c2532e11c8ddca993016c78a8e9b1caa03e421281e1047252f6a018ddc82e3031415f80e3034e05c2062c621018a13b421e8f032996128ca5e541fa63a3a6a062d34901894dd60498263004a5322062d4cf018a0aa4a6984ed034e0084044805b297a3c5408b80f9084a033c37e86ff0e02208441188110f521c7c3a2879702e6188478a842501f2037c07280d91e060eaca28941f04a9031627681a7011203149ba8095087a009c1fb54d3a692534aa64c6ab0d52024c12f826301da07b4a6454d380ca00849ba82a9299e534c31054d7884a03e4a6ac3ab0a221132a69c08909da3c5407c81a700b61094067870110221e5c37f88230e8a1c7c37e88210f52019405e80df01b23c0c1d5945104aa507c0b994c582220562a28c05b03b6004c0f0839b28a23952a0fc1830d520994a0f8415016d507e78a84250d5210646c7809917ea144c223537589da069c04480c5298e05c69ba8e74818b3c542128d9d1e0500860b781710042507c16280c51dc1507e0628ee1262e3b1a010c16b02de022402d8021283e110ca62829d05720b1415f94771cda51b474880f1007209a4702809aa91f009c076541f80420224354948f012a10f41f983f9083a025ca62829d058a51dca0f8ed4a98b533ca47c02109da3b5c16293171d710086276831f298a0094010802701c60394131948ea6873c84044842129a63a041539342a9a73c84210808903b2534698e8ea6818b022418f8e81012650c415f94c704c6397c78c81db03da0ab4719803d018a4d2479040c580b603e421080cf0dfe208c36980c51e19533e21e8620a99b03fc07654cb9dae0c0c75c54c589da0c7ca628e75298e3c0aa64c1030535531e04982bf04c600cc21e83f6a98b0c7c276816b02de022405e805b085e4dd4221810d087252fc73c947f012a0fcc078803901da0fe404e829d1c094dd621784ed011202f43548d9d012a10f41f983f707f200cc20e937501fe526407682bf1cf5367602d8e791e2a024ca1882bf01f23672a61c29d0c4152fe21c94af857e1882a4cc089283f03e41d59322a6eb0a7415180ed04c604047344d9d84c60eac72a81ed055a38ac6b9c0cf046a)))) (q (q (ReplayFast.packedGroup 6 0x98c11c81db0449139e05e80a082db39e4a5f8d9c814310fc2964021804202840b68f0d09ce4edc7738ee127063ce428e82ab0862022402d81e113c216449cc8ddc9dcf4edc04481a5063e3b9a9dbc0f101f25272773cf3905563b9c7868431276e4f36610860d18354ede02d80cf0e0220443cb839b06ea3bea719c3f507f21122273c02101423ce40b68f0d086202540448e812862397c1578591276e139c77081a51c654ede0508e8102da03dca0f82b31d4d38ce04a94311cbe3b9c7868e3325ea4e6611c8ea69dcf3c341d28efa9c673c3404a80bd056605c430b83ab1e4105b601080a11e723c640b680f701e23a9c6c9931d1dc20b3c7408e1d8bd60c7c60d4d1f8b622c862c88c14859f0acc70e416d8042028479c8f19085a05b477084e71d0217ac167851da8ce397a167c02101423ce42738e810112059c4f08ea704722c84167851d15c1278605e82b729b60d22273c0bd00b6024ca1882bd0432397c131834904ca0abc0ed81ed069638cc11a82230e6220843a982d529a105b601080a11e7210b4044805b034a0ac406786ff10461c7c3a287a102da2ecc74085eb063e347c12d800f02e505b601080a11e7210b404481a500b60ac406786ff10461d1472f816d1d0217ac18f81e104b505b60508e5f00423ce42168089034a016c15880cf02da3a9c11c80930562033c38088110e6a4c14132826103b6088a0b6c0930dfe208c36986fd10421bcc050808900b60acc70e825f04c6364c13281db007205a6a21809b07be03160b4801481430084050816d13c2031407880f929ca51da062c0a1004203140b689e109d60aac04a944f034e022402d80cf0dfa208437987a91dce36147488ed529aa3b6c2739476868709a41a14ee78042513c04481a7014203140b689e109d60aac02d80cf0dfa20843d480bd056a185c9cc94d51dcd4dbe1d5809526dd4e6676d83011d79278618f89e0a6df534c1b98511183352a41fa49e18a323082273c269086a0d0ea56944282db0284062802102da0d0c4f080f701e203e4a3b82b709cd278601080c5014205b41a184eb012a03ac1fb8373053a513c0d3808900b6033c38088110f2e278415b947f273216449ed49e1804213ac02d8ed51c965114768434381d60a74322864d0b62513c0d3808900b60c7c1a180cf01e203e49e6942f0d7e30642c893b686870a740d3834282db03140b689e101ee03c407c9477263a139a4f0c0a1004205b427582ab018a0254a2781a7011202f402d80cf0e02204439a89e128fe522c9b7843507ee009ca03548ba89e02240d384eb0556016c06786fd10421ea4a6b53dba7b6391aa3fc4eb1ca6163c74c49e18042513c050816d09d6146404481a70556016c06789e127414f5676a834906b23ad24f0c9e11dcd4e8605e86d99c961b641a449e18e0a1f3c40182ab13c1185e04a8616a6df0aac02d93eb1cb13b9e98e8ed482db008406280a1034e022418f816d1dcd4cde080841c9dcf3b9c07880f9285d3b9e154944f00b6033c1a1c70310021de428c83428c2f10d4087821ba91e0fda050c0210142086c5d994e51cd9086e01080a109d6513c0d380890436185c14e82bd05663b547258e910b2203dc11c94d91da1185e10d8021014213ac06280bd283e185ca3582a5055e0d2472186d986b2391a30bc09504c600cc1fa83f907ee10d40f6825f04ca191432685b1289e069c044805b019e1bf441086f30f52510c99b80af26de144c9d0844b1cb2164478344eb818e3b9a10dc0a11cda4f546e783031cd5028606280950042513c0d3808900b61aac35484eb01d60a741f983f707f200cc00f837301422ecc15a8e751ce239a4a4c803f074a03dca3f80cf012e1bf414b88210de61e2c04f83910daa158410d40a1818a025427580eb07ee00cc14e86170566098405080f701f2139ea6f86c71d3d02861328021018a02541f9944f034e022402d80cf0dfa208437493290d7e4dbc22186c71842022402d80cf0dfa2084379809507e60fe40b580a10db235ec2c884e6a6df1aa420e80af29162ada994c05b1cca3c4c7568f01047200fc1d280748c2f031404a84eb01d60fcc1fc829d004239d47449499265203c4a3f44eb818a0254010944f034e022402d941f0c2e019c5d98e7528aa033c27584351ce2524c1fb44eb89d613b4406cbb31d121afc4068c20867f2ecca2a936f067d20365d98e7b0756513c04481a700b6515406787050f9e200c37e88210f523a2435f8d150d2e0c7430c85870b1a18e440688050ff2340c22485fb0be5507e04a80bd01de03dc07880f928fe098c01280ed086a3a7c70e8d908c2f0084198946b018a0254a2781a70112016c06786fd10421bcc30b86bf2652097c131803303da0fdc1fa8435283e522e0b58c20a88700e404f541f87f2099402d80cf0dfa208437980a1266e02bc55b53379b2235ec6c68d770756164411a92f4a6531afc010944f0112069c198946b00b6033c38287cf100639d471f89e18b22186230bc095011202f4744825f04c6099401981ed07ea38ec1fc9329007a027c6cc40c589da0084a2781a701123c7406293371cf2278476b82c1056e507c30b49e189da4cdc73c80c5053a008478e944f034e022402d831f0d7e278415a8e9b01ee52324f0c02109da3c7435f93371cf20c7c062829d289e069c044805b1caa) (q (ReplayFast.packedGroup 6 0x3af2062c4e7004210fc275843b083e143c044805b0d2e0eac06282ab0db23bdc6c28ed71a2e13a42f58c1b1a0605bc06786fd0e02208440887a90f2e11249a183ff0b1a1b9a77bc021087e10dc36c84e709d6031415583ab0876107c044816700b6193432285b11dee17ac75c80cf02de306a77bc0bd00b63a6c72a93bb04724e1236cc4e7004210ec36c8ef729c63b5a77bd35309ce008421f84eb1dee03129a9c41f0112139c010843f09d60314155805b02de033c75cc6fd10421ea4a0f46d989ce0084062843b01d602f49a986d91dae0d241ac8eb88db3008421f86450c9a16c427384eb01d602f42f58c150b221b629a9c4e7004210fc27580c50556107c075808900b605bc067870110221cd49f593a0818b008421f84e7018a4d4c5d98d851cd94d4e010843f086e03141d584e709d610ec20f80eb01be059c32686450b62344c12f82651aee05bc9e68c169aef3c5c044805b1aee3a6c72a823926093c5e15282af1c85344e02d80691cd238fc11c85912729031627380c517664d4c73640c589ce008421f84eb087610dc32686450b6203146898f17285e0b3ca0d542f89ce4c746c44f178d52025c200841917de2fd43068bec818b139c010841f01d6022405e816f02d63c5c5f180c5059e39b41a483591cd503162738021087e13ac21d841f1afa03146bd4f1789ce008421f84eb0876107c73c8e55018b0abc0624be38072100404e86f510461eac9c544e78042139c07c8be31de749a47834d1f886e3c1a5f1c02109ce03c407c948d011e03dca459483063e03bc05e80690c9a191478b8529291e384c68f942f0b621b1c72c85410b223bcc1e88be2a91f019c15a80ec9e2f008421d8f16a91b49a46c84d1f9c2649a478a8f290bd6347aa45d2691d3d520e93494779b220b3c73d54519d120b3c6cc4f1789ce03e407880f7004210dca148f151d3e36441678e1d1cf53bde2f58c1a83cf1c7c3a287a103cd347e32686451a3e396268dc095087602f429483f3063e384c68d853f08aa2f94779c3af074a3bda68dc2a900b6396474f8ef3047200fc1d280750dd22084398930e89cf008405e932709cd343e1db844689df02541fb802707e61aa415a8617266e03b2273c021017a139c20f852c89cf139c15481a50112016c06786ff10461c7c3a287a109de343c0f38f029a1f13bc0108d0b817a1aec2964c1d856a18823fac05b0afe377411c8e988d7710fc78944ef804202f4277852c8b270ebc1d58f170a7e3c52277c4e7055202240d2805b019e1bfc411871f0e8a1e842c981e71a361fd4033870110221e5c37e88210f520c7c010850f01d610dc78a83ab28a2096c9e6839b08920dec92e41e981b203ac17241e7863e0aa40d280890d2e13bc27483e50bd60fa412d890904b230741fc8603001e077c0f481e704ca1aec0b981830132495c6858d0f00a602e23fac5930c16139c1548089034a016c06786ff10461e843a2871f063e193432285b10fea344e9dd8c168feb182c322864d0b620c7c15481a501121a5c27784e907ca17ac1f4825b182a096430181e103d2079c2c68d1324ad164e01085930fea3c74a33c43f1c9f0b0c31047f5804202f472794668b27520c27382a90112069402d80cf0e02204439a86ff10461d1418f80210a1e1a5ca3b8e551d36078411c825b04aa4e042fe85510bde164c3fa8829106e1b0457354838042520c15a946727ce3c72a33c06709ce0aa404481a500b6033c38088110f2e1bfc41187450dfa20843d4831f004202f4a339343271615fc1fc83e10802528448482590a5a099406c843f016a3662a41c02128ee3c74a3fc43f1c2551de27382a90112069402d80cf0dfe208c3a286fd10421ea418f802128ce02f49c583e104b614b40f0843f1cc9519e05e852d285310dc21f8f28a7170eaca14844689cf00849c584e6a80f39d421192691cf54e2e05e932689cf0084273939b27160ac40d280210112016c06786fd10421ea4a038bb31cea51165d9944528b702f42965445886e39eca0fc3ab2905501e9c582b1034a008493380c5280e00840d280891ca60ac402d80cf017a393c049825f04ca1bf4410875305623a6411c82d6a80f0ac404481a500b6033c38088110e6a35dc72a93bb1d3608e41134d778112016c06780bd02d2390c6bb8e4f81d614b26bbc0930dfa2084374805b04c607b4707803d047e01d41d28e4e82d3024c02d80cf0e0220443cb80bd0b224d0c29680eb086e098c74f81db29950316049808900b6033c1598b8f059e097c131826503b6031478186ff10461b4c37e88210de6022402d8e271b1a00f40b440c58112016c06786ff10461b4c37e88210de635dc01e93b71caa35ec1bc80c4a76f016c2c882351bb935de37f88230da61bf441086f30112016c7158d7706f200e4062c0c50135499e1588089034a016c067870110221e5c73c8e3f1cea02f42c8934324ce39ea9c5c02109ce4e6c744809328623994198946b034a022402d80cf0dfa208437493831d5a08e47898f33817a4e2c1d783ab1e663ca421b93998a7e14a29c5c093017a016c03a8039007a14b46cc8e3b01d64e2a9c1c70110221cd4744809328623994198946b00b6516c11a81dd044536766ce8f031cea1084a5f8f069b3b10a42118e79297e3c524f0c2a3055a390a28ec05b1ca639d474c8093057e) (ReplayFast.packedGroup 6 0x3074976941a8b17162c76b541b817a4e862968f0ca5db307497693a11da9307619c80c51766008404480bd00b6506c60e9491019e1bfc41187a1285e39b4275926709de3b5aa17c6ff10461e840628bb3017a14b4773c02101123ce47408ee724ce3c62a0dc339018a0ad45d980670042022402d92ed2922033c37f88230f424e8473684eb24ce3b5c04a94b6a7430ce406282b51766019c0108167017a042c07688ff12c21afc9ab52ed8672307660e80c486734c7419c526786f20fb2775cc0b0a2a300219cc3391daa03145d983391bb3008473a880d863e302219cc0c5067206940d194751bb10ce60628bb306725244010808900b6033c40686ff10461e849338ee109d610ec76b83791dd5499e0628bb306725244044805b019e1c0c40087790dfe208c3a2871f101a036415a80211e020c7c0bc800f288d3c065d98e810dfa20843d49444901b0ce4062880d28ea52ea406c0890886143c22080d9018a0ad40338021101a3abe18f8c0b29461afc780480d87b6110c062849d10190ce60628bb30042022402d8697087e10f44a883391daa346473a8f0d1e060c7c1548c071816033c2f285ed0d7a1bfc411871f0e8a1e840bb817907ca348693383e692a306940d38ee08673022402d8951019e0ce469082a91d5d34860628bb3067239aa4a8c43d12a10ce606c83390189254606282b5073335cc008c70110221e5c37f88230e3e4d0ca6980111dad031698e80c4830f0a9c98740c5830e00840628e1307323b522c5c09328d225421ccc4eb1c9619343228398818b03140c38edb1c960084326864508723b542d8858b09d5061e01080bd030e107c2968d21289e3ce4218941a9a43107c7094187830e0314a2d80210c9a191421b843f2852347c72c83998b62162a0c3c0c5004202f41cc8e13030e397c72c8e650d7e043c605895d12c203b418f92ec830f0694044805b0732384ca3580cf28d6008432686450b62506c0c3858b8b22333a0c3c6ff10461d1438f81a50042022434b8f391a424e0c18f81e1180e302c0bb817904aa301435e81150236046413285fd0b16495c6e1818725fe36629c5cc0b02ee05e41f385e50bda1af4933c50d0236046492b439981d619443229275061903160628399083e516a1ccc3991c96031405e852d0042022421f843b1daa13ac76b859106f24d0c77587951b93208c3d043998732107c21184271c263c4a1ccc0c5017a0e642964d8d81260acc0764c19812a0fca1ccc1a5018a0084044805b087e10eca3580cf0dfa1bfc41088230f521e841cc8e531caa39941bc93a127150e6604481a500b6033c37f88230f421bf441086f3087603ac06f802107320eac35d8f0318320fac1f385eb000e36321ccc089034a016c06786ff10461e843a2871f0dfa20843748645087e19342d8843b01ca00846e48f0318320e641f34dc98112069402d80cf0dfe208c38f8021017a372418f8179180a044408b859102b237ba6e4c089034a016c067870110221e5c9c192670b222e3c97a9343046a38aa062c0c51b923b52a13c4251e1937266e480c50042384ca0d541f821603b2a0dcf0d27763c4a9eac05b019e1bf441086e900ea00146ee4dc9818a372476a43fd87fa495a775c3ed07ce39b420082cf1b113726062802100b6372477553bb8d7e3362775c0211e1a394c78986bf18160c7c73a8b8f1c4e08d45864dc9834a107c07580df011210f47818e53055a033c37e86ff1042208c379871f0e8a1e8460c83e7000e0f946c6ce75059e097c6c68265013d30661fd8eea87330694044805b000e0f9403a8e75046a2e3c71340c58042022402d864d0c8a108c1d580c51c2651ac2d883991dc2392c27581a718310e660628e1328d6108c010808902ce02f402d81a5019e1bfc411871f02160e6404a83f7004e00c407682b302b2509a1ccc70110221e5c37f88230f42191432685b108460084044839929a637249dd859107ce4e861f684011c7e0b3c6bd4dc988460084322864d0b620e6437f88230f42022478e83e707f63c021ccc37907323c6478e81718d7e3342062c3ab08460084044805b0c9a19140628ee11c96069c0b884eb28d616c460cc591019e334437e88210f521454226417181d6108c010808900b610f476b837902e2139e6b9934282e31e543cb882310221e8438083e7019e1004153816d9b120b3c73640c58756108c2218089017a016c0d280c528d6110406786fd10421ea40b880e501be05640b680310a5e30620b8c089034a016c06786ff10461c7c07580df0042059ca1394c102e22e3c13184a31b92076c9db8dcc818b069407580e501be108c04480bd00b6031406782a9055a397c71f84a304c63734017815882db03643288645286e075a062c43d01d6108c37f87011046204438f8797002235cca694011834a0084044801106f205e418f816c8043008427380c501ee03e49c2931d29154e569b584ea8b1b19343228e530b1a3a62062c021017a03142965385a4d23b6a9a9c101291d3bde934931d1db51b6604a83f687ff4c6407640c589ce00843268645087e13ac0628ed507fe3a646c28e530b1b16c411c84e996362c7c3068b2487ff02f407584e727aa03162738021087e13ac21b864d0c8a031476d83ff1d3e361472c85b10b2208e458d43ff817a03ac2738021086e031476d834906b2))) (q (ReplayFast.packedGroup 6 0x1c143e788030d7e186208cc0110232046c1808eb48237031474c936b0112016c21f8e531e1a08e415081a703b2033c7668e748233004406280210112016c34b8e330a3a2ecc7279473087e10f44a88d191e063c3476a8e75019e0c7c37f8c071816208c2f285ed0d7a1c7c3a287a107ca05e41f3811b02320ff228ec0111c6602f475c92ed002238cc75c80c50112147472594af05421fd4736451d802238cc1518793002238cc75c861b0afe022402d80cf0e02204439a80c50a393ae6062808900b603ac21f89511ca63b541568239019e1c0440887351ae6394c02d93810a3938ce0628e988feb078419cc7f50c35004606280210c9a191400883391b0a031c68bc5b11a250ce619c80bd25da004468b8bb32922008419c83ab0112016c06786fd0dfe208441187a90f4238cc2758e6d24ce256422494ad1dad38ce0088d1717665244044805b019e1bf441087a900420ce41d580bd1c661e4e18f87929c673a2466c844d0d7e14bc2948e809a2f031400883390042022402d864d0c8a51ac2d88d171c66033a68bc6450c9a16c4a3583ab017a1bf4380882110221ba439a852d12c2344c02d8e65047201d4002822292c3191432685b11d22390c7568ea711f71afc2c88cd080230ce49b583391c9e02f497680c50112016c0089459019e1c04408873506f61e4c18f8e4b09cf08e4987437b8112016c0629459019e1bfc411871f0492008405e8bc311f605e4088811728350046062837b002227841508e4a80230dec19c83ab0112016c0678399298e0afca2e80108733022471f823928064f521bdc0c51d2239a4a6382bf1e010ce6062802106722ecc1cc8d8506f606944a884eb1cda10ec76b85eb19a50dee01080c506722ecc1cc8d8529220eac044805b0d2e033c37e8701104220443d4879709ce1e4c18f832109d6345c66c8cd3089a11242f485e30c1a1414a69867306f6495a3c9c0211811139e7368e8919b2334c35f860d1d024d0c21d8e7887330ce421f839912a20c249ad4399887a10fc19c8bb301d603141cc830106125214273829f28a5139e76384e729350e6621e80eb018a022402d8961087a0ce45d980eb018a022402d8e6d1cd20a8c1cc43398042193432283390b621e4c719c1a509d6344e66c8cd30c1a333a3c9c0c50672344c044805b019e1e4c38088110e6a38cc06393eb27b538ce06283391a261e4c124808900b6033c1d580211e2e3ccc7198eb91cbd3cce322864d0b62390c5e18ead0b22301278bc249018a344c0108d771c66392ca1b8e649c67022402d80cf0dfe208c38f86fd10421ba4010816704724f5403a8591000613ac9ab81789aef3a44a1b8eac9a2751ac78b80c68f27031407580df02ce110c1d583391a26097c13182650066022402d80cf0dfa208437487a90f2638cc2208d771cca08e47994e33875638ca689c6450c9a16c46898e888f27390ca0a8ead03ba4eda19cc0eb0756031405e805b087e0ce406481a712a2397c753834904720d2c2c594c91d01162e07580df04c6097c0ed826525450ce621f80c50112016c2c583391cbe3a9c11c82a1019e3b349bd4339818a0ce4124879327c60a9c7214793867202f4075858b069210f4044805b019e1c04408873509ce538472a44e78112016c067870110221e5c273433981d6162c21e80df07560314044805b0672098c01781ed26f651141508e551c1e00f411f80750dd220843c984e6a88b039406280bd0946506e0ac8dd2a6f703ac06f83ab017a0d241a5833904be099421e805b019e1c0440887970e6a4dec30e93070afe08e49a18e54a6f703ac06f8e43282a08d49bd43399cd238fc15083389def0c7c56e458b887a03ac06f83ab018a022402d8ef70b16098c0f68f011c963a4471082a1047200f450d4f01818a022402d89e107313bde21e80eb018a022402d8961a8b20e661cc80ce8b1703ac06280891cd239b471f82a3067308e46b993d4818b02f406282b50672107c2c589610c42513c60ecef31e1925862c5841f056a10a427786171c264e6a277c4ef1e29162e20f8423084213bc78143398672162c0d2931d1dee25422c5d31d183a0ce406282b51766019c01080bd1a3e18842c5941b1e0225822c5cedb09d6043c30b858b01d925867448e6d1cf61afc087896101d9347e68f8e75285e3b547869437863e1afc605542f9e264e0e21c8f06983b4c7460e4d21819e372437f4c1d8672031415a8bb30042022405e805b183a1884a4880cf0dfe208c3d09383285e022402d80c517660ad419c8c1d0c4252440678067004202f46908f01863e302c47f86bf01da043c7944c1d867203145d9808900b630747579491019e3c0476d84371dc13c0637f88230f420ce475780c5176600840448f011dce10dc21d942924ce3c52757c43f08723c8260ec339018a0ad45d98021011202f402d8c1d2922033c37f88230f423abc9c1ce6d1db613ac30b92671dad3abe044805b019e036406282b500ce00847578d218e0620043e686ff10461e8419c80c5056a2ecc0108089017a1a5c9c18e7b1a2a1afc30b8c0b19aa1484250849d1cf20c742f385e106f20f9c68ec50524ad30760448697087a10e478a8edb1a3a39ec1bc82a9063e033c6038c0b0dfe17942f686bd10461c7c3d081791a4205da19cc0bd0672307498e92ed8a5a254260ed31d0672) (q (ReplayFast.packedGroup 6 0x8ca0f41778572147427781770c4113be00880bd01e203e46c8933f1c0505de008843f00da10f420f80df02ee0aa4045851d0572016c067870110221c4438285ed09dd1c1600880bd00b637fc0db81811bc2044408f93ef1b6d17b6008806b1c023c640db949a82ef147415c8011017a05dc5d98df5012216342f2c10b291d16360088df5036e373c048843f1d02128c1cc458ba64a1ba228ec4391c25046600880bd1bf639b4048811882ef384c2c582b90022037c21e843f02ee0e640b6806d055a14722c5c0f101f251da28ec41f0572004403584ef9c063abc1ffc1b70946379a1ccc011017a37fc08c8e7482ef004405e8df3023238fa0b6c011017a380473c8119a6fa0602036c1a9035a37ac0db8e0680d735cc010c05b011a4d649a14011817a008400880ef01ee03e4035806d29be3a7c04785ed018b0b1421c931707fd01b698e806b802203e407b8021023205b4035948b1aee3a9a035c16d017a008400880f701e203e408c8177018a0ad430b806d09d63b5c2f58b09004200440b6811900da13ac07c80bd018a0ad407b80f102ee185c76b85eb00d6284a036c0bd0042004407b80f101f204640bb80c5056a185c0b680ef063e301c47f948f086e01b4a1b945680db02f4010801101ee03c407c811902ee03bc06288ff291e10dc79c8add002200840368be108a63baa062c16d017a008400880f701e203e408c8177018a362427586c71dae17ac1bdce4b09d6193432285b11daa164466640c5804203140b6c021002203dc07c811902da537ca458e69011e50c44b08e9882db008400880f101f20464a28948302da0dec5d98e810d7e28640358b0c86f70044078811928a2008408c864d0c8a345a0bbc64d0c8a3a7c76d8f2928ee0c7ca1b8c0718163c842f5860d1e2a301421d84ef0b61046608c84391c26004407b80bd004203e40bb80c51d21046600880f901e203dc0108e9f1db651dc062c31f15ba0044010806b13b1004601080c5023200441bd80c71b0a14749ee823907310dee0088119083e4daa008c11900420dec2f2944f0b1a004418f8c0718161844101401182321794a27801109d6162c77045e5823217941618ac48bcb046420f80bd0bca51b42f3c52d1dc117962f392690e0a00841bd831f0bca397c11c8adc8f27060c0e84705823217949e4823906f60c7c0108adc8d7b09a459e45e786f6004476d8f070232107c7278011085210bc78a8d1b1e41179608c841f1c9e0314748837b1d32046400880c5085210bc74d8d1b1d4d0dee08c801106f6513c2c68203086230722c6c119289e00447948f210b1710c4779451da6ee3ab21bdc119063a39d421794071d010c7620f94ae82ef3a7c73482bf26e90466062802106f605dc18e80c71b0a04641ccc64d0c8a2c34584860d0b622c1a1a1c05b0472162a18ec177058a004418e93491cb20c247278de72706128c757431d86f60c7414f8177058a0044044805b04724c3c39c87cf0e0a033c0d38eaf0c410c761bd801102ee0b149f980bd06920d2c02d8e7b012650c410c82631cb209940ed823905424a8a0bbc021063a05dc4068ed482ef0c740bb801107fa022402d837b018a0e645d99473019e1bfc41187a10dfa208437980210a3a3b6c27592671dae025436384350686362228ec793063b05dc00883991766008405e8e891cda39ac18e8d1f0bc90c7618e8399017a2ecc182852d29690c761cc8bb31a2a004473d8e6d02ee3a241fe808900b60dec0629473019e1c0c40087cd0dfe208c3d080210d2e10dc21a8ee71cf21afc1bc83e7094212746058cd50a4217ec18e85e71a3905de00883fd0112016c1bd80c507322ecca3980cf0dfe208c3a2871f058614740bb8edb087218942bf859f1daa4e4c7724177858600440108089063e23fc0bc8177001e04540c1825504ca09a413393491b7636447168e4f00aa0364058451d85862ecc73d84390c4a15fc2cf8e7527263a121ccc01107320ff4a3586450c9a16c40108d13018a022402d80cf0dfa20843749328873300441fe80c501120e649c1851d28b21af42c687f51c951636044805b019e1bfc41187450e3e00449c1837b018a008418f88ff02f205dc007818304aa099413482670672163235ec01107fa0224062851d28b20e649c187f51cb1147600883fd07324e0ca578e7487fb06949c2895087330e641fe80c528b20dec010808900b6033c37f88230e3e1d1428e8e4b063e23fc0bc8177001e060c12a826504d2099c2c6cd7b2762383a28ec70110221cd421c805b047250121fec37b0022008472c83fd1db50e661bd851d087252fca618e6d034a51ec1cc451d86f6004472c8e7b1db60ab404982bf04c606940ed851c86f7004406280211d3e0dec2c685ed9d3236147218ead0d56193432286a90b2216c46668c05160e08d42f682490bd6093c74d8b610d8e0a5a2f6ce69057a50522c6c37b066200440628e9f0c1610e49ca437b818a3a640628e91034a163400880210bda2ecc1bd45ed9d3e258421b945a8b1b031474881a500223a7ca5f837b86f639a2008c0110846109c685942687fb08e477b411984724f6a008c011018a04641fe8d850b1a031a2f2d3bb27410ff600883fd1daa2ecc0088dd887fb0464008802107f91476044805b019e1c0440887350472088a1fec64d0c8a345c789411b819e) (ReplayFast.packedGroup 6 0x1cd474c407180d651ac0b88169158a02440db84ef017a06040178111023e139c19f8071085610b421082031e5101c69fd8265011a024405e8181023e044498d818309de06dc02d80cf0dfa1c0441088110de61ba438883ff0942065c6e68da70136056c6bd807104fa4f1a250c08d0c2d0ffe02d8dd327de36b219fc71328b620320b4c06b02e200440be816917660e640db84ef0a620e6404880bd0302047c0db94552736016c250833f1cf2378c6dc808b0076056c06786fd10421ba403983ab0b260ffc294433f817a14b4a2a805b011a033c37e88210dd200440be81b7012202f40c0811f2636060c21b83ff0bda2f8c2f5833e89430e640db801102fa258425094b30bd65302250c4a11bdd25866f184a31e311fd674d8e690bd63ab20b4c06b02e251ac3fa81688c2f099411c805b2609139e075826316c105a6322864d0b624e6c0088e0b073238046f9859102d2305c19d8cfc82d3164404680111bee08e407b81691c0e05de35f8b1c80d701ac727806b0c2e05da19ccabb15720cd4565417782ee394c0b8806b02ee0ce404881b7017a13bc0c0811f13c2139c11c87159bc21c546db44e782e23a6219cc9e1002202f47008df30a5a0044a578df503c202346fb80f700da381ca37833882ef01ac727806b02ee06dc30b817109de024405e8181023e278431082bf09ce3a6c39ace551bc636e411c871582b61c5230bc011017a14b403644ef817a4cfca6f44e786f210a404689e1017a06dc02d80cf0dfa1bfc38088211046204437486d30e6a0fcc27393d91b99139e04880bd0302047c088805b03c2005401d84e71b590fce04880bd0302047c0db8e691b52373c1f98e3e82ef01ac0088e011c9e05c40088df7017a14b40088df30472188415f8df503c210a404682a301ee016c03694bc80d705c400880bd00b6037c075841f087210fc277806d02ee06dc0c0802f0222047c13186d100d63c0c6f08db7011a2f82035c17101d6037c05e8177030200bc13186d1023e06dc008843f00da10e4072806b046215fc2cf86168da35164a398e688c2f25847928e7b1e2a3a7c04594dc8bdb13bc02d8da91b9e39ec01d94aa80d703ac06f80bd02e205dc0c0802f04c6047c08881b7002210fc036843909de107c02d89e115ba022c06786fd10421ba42f6806b1d3639546f183f31b7117b62778e591bce36ec74f83f382b64efa035c41f02e22784008843f00da10e427780eb00d505de008843f00da10e4277841f01d637dc7008e031bfe0a8c0354171802205f405e805b02ee05c46fd940f09d602440c093f50062047c6d9815b07e6022c15585eb1dae0fdc76a841f086a10ec2778edb1dc20eac0d5930287e705c408c82b31cd905c60bb80bd0d5205c43688bb3056a17b430b8399088602541f99337291d1b4636886510c8a1aec5624713812202f40c0811f022206dc008817d00b6023421685eb1b52373c0ad81550e26200438180cf01e2260e99f8d7c901b00440368091017a060408f8111036e016c7448f39160e022ca27871310021c0c60280ce8da305c405e852d0c8a05dc32685b128d605c400880bd00b601b4368809507ee00c41b992ef1bfa382c70393b5074a10c435f839b13061e5c4088701019e03c427786c71ae91b46322817702e2194436886bb10193016078833e901b191432685b1002202f47018e0b1be6381c1cc810f0d7e164404982b3130203b2368c177002201b4a3586510c8a1aec07c939b0022382c6f98e010b2200821ccc011292d05c60b8839901d605dc5d98617036e1944322880c8c2f00440be80bd1c06382c30b86d0873300440b883ff01d6037c0be80bd073250bc6ff8181005e098c73a85eb1e06185c78343ff81d6037c008817d017a10dca14843b1c063c540c085eb005e098c73d439982e203ac00880bd0732185c70183ff1e410e66008806d02ee51ac328864507321aee0db83148733107c07580df002205f47058df31c021b440468b8f059e098c6f88d7503b603c49db4171883e037c0bb8011017a016c07c8171073201b435d8bb328aa2b140db81810222047c60246bb802205c41cc806d02ee51ac60e439981d6037c008817d0d7610ec1cc85eb1e05307607c841f01d6037c05e805b158a06dc0c0802f0222047c1318c059cea37846db808b17c3056c9a54b61883e00440be805b15ba022c067870110221c4458385eb1bc64fbc6dc4b0780b637bc9f78dc295bb107c07580df00b601a40b6808d019e4d1c9f84ac5802237fa4b0c3ab01f2107c07580df00b600840b68de31b72022c01d815b260505c6328864502ee05c40db880d81d652c23fac1b7281114c60d48def1bc612862f58dce893b033c96c86fc867f4cfc6cc431b9d12164471f417181f2107c06c80eb002205f402d86971a1a382c158817117664d446fa86d10bd2178c21d806d1c0e033c35f86fd0e06208440087a90ef21f34a6a833f0a420c6c29884a1093a495a0b8c0111c160ac41d580f9083e05f432686450b6237cc2c8880d0da210ec70387f502e12036008805b171e0b3c6f88d75046a4e723fac0111c1637cc2c886450c9a16c415880f90886107c02d806d0882381c35f8983019e1bf4380882110221ea43cb936e8e0b0ab471f41778572004405e81771bf602440c08023283e0044a07843f28fa3b822f6c0910302))))) (q (q (q (ReplayFast.packedGroup 6 0x191469b8d471aa6359c18f85eb0b622c846a74169a73e4bc208cc065252a0562062c10b057219443229273061902f63d087450e3e13b400886971a6e351c68381e1063e0f949c5825a80e34d446fa80bd002234ec73c8e89085a38fc02f806500e20464067815524d2031473d41559d023a2432686451cea16c418d94648233004469d8e89085a38fc02f810700ca1c0440887971cea0de418d839b073a01f400d8158817b004469d810700ca0ae405e80ed0052056205ece790a3a39ec2108e3f00be004469d807126a210fc05e80cf018b03d46be80c380964c5205ece791cea0de46fa8e8109da10849a886ff10461e841f383fb1ce101c603882a9054e392a038c7051cd901ae15c82e8801f095400781e102f239542768e5e802301ac98e807100220554035407180d6004405e8bb301860fcc99f933100e20304a0c86d480e3004403583f31b0a02f406180910582019c98d8349039203b421f830900e2374c0d58ea6818701ac0088309176601c49ae94670731004603580bd0186025400881b7030200c41fb80eb277900460618095023201c405d80c900d6004405e8df31bee03146fa82bd0692098c1a5803306860fda062c119002237dc6f98239018637fc03880cb01760324035817d00b6193432280c5018e16c49da8adf15864e0499886df0d8e0eac70140c580d60b14a6740c380d602f40618091030200bc9bc80c3012202f40c0801b005e0464035801102fa03143fa933f2662030410b86d4818b01ac0db82c52779030e08c8071017603240358011017a016c6f98df70472030c0498219057a098c132834903b64d12061c23900223804038806b073237d416293110e72188430e87cf087215fc3cd8e03268637fa038c06b0186031403883f302ab0cfc6c240c5818a01aa038c0c3012a02f4038818100620fdc075817080e3030c08c806b0022016c32686451be637fc6fb8239054201c406385b108621644a38889f03b1030e03580c3018b080c98e84ee818701ac0b480bd05820c241a48bb300ce05540b6809126364da40c183f31b0a4cfc0e480ed018a0e14061829f0b19030e061801102fa36b47348d811d323a7c01d815b04960eac4e943859ba60a7c6e7416d80d600446fa829f10cd05560358169017a0b041a4806700b60e14048931b03024da408881c901da107c0aa80cf011602340b6415580d60c0402d870110221c441ff8b4b02a90ffe03583010022375a1f9d31d00d50e160358169060200446fc416980d619443228169040606dc277881706b20c42101c0f700d60044433416980d605a414e8203036e4ef2101c06b017a0a741a480111be60a843bf8df682d301ac05e816901220604017937904060464035801102fa016c0348385018e1fd4218842d27ba183c3088e7504722b9c12792a4870b080c20f936b00d5080e0b4806b02e20af4101808b011a39e2101c01102fa0464035816902e20af416287f5018e016c06786fd10421ba41f985eb0b1e39520b8c1b7277a01aa0b4c11900d60cc40088df71c0237cc0b4841f085a4e520b4c23900223804046806b00b6033c0ec8701070a37d208cc06b002202f43288645056e0d241ac940d062101ae00880bd00b605c40358dfb281e02440db818109de00bc01881691dae0fdc1fa8ed501d6107c21e843508760fe408c826329223b8404581ab09ce033a0b4c01100d6503c6fd8091017a060408f8db302b604440b884ef02fa02340b48e4b176639b436885eb09d6080c0cb81ab28ce3b820cbc05b032e033a101c4291da905a6046801100d6503c6fd8091017a060408f8db302b64c6c0c1817109de4fd474893bf0dd6208c37a816903563b849c2933f1b12100404e416982e201ac7488011281e37ec04880bd0302047c6d9815b09de4efc37488210dfa0a84046805b019e107c21585e680d705c400880bd00d605a40338bb30da20cfc1018095002202f402d83ff1e263a646ff8e7501ee0604045803107ee0fd420f843508760fe40678f071e1a1bf49dd88210f52144422543ff812a02f402d84a107fe0604277803107ee0fd420f843508760fe427380cf0116021c4c144e78dfa20843d484e71bce128c79044e7875611221ffc011017a016c6fb8dc526a2382c07b8431019e1bf441087a907fe128c2968e068943004405e805b036e37dc9a88e0b01ee10c406786fd10421ea41ff86d9006205621ffc0111c1610c46fb80f7086a10ec7018e0729aa4eea19fc43d1c9d05a60358011017a05a4101d32700d905a60b889e100d6025400880bd02d23a646ff8e5301ee06dc0c08239023e1c520b4c17100d6194432286bb13c201c4008805b1c1637dc6f993b5086203dc11c8dfd074a4f5436f800b044901c600880bd00b610f4a6386d900624bbc6fe8df71bfe37cc6fa803f074a03dc11c80750dd22084398940480d700440be806b00e22ecc1cc81b70a6201ac0388bb30732024405e8181023e04440b884ef036e515402d81691bc636e473c815b0116065c067841f289e14b478c419780b64cea0b4c06b00e22ecc1cc8091017a060408f811102e213bc0db945502d2016c0468197019e107c215842d2619065e008817d1766016c034870110221c4478985eb27e101c60b48ac5036e01c40d48de080e305c4035816928d62b1404880bd0302047c27781b700e2) (ReplayFast.packedGroup 6 0x3c934816d036a076c216837b02320e14062805f085a49a49a780cf0e0220443cb83e301fe00449348d5700be10b40da8d4f03ae0de42c8839b0a820e9c6ad43e38022355c3548d25083210045f8833519390e160aa838486f701c405e800f02da49a40da81db0496031608280630189076e4f081a501123ab47328f2900be108407d80cf0dfe208c38f874503b600440aa8d6684ab01f4101c39d0899076e0088d67020a06940448e8926ae078412a826504d236649d192ff03060dec6e1416da4d227840d28089069605b4216820302320e1403180c31862041403180930d561aa40ed43858126004469b934f00be033c9b186fd04ca2084130875303da4fa416d4203811206944f086ab02da1aa4101824b18620a4c1c28e3f1c1e0c7c1338b42870b49a41258c3100c610b41a581a50112030c02f86d526da364471682330681092e0088e1d1a75080e3fa8bc3183505b61a59269036a00446b38ead1cca3ca40828c31084203ec71d816d07ee3664132826727463a240e683e30a51003e05e80710022003c6a98f1d1e321afc0aa80111aa630c4125400f840602f40388011091e0ffc00783851abe05560828063012630c40aa807a870b10b44f081a50ca2191427686bf12ba0c540d88169011200441c280ff03a2075c0c181990a5e34a429081150fa205d43be8724870b256c1c293ed01ae033c0eb87030a5e20043e6852087ff04641ff448f93c2069404480110ca219146b38ead1cca3ce4031805f09da30c418a8e3b03624a340ee82330306088c39c87cf0e4653140ba4203817a01c44f081a5011200441a582031aa6395474d8f1900c630c402f944f1c5608cc1a080c31b1d092e7158e9b0d561aa473c8293063e5222101c071069602f4008800f0406123c69b8e5f00c613b435f895b0186092a247c20302320d2c02f824b059e00449368d5f0d7e2c346d193e8849710b408c809313c2069404486ab0d520e1407180d7049630c40edc29b03b609821a0c26d01e64c1a125c0111abe4fb435f80cf0e0620043bc8340840704641a589e1034a02240088d671e72018c618944f02da030c6cc416d9c7603cc13683f68233024c0088d3f020a30c408c8155803a012c5c382608233004493f8d3e801f046403880bd07fe123c10180bd00e205540b6831f0bd6092c0078c06840701c41ff80bd04060552247c0110d561aa46b38e8926ae3ce461884ed052638ec1338b3c87ff004469f8e6907fe092a1fbce651c76017c119930687c7017c04980eb2852097c132827d260208cc71d438581261aac354932d04bd0c7618f80890e8a079c12a82691b3102f618e80bd057e4a6218ec6a90d5601c405e8093057e097c13181ed053603fc012801d13c20694044831d01da10e49c38385262a0afc049826303da004469b934f27d235cc9d6438580224c5469f40bda8c201c44f081a50112004405e8d531caa39e402f81e1063e0b3c0ecce791d361aac35482971b1e09a40798b3d04aa2d1c3a288230dfe033c28d8f1924d23c5420c8b3908123bba05ec07103b249a41fb83ff04060b3c05e400f80960ffc18f810d24d227840d2808909da397c02f800f10461bfc3998775070a033c1f1848f00c60c7c0868bdb07c22f5c9e2807c87c727841f14385a4d210a4786400f81121c7c3a28385001d02f618f926900e227840d28089002234dc9368d5f00be10ac05e88230dfe1ccc3ba80cf07c62f64247c2d3261d0f8e0d2834b28c5080e18f807113c2069404486ab0d520a5c247820304d203cc59e88b3168213b41f18e5f019e0784a1f448f802249b435e8d2487ff0c7c93480110d561aa43278d3f1d4e13b461882931c322cf41358d8100964bfc94792c91b5a3a54751848117ed0fde0088d3b24d23a0408683f703a6151473e84971ce90fde9cf928087e71c0c06741d980e20764050824a873310849eb424b859e092a1c2c26527464bfc0c18dbd06f704540b942cf8096018c98a424b8d561aa414b841904960c7c10182cf1d3e3c8413484ed1679080e35586a9052e36046c984ed04062cf2167c40116722f9c13484ed1d4d092e35586a9052e39a46be8e811cf613b42008b53040730c436a41d993c2069404480111a6e355c69d8d3f00be03ec210831f03c2033c37f88230e3e1d1412a826504d2099c6928d33011e014c97f80ff1a5202c408a818302e50466328864503620c52038c6450ca20c540d88119002201c46974119823200446a3807180e2024c159820304c5046603880930566098c0128b8f059e097c1328119011206940ec810703b507669cd93870022354c0ec824b0687043c18dc43701d9080e08382028497191432685b1002234dc6b38d4f24da23ec6af411980e2024c15982630022092c06c8119040634ba08cc0710496036404982b304c6004408c82031a8d092e15986208233022408c851d00e2024c159825f04ca0b3c5c78249270e36741258e1301b2024c159820304c5092e00881d91aa5080e01281db803a01ea0ecc0111a6e355c6998d25055a010c20080f502fb381404f40718c9a1914038811902e2069476b8e4b1cda13ac2f585b11daa0dec2c8816f1829046608c8dfb28fe01b208cd47f12a103160be81d080e31944322831500e203140b8811902d905a60b4928c82fb4e7c03d4171a92a123a0b6c0110c9a)) (q (ReplayFast.packedGroup 6 0xc92342c65d0d09120e33084828d871a643614259811609622b3c65f0acd15a632f85688f7b206440547b790321faa3d7c8190f791c6640c87188f4320643f0473990521ce23a6c8290e99005640880148e5f2044397479f904251e2367c8210d9d1e5e41087fc8f1320843cf47878f121e1a3b9c7890ee51d9e3c487668ea31e243a8472d8f121cb238ec7890e391e4e3ec87d68f231f643e4478d8fb21efa3bfc7d90f6d1cae3ec872a8efb20143fc477b900a1fb23bcc8050fc51b5e41a86d68eef20d43f947758efa1fc23b5c77d0f5d1da63be87908eab1f3c401474f8f9e1fba3a5c8010f991b4e41186d28e93208c3c646a590621a923a2c82f0d491ce641386a48e6b20b4352473190561a9231cc80f0c711b5e4038638802b1b5c00a46d38da60052367c6cf00291c9618f81a505520cf20c3c05f030d1c7e08b805d265d1c5633193fe8e271a7441947118d325002383c67725cd1c1604992b88d2b199434a47038cca4a12380c665250d1bfe086927a8173023c05c40b5811e02d22bbc6670aed0fc604a83f087eb02541fa423180ce08c2131c09304c50976049825c84bf024c12f426181260982346c6650d19020e03180828167023c05940b1811e02c205bc08f016d056603281588aeb199c2ba457d8cce15f22bcc6670af115ee333857a892b19a424a44918cd21242249c669092501fe031807e8d1f199434746938cca1a4a348c6650d2105ee048817a82ff02440bf46fd81261da2036c1a500d91be602792768deb042493e46d58022359a35ec0111abd1aee0088d5a8c7b00446ab46178022354a308c0111a9d183e0088d4a8bdb004469f45e7802234ea2c9c0111a6d163e0088d2c8b1b0044694453180223492293c0111a5d146e0088d4689df00446b144eb8c0a1ae21c0c5590701139e3b184a1900a1d3a247c0f7277d0ffe209854887ef03fc04780b3016207441fb860906560a4a1fbc0ff011e02cc05881d303a2182414685268137095c3a2874b10461f3c3aa86f905aa026c1a5879287db012c032931487cb182420a43e3836a49ac19581d0873315140ea4385836a15040e9437b8a8207521a0c68b09c50c762a0928884974a7c29541e7821a11720ecc7cf0ef5060698e800e82d3030c00782b706b2218c1a440cf810e03cc13680430135003e0b4800f012200440d781810046006c9788d531a8e02340d7931b0322060c99f81b7002234fc69693ed1a4a34a4151805d035201040ec809b0dea208c37f8399019e355c21592691abd0766008826504d24fec69d4169801e06dc3288645061e0da43b54155853204041744119812206ec1a140c38022350a03dc20b24a5003e00780c31c0237fc0308429068237dc6fd8df9002234bc0828bb31bea0aa49a88067186201ec6f880370096099c1828d751bfa37140798405035205f2061c119001e030c74880111a8e04145d98e6d1dae019c35586a9186201ec7108293009a012c9cf82671b6636241bd8ed0818700446a381051766019c35586a90185046600780670ca21914125811902aa05a41874155820a18f432286a7010601ec9cf81d503a20c6426c81b50d1a0f2c2a54119849604141c2831f001e2ecc1a086d1034a4d4403386ab0d4e1aa41a58371186201ec149804d00964e7c08c830528c61dec3bc87750f9e200441187230f4e1d240aa8e9b1b72363c36a8185148905560d281d907ca49a40aa81e707da521a0f3c1e71d5a38ec0ef831c83b30c7c0d2949f09da50dca4341198496003c03381050d4e0d04355837100f64bf4025804d003a020c1ce86a9176630c4149834b070a0c7c36881a526a20b0c11881190afe0c149f394630eee1dec3bc88110f9e20043cb87230e92527c1f18e2b03be07621f1c1a507ca10ac276839b2971092e0078bb30022092c1f18d42849700446a9824b1acd0f8e0088d4f05860c149f393651a590e160078bb30682019c0088d3b020a39e473486ab0d5230c403d8293009a012c9cf8da91afa1b54738837b883606142028a468683003c5d980670d561aa408583410187076c061810b056a0b921a0c10b056a05c41744339836203b20edc067009e4bc20b8c01106d2350a0b6c1eb04390556210842d1e5104660308893120222cc1048e2681874c2c14c4071809e4ab2007c00f00e204640b8801102aa34ba038c00f1c0202340388dfb1be627840618df7002234bc35586a9186205546f88df5052608cc1338338818737ec0368df700be381ca3780111a5e018c1a58c311be208cc1a080c31ae903160499254801f01c4044800f1dae392c748816d27fa03149c280fb03b613ac725864d0c8a16c476a82559a2616449d341db8022351c6188e2104660a8402f930504ce0554736416d818a04660da80a0818b392c77084ed1d2200446a38c311c4208cc0aa8e911c421aac3548e6d0526099c55f40bd857e189203ec063009e01fa007c08900e200440d289e1017a003c0da926900fa354c72a8e9b1e3a3c5402f842701f6033c37e88210ea61ea4062810500c607440eb939f0a5e0952062ce9b0022354c1a582db186208cc715407d80e202f400781b524d205b40ed837b023210b44f081a5011200441c280c51a6e4ecc72c8063020a07440eb939f0a5e01f41ce844d0f5e1df4383839912160cd44c840c58112069403889e1017a) (q (ReplayFast.packedGroup 6 0x4c446b47c180ce08c401580ec83171f040c54ee78d9a4a82772c6790bb61a32770c4d725913b6e2a785668c5718ac3168e648e1306cc3844ed7818e3b56162861c9da319ac33f4e9f8aae3a7a766c32f0c1202bc14b4eb98cc607c275acfa122ce0e948b44eafa2aa45ac2f591749d5b1b2c347488d911a01d2753c7bb09513a8e28581331cd93a7e2e885749d3717dc35c4e999ba614e274ac5091a3524e6301893884e30b1c1384e9185f23a263b3881f2589230e2fd88c29d0b023c04982970522181c71f4e8189a64b2273ec56907bf1de43b143dd87ba0f7c98f41f183e21c5273dc8150ebe1c5273cc54f0ad124e62fe89389ceb1314738c469090939b623384b3090939a628287309ccb121472fc2f91cb31d9c3dc4e55803200ac10b4e538b321962725cc150531390e14b80dd01a20ba271fc0190056087271dcd2d0be138ce2e088a89c5b0bbc96348c1807201cc46087cc9c571b942424e2781ba03441724d439a861cc2710cd730905387615d81f30461386615a8e069c274f4c19141f983f207ec32c4e0f81160a7ca084e0783d608c2702c36905c1380e12291729bfb03dc07c912484f3040413c80b49bf719c43614df9821637de0d980ec9be30da41714def821637ae0da80ec9bcf0da41ad91b086431a7c1908808911322244094de3a4a21a026f0d01d02be40126eec10d01fe406a6ecc4ed07cd375e02a814a801310b42f582ab01ea100404e86f30e861e241f483eb0012004c687816f04b5374e3c987449047011c411470981260af4076413b8776120403987090275373e36986ea9b9b1e041a74dc58aba370e33d86589b7b15ec3028607017136ee218858107350bae08080b485c70bac06b82e29b734af43c14db797a62b5c2e08bc49b6715342b44dad88ce12b42424da9892e12126d3c5150e22367629c8d998f2620ea6c8c6cb0d71053e33586828293053c00d81489b13354c9644d81887e188a6bdc10308bd35de3d087f69aeb040c05a4d738efe1d126b3c5131ac713ec29c4d5f8bf2347227cc51909f1356e19a83269aaf1b342a54d538ca615d26a7c76d257a502a6a5c4b11a96121227ac51309e9352e3bf8d47903a4b126a1c7b5090934fe33592c49a771d243d54d37902a4b12275c66709d534ce2ad8559006934662838d189a2b13f468a4d2f82720632696c77d0e6934a6352862725893496a11867e86530bbc1944d1f83da097268ec08d0116345a68dd4232589346604480870315345e2a785f29a2b11a427b4d1380be1e6c9c68251272e002c1124d0f811a10b43cf4d0d811e5332685c01b042d341e35b8414999b107460c4c6780aa087260ec39b0b1601d218dc1b5021a0c6a60ac6670439301601f80f7048a0ef403a4be381e61014022817c97c300fc1d2839b0b1601ca5edcbdb23720eec8d94bdb874a0ebc8da4bd9809602ca5e1c60908352e3e06c80d70c412e1e2c0861496c303d40228409013d2d2e02783cd00fd2c1e0858b0726fd2d1e0d8835f03ad0a2658392ff03320144145828903aa053c3348548967b151c35c4b398792020a590c10f05c92c7601e8074961b2c34212842f24292c36917842324312c1e97f819900a20a2c0a7866915b92b9ea2481d095bf022c1548c66911b22341124add86de0d9c35c47bd8f7a1f142784ac5a50206c400d8158958711a42784abf821e0ba2522c065037a03b24f0c54303ad274e3df8991805e05124c1c039076e10240398961918202724aec76b0899256e27d873092170ae4172433980ca0ce2480c0e703a123ee15b9434916706cc0e8489f85564e5a449c10b08b9219e2a2929082e70c7c0d28172906707044194863844a004c1cd4835887e209a419c2c5251520c61778322905f102404e482da62608a21fbc0ff07ed20ae34585de851b0a3c14686b8905315fc2ee435d86ba1ae22e5c2250e661cec3a48775072612c42e54827858a188a411c481027520860c18144813703dc14f808b04d200e404d481980ea22340c34817809e49fa408c37507350a562a481d685230a5435b8290901f1ea4223480d80a603fc146819d0161202e94b856c900f181495d8574900b1a943c3834e90071d143c98536900304740ac47fd8d7215cc147813e8ff30e7427143ff8d1617721fbc46107fe1172189c05103320fda185c30b0c960c4a3fad38907351b6e04686da8fe70224991417d810e05f23f8c05f1bb91fbe02f93ac8dcf1a6437347ed811a5372010c42900411b7e03086de8fd703e468747e3811a499a3f0c06127d51f6604389d28faf1a6492547d180aa4a9a3e7c42329a51f3604394428f93004493647bf80aa085a03ac05b00e901de02d807680e7016c039407980b601e22fac69b0be917ce34d85f28be31a6c2f845ef8d3617ba27cc69d09f113d634e84f489e31a74278456b8cbe15aa2b6c65f0ad905ce04481728447017c111409f810e027a12bc08b04ad05d6044817482f302240bc439b80c20e6a1f4c08d07d108a602f8228844b017c112422780be089a1f3c08d07cd0fae04683ea813b021c04e42fb8cc60bea17cc66305f10bf633182fc890f1984243448b8cc2122a244c66109111216330848485ef198c17b425b8116096a340c65d0d011b0634c86c086471a7c19144f78d3a13da279c69d09e50ca634f8328864f1a7c19343258d3e) (ReplayFast.packedGroup 6 0x20a4112519780ce45dc01281e103ba465c89d921784fe1efa82fc06722ee0a8402c8e8d04a24e5c7078087232e417c14092fe813717ac04d50d1a3fe0f0c90290ad8d161fe283fc39d01ca034c83f8460a14f155c2ba507f8a8a0fda370c3ab074a30741fb839d0946039406980650dba43aa225c6e108953d860ee822297c71d9c17e440d8cde4b121fbcc1d00c60fdc2068be3261e125c5f1c06300ca41fc7f4440d80ca4c6498a83c1093243ba1fbc065214e0fdc1d283af21da307425183f7983a019c03283f722fe126486843f7a14e01941fb90f1077643a21fbcc1d1ec20fdc24c91b887ef30740d590a703ca00441ce80e501c6034c02c8025054221a40af90ad1e124c0c2a4920107ee103422e8bc320ce485c215825d17c6466e134919aa5771a0496d82f8a14f30740328063214e3fa42518f7ea14f30740328063092e41fe24c8f789fe31b341b286b89ec3018c7f8907f1ec63d9c1d08f60a0ff3fc483f83a5075e429a83fcc1d00ca41fc24c90ac9fe34aec7f8930106c623427f8c6b50d6e3fc40718add157d4aee60e806325764ca47e58fcf07423f22994c0652652477424c90e0a6530e941d791d4a6034c04991d323075e0eac8f55323a3ba0f048ed52bb983a4aec1b588d0a5db4bb490083c524094bb61dd83bd244d4aee97692baa61b3c241dd8ee8a5fb3c141db8ee8a577143c1ce8ff10d72039407180e101a60da40eb854b112618241734c1d983a4aec97e932326194c9e0f087f0a6474c641d783a50a86483298cc3af074a4c5e1d59206a61b4aec97e930d262a0eec1e091fea62b48741db9200a6270a9c9d4530d983a4aec97e8543244a0eec90152fda576018c97e930d1fd23f9c988c3b31fb14c36031930d261f3fd41cf8fdea61b018c985c3a707423f72981c023002e066c0a2530180c63f2c7e783a71f994bf660e92bb0a863c5a978cd4d07423522973c2331e0d4aee60e85452576018c97392f11fee0e7c7f052f18a823072976c023002e19a40a54ff181ca018c01386d902d13d567f884051ea94a561d492949ce313f473852e7a576018c60e85411fd54aee60e92bb076e0e942a28541243d103607280d3081a117295dd2bb18393a26744940aa413151490452d988ba18142ef52bba5760eac2a09202a57715142a09208983b30744b341e5873a3c520f1c1e503c61b5a60ec52f096a307294ac3a31fb9307641d9295183a0e7407280d300c611842718ff4a573153c2fc85689f5b155c2bb48f791ee3eb2956c5df0bba155c2bd52a781c6034c2ef860705c94a961288222983b307495283af074a4a541ce80e501a6118490352a5896a4a541ce80e501a6118490e45af8ebe0bf22d5c5af0c8e16aa951d1db25430e948e95295a52a0edc1e0892b073a20ec2719200a53319ac3605295896a24ac0318c1d1fd14a2e30480af083924ae1d3839f07560e74031892b1fbd495619a92dca31f019c032915f8c92195c18a4f6986f20f9a792c75f05ed3a6e1058714983b0e74495c83b09c524a61cf8fc891d74a447e548dd8dc6502a41dc0e110763c9246bc7b30fa62256281853890ff004c0028c1c90fb018c2de83971fd9213e1db90e8907721a441d806522be4a1c345806706161b2c255866501ca038426e852b0baa463c43e925526323a6c1af884e90fb008c00b814b1282237409b90a0909f213c46b88eb0cc2140c34c8e98909f005c012821d0046052c031887d112a213c79c8f6890fb198c34f928b128520ee032915f250e1a2c033830b26320cc436584ab10fe199407280e109ae14ac94a892b11aa24c433186730e2220ec3c992e310fa0cb435c85f7125213ec3735295a3be018c1d58fd0a5230eac1db91cea517140c74c52878cf20c5c7565285843a49f630386b8a2bf4b54799511188ce120a5f0c37517c13e9e03380631f4e444411f915ea4f708cc11a8fc4a4ef0f7c17b487f81c221fc792526d9eae05747b7507b9ee605747ae4f5980ce01940318f591ee2058483d4f5980ce018c0af815d1eb14306033806500c63e240af90c090c3218425c84bd1255218643084b510a549ae32992c890ff0c5c43f4f1780ca018c7fd8f8109363faa43fc87f1e2e499e8f891df00ca495e24d90e69e2f0394070852a90ff0394070852b01c2034c916887f1e2d495607080d324a3075c19681d2a45f3f44873815b214121fe07080e50a56494443f922ea45b0c5c0eb518f80ce01940318023002e3eac869815b029642328c6d22b231a46042c0918ea45749549158583245949562c285912479494634583c723d9492e31085aea45f038c070806700ca0c2c33c8ead069148661a6883d8f0e20f247bc2331f8d234607180d305d121fe18b8f32908b21fc422484f91ee234409b884ea3633964a054f39847208d488e4f3381c23c9606981d6909308e44244f218c0e15f278ec5570b593c6611c91a29e2f47b478ac0e501a61182789c1371b59392e35a8e4a9e1b0f340414f0785421fc236fc6df04493c0e0ee8f01855e089277bd2c9029503361cd80cd0449274602589d09de703a406c81d682f313b40bc4eef86fe1962545c2a70451274607e807e934b1df43e34859999a1062426c84d10b2269409b8a8a90b304c409c8a04909b274452c81331751211642288590272213243fceef10ee04dc43f4eef8266)))) (q (q (ReplayFast.packedGroup 6 0x1b640dc800e8b1f0384031861101ca163c29686bc9287166c4a148c38c06230a499c4fb0a0a24ca12ec4110502347405a801d003e097407583f0a157164436f4d2d8112022c1944d1d81ae036412e803307e109ce4c3827311c5231e21f82bf01d912862c885b112f109ce3318d1d0d3617dc4638735010e022c2508273040e229a68ec69b0bee181c4b78d2d1a39429609682fc925b134c2a5492789b21354496838d124d41fe09b8e6ca0cf13543484ff18b6e08243008db2827b120409e4fe1805e006c10e4f7d8caa16b278ac0f70dbd3c1e32b83109e0310f405e46df90fe1b7a545c1e11515379e27e8de69c0b381467985ff192938162fd85f9191d379e285850914f933fe33a866f0ce633fa6e9ca2513fe0e345044d47875621f25ecc67b0aae169a07ec0fd17b132b628092de983b157c01a4bdb8cd64be43604b3d86ee0fec1f3470583e61c12586c1051e192c1e02483b50ac60e4230ec43b0a51186e30d80eb0c39250e323863f0c9a194c0fa8941856a08c245cc42306ea0ecc204804501ea12cc25c838f1a76111a3fcc4b3097212fc65647bf88461024022815302f9159e0e98ee703a10fde0838f0c85cf17fc2b341e5896212dc4a041958b223c02013c06503ca009c0ca82e7075e0e9487642e780ca018c7bf83a11eed07961fb8027032a079417343f78a8a0fda397c3a31eed084637b872f04210fde0ca802705cf01943df83a5075643aa013c195004e0b9c1d283ab0ff215041fb92088ff3009c0ca839d11710fde251819485cf009c173819507ee018c2a285410ff20e7c2518fe09257064c05947f98a82018c2518ff687ef1fe41ce80630d16417c1fb48b99172138a45fc4fd08d2120a45cc4a31075219e3609249258921860ee92e68e671ccc111484984a20892387cdd30a79123e23794391c1d009e0ca848f07560ebc387802705ce212443091be9093019c8c4815b109120a63749339044d1c3e3878543091e06541d283af094648323c6c83b10dd1c7e11c88aa8e1f0e7407280d308c2065498c848f891e126c0ca448f80c60654013839d01c2034c7ef839f1fea123c0eb854309463fea247c12d1e2a125424742e780c60b9c0328f75032a128c1738063032a1c3c7e693011fa21504495470f873a0394069846105ce065403185450a863f3c24b8fd085cf06541d583a5075e47548e98545032a0e941d581e523a506561ce80e501a60b9c0ca870f25221b748ed470f85ce01940ca90e1073a4c8c8ee8f150a8612648ef419585ce0e740ca92ed20be21f20cac2e7004e0654387815b10d11c3e032878c832b2184096839d01ca038c069802520be2f6c24a819510521174302860904ba1c3c45f88b9071612bc900470f928612bc8cd9066891f0734422419583ca018c308848f1fe20652247c39d0cd2219c986419590c2018c308839d00ce01945838bdb261a2c34878917f02b6123c374870f1e2a15240ca871f22112c361ce80e501a60eec230806521d2150c24c9202960f1514799487d90fa0edc1de922090fb47fc1e1920490c30da4468484f877a3ba23c6c84f21dd112e33784a70f1a351a189c1cd06310b9e03188611fce0b9c9888fe8832b0384011819502f50b9e03188611fce0c4c0328f791f963534308839d10d2054c2a385411fd62c3458386b905ce181c2ef844a85cf109403380631f4a038c0698b3d10fa0a841568fc11bce0b9a43ece0500ce018c7d280e300b200949cb8e8d10fa3072702c0e300c600940458c1d84ba3eda59ec0e301a6018c07d8e051f8121f60f082a7073a061c114857f0bba21f2586c68b08952c1e1b2831890c30c4c03180651ef2150c2a28feb09323fa2370c5750683194c249431380c63f2c031839d01c2034c4308fe9245a138a013c39d01ca034c1898461004e018c1a08fcb1f920e7c7e64341804e0d04225c06307ee3f647f383b51fd90fde94a8fe3073e3fe21a0c3f7215a0c4e01383f7183a038c070806500c601642978341167a1b8458386111fb23de47b18545161a06ac7f38313084a3d4404380f5081249d47e082a108952c1e2a284a30f7d0c4e58392ff05020c4a59ec02707ee018c7e58fc9073e15147e6482981ca034c209845c8f7f01940318f77073e3df22c7c06500c6128c2c746e180c6008c00b86690296349a1a0c027183a019c03280631f4a128c7b8402787ee0e7403386e110520edc1de802722d245f48c1809b8a8a0d02013c3f7004e15140f28027804e20a41de83b70dc200441fb839d23b642ac97e922101361efa586d30316791efe34592ac81371a2c01283190f7e3b9c271402790520ef41db86e107ee0e74012809b1e0e009c0f081dd20fe2c348cc9217228941fe0718025233a451c13f825c9e0f42ac8588b0d8d1641fa04dc829076e0fdc1ce905f2545009e41483bd076e1b841fb839d004e417c910402787ee20a41db86e1183a143c1ce80e500ca009c34592a720fe43bc8db81ab01ee08e404d88410bbe15fc783860508560fc4586507f81ca034c96c506584da027a82fc5451e29026e07280e301c2034c0138017004a175c302860708ba0fc430f825d016a4854911919901364192414c6e100220fdc60e839d00ca473c8528ee921d206ac83f91ff01f210941e192050d16434498185470d72465c0339177254e46cc11c82a120be) (q (ReplayFast.packedGroup 6 0x13caa14c01d285131fe34e869b18fd51262228c4e9be704dc72f8df2a88f155ca22c6050ae9510e27d8ca4a6db04dc9b64b978a0a140c5cb52b381b214aa957c739106e1b026e1c43b07e11d1e1c392ae88df04dc6f941df8a32497200ac1df002a1d1c2374d298d5e15f268dc4cb270931e6367878b072131b62ab8578973b04b46374b5d98f231b25a8d2b325892cc659886030bf62d72598cc730bfa2d42595cb2b173a2cc2637c19f01fe02d2636cc6f0a0a13ec6364c6f98de13fc6504c4d8cce155c6e14c43988614146264cd58d363352316cd290ece0bdc318862d1a3550fe31882f6992f325c39c5437996e17f45af54318d3a1a6c651542f8c0a007c0559322995f32bc2678a0c869b0b341a65429805e052a970c10d25c1509e0ac830aa837138c9644d53a5921abc6a94bb98a2a14445dc5419896e2ef2a0acad70b8a2e52a07c65d1e252e763018b9c939312e44e44a178972285aa06c0d101b6075a4f9c4bf097627caa04c027125d501e048808f033d4b1e33192c6a80b067c07f81d69a53207c6945323a646106a965d2cb05f12d66a0285fb0bfa2d62a02cb790c063262a01cd030bfa2df29eed3dd0bf617f45aa4c9799a617f45b24b7796ee17ec2fe8b5696ef2ddc3018c96a803173c349530188ca18dc9805219a4321b0a9ffc20705ed4ff623292c8a7f7146494c53f58c0a3a7a980d30109254fc60b384f6a65f11ac9974cd58d321a7466a53ef8e721e041a853ed895a235a9f5c5570b6615e29f3c6050af54f8e28a92e2a7bb32543018b74a7b7141c2828a82a7b31ebc3e253d799e618045ba5145a28a189c3188e90a7ab0804792d253102a18d479253d38c5a49da9e4c50509f631fa9e3c3df1b6506262838188958308341058ac0a78b19ec2af8658954f08341058ac8953b2a746628501154d2a7627d850715394efe0378164a767194c32493b294af4efc52b850117614efe27d850714a9451632e9144a7774eec27d850519054ef632e8d1aa777323427f8cc6a76f45b411c8fcca76b13ec51d53b3845a16c2692c65d1a494ec61df83b9075a47fa9d6d41d25894d6e9d482faa28b4d6c398862d22892c3e1038b0ea75304b42494e7d9cfa0bf29d3c50d14794e8e9d18c8d0a1a2aa29d1c5050a0e2a1a9d0d3a11736143452b53a18a0a141c528536980aa124a6f1c5f91bc63b6a975d36925d64e2a9cec7791fe14e6e3008738957708341058aba98f713f42848c7aa52f4a5c76d5395826e12129c4c76727114e4e2ff838d1c411e863d08782a717183433886c0a71318b417b4c7989fa14242818c78a70b04dc94a538381fe02c29c0c63b0c7e169a9bfc4a3203d4df63a7879a9597082c565537b8a2a1b028c1c5510c1a460a55ec20b15794de61ef82fca6ef1a64335935a8e331e0c38c81649c431984710536f8cc24dbc3a253759b720bf29b7c77f20fd4db672f907ea6d71ee438e8164a6c719b49b14eef86fa3bba5f1cbe30d494da62a8860d0bdd2cae2fe85fb16551f963f287e70ece1dfc9b482faa52b18ac94a53698c6e12229b2c20b1b654d8e2da8680a6bb1d943b3877f0d4a18bc24450d1a1a212229adc6631a35235e28a88d70f994d5e28a8e98a6a31a6c2a785f9268f4a5c2b4534586d249fc061533f886a118299dc0d90db146fe8df92c4a66f490496452dba5b61a12997c51909e14cb62888e988dcf19cc28c86e6a653366429b470f8d321c3a991c6d9086a107298dc0310db14c661958d90a62b197432f8bc6a623264c28a8966a61f4ab42be530d805e00c413180eb0db145de07380e922ed4c0e096940a8653059c1945301825a0be297ec45701d94be633286c90d711a0e09b86829a2f17e468b52ed8632386a973c12d02ce067a96fc37f0db1202634d85510cda202490b41f783ee20c2716c69f0cc638b2960c33504024b0441852d98efe1f922bbd40b25b608020fdc1fb03da15da8bbc26300661b6241cd17710714a9e96586c2a54707fc2bd5295a58a48b640a875f0f664382911c10d08c143c634c90f0a42f205434050a78b9e429a6b9cd73091148563068ce2a413183465a49ad827204dc4d652038c1a2f2a8dfc5af102946de09c81371339127607d849c80f7170403d519d803e08726a5c4671a95466e01280e304c5466616f829a9b2319946c8519781ce075a231c4630d09462619481f70e29222644492c4a3070e5c2ca45f58aa218342fa4d4b8cde352a8bfc2150af545dea098200a28b4af417c5109835e03b2878c739102a08025edc58517b53b4634c8739102a3b4246ac02711a943be15982e8a1db396417e4925804e2492875c3c70b5543a62d885d8a1c31214868c63705f142b6a098728a0cb1a643358d1a9e27508c3424bd18d321a6c5e84e75978a17e45e64adf834a2b7a09ec0470279392e3598e4a9c1704140414e0181f60b6a5c3c431170d008607c80209a8f110c6a34b4782162d1a6ffc04320c937e62818f129beb0ec494a4df389fa39d20bcc1a702f120be07a882e9b5b0adc6fc44f988d613e227ac4fb09e9260e07a89828fc710a43f147e185561f823ecc0390fb11f5e32e87d6967b108459e461d837618720bdc1bb02f5347615c92748f9b140c6d644a181e21f320dcc089011a38046ff808b1bea2ecc6f994c71c16193432284a082ff05fc018931b01d2) (ReplayFast.packedGroup 6 0x259c0f2945511cd0796410871f01ca0384295895512ce019c0328063105a53cc0f28f330e461e347c090d321ce0da4455823921bd1e36033806500c6056c7e8835b28fe0c52391c9970ce6019c03290af211a1c8c1ad878d062920b6988883a90430cf44b38023002e052c41094f309ae24c2410c83b13151e3603386551222502c3ae92470d82182c2c885b112f91c8e473899700ce0194185831106620bb496587108e3f259c437887110750cf619e80e501c214ac4b3806700ca264c34c871f0cba19ac3918d3f1026491c28a87111e2e48948c590f521020ab424f8949022606a40ad93e103c620b2391d4f90e3f259c4c9871f0a2a12e43c6471f93260cf407280e10a56259c032851510763c5c87a908102b621ba19ec99326220394070852b067a0394070852b1e2e20ec4b380d300ce499c43784b92316075c1b4871f23850cf60118017104223640118017028a19cc4b384b700ce462c03290f5025a038406981d703220d2c88581a3022e4eb40ba87231112076474482ad06794eb625b867327592366339883b12ce239c46c84b7275b13ec9d6483d907a52e2a7dc5050e7153d621881dd03292556a7d931112ce53d44348955248a20743c98d62a9f753d4a7cc4b712cd42de0318feb0b22400a192c2ef06492f6e23384a6929316445ed41e592ce53cc07280e10a5607944a48023002e21bc0a584df026e42daa7bc3a5241524c6013893090e3145443854f58cf2262a498c515126153ce28a8996a9e3019c03286550c8e0c42a77c75f0d3e0bbc98086d6a9db3e842c88fca9b9f373c03a4e2b9c5619faa75c06700ca19eca668655062953a630394e7868215ea4b6c67b0b6107960f28949095a25b2a72c1f904c538061528e00a9c702bc5e145ef8bf217baa70c60922fd3b6e2fc8eda9bff03cc6ff53158cc64c523dfc05d0f7d0f7604683dca69701749a541958b221fd40ca54df876e00fc039539b8cbe4e6a6ccc5371b321d82a6ec4ff0e61397e83f82ef1cbd536e2fb873080ff013403f54d98272502a3a3c5090e8d4afe08693e4995b32b495f940a9d230bbc0988e90a9af0ae46f7545ba8b652e2a6acd010bf6326a84fd09f1f9e056c872519985360a6416e82628147028c8cc54d3811e025420d54d185de0cd4371485f8c92192c095485790ae13fc42f4c47a6661baa2d2c5a50cb1310e62185030a12311aa66c67b0b5907ee0fd8262a54f035c8cb5211835e4bba8fdc5230881464619a92a70e292dae127826e939327245b540c18bda03042984ad185de5332567cad3159e0e1c568434d840e0d32605c69d0d3e302a88cc4730925300688c8c0109fe2fa25f7c6030bfa2fba88cc4fb0a0a2f9a418c2491061413e0d994b103ad412690891faa06740cc8c8904f04d6449a819d03304ce09b48245033a06609a488c54cd866a0c92a65c0d101ba0b82908d20d0d7e4842060c219018209a42f3482f808a20ba685c02f1a153b4632e8ed0a9930fd42ac857a857b0af413154c58db2003aa61c37d07e1530624986490cae11d492081eb2843508418854bf8ca615ea662c5190a2a3312371c6e305ed52f67e791a9047245baa5dc2c1046152e619a834e869b0d346dc8714a397472c8f886bf23e9528e33d94ad0cb13ce6a518f8f1e72443a4f9c4b713e552de1038714a96b0c44a59c1290cb152c606b80d5069152be1d483c31f9552b617994aea927019c07194929013197440454a3a95a528aa57c2f5006949261618230994319ac92448678cd6219a62ac51519410c9e19a876118aa0c9aa56c23f04663e82a55cfd3235a08e48b94419815e1062a54c65706190c8e19a8322994314646504a0f8a2a14645074a198a222862a51d15b1e723eeaa50c1bf0615527e63584451939526e33c949a824304840918658a93b04dc9f6549b85ea0c32a4cc1b306914a6694c915b047a3eeaa4bce7b0401525634591d28dcf13fc373549380ca03841a4830aa92319bc3405299847609147d04e958cba12c474a4c25973e11145ca483990724a624f1cc25095e278a612cc25097a279aa43c4b1290d278e25989e2a91b083473e4a078962281aa43c4bf1405314662884b3290d522e65c84b3145d26f625d84bf137952262589488940f12fc5035489897e2822628ca0b097a3142a43c4af13ed521622a92c9092a11cca4286af03321072a42c54b0332094c20b53d5841a4f52a41c4ff173d17ce12483db0be517be2a785eea8ff195c249547d887a086a2dfc5bf0b822bbaa3dc67b0b5151e665284ff18e92af61068abca8ef20f436147ab9b921eaaa3ac6770d921364a39c5d30d1951c627f8c86a7a74f4c2b4546f897e287260ec55d183951b625f8a20911319ac4444ea79d4e204aa34d433088d519e07d8448891f0a7c247544fa89e1d72a32c38d07163122254c46b095213ca997c3e1265d518e66184fd1955086e04a821aa42b48546754acb841a2b2c59b53d7a7ae17f42fc8b6ca52f1a6c94b54438a06510a4d8c209136149de1068e79a4ee39e2664c69d0d363322a2dcdb905f14f663af871689534f642544eef887a3bbc36c52fd889e4bf24d2c9a50bdd4d4624492d91db54b1632f93509cbf04dc72f5249a58a49243615459821a075c074845ea0cb1974832545789be0f52a2acbb91075514e21d8c18a8a310d460c544fa586))) (q (ReplayFast.packedGroup 6 0x23ce30294d291df00ac06e823101be034422f897b000f001c4778fae800f024c47980951a26023c04885830b02001c87d48f391e6160c2c0915691e7467c2c2915891df16147f748b181ba03442d982e9250e263a450c3e70b66226400c802b0b66085c63648998aae250a44bcf49112e3d141338f4a912f09a41358f8c9077192c7be47a3a012158c80a43e787ce1cbe068801924fd0f9e1f380dd01b616cc397897f130a241c943834912360cd406e8019005608c4450821d1f4608dc7c8472f87ce3d442d985850e5e16dc45680dd01b600ac9438349046222c444b88991f451cbe06e80db005625cc4bb8903250e0d2448c833504623e8a1f3d35f07ce3d4404a872f13121e8c2518ff28f471e8c2f584a320051e8e0498fb88e5f037c06e862087cf4d7c1f3883b01be03742d9867b0612492a1f3c57f1ea202540488f6d1f023dec276842f06f223bc1f387a3271a1cbc1cd48ef812a3dec0478f43080a3dda41dc83b131d234e06f80db0a5520ee2d9928701b6034441d88ef1132240c44b85c311e651d40eb4899803200ac10e809301220cd448c88d31e9a2262477c01900560874049809112ee245c45888ef1e9b082c7c1483b803200ac10e8093011e3d347d98f9104d620ec7c880dd01a209041748fbc9077037406882e910753e0e7c1831f1f153ee62518fb8a6c723244c4824f121d3d267a48f8b04da3ec27a8cf51131d4d7e06f80db0a593d4604780dd01a20064049802b0b664a1c10e8f951ea23ede17482909ea3023c7a880931f6e09aca65888f04823f02988c4d709290d061a093e6a5971a6c2fd850d0e714ad6351908d8b824232531d2b50a0213f453152b594ca142c5fb4cc7953e141c6634a678a0a14345334cc1a79251c4660517f8c0e45fa080c299020202ca94bc55b04264f9a933c33528ee52e2915c5070e7146b633391aca4370e3476d4bbb9ac22eec791515d8cca19a45e9915d197132ce082807c97770eac7874b678afe1762597c5ff0c512c3e07c80f71d392c06a4785a8955b32cc1058b0094832ab41058a4092bb25743784ad595aa2eec1048b2e95832b045878b66a35b0a1409f518f8c6a0bda8c5c6670cca177a8c3cebb11723aca653c6670cd2329c57d820b174d461618c8eb088bb103c081845ca303508c9b150af8c0242ba424c79b03ba0a84424422583ba0a84112517da64a1e2a8bdc0f929bd458e2fc929695272a4c09b8a5ea2bb04dc5174613808e184a50cc49b09323c2a507ca0f1432288288ac20b292d442e28592c6a1eb19a493050f384124ae2873c37d0db104860908034a16f04b485b50d78cd2434e1868311037a52d40ac50b7a81612ac96d50af841a18a2855d495240d0c1e32c83070b6102e602880b8a11b082c314503d887e535a47bd03d11ee3e7281ed03d047208d4895503da22a08fc8b14007a2fa46148ae800720793de602d805d00c23de26bac66b0c024f5259fc66f0a224ad2593c0531ae92ae659f8b2704162ae24e6c6610cc62732840c6050af940ae04982bf257d3cce32494a89e4b10c48554f1781e201d278ac2bf04c53c4e7899139235a08cc8b94f139e26090411b915a9e27447411d910e9e070e241734e59821a152a6bdc6610a161ce26b1c6c909aa1a32689cd1322f616048c34d138b0a160c90d4c4787420dd40f08b5b886206522dac5b516b62c8a564cb1715b208345644bc7840e08245e345b5988e2c542da8b1a988f16ec2e08cee96b733d42db8cfa8423170c67a4043808609b41088dfe967307bc6334b07a8be0b5222ec43508b9286e0bf8526932f0de4214839a932700e4039498b81aa03a422e498189aa4b524becb3328162d0a4bac08b053e099c98349678ed21bea4aac10916712526027821d042e250e3038574926304140d881d6922b04241e5846113a2116c21a841a922306c4a024775820a075a39dc5831e061cec3ba85c88fe3344c1cd800d00261fc2482c2b90b1249c2473c9431c3215ea46cc5fd0c2918a646c862927a523667928680919b04e42859294915f14446b148ab88421122438c66d0c1a1b02261c8711386130c4e04871899e132c5ad486fa1ae09ac81548678a021ce23a1c65d0a1a3c4a216c40f1af50fae36484d90d1909661508f14813f17ec57a4009835e0244086935e800f17ac152842d080200241348007000a0fa412b94390f4d002620082690bd60a9407d842d0012027c37987430f1209640b583ea907f016c50d483b8126023c148888e905b05d4623807290430fec58347bb81260aec076478d824a05ea09dc03b02751c7e1b083570d71184e1ba83a109020e3a253d40b093f39643e6446d81ee01d219ec66f1d110796470846d12aa0cf40f284ab12ce10344099247102a1d7c337867d00ce019426f84e3093e145438888670662182c18a918f0caa16c438f8904893f22bc48a89810e2a52dc10588cd12ea181c74f446d92aa0cf40f284ab12ce103440a875f0cde19f407280e10a56137c271846d115e24547448715296e04b40ff820b119a53a44ba446d8956103440987bb248e20543af866f0cba019c03286990a2a1c4443383310c160ac4309831505da127c2c8922b216e43cc25383c7035211b490f80f90f1a056c17c478d907e4d2a24fc06700ca46048698587093e1b5a391c78f07211c7e9d48e8883cb) (q (ReplayFast.packedGroup 6 0x1cea1d6d00b1be6403c80b874f204208ec2e3901d202a0dd41d685850542041493f8c31006e40243d181dd0b95171e3a7902112aa30c480d90090b8e405a6f9c2b9020a2084174474f8e9e405a2e3c5c7202934ee1de901485af0a7c13382d69a27049ca594ce192e6402a653c063020e03b2638c3ab075e406c29f901c977f022c1549396973b108c80b4b87846a2cb6808830520152bf601f901495d30c148024acda00a2ab60db9006943308cc0ee82a1087a4064211897b14320de43a7839b0b0a408249ac97b201e03ec11f803d00ea1ba499c893520160a847b0493592f6403c07d823f007a01d437787590dd24c9420f87970afe2924811843f087a407c80c808d094640140db8309200e404c0d289349493403c11f80fb054a387416b82672019290e1ac901094334a943cd49a5856a2666a1a882186d240423a7cb0d203a126c56290048b930c7480f45c786ea25ec21180070b8e1d3c2b1900f01f617242c2900b0586266421e9019115634ec4104999820a018c19c80ed200a263e0da937e9313090c1208f410e9e403a4c2c0f900e917262e4839a8e9f40442e382b9020a49ca2e3d01506ea25ec81185cd0b0236ec807879b00e21d3c3d185c70cfa2f3c808497f81f611324bdc39f20291ffe4ac900b01f61ffc9c68755086201843cb857f1c3a381c80682c11c1e404c0d490050f9f0c1480847978f2e1f3a2e4d37d0b9125de21d90e692e70c04808497181164c9a4b5c23b046608e481090091e82256437a901a92b3252c6188f40929703ec157823907563c924a3c3a5202923669218b2286070c0c808488d8002002c446477781f6108c46c839b271a1eb4226852f0c3a1dda46cc37304a51dde80381a503461d6e8098309200917363ad85cd0eee38022e6c5cd0eef09141208f41186240222e6c75b0b020ea415280fb084601846b48d6d05ae1e5c1cd879b271a1d3c3aa87ad0b9217345c3861911b2519c22685052736209441b87771abe4e5c19b851725b91e5e1ba90148eb716041d482a501f6108c3ab87530eb64e343cb876b1b761864a33844d06e60de428a83f92032370c80f459d8b3a394a49ec93d262e3f7a49ec39f074a3fd249cc93904d6099c8144939a04a09a48624937926e24e45248137148524e60988133165924de4e08999027226e249ac2a3107d24867178dc70936389248dc3751b7505b6333816c9233137c75f49178cca19a426f49079e7a3c3c2c88e60920719948c248c181e2230247fc6650632360a47bc66525d923be028814c91570fec45547f588621f842c887f49123199433488ef112212b425b8bae912323bc3328891194d23be333866511de329c2588ce104162c4a477c6670cca19a425684b71559232657e84b1162d230e6ef8a191e1122de45b85830b0a3c4245bce630b023942448c4b1177d223ea198448910b387470c829890db199418c8d4090af0f9c89c9173046a3f4a1f3c3e7047a08dc7c743e7a21e090c7d043dda53252aa1abc8f707ba0f9c1ab88f707ba0f9c7c64843821201fa3c1cacd15762ba21eec8f70482090c11b8f9e86af08ec7c4433387560e7c7f142d1876a4872164c10701050816285850d18e107c63108bd8826b19bc74a412f88ce12c424240db8272442a003c00711e62242003c8e5000e036c068835703a2215c0969407065e230c44d865d012a023c0498843124221b44ac893d121e23243c18135025e13fc0f882c905a22014133826d040a0ccc1ee904490af256449e886d09fe262400385fb097e45121abc857039a0d5c43681311109212e269849486af00640148857039a0514068808f012600ac93f835706ca0da4742821726c6423c843900d1eb60914136888e86af034400c927f0052215c0e681451ebe22dc1ab835f1d0a424c122884a916f025484d8093212202448419095063e23fc47a83e11211215e42b8891916e25c242bc0db01a2075c44888e503a60cb404a808f0126181c14b836f030243d4487886d12b225ac42b89469123230c439800701b603440e981d711ca22444b5489b8d3a1a7c47f489190da0cb400c8091099e2e748a2487390e624dc27d893490e713fc282894a90af0bbc6f9478386a221cc3c1941310ad21ce32e93ee909700640148145011e2244439889b1096223c09880992021215e9228856918724e44618b54916f38cc00348b18b5216d2454c511100522861f085fb134a13c243ec60924c1192e32586550b4d0b86177945a810b16cc1d8887c800f001c06e80d1131e228445b808505d23a12042c8a91142034406e82e10486091402d8095011e021400c80930056024410b88b1223a448c87b9121205e445c1188305060210a41bc83b101e215fc862911f0736068c1549358916f22a412182450cf2228406e80d10032024c01580910b661ac434788b711de0b8410b88b121ee445c180831f223d23be06d80d111dd22de06d80d1116e23be19781d0916f090c122805b01ba034404a808f010a0064049802b01220b8410b88b121ee4484817911722460c14180842906f203c401c90c5223e24240d18117116e0aa4126931e91630374068801900560b8410b83e6914316cc94343e7847a0914121910c800f228401580dd046222c41f380df0b66187c4c786790e5e23bc364868d12f6151400348ef8e5e037c06e861f11de) (ReplayFast.packedGroup 6 0x16444b5822682a700048059017017e401402e8f5105720acc811900d0b22022c10f8a8a8003000405f900501d605cc80f901709360c7480e4001860605cc80f80a1200e405c05f90051ea200bc24d901d0002054c11b8f410a82187480c81d90041000671980bf200a0c0c0b9901f052a3d440888001032e06a43a74343887e0c72000d017075605cc80f8031131e0234000901900e610ec1f886f10a4a0fe43b5852f088d0c0e0b9901f004600a418d901a852b008c014898f01de398c0768437203507662bf823082cf00c40b34173817e38048024167811a406421e86d8814300a40b3900f03b2008c4c7829501da405c05084231bb9028604480a1201602fc80281a302ce403c72981730afe218480490171ea21fbc24d8239047640747a080812041059e0b39023004600a44c782b9283e0a560b39023017e401480b843f26fd05ce80781732026059c81180bf200a405c25181e3906a407a0b9c1d91ca600bc0f181731ec1078e80b80230052263c14a41d99ca6059c8119017006203ac16282bf202640343a5817282cf059c0759017017e40144c784a30936076480f901d1cc64e6480d41d9a02e10c405f900503463d44044805d29021e74a0882510142402c2c8811126961fbc114896b00260774807839b20120e7403786f91e81059e80b84310142402c2c880bf02ce40140d1808900ba3d4408880230052263c6b48d6d05ea04ac23281d9282252049a587ef04a21e7425184a512d608a480f900f002607740f1834307361cf480d806f0752091a0ecd017017e40140118029131e03bc73180ed203610dc9bf40a1805e02840ec8e531282403a0ecc1d906060aec160900d02e6404a181c0a11eb5076680b80230052263c21884232046406c16192be814325cc05f816710be02847318e532036403c15a8abf05ea50f2050d013014240842cf9023202e10c40b98bb3201905ce80b80bf200a02240d181111ea2126c80e84a3203e0174a0881d91b3e4ccc0b9872503060d2c1bd4295883e108c6ee80ec814302fc0b385b3052a401480b898f0946028480f429590be192c2d386530255096e23a849282f301d4002c005044505d6453883e824b08f444687ee817f405c05f817520460b0c8058125057e403400d80d70572403c093c18704721e8a092c0bf02ea408c161900b00be049480382b9201e394c09380eb01123d440188e8d0e964e5a0bac127017e049480380891ea205d480782b502f2404480b900b00be263c2188d9f1cc6406c1b4829527a240720bcc125200e02fc0ba900f056e404c159900d063e0ad480581e101d63d4401893ab04b617ac3124175965a05d44b5901682eb37cc7298127024a401c0448f51202e16443f74127817e03ac06b8125200e3d4401180290176069c0d2901f202620cc11b8dad0582408c7a0900f201608e480b8f2512960e746388461203502fe05f8303202502fe0929007022200bc05f83f30e42049c21f843d02f2407a093c0bf02ea049480387cf201604a40938029005e35bc6b585210afe167480b90210c3e3d840d28f51006225c43a5c4290c4b1b6480c461f931e08ec11e900f194e3d02290c625017d05e680c8179063e3d821f9c0bf02ea049480381a50f9e402c02f80891ea20fcc5ce80bf024a401c0d280891ea21f3c805805f02ea0fcc0148023131e107c0768521203e1cdc017901b068604248078f410472187c2bf93131ec114862128ddc82eb008c014898f01de398c0768439203502fe0929007034a04440118029005e263c8118f6d01de398c076901b086e10d480b901f20321afc27680bf0f4a1f8c7b040bf9cc6406c21b901f086a406427680bf0e421d2c0ba8521030614bc94f4f6d9eda408a7bbc591202d3db66f990170f9e402c2c8805f024a401c0448f51034a5044128802f15163d86131900c9eb700bc1184f519ea20a740178263201a0aa43a745a58b4616927a8d00b054e403414e802f04c52b360d581a715991d6e0d581ad0eb53d362ec85b520413d2e17993b327893d268098aad835240140d28aac988f263c0ac4b2185662c825c3c23908d9290e15c93e491f70c146f04295846e3d04087898f1ade35ac80588fb046a40448048df106d20a0e1438283052923ee805901124ea0acc8068c4720290eb61d681ad2026290c47d43ad8756398c21880610556022c3cf86e9170e3d242c8900b1c32402401e8075075a128c8024f4981160aac2188b8700c2398ca08825107564bd42519005075a1f848054b879cc60eac4c78d6f0afe4bd4251900502b20bd40948b87189a3f848044f45873e4e42442c57f1e8a402c15a82e905ca0cac44286070bb20c5c8084f458afe1644811843f24e1347668e90109e87022c13393049d2b04240414e8584a22a2a731c0f91c652c8613b8b20931f06c44c74e5381ee38ce11b8f409c1f34ec03b498fa00a263c80b4e018946405a6f9c431202d1b761e386dc931309dc17247a3a4fe3d022e3c0070b8e1d3e4b990128b8f0a8c158900f2046043c21c948e875b38645c39008846f0eb480b82370b8e4074808873b860a126c80243ad875a401480b874f204230c48048989203625542e5c49b20390eb63e78237a0161d3c8108105075a408c39d900f00e2020c804839d046e172a39dc74f204208ec082808318620e7480485cb8f46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x108c11b8f4100060a8411c8e5300b62ab499e40798006394c11b8f4100b6028414e82c305760b04811900d2026022c03c901b084e405c1d5812720121ffc04d857f0c32185435f85eb203e40643bb8f452029026e00180a10586408c03c901b202e1734810809b20220ffc0b9409ba02e08dc80880a100f203ac1e88305200a128c2e4407981420b0c8118003046e3d0404d8079048a408480883c7030e405a03cc29d057640341609013073a03ac72982371e82263c0b781d90dd21d4c03c82db20220d2c9e888fa83b3022c72982371e82016c4c7879f035a065680f85430a5105be1618df32045049e01e823f00ea1bbc092c75905ad026e001809b204208dc7a08245202a0ef457740bf980a405204dd017046e3d0405082c32046000c808809b030d028603380031ca608dc7a0805b131e02fc80d93672032023480b80a108520de4122823f0232402480890231c0e0c0418282a50afe404c80281a9272e4e344a3839a814302fc80d8067131e049480f84370f7603b4806800702320282092c0bf2036000c11b8f41024a0ec41d78119203a408c3ad82a51ca608dc7a0805b1a1e1d4c4c782a527be4f42092c429011a02fc80d80670006394c11b8f41024a046481182a50eb64bd441f857f007a381c8044125800608dc7a0898f000e03b421c90230b020a9456687ec817f019c001898f024a408400380ed202e173405f4125800608dc7a0898f202e108c092857f0b3e408c152812702de08fc80490110ffe0c0418286192026401435f81a9203e008480c843b043505be11b8f4115fa065a093c2371e821ba49928796824b405c00182c7046e3d044c78e07201200f411f81970dde1d64524823103b21f02001c003201d028681185eb1145000e4108447202e08dc7a09015074a405c00180a1202a0dd408c9023024a028411b8f41131e35bc6b5823505c60a0c804412588620654a7a81e120122c8480640a18686405c050898f20360eb480c8127201a024c6c6948f20160fcc0329005046e3d040b78021055a04920b7c1a90249049e80b80a1046e3d0480d83ad20324d0c3cd8251024e2a2c8054127a02e028411b8f4120360eb480c93430f2a37241a180032042263c093948f2046024415585eb0fc6401c010816f1211111ea15900a875b405c80d8423046e3d04731834300b6263c04a948f201620841f9900d05d201ac15b902320263d241d643f3931e23446c643ad977e3a343f0434381d626620cbc3ab130904961af901281430284805882100d63ddc81140a18afe000c81082b51c323874050901b157e0b9419582990c0e176c7a683c725a902862bf800320423874806861b2046405c11b8f41075a221480f4003800e000c050900b032e405c2c080bfa04610fc80f901109462ba2050c0030b0a405a001c2371e82000c033900b047a227480880030142038c92740a18b6653aa001c2371e82000c11e89a52015000e68e9023000e08dc7a0898f0142402c157834301da000c15b9013017e020480281a91be6049205fc2371a763d02050cd1d2046001c4c7948f083e405c1f9901b086a10dc2e39019203e08dc7a0837900ba1e64a25808d07620ad43ad92f501420c2405f943487e708dc7a083b1202a087c01f879d0de226120fac1f504610d0e15782371e82107c1a1901706f70ec436f434381020282159c2b313110c0e33d85a6852b0a8421183a90b0a25fc3d6938d1d1a218a114c3cb1d29089e9d2901e843f108c1cf881082f3405c80581792012087c811894b1c6505e615080611cc6107c06c8959204610f421f9019203e02344bd8acd0fe250443cf858504a21ba48108497203a05e45a58f40843f0b1c50c89351e810766811843f203e0184731841f03d607cc804900d053e1d6c7a14197931e17920c3d01d054a394c1d78173201625ac79241738e7640720a9c9470dbd046668e900f204210e44c78237021a3d0408c82392016049e161859f0f8104660b3901d1ca610e408c8153201a1ba4093900b05864a4a0b3c10d08721b720a9c2371e8200044c784ab02a601e40ac8de082a70eec80a4127a672061a08cc10d0872263c04982bf20560ce480290170b960f1c82f40bfa0260d2ca2640a1a00a398c80d898f202e03bc05089e126fd02867298821201d000e7a080030103000462340039ca6403c731901b131e4014808836900064f446f040039ca6403c15a900b047a0ae481185830566403498993390dd21cdc94d80bb27c2000c707405d876236ea014c10f1485000601890170002107c3a5400182e6407c80b80bf200a263c24d901d0002398c14a901b01d64e62000d017017e401424d901d0002402c0b9901f004600a402e81a9202608dc2a083431e82408c040831b2036252c8078def06be3bca040c0eb0639017680b80bf200a126c80e8173203e049c050902302ce10fca2e80bf200a3d44088934b00ba4e5c746938d0002402c80b80290fde08a430f801303ba40841cd900900de02047a040a1824e00048058173203e02848039017017e401402e8f51004616440a993970fde4e34746896b0452403c00981dd02320e6c804901b075601c47a0415382e6407c018808d04a64062093c03101d6049c0468624824f054c80780d70002402c05f900500ba3d4400d93971d1a065c81182bf024e40320cbd0171ea2) (ReplayFast.packedGroup 6 0x2b2c56d820904162cda67fc2d7135204e44ea449d884e127262ec10f08c127de4f98c5d097227da3d1c7a31a09338604580872085336e0dd843b198b4c6c9774ca7815e18249914c7984163a6c2db93c698e311d40a24c59a592194c9f34c538d1a12ac4eb499f8cbe458a42cc6b710b11336098940b27b213349df44c1898a13044cf4c518ba23eb2511c3351445311e65b85fb18e92fa689a91a9046645ba5dbc55702a52ebe117831494470d3c5118200973b17ec5cf4b6b983617ec5f84b4b83622a4a596c16b289e502a501c173058222324e7c283140604e44e74b21873a01d2549ce5903a1275e8d88e70935726ac549813302622eba4d5ca0b135604e44eb412b8256307257ecbe90a0e298211bc237145d2ba6282850d15492b369238dfa955b19543a54a7185de082c49e417d81e605f2524c955083929165fe8a4394da04e45c44a1986560c6250bca250bf228aa156c26305210aa615682a922a9222619a888893df331466d429584760a524f0c67326f50cce1d48332934b17f45b549998b8244524c9c1b513c1263e213946681470cb405149898c0a10724c2c4d3290925fe2858d2e92f708e4701497388523da24b8c1b127a1030699880c092d7023c9a9496781e2264a4acc0391e2d10b621a842c929719f467f4521833214824a3c3c910850bd617a94b492830cac8cc493d8bf239e2316c6630c5924e62fc9350926b19849ae492b8bfa49da48dc4b7142d24063ad8c5091f7316428a8c5291d719743318bb6914f03fc49548a380aa4b4244ec055266e375a15fc2bf1a3d22363248f06823706b408d416f82de24f41d7930a82df05bc44683bb07663f9a446d1ff07823f620b7c16f2401221647591da90c71354364854a90c3050c0a08c1c90bf181422a841490830f2c9454463899e118c97148358a2a36622aac54d0aaa31e2419c5610bb1208632e922a90235074206424b836a092a3d0cff10f421b123ffc22d03f91fc626a84908fdf1354094c159023a04a424847ed9d4e19fa3f1c55727cd1f860998e2a8f9f197487847c18cce49f20b7c16f24391eee2e792868f4b1f7c3d985690d4639b23d1ccfb0c1a34023ccc43908c11e5e103820917891dde2af82628eb712ec25f84b113dd0d960cd836503a9171e2e38939204d1d4e08581d68e9f4de46d9474b861e0c4416081f48d2b135434a42e78a9a0b9a39ec6611a851cee32e94248e6f082c39044498846112239ac045071e259c04e47218cc61cd435287790ece1c82392c601041a1f7c3af8721a31e15a2388ce7b1a7d0ffe03083fe8dbf026c2d446dd896e103231cc3350e211896a328c4f071231d230fc3c708b51736098813714e1172e2a686750c7117267ee84011fb5171e04b8939218609b486a459d81ae240205bc0ff016d04ee08a813a8ad710ac6ec452980aa014c0cf45258aea1564991452181fe129602880b2888f082c2e08e7c88333314676434384160d0c17e43ff923610c49ac43f38d3e4ef21efcd330af10eb6331926285cf0e34173437b8aae17442bc434387be15aa16dc031003e051216bc2d7026604dc52e42d7952204c45d6428385062a240988ba4850704cc09b8a5484a3025421d8dea8007000c828903704ce412a11bcab502622f4a113c6af0d6e0dc2111c4550839086e0b9849283c7438c84e815b1f99076628a8cbe832b330c28a8cd8830f124c26f4179a13e05e483e81611ee905e60af815d1ebd05ce3248657061d05be49e83b71fd1054e303857a8233119c1c685090905032e0e0852a817f040c05840a18c12106204dc6550c8e0c32040c425035a1e7a002c2c51bed000e001919304d644aa001c26d04d2446a000c0010216403c00182a320260a84670400380062e7404d4003800640441ad94b10001000e80980052016000c80a40798a821872001c0010006042c80740038006023480c808b201a00046ee8079264a028470e4079846e3d041db800101b235bc6b586e90f5230148108e1d2022166c33d82ff0cb2519c1fc94c28007020480281a9000203bc06b82371e82016c3cf93970dd24e3404d8079201e4054001823f2012381c050d0170afe087a04dcddd000101e60858000800b020480290130352000407782371e823774085900f0472405401f8003076e20fc374800b2672088a000c001202d000e01f83b713090006000898f0006032c04d4003800a406c11b8f410006394c03c900b054208e405081528137056404d40a18b22161408c90228137001480d800300f2402c15082371e8208e4729898f013615fc0509023023210e41bd842f0329028611b8f41000601e48059005000a406c15082391ca63c941ce83af0946407480f853f24f1026e001807920160a8411b8f410472394c04d90230b2210c44bc87ee8137001480d800300f2402c15082371e8208e408c85850fda4064780900d26264ce437480be800b000c03c900b054208dc7a082391ca6263c4a581790756108c81186df0afe026c8068093057e03b403290050142210402d9397107e3a3400240a1835205bc809409b80f2402c11b8f41000608e415084231ca60eac36f857f1296408c0bc80010136404c16280a102de40145228091200e069c113416f8356078a050c079201607840458423046e3d0400182a10472394c02d933c813701e480581e10116)) (q (ReplayFast.packedGroup 6 0x1b762808b2c89e71b745128aab1996140423585191a7e2054a0b84f302d63042502c4bf0962281236fc67b056e0ae436f42218e2a36e411046dd8dba073467b8a25248a204c9238ccb0a3235aa36ec6dd19bd3c1e11694cc8dbb12dc36e881d0f2622bc6654f018a064e126fbc141002d29e619a8ca0868f0d1c0764a779bee29dc53c4ea798ca153c03d8aee8fc3132c3f04e898a3223ea012c4cb004939b614b81ef1add07e60fc826089ef19a492f418b831613da731c2ef257537de280850d188929de27f8a769bdf036407481d0880337bc6fb840107f641526fbd1d10812415a013c0271eaa0fec2048f529bdf41648f2840523a5363686c90c7047e3dd26bbd211033d2cfe27d8b3e850f0cbc143415582aa0a4a699c1b71221349e32985b08dcb37e437286dc9a2719bc39d4017802e37da463c017118d2ec600b8bb08257005c09548a3802e228a430c01710c1227600b889c87bf005c1ef4251802e094260ec0171839343600b93668053005c0144005802e0012497c0172945249600b8d32923b005c99b48ef802e40aa470c017257d237600b903c91ab005ca6048d1802e52b2452c01725f91c2600b8708912f005c6c64877802e37ba43ac0171a190c6e00b831a81db005c0764869802e493201ac0170069214e00b9240908b43b483f45c982622372004c017015e4a2ca718009033d163e2fc8c648aab182498c4311865e02bca71819f07b64fc2143c609015e0a620f2c051092505e634d8c6482974b4c29e41238d3a496a072c017011e4cdc47740e3833203860a2814902464b22069c10b21dd02ce116947a80cf043ca4740599a260562013c5c91e9d005e00b8059062e009c43480e103c9009e01381e5002e1354731814b10a501961ba838e80c747748b7859123e9005e00b88a4804b04dc7444017802e5022011c2331a69005e0f2855500c6005c0968845039a016200bc0e301a60b9402c81cd004a005c10b802310ea051443b820702f1018e02c80630b1e019c03280b31dce190c31d835b062902ce02c806306d2016436680e5039a182406980170166466c14840e580b20cac2c78017004a3054942406380b21b342c7806700c6005c012828706220cac35c860701ca35da188c0e301a6019c0318017004a0b9410b8f38850f019c03286430c760c42072d4f101ca038c0338063050e188442b896d0bb1155643488970aaa016446880170046060c0a288e111aa0da40bc48e18262238246ac01700b2008c0c181450b1e034c033806311aa02cc3048ee71a4e08d46d248d580b2038c012826306d20a42462c667118915562aa88d1912e009400b8c1500b2163c10e88c58c0e3b9a2aac55500ce0164032835f0615225e07180d305ca060c0118017004a085c0a2889702f221164258844912f238410388c482f3019c03190851eae08e484440e180b2005c032806302f2008c07042d389b24b520a5c92500b2034c03280630046005c0a588d503ca05e409b81cd070a39b2070c1cd0289033e259911080b3524c497943b1e0e01644528063019e3e6475388d11f89033e06788a50472234444b40cf80b222940718067222650d4753916080b321a445280e31e0e50d402c8897047208fc860405981c62294783943500ce019403180591ee63dc41198f6e80b3038c45280e11e0e3c5ca1a80d303a206640c8818303ca21a448e806700c601647a08f9f1f4a3e147a390c105a60b2c04481a3019e1bcc3cf84231e02150c7d34f4181c62294a1a80631e8208cc24d8fc09e833c1c031849b1f293c5e43488a501c601940318f591e8250d478b823324d93d060b0815f046a41e278bc06500c641ea783c0252812005c10e892f2926175418c489790d22294033889702be449c11a9160912f019c03290c5046a43322e3c8972066057c2e3492fa926009c49780630632398c1ea4f0180ce018c7d5842f1f493a9e0338063047e08cc7d44e9b8d3a5372408c4b7102139f619780af0c120a6a73dc32f0c0e4be273cc4a321b939b683e909909464282731c4d903c935de10e8f388aab019c0318f388aa7154c2aa4d47847e3ea269fc4bf1a7d0cce1998ff929ee4882199cd4706663fb26b9cbe5088a2fc2370c6050dc124d649a82f90c6218dc6b94d538baa135c6a9868c9773192426b92b095ab35dc2f74ac195822b525d8c09122112cde5dc8b37176139661088ec88b7f3614a624211842216fc63085c516290846634821116450b461d182d09ca7483c913839f246d38ce2048045073e0dd410f917d072138ae043808d2059383e2588cba9c072df41668c408c33109c15286189c030b345bd4dfb8116021c04690449bef49042494df386ea37826f5caa50a2a2ada24cc49b093246ea6f0c06108624e3a095c653025537763548bb3052d168e027927f01ae381c0f58ddd0b3e168c4a44ddd809e49fc06b8e0703d6347410e4dd98c12088a6e4cab10bf62a12226c427089936b6027821c9b3f2afc0758c5c9b3306d42a54d6f80a608726b6c505274d35ae6088c3924aa33da611c6990d3e308a6b4d2431a8733a42568cb8854f337c28a8cf684af07841538256861b485467342198e0a08641864d3b95d22a14697c507191134762e88bd89a1f10f41f848c78126231a5e0c0d501d2118259bc51917812b6e73d867e8243018c02681209597) (q (ReplayFast.packedGroup 6 0x30744974eb99d7253a2721c093011e390a7b9c633091105e61c381789d73085400b4d179ce20c4609683108bdf153c75c92b8802b357c2f78d170556005265ec6b729cd2a8665e850115413dc625d8c489edf19f42ee47438bf61d0a7b4c5fd16653d6e7ad881494a3294427f8a549eb7197452e92cb173d3d6652e850117693d5634d854f27fa1b5a7a9c6051ea34ab48404f458bfa17ec4df4b0995e63a6c5844f259cfa034c14349e7878e177a2e6d1b70b9a279a67fc14302822492594c34127ce050c0a088f312492aee55d878304122ca25a6c5fd16990b5e67f82d71411210e4218f1d874a3f4a780c5fb13fd3ae60ff85f29a0f115474086b11a0e25dc4964a7f8bf6291a53eca7f14f938ee33192ca8dbf0ad436f444d81f6113259fc4b7167d02ce2af80b29bbb1aac6ee4993821a264a715c559288937de0448e2a9beb37d49cf46fd85361bf414c4df5803605fc355804b009a35da6f3c66329dd373e33191809b131a6c71d4d6d80b6373a24ec2a509391efe07a87be8a4b181429245cb8cbe172a09dc1610275228627f88a0855f0abc79242598472096267cc69f1d7117ce14385f329c52e662808b98998f47648f0839f23dd32fe00f8f448b573c542d54caf90e6503a654c0ab00ad2ace50a84fb14391f86317869b28622acc3f08a2c9553331c27d85011551328666a940e990f13ec2838a9698ef12c4a184aa3a7b62a8c2868c86930f37dc01a496f8d5e1ac414944cb89fa132a175c9871abe25ba142c28505d531ce6408a8f8bf6334a546c6051b1129fe27d8a7e840b2a341028f50950731cc5478509150531ce285850d18e531b62868aaa97b312fc4ea4ba7896e2c425cecde718ea14345484b9b80aa12525cbc145002d2d8e2588cae9683194c7aa892483b314640ec4a8d840a2a32514cce5099e28a2578cb97174e14245cd4a9595e22a542848a8695e3142c2868c76946f35b45788507146d046e219811a93b712fc4ed4aa3a7b62a8a57dc4ff0a0a32fa576c4bf13e92a1630492e4948b291454284ff153529162868501190102160428df51fb20ed47f34943a95e3f341d891da8003052400048a3917e2ed2388c69f0d362d02372c32f0f811a0e70e8f708b8b291417e45bb973a2f322dcccf90bf6324a1efc14102860f7a243c20716bd112e8408c9c86af1b3492f41df945617f44e341358b660d5c09a81df0b720d7642584d310ca0f520efc487026a0d5c38886070b66077c4258c6d16c62bb20efc487026a1c4430386050aae19ec32e85b327d616ec0f892f71966342c2558bd906ba119422585c518d6315c63281df1891112e5778b25161637d422545bb8c0e155c2d993eb1ed25332225c519089505a60b4800e899714246404135899616ec09a8cb519fa19ac2dd8bcb144e1a0c6674135890e1c442fb8605026a2eb45ea8bd1173e12c43358f52826b197409a8a09248a504c3724135914607fc258866f237e04dc51889ff0d3204d2388cf5b090d1b9663a8c471d363292265c4870b661b9456b8aff136a132c09b8b1f129646fc0ff9081013e250c38846e592861b92576c67b1e391b96372848715da17dc9fa871095db121c74f86e5936a2bb4a0a84870aae16cc2ba94450dc92bb626584d115d91b962fb86e4928712c457f471195ae1b9657a8b2515fe14249bb435792861b942dd8ce3096e0d5a372c9b5097e0d5e38884870b661b941ab85790ca6219424946e592862bec78086e486af250c2dc8357095616cc1ea471183fe250c7b781ff0e210d5e4a1835703fe3dbc388474ba88a06f43704357890e16cc4a185b9194219f42bc86530caa191c24981bd06321d2c1ab934c8e973d641e941bd8c8e195432686530cce1d2c08e815901ce06f465446e596222b5c4da86e515fd1c4656b8b250e222b8a650c9430b7219f42d9945686af0cc41ac8357164a13a46504f7184620ad41494f018b76289c5e58cb51e02338a7b7c5bb182e2f2c3888cfc9eb342042bc855b04623d3e06b80eb08bd16e62dc8aef0b76318a2dcc5c50b722c6a4a1c4870b6619ec2ab85791e9e3d644a185b307a53d1e2588f469edb19bc9de4f4f809e49fc0ed8b8f0b51250e24385570b66250c33e84e3090e155c33d85b31e9e4fac2d68f6996c612527a7c4870aae16cc45181ff0aea51147a789f3282a17dc31648a3a7d6121a1aec667000e16cc2ba86a911450d4e1a9835c9e9f310c2e28f4f15fd07c62ab867b0b5a08bc0f84f598b66121c5ec8f5927ea3d86086845e97b310e45ec4f5b8aae16cc2ba4f598b66511c22d4f578a02143463e4f558282124a57dc4b1096e2bea654c55b0462026a57dcca90b762bea5fcc4b717f13d4e28493bc9ea3142454041f582e607d27a7c5030a122bc27a6c0d525652efe9c68bbe82d305a40604f498cd2214c49745a38b460f4a7a3c4b715f53d1605693229e87194c43084909e8311cc9644db9852635bc14b4b518cd613ec2898b509147228c2494d3f896e51b22e0c1c101d9121e33e85b51a7e19f41088db91b6e17044da84bf090e2bfc26989b5248a19ec2d98b0b164a204c92393fb0c1649ac2d34f1796be093c65b448788ce04dc337840d102a1ecc2438563237d36e669f85c1162226d425b9245103a1e4c457c8af161535ae25b946e8dbb11ac36e4d3f89e633da596c1cf01d9) (ReplayFast.packedGroup 6 0xcac14d829302a6194c326864729ca035c25294e89337335432e899b27424e8c5338a371f5e291a3f0c607138a054a382c14524861f82272c7050c4e13924cdd3dd0e71051605b8b091d02194c0a993dd028a212c096837b026a33544a5873b1496398c4cd4b09a9120512130cbb304c600bca134145816e199c3f084d310964bcc740837b0c92194c32b847504c2051400e94bb06b6434a130c0b70fc23a04329815304c207a4a538e27165a0ad41b48f3284c302dc3f08e810ca6054c23a84d3109614841bd8135028a00741308b088203508400d81008fc31f8430380b718a204d466a8b590cda16e42724b59973a33545798d249657054c2ad82bc8fc302dc1bd894b27ba04d4382cb9d09ca3b443f040b7890619f47b7867d0e0a2cac5ac8c43016d32be00d81431aed310e1b494a703d2389c0e4835f291e3ccca0d4b598cfa3dbc5ac462b988e18ac2dd4b59a7ba04d45958b5d19412cae0e687058e0a2932579cc470b7634bc68d89a894c3291469247ff99422d6433592db0ffd2716473809a90e706c418547ff95e62712272cb9d281d02de05b855702a621cc05b84e5039a19f42ab81350cce1ffc98786a903f20f7c271891d892a050c48e47ffa7ba1ffa272c8730cfa073466a845b27ba04d427281c9010605bc6214873816e1c162ab81530e091ffe44d8cae8e0b33549ee8135148a503a1efc2f30ffd07e633d8705018a349c0fc40b7816e293419683df0c0e0a4c0498f9e87bf293433e80b7039a33549ee81350cba1a142ee88150e7221cc7c8865307be124a526c67d1ede04d44a5867f10361dec40a875f28264f745308a4c9613252c8198a4d99aa291c39d89c5965629345f78e91138929864a58cd50cba1cec5258a5514c252dc5844af396562fbc2fe8603296e2bca797d4c9001d02de33e80b70bba3c8205bc0b7026a19f4272845b27ba177479782d11887310ca074f6f8c0e4c3a05bc1cd0cfa3dbc0a486070d5204d433385dd1f22194c32381f909c242e405b9033126d3dbe7b7857c95e32bc47d7c207292d3eb63018b7c9f572f445958bbd29f62e7a7d4c5050f9d3e9e588850515e93e966108f850f9d3e8e5958bb51d362e7a7cfc15319fe53a2734c71127ba19745b48e6916a931ce62388bf18e53e562fd8d029147228c5d64d2f827218ae315922d0cfd29fe317940e949b29fc5264c999a76503a63fcbad1ce22ed2598cc7f1a5e1ce2576c65d0e723b4434d8c98890712ec576422b89062cc47688cba82ab387411581549e8b035c1314a7994f230ba4e2cf4513893e462ee8578990b131c45f4afd89724f8a533ca6715f92fbe5f78b4298df31bc59147ed8cde1fb2452c8a5083927266428b1e83fb07f432c40dd8126023c06880dd1f6d07f60fe88529387270c4e44a498d6e0b3c5244f8d859e01c414b4e019e9e2afa4dbcba7136e12e45894c6f9c0230fa294c52918dd0a160298284990f321c58a49db8706005225bc4b713b504ae32a812a9f1704b40814f778bfe2fc2643c5ff15e92be692193bc938712dc25f89c2947728ec280850b15f12a866438aa0998f3ddc66f4843a3c247644218cc69017197c4054c8999be17fc6444a1f943e27d205fd32300a202fc058841501b24b7a0cbc03d032d2a062a6859694f332ec7448a7917f92766540850b09fa2a6a4cdc4bf13b214044cd4f89982218045a14bf989622fe27c2cbf10a122ff27c1d44328c53e062ff86a49efb14249c945ab976616aa7bdd4892915106620c8b7a9eef18045b44d999b3207427bad33f08353d5e779831c9d1332ec729d209196d351e6a38cf493df035c06c862287531a6495741d983b227ba168c2d127623a2490583a724090b4672982d1240e0ea49004e8987660e849104d478bfe326a080c10105253396364869099a327fc2ff8a2498bb197c9a341d983b2144466849ef83b2339220cc60119e90f1620c851113dd0efe2ef83be878707a462e43bf842213ba1dccd4707860f141dc83bf1fb9371621784251fcd351e1e18d4707760ecc7fc4d479fc60f049054c858bf22c52641c55703790f0e1e18c83076a0edc7fe4c839fea0ef491b4c45846a0aba50fca1f143927de6228fa093e727cc4fb4c7d8aaa177a50fc44513fd27ce4f98a1e98bf45bc0af90ce8b0b317c2c1858523c5317e8b4858122e931168b483ab22d90f0e907920707863f7a60ecc1d24f63e6411c9126983b45846a3911295ab52940e948fb9d1223ec2888c5e86672b5495c4085810a0cca5a0cfb51fca17ac7ed49438c7a183c1cf86109253250c5a04885910a24a49508fcc943f12d425e8a1e974b18149724b419fa647bc1d591e0832b2d040ca4b998c12159a5a9c44519350656675851903292d06288819492534a444944b058e82091a57dd29f24452a6639f8246950332942808a908997132ca3c4a7791e62d02530ca770cde2a645408a6123061404543410382060d0254fcafb18fa13ec6424a9989fe143454f918315312a067ab8a8094c3320c622918318f9040e479860522324c8c0298017252e02c406c81030db24ada528c5510c1a4e2c24b8594949729442868b98948f291c28684ff1495291e523850116a5295652a850d09fe299252acbe70a022982529cb0514aa13f45294b058a1614045d24a3b947613f451c4a3d947a1404582492f9b8a)))) (q (q (ReplayFast.packedGroup 6 0x10e431140dd868203722e5c2ef28161d9c2e54aa3879a4b224ccc64913312a7e8b4842f22e11f5e09a87d6952b427484b839f21312a1e35f86bc95072c541668b6c94ff07346b44a37946e43d253ec4d725a929e62ea92868ab7181c2ad82130af5299e329917f10a529866b392cf1ce128ee33c8a3a94a315446c44a4da5c62ad2525cb4d1879291e3308663175128f64f9914c94771b2483347cd8f9a4b3c57e4a378a461af2130c1c3015e155473e828705ba4cd41304a29859a2cca501ca0326aa2b1a501c209041a2b5a4eed42125f6381c18780e702b1270e7ba845a9373180456341f58cf219940fa830a90e721cc4e149af8d324d5a4a0c941135e082c4dc49cf900234ca4e2c2db2231270ea4d9426936333a42828c9a93371a7c34d89dc9333194c32b90d292ef33a45a98c6892971e8c30d923c928308344d8492d8ac22aea473d20317991dde3bb8bb3299922864e8807d10e3042420e4835815232ba40ed2c5179920469648c710929202635894048fff03c439a40a1a8c200a4a6780a08fc30f1c94547dd806646723e4c13f02e5095ea1c82568f8711544968e81109625dc97f84168f7b4ad451d4711841a1c42283ca3d0a0e4ed23bdc38b190914366d98acd0fb908ae05b850d191e143405b8c6d0ef604d41158d128ef7143405b8cc882f314640bc4489871a1222286c77b0a1a2e8c09a8a8717ea0bbc33792bb026228023bdc135016e38143adca450f9d159609c82fd0aca4342286c75b09fe143454d401585e200523adc1350bfe335468947058cde378a341c1351a2519b634c873086b30d645e24655826e2112004c32f00110f7e2af83de83032ee46a940c1a4d2003c0c080c127ee1f22315c69d0f79062e280818a81cb0144072411b8562046a1ffc3a307fd038e02880e28b7319cc41a44cf8306273a093c0f7024d130e1278e1286b317fc5cf41bda15e2b1a0bcc46b114105ce09a81bd02f205cc1aa908d16490d562ff8c9c837b05e405b8cf682f305cc05b835906aa05e47d481bd15e905e60b9835902f230344cc8b1086b302dc64783590a0a080440e8793016e1f3c66884cf1ace332a1acc179016e337a0bcc1cd02f10d562ff81bd190d08ae05b8e0482f305cc05b8e0502f208ac8468af4845742343e7850d147d05e66478c6d02f106f64cc8bf082f319ac34c8e050e7505ce5ea80b70cfa36dc0b98b9f177a141428a881082e707345e68f5b0401055e2ef8ec882a712fc51840b781ba2edc06e80b702a619f418c817309564b24327865702ad05ce06e81530cfa02dc18c8557026a1974342881528261d7c2bd86a902ae195c1768493025a0be47d141578cf6155c62690d708ea08bca4c92a9061d054e06e837b026a1d6c26593dd02f21a1440a87b314fe08aa06ec1bd016e03740b9815702a505ce06e8d6b02e50b7e103911c82e7037409a8685102a504c1ac82de82af50347cf40dd816e19f40a980dd10963a0418c92ab02e6280ca4c40dd816e054c0de815701ba3e7a0abc13512961a0440d877b282619749ee862b0cda3a6c62b8ccf2306334a0a9d489037a02dc333867d06aa181c19781530caa191c2ad81550632130c04d942102ae16e20aac1550d050d5605b813514f2252c3828cd527ba503c2848355173d1c169ee8fa48cdb327464a8c492306324a315ccd9193a3eb474d44e597e213fc6044205863247ca0dec205026a1974315866d12961a0440a81bd19aa1cec57484e4837b12ac05b867d0bee15ec3298491063206f2336c62b040a04d44a5866d19aa291439d466d8bee19b4a5f8e808cdb3dc42fd84bb18c918ae10281350d0a205431587050cda02dc33e85f727ba15ec18c8c8329d11c1631581350d0a20743c9894b0e0a1f0c34d8c988f872a8c66a93bc8e0b17ec7ca8dc927c6339a336cd3b15d918ae09a8205149a3a04329894b19aa054c9ee8a6089cb2cc453e44c386320d8a25bc52b01965282102c13512961a0440a881b10261dec92384c309ca311c25b8a83040a294454a44e58962130e09a84c309c916e615e87c30525130e3518af2896f197463b873882f3503c313867f102a349457681792861040607592e8816f02dc1bd8100828b08b418a41018202051425b86071f3e00ac0478940896f04040e681350cfa130c4e194191a7e12dc7d78ba6898704044a581cd026a0b7c33f8813248e4eec6608a9f032a21c223ec65319fe124a1acc75f0cba3e9c7348fab296e30020a2c101028a11f49218101028a0d6423ec6070cce0d5c326815286b304d434288150f662d7466a940f188e16ec2dc862b18e62dac9c282ef08fa202451543558a1200944ff4145820207340a242dfa7ba32820a2c1351296051466a93dd16c62fe42618f4715e22be20a2ccd527ba2d746924101816e0dec16f83450cce19b41ac8355028a181c0a9857d11ce194c32686550c8e53940804145828a04d43f0466d85be051409a87e10c0e0cac595829286c7194c3268aac85bf19b438283630956051409a87e10c0e054c16f86530ab6124425289408fc3266c40a94908cdb02dc1b1837b028a04d44e288150d0208043368a2886c704d405b837b028a1a1440a89c51a760d8c3ff86070fc215f21b1c1350d0a20544e2836306d628dc0a9864d0f8128de09a81451a761ffa4e2c705028a04d4333899b0c0e) (q (ReplayFast.packedGroup 6 0x3c4c6ff80430dee004c3914427a2d238cc2c288dd22e2128c95490ce87fb034404183cd22de22e48b4433f8e2e0592194c427084a45d446e9170857b034493f427d859e40ea077c0d1010503562049469105d034619f81051f42123c8b780d504fa0ff406880d901de035c43b915b020a3e8415e8329118109f662f816104f9123e07780d906390afe1e9802481df035406b80d9021a45b48b8887520760afc06a80d701b221d481d810b22b60ca406a80d701b204348b68875207604147d08425057a03bc44784a087fb043415f916c832f3e8479c8197221d0df64bd8958867f03fc81d432984ca09b4134910f1a3e455215fc40922cd0af6086916d22d20e7c8b342ab857e455213ec801211509de87c81b7219d095e6e08dbf0d71095636585d5100d08560cf8249065107ee34591b883c315a40ff8f2482ff06fc932417d827e0b8c895410f8cee1a32063ca3915a604c44d940a79bde2162002c64d0c0e15d400483f90c0e09940028bb303f6084c13b827d057a3c5420e946b08861bd430893870c1e286c2f685310daa10c402283fd02f9001632694e10d56002430380051b7a0a62002c6ab0c9a1914004860729a6085400282971786107428e8435021e1bd436a861101da019c50d85e7056e164c2d8851b0b220c7c60b400580120fe413293af000a1b1c37a9269001e183c50d85e70c2e1af49f98d8506ee15ac06385930f4e17ac12b4005814e00249d7860729a61934a708265082a05fc19f927f270e286c2f385ed0c7a18449a785930daa108c0f0843d000a146c18f81a5091d05fe00493af0c1605fc6c281db0c1e286c2f385ed0a36250c308934f063e0694155417f814e00249d7864d29c20fe493f860b0c8a19342d8938702fe06e450d85ed0c22164c12a837c867f0cfc0ed86d485574f34155437d9286127431e42158c9a53840048215275e05fc0dc801107f206cc0da81b1001e1b44363837d03aa14bc16785ed0a361af47bc89430c7a37149a78081101d0df60da81b30da2071c94086111436179c2f6851b0d7a250c31e934f063e1fcc775421581ce1aac3038297083a1bd493a80c2801302bc1978009042a00c400f928b29c615141be8ef71aed085600480af065e181c333928b08a2152499a94c48013028477994e30db20284a7180af0c0e00c400f8e2b06fa4a2c97089c303ae1f840738ef700110286057832f014224d410a94e3251610d40e681c3198a067c653803106fa3bdc3f0922294f745dc97749359cfa181c3338add03f7193c322864d0ca22c5a050c1fb0c0e02842be41fb812a538a050c6670c0e30c40fd8ecd05ba2b741b783690142191432684ef0daa1a3c2d38a7a83f738ac30381fb01d61b64a714325866a02bca5c87810ebe2eaca0592e706491f96330893485f70bec3f287650ada2d3e3bf8f72962f199c2bd86a90cb127be4f7808295df167c1618e06862312f496b412f88d213f420688150f66505c188812e9593177c72c49e18a2a4ca44f045c1886e1702553c4d908aa0f62523c65f148d264600e8990913f022c44f4a7b826a1e8a492c925288928de09f8e35127b24f456449f58286214a49ec93d178e2a9c59a493d962e2f1c5b742618cee5002012c26118d204d4635826118d22ee45ca826118d2080440a875f004a07fc38a8be4804b2e541308c690cd602dc5f28577025a0d04627802513e918ae9f380b68b1f1a949c4873a83ef07dca0544a783fe3d4a1a6c46b0a3218aa130c9f5172a2f941a68c5b04c2313c09b84a68a271d7c3d98bb684c331ac1308b4f05de0d3462d86790b92309c18b8ead0b66144c630892b18c9144e28a87bb18c62bbc9ff875d248e4e2c6324261869a316c53d826118d6144c365858e8a2731ac303832f18b6315c41a8513253a28da130ca7b05de0d3462d8c6b04c2163e2e48c2684c331ac63086630cf20c5c75692d518ca163c2d984ab135e24f428281ff04c2312253dca7b026232b462b45c9907a18e21a6c5c9189e26041a645c9972a27d409b84b313ae315a1a6cc2718d62e543318aef09aa27d43648335069a17245a78a7b065e319462b846b0a324974624864125912ee6635866b18c22e542c78ea68acb1ecc3af8d7b0a161592286c60d0bf214325dbc2f90c6e4e525c6c1351ae92d769ba8350934b04d43e744e7840e269427394b695072a0c61c4b0d961a2d740ea41458cae19240a24b0d971a174c23a8183092a1354954868b161a3bcc5799289110a23ec7e8905b23da48bc4c191d6928325045124b9d96ca0b345854b8d8c92358c779865316c716b472785a696bb135424a4b598cf20c625a9c49923710aae04582ab1be52d26030808d08524e5a419c39f106515c62b88fe090671bdc3c7938d06ea087c1c8857f106524b6357841c8b07160c11d8b1a8f0724b43c18b8d040e2d2244bc6b10d5e0b8c238889705312d364308492967b3bbc2d84b31826a19ac39d4b2d895a14542818d9d13c11eae3318be2884310843d58b3c884310841fd87ea88930e7c2244529851a14a2595c49923852bf657e8b2b1375126624c90df092e436a311cef313de465c3114b2b859a271a584cb5f059a30ba57ec2cd13d91626075858895f311c43a94af39de6488a578cdef03cd2bb633c8ce495d310cc21891de959b1ac40cf81af0ee92aee0a18ca8955b) (ReplayFast.packedGroup 6 0x514c03f903b009602bc20880d11c8a391c1f1404b80ca01fc81d9453092a459c068908b017643e408a83f9081e45b402580b10306004c8b788230e1a1da4309916880970194845916f0902011c1d980130096014c7d0910f22f61bac3a4888b072a2af409e40bba2de06dc05d90ce80ff45bc032908b01de3e8407880c921f2061403f40c9819245c493480c922e245a402081830f1a0572077c0ef22d245bc032908b0026051c1e5916722e612040bb849722e105de4c98701092a04d45054147a2d2019484580410306061487c814702bb433c251917102f600c412941478f1a4a346ab928282770eec012411f888a0092020d16d22ce01948458041008645a2089c0652116044c08a82768087108c204839f00850276032908b21f206147d080f1002603448b38983027645b48b784350103151422f407f8276459a032d1692556433c032849b22dd01968b38029028e0194014807f09a6052203fc09d22ce01fc078808080ff060c014852f01a2047c8b7815d128e01fc8b69169073a108c06a415d8306004c7d08983028f15148b6411f81764aac86740bb893645a2050c96701e2258204ec199207502064328fa080cb00941cf91688053004c2918a0f22e1004e05d8fa10102004c8b680d10a8a00a40e98385036245c4867805d894645a2014c01322da1514032903b01763e8401c80f101a2391c0c1802915e6118422d80eb083e10d421c83f922d245ac8ba809d06f21bdc379938d0f1201741f491731d5e097c0508c7c8053004c8b6916722d20dd41e39173000e0e740c1854500ca40ec05d8fa101e2021c068811f06fa25648ad83e715f24c7415981c322ca0aa4014917507fe06b415e411f80ca40ec05d8fa1007203c4009916d01a21ba43759325277236ec04e917507f210e422f40bb802645b44aa801322da02ec2a180fda2e203268b7849722d102ee05d8865211502ee096916f02ba433c94180d10362494403281b7033d0196009916d1c8e03240cc8193033a422c05d80650156104c07e8fa1251e45bc24a815d219e24446c887f881fb004c8b68065081e45ac20983f9017603240c990f90332422c08a81831c8a391c0ad8161219e45bc4b8831f0a461c7c56e917122ca456c21584ed054603dc36d40658176004c8b6845b0192066484580651f42056c867816122de02ec009916d12e2148c8b881b1011e0f1c8b980fd00520d7c14291750b0a43ac8b2885702ed03f6009916d0192066484580651f4205848b7916922ce0dd41e39173073a056c86780bb0a462a7c0c990f9063e06c401d8089022a023c8ad83dd01ee35b441f887f053a23842c24065817603240cc908b002645b406889d107920f2c24a916f02ba433c0d88064817703240cc908b002645b42a2916f02c202ea064c01322da03441678fa10192074c2a2916f18be058408f908a81930b3c7d0805b002645b48b38e47034206bc0da81b3036243e48b89165219e02240ad908b051214848ad83f9081e03dc151916b06ee10ac690856a81770b3c7d04013828e004c0688e451c8e061c07e8fa1065203440a3825d030e07440e380bb01921b341a58e471c8a004c07e916904ca159c146828b22b63ce45838196830f061c8b441c784ba051c00980d11c8a391c0e380fd1f420aac194d2ff2706422c00d815b02b2433a155ce471c8a0344009814704ba071c07e8fa101f21b341a59169084601841468567221e0a0414582aa81fb03f45cc93c284bb45a4068814703a6061e0d890cf036a128c8b841478026110c0688e451c8e066484581471f4227dc0ad8161219e45bc0d8825d03ae148c8b88329133221cc0c34329833a06642218b4706c2266459b849311f604dc1e98c550ffa3ce4581431f834e0af629191708557456c79c897522a909768b38013032643e40cc908b028e3e840b0916f0a8245c42a3852f0076110c4fb9169055609748b584ed0841097672380131c8a067435c81471f4203e40cc908b032643e408a818322d2108c030841104ba14a48aa8f3915be4c748b242ab81f2108c4ae8074828f0b3c009411f80a23822009c01322cd02460378024810345bc62f81612556422a032c1d724861c046a1404381ea223c04e401381a2004c1ce83b701063e82009d03b0812110c009804301024c74032408186523e8402d8409263a02041328b610df61dac3f5852f15f20d9c1b7826516c21bcc8b283291c8a391c04882a904f61ae2048d16501ea021c3cf81a9034a09da040d31d22ca0ca47d0805b01ea021c0688081030620bc37982e5294e0a743cf81a9034a433c98490f881034c748b283291f42016c20480f5010e034404887a905ca0a743cf8081035206948b890cf0f1a43e2048c7eb0a5e2b52032d1650122024c04a90f922aa105c18f88f48087004c7d0903b22b601943c780131f42456c81d804300cb102437b87ad094237fc4c7826504d2443c15591748087456c7d0805b08120114043938d0dda25646028f39047e010c8458055023e45a4845837508460e6c03283910cea11e42a6814725561e940c890cf0fd243e40d1849d1501047e845805b0222047408f90cf21f2068c24e916906ea108c1cd8065072219d42a98a810f4a1fa2021c15b219e45a41ba83910ac23f849544013a076102402282bd0032006c027910f07fa45cc2b1842722b6))) (q (ReplayFast.packedGroup 6 0xacc5634361862e155429181951d8d053e19e8341162a2b5c57583611e4a28fc0a789b486c307845888ad715c626e45018cf909f62c2a19ecad7164a2bfc0f08b11136a04dc2628a6116150a1e14389b4814300e40504329865e20d218fc50909110a263238288863b13f456142df8abe3c1a15cc0ed17a5006e9fb93352422006c940851b0062531407580d9035e003ca3e86d519b62a1a155c39d10850a76a23874a8517534c45242898c7e0d8a13ec55b1d7107864da8ad7013e28fc13e8aeb029f04c4145409f84fa2bac5928673013e1ec49238b0b0a321d8419a8ae2813f053c591809f03c22bfc4da8aed09560a247388b0a829f078457f89b5164a0a240a78b0a851304dc56b4043808a010a0f0c289164607845854289813e28ea0f0cb250a3209f45758b25136a12fc4448ae28337497458f409f84fa2bac0cd8aff013e2b1c56b89b5026e2c9458f8ae305de502c19a84c30eb9027e197819b15fe09f457589b515ae2c7c09b809f162a27240f08af515c60c9459241e1826e14241c687e4813f1a6c004809f09960a720cdc19b057219e40f08009055507860cd82b9163e19e46b185b315ae13543648b1503c22bd415e849508ca153c34d8ad7025a0a2478180250e0e2c6c2e58ae285131f9c3b38288857b135496441e1963e2c542a789c90d920cbc13e81e10c821f9c3f88ae30ece4c0a15cc27d0631066e13e8ac715ae0c640cd8b150cf2358c2d98ae305de0ace4958b1e833719e46b189b509aa17540128e0b055612f430286bb092a066c97c42ab9ac6173c58d84d50baa382c01289b5097a0e5c0b781e7087213a4914427d839a26d413e828685530e1c012429da58e0bbc571428b95c60b845924289a8162b8a143cb23147e2b5c0988135164a15dc57141898262062213eca3f13022bfc5718ad70a16397a13cc65d0b1d09de2fc85ee84bb04d4100425388aa1f0c97f892c842b380c59241d18a8a2bca0e3cafd136906f62c48892836b27444388082834f427434590b283473eec3458fc68343082c16687251531065e6558f830ca903d66b08f0f074a3bf206ac0f501a902160428024831f221401241878b9a293a0c2c18509ae28ba0c2c66f0956061c51281851a6d061e4ef866f095604d44ea8adb067a07fc096837b01b906164ef866f095604d434288131456153c6f389d4821f173c08740e19096134c02a80e082f7115420e82cf07a105de324865708ea27720b5c05513a505766258b9317be3dc43378ada828f19c490c413d86322212097cacb16322dc41038bc88233142c6974115a88a23cc23e4113895a1a643309356800326ac00040ed81da2eb45da84fd0d3a2f540898bcd1ed22cc2089c11317aa04d41008813248e4fec5da411397aa04d410088150f662f3408986070cd62e240768bad176a13f44738e9f172a131c4518387173e002408a85e107e504565ea866b17122ed40768bad14ba05ac68a87c5282604d43404113978a03b45d684b1081a20543d98119173e2ed463f869d09fa4e6c599812f05ad03f619a8b8881df04d46f140ed97b22ed45ea80ed173e13fc2dd906481db03f40768e7501de2f5207ec0ed1cea03f2076c11317aa0344076411397b219bc09a8113215a19fa089cf59020604b43028a5d138a4c8c04b818e81fb2f547ac89a481df04d410088150e161f7c5e680ed178a4ae42f78a0281db04d4100881b0e822394004847d27ce07fc0768985172a275456b806f048e28a40e68b9081db04d45de87cf09f62ed2068cbcd1cea00247b440c994522b5a05dc4691a2d02c619780af042a0a1a04ecfd5047246ba040d4ed1fa901fe2f18079866a1f5a032cdb30fce1d9c17b86310e41017609f805d16da2f1418c807880bb01fc0328a0300ba2ccc9eb862880bb019403f8081140604fc171809d172228a402e409d80ca01fc8574081837a2b5a03fc13500c901e61718a8305be2c52032c2e318de04fc49e805d86324472025c7211039011e26f8d691e59000e003808f0126389c00188ca8083484c83b8405246500a606b82b91601004e0258029008206c4023916b00ca422c00980d1255206dc00d838503a643e48b88545250213b44fb89f11342134c26740298082011c8b580652116004c0c1805d1f4200ec0258113036e43e401485410a8a45c48b689f7034e13b407c882c809745a48b7849722e201747d080651c8a391c03c804b13322bb42488900809745a48b783af008206c4932916d0096459a03cd16922de125c8b8805d0052150c1e8405d958a01068b480d1219e0174251849b22e245bc1c28183059e40ec4aa804080bb3e84867916922ce3ad42519171093606d48b78541009649948b6404b808e45ac009917b01f21bc43b588aa808f012c06880472076017421a840f010101768b691690026459c02e8fa122f61bc43b586ed01f2016c023903b009601e486792a9036e06c400d90f9011201fc0d3917108760c7203fc42322ce02540689397053a03b421e9175113e0a948aa844922b60fe413c40798846012c009916700ba3e848bd86ed01f2016c06884a322e2150430e825121f20a7404481a3272d017613e804780960194845805d21f2061402089551d6a0194025908b00ba43e40c2804112aa3e848b38047002602841fc809c80bb012c0db90cf00f201748b8404b81fa) (q (ReplayFast.packedGroup 6 0x514482090470a960e7c26c89271245002e19781b90d92002c26a818c801709cc046808720da002c837849720c5002e043808d04e60cbc0dc92f904fe40c413d904d20c6021c046906d00162ecc81f400b846637dc0dd800d0016023404381cb0a86231c8359071074e2d6a139c32f03721994364887d28a65144431818c83730234043808b03720c446be82731b1d0c469fb81b8813f027c47142f1821e2a0a04fc09f0112023445a8d2d0ee21e4445d84f9119d027e486808901164624103809e84e74c3453d418d8cca4be443e8273128a142449d41898312263496a84d5128a238c96a84ab031a0bc40e6884685e34b54255818d026e12fc0e68878831b142c0c68729257a1ed4178813921c10bc675189d4831b142c044808712fe0bc40c6418992d2263404484bb11c6062438987cb0ee634b4428418988de238c27d8273011a48fc04487c50f961ebc3968773031234b42618979098e11ac288831111e1131e96a84d711f1130e26185d3250d130e96a84dd0d9621e427b8e0b070911be27d8273011202340458d150f8e1df42378bcd1abe23b446f85f5214e25e2237c08d011234543e287b508de21aa25fcd4f1a5912ee42e88db0d96022404584bb127e23f469691890eda1dbc3b881ff257a1df4395940b031204b444084bf0682253c6af894c897f24cc13984f70c9e124a25dc5031cbe23f21a3c67d026a42bc15c4345868a0d1a258d3411cf912be73682928943182465f448fa6420a6a244d3690439120ea06803488d3280c5b643e787ce2ef2224c6a5258e1d9c17782fd15ca081c5a24209a86e346c0ef40c79282213449b8209018d111e6d78db10d7110ae0f58d6e884f289c2db8a2487730ee4012419b833618140da44218292375c6858fe1000a21f2209c0d727f11046103820b16d9103e2648024881b082c2db874e880b4f0424a42fb8a12082c2ff838d05f51006167881705350ff670586ba875b06548504395895e009219ccfe11bad0bc609989d484373dfc7fd84a31fd104f625c85b881ff082c51240a786561ac435b86ab21ea075410d84d501fe134c6598545101a37bc0538ccd143204f40aec929004904f619581ff0b6604f4200815c8437125435886ab0d6e43d41ca80ff8d621adc35590f50656075407f821b05e2134c26a80250672042c041813c8673075426a84d30b3a0a44131801d253a04f2178c21b01fe1ac435b86ab21ea0cac2ce81d51b322044085801d0559086e07f86b10d6e1aac87a832b0b3a07542a2854310222a4c00e826308e20a420a9cb591ac503fe35886b70d5643d4195859d1bde075404780ff10ea0ce40d981531432086c68389c5015a1b64178421b81fe129410d42f186561ac435b86ab21ea10540e8881082a70cac35886b70d5643d40ea84d5092a204465f852081cb35ac0a984ab2912039419e81ff026a19f410088150ebe120c425812d02f70bf415c40e581ca12fc51240e581ca05ec25f8561026a28b450b87ce82f717e434d80e50d0503be4ea940b13bd039607282f101de13fc0bd84ab0d4612fc4fe854f092a04b44ea8447029d0396178817b09560ff40728135130a3d0401284d1194e275485789bc85e305ec1fe80e505e2261424142f182f612ac09a82f1067a12540ff812d17b20e4617e8767103e5242178c0ef09fe323a077c3fd02f603940778985075a04d43378681102a1c2c3ef86a3080a17bc1c889bc81df0eb409a866f02f610140778681102a197425588131eaa12fc3ef92b90092153c385839113aa216c4fc8de705e2100c4ed4405897e284a1d6c17b026a0eb425f8a10875b19bc34088150ebe12ac19e81ff092a04b417e8bd882f7521c27f84fd18ea0eb41fe84ab0cfa2814480860502f50eb65038135075a11fc38243ad8996153c07286a3026a0eb4337868124a620540ff870b0be50eb609a8b5f215e03b2072c3ad01ca1ef452940e5875a15841fe84ab026a19f432e84bf0cde12ec340881510261f7c20289a71eaa4ae417681ff0456009496484750c9e192424a866908aa094c1f28dd91dde03941e78f4b0bb1101628084bf14290eb625584b1080a14046528501148a0eb46654405952229141d68aaa87fb0ff425584bf1f0604d43378681102a12543af812d13aa502c60643fd8cfa13ec48d43f3938a02fa0c8c19102910fa63b3918e87cf1c5460643e3896a1c3a1eec67728e50eb60818c59072b01544084391a1e6053a1c3c38713aa285c3358a250a9e01ee03d814e870f27541c88387026a271c4ef94970aee07fc09680b70682002416b43918cd604d490b43878a5e266c2fe865d15661ce21c2c31701850df610582fd06862d3c3b2437986c627521b3c663075a33e435282c703fe1dcc418829286c7082c0a743618bf22cc219ecc59016d0bde195800517490a1e2ff85050e6d031e0638133026e28ca0cdc5d5210230c4553414f936a066c56b814f025a2b8ca0587650f2607844578b108337078425c8b10829f2c2c23581e1162214440a78af515ae198c0cd414f95c60cf456b814f164604d417b8685102a1d7c5d5871503fe0d0458a8a0301620a1a17bc1e1174d053e19e8ad715c60bbc0f08b11029e07fc17b875d248e0d84575863916490d8618b8361027e1eec159c1770925053e19e8ad715c60bbc0f08341162a053c94385b306c2) (ReplayFast.packedGroup 6 0xae1d183b11a9100a68c5801980520064049802b011e392c71340d380aa05b2050cd4517c23b3a038cedd06023afa014c6b50d5a19a43598029029201ac1b482d7088d01ae0858ae6805300a406980710306042c1ce866508e20c6443681d700d63b2c0508d83235a23dc06a8ebf078e3acc75d80f9188a50b400940d58cce199433482b5145e27540a7820b1409028633283190b660e74333866901aa3afc15a8a2f13aa053c05087d9140a081c59740d58a5e0e741e3854115d23aec06a8eb0856b1ad435686b302be05846ea92ab088d034e332866906d20b72038c6b50cca19a4359807107ee0f2c43282cf033e10740db892101a60ad41b48a7f1d7d0ad63328319120623fc8c38ebe81a7199c35a86650d6628bc4a0817301a60a62023c6650cd2011a014c665179e0ad401442dd839a29fc48c42b5826a3b22014c6650216199c014893d056a0ba43328a2f0cce18ec32186b50d5a19a4359836906be3b246db8cb9026e111c955830e80531994517810b0cce1ad435686690d6600a415a82e906d23b2470d8db719723f842e242b58cca0ad416e83190b7100a6085802885cb16b42da40298cce18fc31d8665294e07a417285a3005216d22e5c66519350a2e14581728b8b375c09b84468b7318ec32194408b47199c3328a368b1f33cc3068cf68b0b24f46d0457b9bae35da2bac335100915b609987cc82a7054c34a456b984a2ef22b4c5dd022910ee21d9288864b0cbc192456785c644722afc20b287e1cda2a9c09f102a1d7c07687151f11151e9eb87388a63027c40a87b3026a0824a07862f28624e544cd452999aa325a25fc09f102a04d432e8739097e2f443888cc88a3b205404f44bf8cba1ce425f8bd087e716ec38a8b6a840b138410240dd8c0a1f8c31583f301b9144e34e886689f32b041f344f78872079a27acf830f5513b62ea83ea898f1a744ad43118d0e1a247fe420d841a0c421c0d2c70c6e1cf2163c3af004908b62398380806b0b1c302855701da027c40a875f006a4a8c38a4035858e08b40048b43006a022c076403581da00d45fe809f102a1d7c263437b968617f460d42c781da027c40a875f058e02dc0ff871517e10b1e076809f102a1d7c05b81ff0e2a00d41bd87b317fa1d1c012422d806a03b404f88150ebe0b1c05b81ff0459130e00288c488c30b5ca0542c78c0a155c951803501da027c40a875f045b1c542e2403581da155c04f88150ebe18ac0ff8035045a0bf40968103013e20543af81ff0e2a04d45f784ec845b03b404f88150ebe155c31581ff0e2a00d4116813511e6226c48488f510f603943a1422d8aae18ac109803503fe03b404f88150ebe299c1168697000a027c40a875f0e2a29545b5827d826a09e201ac0350aae18ac10980ed013e20543af81ff0e2a19ec40d8741026a243c533822d002209f41638247029d09f619786070aae09f499882971bba003ca6385b084fb0024290827c845b155c333867b09ea196201ac4f711e60dec076809f102a1d7c2ab862b03fe19f427b92f71a1613d4a178035214a08b4302867b25ee4c8c05285570cce124c3278b3d256e4ecc21c846106ae130a27bc0e501da027c40a875f0aae18ac0ff871517de139431644f58cae0bb49ad44ed94aa12fa268ccb30af5133e04f8815026a197439c87cf1815132645e834712c5131e38a82fd026e277a261ce5502060c64a1788d4897f09e431386312795129625287328017002c6f944bb8016378208dc00b02350ffe00583fe893b002c24e44a580161b4a24fc00b0d9d11be005948088d7002c9b0445d80164c1a21fc43f01950e9e6b98c0c844f089ca5385e486f70dec2e88d1d074e10e40f843a78aae17442d194cc874319ec5b1431fa3b23c748f042fb871a082c2ff82fb0c6a18dc2b692d9063d0e4630380051e5d0c9e27585da8623180439041fb83f646f2175cfe90d163fb216dcb9d18650a0617e86a30ec61de40c4427b979a328c5098e5f180d09ce34088150ebe09cc17e8f8b04f509ce34088150ebe1c54532827317ed09ee09a8681102a1d7c38a8a65180e38ec5f3427382720e420d1c1a31f89097605b942f14ee18aa0e7c1370a25072e0d888ee83770e9c01241b9874200920c6c48f1b5905be0b783d10049062e24f82fc831316dc9b240b1825a02c204ccba114be026459a408da31a33ea044c14901c232cc4c8805505b60c6410b88c5000a0fd40b481cf0949002e0058089011a265412e8815282e13e44ab409f826a5242045c207029d021e166814e8017022c005888712be022404680870315022e0c689690116027c3fd408b931a1b24044808d011606240dc85f505d625e4087895709aa34544a241b98112023427c894e83131f2c04fc7730312027a0c6c18d0112023404381b912be062e235818a837302240468d190e4e4b0c27a89568327197c7c0418d8016220a04fc089011624346ad891e801726340c4800b0112022c04f8995123e24343398326813f25a428a8994801b0e7c012400b81120234045809f065e06e497c800b050200340c99100801b0cbc0dc92f905021994364887d1cf602240459453183251441fa80e90a9600c40c9815909b243fc87e90bf0112022c22e910313a20e7c7c388551246057c49391048017199436481b910fa39ec0058dfb19c21b24043808b28a6))))) (q (q (q (ReplayFast.packedGroup 6 0x108c07d8d090cb635241e8821f001612ac3cd938d0eaa1eb430c8615131e11342fd80a1880e145c74c4021812601dc01586670cca016c0108f051e1e167c2ef8f11073a053c11f8eb31c4a10ac18083051dd2362c7698ddf081206a424e402180ee00ac010859f00872eec15f402184ca024c2bf802b0cce18fc31d86650b4e177c1ce80cd00423bfc01f821f0f2a1e749dc86f116c205b46cb842b1c710086211801900562c3c049857f0cce1ad435686650d660ae40a7823f0042386c758842b01a62f846c18043088d008613284230cce0c0418280211b8e376c21580d317c235c46cd80438262010a010c2a50846199c0108e1f01423b3c21587bf1b0d0086152805b0352046c24e84bb0016008477c83f906e6370c77640cd80322c3c7938ef1054a002c75d8301060a3b640d48de4812701dc2bf802b00323aa474e8d3d0b3e03e474b8eab07563a2c18083051d1e374415881a900163a4a03bc02b0032199c35980931d3a03342158e93083a01dc6bf40cd8032024c69e8e150486053a049c0290056355433386b3029e0904698842b083a348c6a48077881204d42e540758ac6199c3328669119100f6240847f1c5900ae01e802b05864d22015c02b0b6601ce333863f0c7619942d385b4807b00ac2d986670c7e18ec33282e48057024c1ce8073078e358401580d500323aa471a816d0dd24c9401e86650cd201d429f84de80eb0f1c7878efd06ea0e7479a842f073615fc2518ded00ea10e4413407586120542039c09300561994039843708a601d407283c5112238c203ac073086e024c22984390cca33543348f830cce113c702802b1c5e08f47988f2b03b21e8c59b8dcf054d01ce049802b0cce19940398f2d1c5e08f42ec407381e2024c1ce803d0056006407a80d500e6049c03a86e900ee38545c38e0c80ef0e7400c816d1c8208d403b407580324c9499c80cd00ea08fc07b816d044a1bbc0928e3c819b006470a8e0d1c2208e498940759d2e39047498375046a0332039c02b012600f407880f501aa049c160839d00321ad4359829300ea1ba403986670cca1acc0d98875127a0a2c02e416d847e11b203ac0190d6a1acc14982c1073a4c940b680751cde39cc24b8375132e39fc1cd8e77038210c404a8869087e3a1a0b6c39d1c4a265c24b8e2902da38c203ac01900ea3a5c24d83091ba101d61ce86670cca08fc07b829f04ce01d4377875905aa0d2c02e4127821a1c2207ac09307aa15fc0e540f18cca199c6b08b67012635846a6802b1a62356400c8d3d007a199c31f863b0cca03c469a90e9058a03d4119884881eb0e744cb8497112235446ae845903823432078c03d06023502049c6670cca03c40d2403d807a024c6b083c72315024e01e80f50afe006431f863b0126049c1ce83c70b5a3c3c9c08efd1d520b0c1ba823f01ee2c7437493250736265c2178f1b1e6a05b604a831a824f00f4078c6650cd2151426d4093807a00ac333866513ce38d201ec0f50afe00ac00c823b073a00f470a8d311c6a389471780d51c460dd403986e9264a0e6c2188e390b3e05b470640738032385407b8b8700e638340af8e1b060a371a01ec23b01ea08f401e8d4d04b2125c6ae403d84760e7407a857f003200f40788e971e1e3b4c11f80f7054601d43749339044a39442cf8f11024e05d47398f0b01260aec18d40f181ea08ec078823c84b3150c44840f1803209644488543092e3a9203bc39d003201d403b80f102c2038c6d54259847e053a11ec39d0afe00647968d591d423c2401e823f01ee3bd403a83750dd24c9499c839b08623cc42cf8e5b019b0774066423b8cce19940d2c1a50bbe3cb20d2c02525e200941dd83af1dd103d63338665034a00942eb80f4834b069430d802b0cce19941ce85d9003235847548e351dc63cd479e80f7047e00f41518175835a10cc0ba40f1803203dc0788d7e834b10dc287802b003219a406a81cb1dfa35847548e351dc603dc11f82a3021a1bfc2a1845f073a3e0c1fc80750dd21bac37693250f124ee43a48dff1b2a10b478d8377071e08ec2558f0f1692265c4b981a9034a19d4254423b8d6a1ab43598f2d0902038c12b41cb8cce19942ec40d581aa35240248d3082a322dc4834047803208f411d8d3c8057011c01585b307aa1994334854509bd042e33286691ef5011e015839d021609640a883d51dfa00fc0238ded060a072a157cdb9027d072e00c8ea901ee3c3c7308239055e3cf40e588191d05011e78784a31e6a14fc02341518056042c3338665078e38fc2ec82b502a20c6416e863b0c860d6c5d7831a85bb054446184a309363caa15ac6670cd20ce43328667021617642bf802b073a0ad46da8d9b007e00646d5830502da369215ac6671fc200ac1e392a90cca19a46f48ddb090205840728a0a84b300ac3338d4d1ac20f1c7f08d59093634ac24b93a51ab900ae012918b0055042e75880190cce18fc31d86650cd21f747458d4102163b242ef85d9078e0e742bf8eb31d7e0ad400985b1047209642148eb711b2115468742b580323a2c07b86b50d5a1acc57780d31d96111c218816117c105b611c82a110522e1a085c0191d1600a6122814e803300a408580190cce199416482111ac1042e0148019004a1994334890109c23bd41de8f2c81ab00fc01e8e22805703d4015884f1a99) (ReplayFast.packedGroup 6 0x24303832f0d320cd4265836681a71a8c6238b6b04f6397c78040cd9996330c00a8cd9019a00940c08a15293a3292066c02100e62d940048c81151e00840398b650012330c64084450a0a336433183e280e73364132834b05b6053c10382211811005606682b9004201cc1328cd701a6027c40a870b0ebe1f7c40981350cba336466a866b1866254c6698ccb0bf218a42a78edb041e0d8413b8c8109964c0451183830806005436b40d399ae034c04f88150fbe04d406a817303fe4ae466940d580e6335c069809f102a1c2c3ef8135004209dc66940d399960336066807399ae336409a8201102a1d7c0398bb4819b335c66c8021026a002405b81ff176a525c60440c78bfe1a6440583e90325024e1c580248043008450a40758baa01c633c83ea80432a6c5da813119b2008461982e1181101be09a833d216e0d02010cbb500e2008466b809f102a23ac03a806f13b214a203acbb500e2008466b8cd916ca2e34665407396ca053ca5b8c0880e301d403980710042335c66c813518062a5c2bb8131142101d6039802119ae33643358699013e204c40a8a9b1812334c2b2854f1bce3292039c02101da335a038c02119ae01c4261822b03fe3364335813504e501c6661807300e2334a039c52f032901c60108cd7026a33641c38463153501be0108cd719b219ac09a827303fe03741154047839e1f4a010c02100de05245da83170a46285402383ac80df285454d8a7d004a2ed40108cc3181213340a7402185a6009496a84d5250e0c5c0a78a15029201bc1418020808f04c409b8a8880433d7c1148a948033094c425400b8cd2002c3328f7a8017199c33280190bbe006400580470042199c31f863b0cca0f342ec85b1060a3afa00cc00b003201c40398ea11e5a031c005807100e63cb402380210cce18fc31d866503b622c2039c0210cce18fc35a86b300e62524049813e80e700841e48075008e01ca03ac02107da38d477e8f2300323aa435a86b3083a0a6c6ca840904da2d52038c6650cd2138433386650199002e333866500ea002c03880cd84223cb2038d18b00170e7402380751e62006475082a51bd20084333863f0c76199406683cb1e123bd478f80fb0bb215fc2d8800b035201c2066c0750cca3cb433385b5008e00647508f2d004218fc31d85a903b6031e7178241029d01d603a8541122d02863b5846e80eb008403a89551bd23cac2518f0880eb0084333866500ea028406680470cce199478793810b690286356854b032a3caa03ac0a10cca19a426f8021008e034c9c080190d5a1acc33386b50cca19a408280d5186221942da80750802095c0638e3481ab011c00c8ecb1baa3b1475d8ec91d623a2c15281ab01f60ffa069c0210cce199405080cd879a177a050cde909463caa023c0210cce1ad43598047009e04fc60a809383da3e3203ac6650625011e03a804722b901d601088650d66006435a80750536011c33386650b09011e0238021020a006433386b50cca1acc0858093026a100416783190f9210741e583c91e59024e705802080eb0b3c0104047808e01d40498ec900323a2c01086670c7e18ec33285b5029e16b412081db1c35024e01086650cd20f346b48ebe80eb011c01080751d663aec012839f1d6101d60848798808f011c75d8075004a024c1da8eb0812701d4333866502ad01d60238ebb0c160084356866500ea3b241e68eb31d7e152c758850f012628bc45c82cf1b05024e75f86691072383a03ac0191d16011c75d852f0042199c3328eb31d620a5400981db1c36158c09a8cf4808f0084333863f0c76199402383cb1d920b94010804707963b2475883c91d7e006474581db1c36090403a40478cce1994564403787660092015ca31004704dc65d4021829e00dc04980210056008c02380a11aaa34d469c82a101f6199c09f82650afe21b41a58a8b1d1a1d5c16c40a18032199c7f0857f0cca19a402d8b0f0472395c0098e3d01420ce418c8da502b6372c1ad93a51c9a39447248e5d0846087c0d68bbe814315fc726917b0dd24c9410f8e50808f00dc00c8021012600ac74e8e671c823a4c2bf80191d2e087c742879a806f008401580190cce1994050813f03da368c1328c15006e053c0668e9d1c8235fc749804716c2102475488331d2d03360a780a103da305401b8667027e09946d180210056199406682450472395c6bc8e4d1cc22d8420488331ca1033601580a11b46053c0f68c15006e199c09f8265004219946aa8d351a4635240238b61081235844198d4c814300840a780238142008c69882391c19008e11f80228143006469e8e15046a3902049c0210032199c33285d90b6a35847548e61008708e40a740218032199c35a86650d6600842ec85b51c3a35847548043012638d4149823f158d024e00c86670d6a1acc0f582ae8087199c132813f00323aa471a82671d0500863338665004204fc0218d3100ef0ae4208814e80871994333802100ba0d2c09f809300ee15fc01580430b3e177c050839d019a3c12050c0d5003200ac587857f0cce18fc31d86650b4e177c1ce83d1095602847888eff1c72087c2c5816c8143196c152814f047e38946888e23043e002c3cd938d0eb21d543d682d90c32263c22686030141008604980770afe00ac3338665004235842cf85df1aca3554152839d1a9a)) (q (ReplayFast.packedGroup 6 0x4b542ef412182423e4a091c1372151048689d83af2279047630481b4815711cc2ae80aa823700d42b440b18e2a502c0ff80b08217005c2b4400b80161082082c00b095d03e6005899881eb002c0fc40e380160d5a02cc00b00b1031600594e4817f002c7a540ad80161692055c00b060d02960058b38812b002c43e408d80160bd202ec00b1dcd015e005828c80a7002c0f7405180161522025c00b0d7100b60058658803329bc9c58a68802f00b400c801708aa0752016c017005a060418c808c805b005434e802d0032005c171845508ae110c02e813f26223b8426b8141028611cc93f85230216038c95581d7090606cc8af81f327ae171c025812f15821e0c55c851509f60cd476f853a8097148c09f81951f36452c0af90c8802f00b400c8455088629f40298017092a219400a813f0a46012c517893d078a3e6c8a5815f25564322025c135013e20543af8b3f09f1005e53e8053005a006422a84430956061400b8015032a014420c8cc701da04d42a98b5108c6290200bc04b00320f1c029802d08aa113c00b4051802a1a7498a805109f63db400a84fb0d3a0f14401405189f21d9c40f809f19d1005e00a84ab14fa4f5c02880170c36025404f8057102a1d7c27c40958a4604fc49e83c50f46454202bc01509f612fa00bc2df0742218400b40518d3a04fc0038003281e13ec264404b805a014c09f801912aa2aec1e38a7d08aa113c02b80510926194c1d085b50095015e016801912aa014c09f8057025a005434e802d00a604fc00c8955157629f422a80f9262a4f5c02584bf089236da047c2ff1075014e00c8095011e014c5cd83c70a49025662c83c72101023e00c8457089e23cc1a2802d042e342c0f58925078e4b248af81b1025102369fa8019053a0f1c964817718b100b600c845508f20fe41ce802d011a255426b83c706320a740ea8183015e023c2da8fd323b2478482e83750ffd023e16f808f0b563b32047c6df157d02360468f41194d00b630494d3065600b4964864f150a023c057891d06de123a047c02d011b1284408402d803225540478455005a0654057832b0c12148c19484b100161af456e402d803211540ca800b0032115453e808f09560f1c195860929a6115c2278345138a5314542808d0a4600b456e829a805b02544c8801908aa29f404784ab078e0cac30494d308ae113c1a289c5298a2a1404680ad01ea2e5c08e80a50b6a19ec01640958032115453e808f095625540c283c70c12534c249801501f2148c232847501560f1404a83db083602b45cb82df0b6a252a055c523026a065485e900102b61fb2046c7d10926148c23286490ca6023409a8195014b0db48fb408d8a4603e400a8609078a02541ed841b085616b430d808c811f006430494d30ab60bdc53392c9078e0db414e40198032182420e80ad07ca4a2c4e2808e812b13c43e2941728261f4c04f8a4d19d1023e40884d3253e1b62018c4932766005a016c32b068a2a14187831506d62ecc4b74019801600b408d801927ea18144c492b70db203ac07480730062381c97f84930c9e26648af8353063100c630288f327ce0d0423e80be803300b4082811b003200c404a86d907a603ac2d985d9027e012c12f8abb07be261a018c11b018a006420b8121024616cc01891fb08ea023c02e804b014a02ac1a28853028a070c0ac404ba7ae005434e80f9097e24f40258cf48247048420b8105023603141ec8031095602cc04793d70032005434e885301564c5407c8731097e1d1495e83c50f2614e427c4121820a046c2ec83d280634bfc249402da2324bfc0058473003e00c401681050236031420e8989082e1aa41bf83ef07a6176433d85b1060e24bc17f822700b9041608d8019059e10744c484170bee1adc1ed8105059e105c36c886522310416167801501b249fc0268493262a119465780f90209046e9888ee108e6046c02682cf24fe4cec20b411b89ae0f42085c13f05c6283c4a081c72251031600580c51dc2135c33c864f0cae3bbc20a86af07ba186a062c00b0032042c08d84930c92193c32986571dde4adc20b85d9027e023c2cf80c528c22e3c0fe80ab03a5046e005810b0c364fd433d8599018a04fc1ef811b25923d041e8864f0e5e048208dc0190216186c9fa9315027e4f5c00a847907f20e741e692ff082e2e3c291843d12161b641b989c50306046c04f83c5127a44fc7cd90351bfa1cd208dc81528261d7c26384f88217042c1e9804d171e49fa085c00b0926192432786571dde105c16783d2820b133c1e2812281f3141c54e8a57256a2a8207ac65703ca234206ecabb10c23d22039c80104b60562010c6790d1d005606e8025002a0084039832d0d960c5c07a80f909d6073422d8e0b110903e607c857f002a037403985db250d03e600a8073250e16cc07c8cd319962ed46048a71029d03e600a85cf199d03d61c28df5253903c62028fe881bb037400a84d925aa01ce0398c3281bb28540398c33002a29f47c18ca51812397c5da40d589b22bb2039c0731769034e23c813709e901ce0398cd90b923022039ccc301a60094039814f0b86334c5388c0881a7336406983351811034e0398cd9002a19e41f585b328ea334c0f08ccf04161432066c33506cd01ce0398b65002a332c06680211cf6193c15e8ccb0042002466c80d31812) (q (ReplayFast.packedGroup 6 0x5d627d84ff02e908961ce839284470e741cd4025874a009210fc3ab004908661db8024842f16f4012420f8b860092104c3b5004908161d1802484030f0401241fd897a00920fcc397004907ce25a802483df19cc1a640d181a216ea089c503022502ee27e80ba83cb12b44f041e189fa00520c9c0150a0205ca044c017004a18142be86e101120aaa0abca7102e103b61e782d10049001e00380ed02e200140ab819283af2ef46068ac119f1014e029848882af29c40ab4005800a33d204cc0050131074e0028a2e839700144d84003800a000a000c0050001070e0028cfa838300144bb41bd800a2dda0d6c0051a8d06ae00284188353001461141a5800a08da0cac0050f45064e00288e8831b001461f4185800a2d5a0bdc005174105de0028c9a82eb00146454173800a2ad20b8c0051a0105ae0028b1282af00144564151800a2dfa09ac00519d104a60028d048237001464f4119800a33b2085c00517e5040e0028c1e81db001448940e5800a2b9205bc00515ed028e0028ad8813f001465c4097800a535203dc1371c5901e60028b7a80df163c677403593a21be40c6401996e60b3461d400580f600d400a807b00f2006412e81ff000a19f4085809f102a1d7c1f394130cba0fcc2634019803233540028aa9013e20543af807900f604d433e815701ca503c0ff806e8033006466a809f102a1d7c03c800500f604d433e815703fe0f9c0b8806f80de3e2c0bd40198cd6027c409924700f2001403d813502ae03946f581ff0252239c56d801914d501e603c80e5012d01e604f881500f203b43af846117f9025e002807901da04d408c8ab7154a001403c80ed1f064a5468d838714b501e6076807b000a3e0c072853119aa01e203fc9df0e2a275203cc09f102a1d7c7c1865d001202dc0ff83f30e7101be05b81ff07e5001603d80790c0a028c111809700fe0014037814f0cfa027c40a874d0572040c0e682148207500c5be820704e9028e33e813500f600d403c85dd01ca01fc08d81cd040901fe002807900f619f403f8157002e040c479803500aa342c2ee892480ff01bc0029403029e197403f809f102a1d7c39c86310d362de49ff8bd080ff14743509403156e35ec65d400580f201bc03d8009000a05cc072867d19762adc46682b880f301ec05b81ff00de19f464e82b9002a3e5466a84ff04f901be0378135040220543af814f01da01e417e820712f901e603f80a300f604b416b810300f101fe03780a300f604d407687cf27ba08240ab816b020501e635181350eb501be03d806f098602dc0ff80a3026a080440a875f0d320fcc05b81ff01da291413c406f814603b403c86a300de01fc5218d4a80ff04d4100881517561d7ca6c82ef156201fc539406f80f603b409a8201103e1e1c40a875f00de01ec5b5815117f901e603d80ed014604d410088150ebe197403c81750a260052037c06f297230ba0baca6d00de2a4203cc66b0d3204d439d8201102a2eac32e8d7b156229cc536857715a201e4960847b0bd20c82051c0a300f602dc0ff813501da525c10088150ebe19ac34c83f302ed028e03d80150236028c42f93f507b614640ba40a380f6002407680150236028c09a807b0cfa129ca4b40a386f6028c5fe417789ca1cea0bac13504022054a0b8129063a3a220b9c8c502a105b64e9849280f705b403d84f282e30804410881482db01ec67b415b902e3d147c6407f80fe0c8a0abc67d02ae08aa037c71503fe01ba0abc605002e3d420a8c0170c0a19f498788a1004a04d401a85dd06320c7a08dc67d002e046a037c06f016d01ee03d85ff01da42340a740b1969a00b203dc0b100f632720a1c639177901ee33580b10ac2381464a854f00f603b2058c0b101da027c40a875f06c61c52058c0ed02ae082c0588143013e20540a88cd502b62b842fc868282b700542808a3482af04d404f88150fbe4ae460d41518c1202bc0a8911926450546057832f0c1204b42d781ff0dfa00cc99140b1813e20543d980b1004a00543bd8cd50e161f7c09a814317f62ffc2fc827714c62cc2058c143002e055c076809f102a2eac3af80b10e161f7c09a89df04ee05442d7813717f5054604f88150e1604d40a1815701da2eac3af80b10fbe09dc0a84157802e0b5c076809f102a0d8c2d7415184162b820a2c33706762e020a1c347013e20543ef813514064ae45ba40f98c9e03e2051c4fd099d01b69f3834125921a2c641405f80da1aa419680a305360b3c03686a9065a028c1498bb3053602a473e82650bda030c2c9805f05424fa41a5835b114e003c2938c1928a64f3c4a8841f08b9028e354806d01460cb40a186fd003a4d120a1c2cf02e101b661880c3065a0d2c0a1835b0a36003c1b4806d004a05143638942828b0da4196800f0d52123c14b930d18ce35da036c61100c209942f682a3279e051460c9453083e01b42354145802e02bc766930d0af5050e0ff8009028605141ad800e828b0e743548c1907ea10f430880eb1d3e0dcc36a932b1c0e179c3fa85928287073422d863d0ad60e9c38a8767103e0c5c04f89768283194410c8e6a8263198c4124129826a20e2093c60900b901a6012820b071201a474a8f9280d3082c01285c307124504034820b004a0e242b0882b225d04862cd85a1005901a6012806904160e240904125837a) (ReplayFast.packedGroup 6 0x27541698bbd00622ea452c856d179102e605b80b9178a1eec00040b980622eb40a789d501222f2c000803125aa13740d2814913aa02dc0fc80b91d4629640cd8f62817300040d292d509564daa05bc001006202dc1698bbd13aa2eb452e856d17a902de115800100624b5426e81a514a62eb4233809312722f32053c14f00024b54048820f0f2e04fc7058f9d0d163e3a04fc00125aa12ac45f801480db3d7c10f909880ab1aa40618ebd13a204244e1403f807e2c82018c00125aa135c7058001013e4b5434584d7031e000496a809f0d16015401882b300024b5404f868b09ae030c4c0805500621b2c2ed845b197a2e9202ac00125aa027c34584d7031e000496a848d013e00c405384d713021b2c2ed845b00da0bdc02a816c814f00040539286816b13bc30782090c79029e000832d25aa135c4c086cb0d1600c405380b5064e116a05ac00125aa135c705823a814f000496a84d70425028e04f868b0425027e9438000813317dc0554097826e073c19f408b811630bc72f8bdc8117195465d85c917f902266588bc5293a33da03cd0a7000101de67e8c3b00c3172460b405d83f24892024d21f246a0b1c7fb4005814e0012022c14f0416304200fcee50001001600086c913021354964816f0c822bc2000c129020600040c683350ce620f43b080038a320052000c0150002069415c81cd025214640b94001829e000400186050c0e072c0d485f70572198c1214003800217dc00182b90396001404c400781ce0942000c049003e01140d69315002a04640ba80b70002119492e8170800b08a40a74001808a007c0d6801502ea02dc291811900023bec35e8409059e364a000c045003e06b400a8175016e04a498a8005000219ec04f8171000e153c1f0805d0162038202ec2ed03dd012600f8045002a06b498a81a902ea01241148099057101260b589b701b901160008e9f261e000474f855709a207fc00f80011d3e070422d81d309c627cc7fa8015012205d404b80a2803f000404f801700061f8c450801e80833f3c8ea802523b9007e04f801709c627cc0b780151782499408c8167241a00947fd4003813e005c2ef8211000601dc09f84e31479000e04f80170422177c1958003150a138c4f9836d23e5000e04f8017023a0efa000c61b01ca000402e8003013e005c0e18195002a025c0b8809f0cea046400f822d07b604d200fc0970089000e0e185dd044e022408a4001813e055c00085b306ba070c00080e5013e055c2d981950c36005c0de867500c215e42ac80488003065430d8157013e070c33a80e50002000c00b85211095000e04f8017037a012404f8017003e08b405a80d9183100060018041013e055c00b80e525ee15cc030816901c60002030c1c325ee027c0ab8017037a19d4024c015008b05c41fa81190a4605d49188f3707520f8408d4041813e055c00b81c302e215440208151030a05e400a40418386027c07281710aa2055c00b81bd0cea01042f887f70ff61edc3a88597008a012415c808b04dd012604f81710386055c00b81bd04da094c71b914308162942022c171013e005c0de85f10ff61d4481c827120a608cc0a740418ac211e4124824d008240e483090690092099c0308375044a414c3c594a703d2127c088852d20ea128c0ac886e8083158423c826b04d2450c8a4912d008a01841ba94a703d208943c5849f022201048a784970a5a4542020c4d30a5605648a884a32195000e04f8157002e06f407281c302e2186c0ca85511e760104001857922a6194c23e8493032602e46c4807904d641da020c09f002e4bdc07491c703d20a141f8804102ed03a6909809f002e03a41f8923304a601041fd8b272475094e04f801702ed03a604f801701d603640748d1f2342094c5938d0d008241dc134818484a7205c1e941578386089c2ee80e50112055c0a781f9034a42c49e08fed0122074a0abc1c3044e177408ac45b038207e49104089813e0454546808909c503962da82b9000a053c0ab81028147028c67c80e482d3134c00b864f09220fd4432816881cf039c966423d8552444204fc2b9013e040c0f0823c848b1a6433084670ce61b5a121c6a50ece01e4a5b810284831a642ba423d9cbe074a0b3c1190a46489206ec52f02ea22a2055c32d009500c60f585cf0ba619dc96a86cb13021a2c705823d0c3e155409f83c30c3e2f0457d8167244604349288abb01be0dc40558031017e037211ec5d31c164b5411dc68b031d07ae2e981eb0427382c06141eb8c9e1a2c96441ab9b7207ac4b7417b8bf630f20add1d31f9a00948ed410b8f0e0d4205bc0b702f6042c1148cf8826b4bac09441278122053a070c1930d3a197c1f092590269026667c8102800307fc0d281a901c200040de819301310176366812700ba0cac3e08391032a3b5a02ec1a5024e07340d580e10292084c303832b02b6163402e41ab8386177411381270c0e065430d8f3f00b9049e11e85d90b6a06ac09381950c363cfa0d5c5b5038600140d281ab047508f600281ad029e070c0d2840d057108ee2a68079291a0ae20b9c1730dba040a11bc509081e0aa42454235a146425c1029098834b073416b8981039a0692115c20f029d02663d58098826b48fc09a4229800a082c15c40718b6601c42da41539302054a113c217029d046628c85110231)))) (q (q (ReplayFast.packedGroup 6 0x278a0c6c011281906160088ef282f3004455f41778e0e00020bac703000105ce26c800082e31a34000416d8d0e00020b5c6c9000105a633c800082cf19dc000416389ae00020b0c0111859057e0088bd682b7004453a4157802230ba0aac011185105460088c2a82970044539414580220d220a1c0111871050600882e8827b00444f2413580222672099c01113d904a600889e8823b00444f5411b802230f208cc011186d045e0088c3a822b173c00041118ba60002084c01105c5040e2ea800081fb1a2c00040f98d260002079c691000103be00889ba81d3004461a40e58022310206cc6890001035626a8000814b00445ee407180222be2035c5190a2233aa02dc00100220bc202bc01100d5009e01380a5195601c402b85f9196d009e01380a5195601c402bc001002232c40a78a0900ea024404c805716120b8c5af8fc3040e32cc892405780021b2406a86e4804f02640088001014a32ac0388679029e03641058a090ac21b2461780e50122382c02d81a10c7a3e5c2558b5f012a1f7402b854b18ea370c01340e5800251d465a8c7917f9036600085b307d6083a06ace0b0c79029600880a50a5e3e0c617814b066a2ff2052c4b9141101c603889d50972004403880a501aa036461791fd066a2e1206cc011185e14bc7c184ab0a7a1f6c3c394b9170903564ea80710a5e3e0c09e801100e22754262852f1f06035426e851513c214dc15887d30faa1ecc3d78145000200a434584c50a5e19cc28a89e1019e2f6c1e982cf01b200447ab40d9802248e48398af907fe03cc8e040d580222754262852f1de64a2428a9234814b0cc4038852f1f0604f44ea4071977a000405589d50cf21b2406a84d907ba13b40a78bad178a01c406c8a5d0966029206cc00117961b242a5850f0f422ccc5e6861b11ce4e2c7948837012a1f7c90d8b9e81ab2eb400080110156275406a814f0122083c06c8bc51c1618f473d82e314523f0a06cc9d5029229740998e0b1ec903564ea840f1c16049c02dc00100b600a2052c001030604cc0a481a72169016e7fc868b1fe900e600881548053004401c805b209e00a48e4405b81aa0002014c02913be28c419a8011005227b201ac035027d00ee03780931d1100a6014803981ca056a014c001002200a40d880e51f9a06dc9558159213a05848f584d903aa4a9c57c91a723b6000400880e51f9a42740b091eb09b200ec01c8809004100e60008111005e03947e6805b0ba6175406c82311fc20dd400993b722660a840ee84a48053004400080e51f9a19e402d8ebd21c6078c0af91eb09b2135c0ea92a715f250a40c88199234e441c82c81170072476c01485d30baa03641188375002603e49db82a1094a02940ee91328053000400880e51f9a438c0af91eb09b22be48d3802923dd03960008ebd1c16035400880011c16219416781d5254e1dd44988acd036600842e981f481c72bb400040538022000433b828f00a6123458640e1802208542b340dd802204fc097821505c6385a05cc011027e04bc10a82e3224d02de0fe81f3144102ae0088b90814f00445c581431705027e00880fd172102660088c2f175a0b5c65d806d85c22ff202fc011161100c60ea801180020c5c008803105ae053c00080110062052496a84ab016e119c036805f05a63e0c24287b90e3a058c00080110062052484c92d500da017c16984a3015501b600080b708ce4b54255803100da3e0c24287b90ece03ba036c001002200c40a492d509560b4c04c80a700da027c0d340b780622824000803125aa00440a4805f05a602dc0188cba816f00c4655801102921454055c24b2141017e02f80a792aa02e484b40a381260df204fc00125aa15140088afa8133004401881a5029208d202fc0911ebd004601881cd1f06004404f809917fa004406e809f000200c40e68f8301321a6494385b30146017c63a80a719620a1c0a740a780024a1c0e492d514f23c34053405f80024a1c2d98679006207347c1832d01461b2c02f8cb716be083412780ab1961027e00080dd00221a6494385b30cf200c40e68f83065a028c36589df013e017c51589c7041a093c51280ab828213aa04fc0010b6600c47c180a3013e175466880b6813f00044ff803114123e0c96a84ab143e0aa429e87d30f66027a008ca31184207340188f8319760004051869f0cc64b5425586cb026e025ca05801101564af4a6d40dd806207347c180a31956303417780dd26da288206ec1cd143a0004051803119563e0c33192d509561b2c09b80972816004405592bd0bee19b204cc0010d32028c96a84ab0d9604dc04b838100220262053c1270002029c01881cd1f06028c96a84ab1f9a025c655944918e902de0a786990e6e2892053c00125aa029c1e392868147028c5cf800101ba02dc53c8bc481bb00c45d68bcd00024b5425580b705a60e3423385fb0d3600c47c18e2081b3000425583c7215502de0008317016d0036102800d216902de0008031014e052496a84dd034a275484b80b701223d7c4aa80b9a132003484e40b7814600c456740a7800200c496a81cd09b9028e00080b925aa028c00080b913aa02dc02f832d0d9613ac5e280a7166502e600080b700be00c412a8a4727ae00041698bbd00623e0c96a84ab135e2f5202fc0010d96017c04a40b7800202dc05c8a790002) (q (ReplayFast.packedGroup 6 0xe40274011809e010c00381631f0600c403b801126e628245188a2b03ca044c22181df25163c02008ccd50206001c0b1806717aa32ec681801126de07fc2fd844a80cf019c0ab811b0c1a2cb2033c515000e12ac2e485390fa61ecc5fe8df91711013e0218ce3009e07e430d830d23c5013e50e8bbd000e058c0818197004207fc694404399be010c0038163009b022451240398a2a00e2021c52300860a9c0fc91de8087337408c8cf10b92303a020c22b031d00a6675845b293e00a201eccd10bfe022201bd28b027d00d616788650419004e6fc8655012e1ee411f810a800f038c01b803d000e004c01a821f02060f2c09f814f007e44c424d84971b1a05fc89b403f8f2e11a201ec0130211006600c814e800f001c0b38175022202740794007806e004c0b480f9020616cc07181090052001c01e803f01f646aa01fc16901e61a9c07180e700f900f6009813f006a14cc56084972261001e0b480f9020616cc07180130212010433993d7007a0f6c0038017002a146401f403d8c3600f4220403f8d32291c7c183a90e6213a403788e7257a157a01ec0e30a45004e009810102d203cc009822901d603e401b81030d621a9c35780671e66031408240138026084c033803d02de05e415b830b03260562009c03d00ce004c01f91a300863f2a01fc0670026038c01a8037009e00f40b7804d0142125c8ef91f91fa2475c8d5837515d203dc01f403d814200dc0b480f9079600f4014404d806e013c0d48080807b00dc0b480f9009e03cc35380e3006a019c05c8289111a0234551803d24ae477a01ec1030a662ef46558c0d017a120401e80b719120134420814c817b125c8e740b981c6069205bd0a1092e4262050c0e300ce12da040c16901f200dc081804f01e61ac435386af00ce209c05e8f33020900de071803680cf019c0408213045225aa040c0a102d203cc35886af01f2038c04081aa814305a407c80e30141019e0b480e301e603e401a86af0d62019c050ce1d022200da033c1e905320a5c0ed82130452019c70c802902220802031cc5d0e6e15345e54041843e02840278cfd0142038c08185b3016e053c5ea8cf719d6082c2568cbb002e018c1aa804100c9028605080b781c600d2050c0e3016d02760b580368103040c01b4063829e00a40f1845b1e9e013c55680b90142018c009821f0796027467e80810b223c6205cc103043d028609f812f01c1010629a8034807f160c2c891f704460f2c3ce8fd123ae1bc411c803e800f00dc02780a1008202e47a68219000e47a205cc61b23f1010601a8037009e010405080b9029e041c08f80130276018c06580188277039c16091cc823f164467184b9144d041e01b804f0196045c67e8335182d032e01b85810b22004c065852301f747dc081813f046a280c89b40cb806e013c126806280fb032c03e852a8173469421d91aa8143010424b803480c73874703816912de03ca020c041045a00a2027c11102e9010601a80410a6600e2020c037029e468c07d8ceb01d225941658039084a147c05082028073148c8ef4037806a00dc0dd803924de00a201cc1b9092e475a01bc039006a473c01b8e95005100e609d80358072059c0ba80f302221abc027803500522454020403582ce03cc35886af02ea044410881eb2352274401a91350536280c11a404f807205d4088816701e608a4104802903f6041c37c89d1049100e601c91f11e9a039c10c814123ea053c027919500c610ec8f385eb1a05018e01c91f11e9a039c0a0821923ea3b0c05c814f009e46540148ec10876479c18688e70bd609640b491f301e6018c35784151929018e08f8287020601ba027d1a91c3a004c03194bd17d2160c02781ed23e6040c10e41bf8c1a046a05ccf4d01ce234c93285c100fb06fc0fa403980720762031d4bd00fa2fa201cc61b0a1e4774031803923960c2425190e4807309648f980b900721abc12d40398072096e0b480f28173040c0fc40398d62387405c80391c3206aa12cc5b3043f05a407c421981ce36020fdc20103d7475410c8fce827707ac7e5813b239d07ae0dc82c71f91074e0e9830a824304840f581fb0345080610081bb1f9507ee01281fa83af331c0eb41eb837204ec7e041219f7e46cc16391b4809301240908feb03763fea090c201043e4892045c2ff02410046008808a80ef004403b41878022061a000c1eb000105ee008817a80eb01d4000401980220062010c0210001095e276800082a7054c0004255862200020d1c1a30001094e1758000820300440804251802222ca127c011073107ee0fd8000849b0044953410f821e0002125c3dd0001074600881d0842b004410a41c78022071a124c011112d090e0008011161908ee0088b58846b004454142338022413a116c01128b108ae0088af282fb00440be422980221622113c0110c4508960088afc84270044238421184c20002106c011159908260088d9e840b00444e741f583ea00020f9c011149507be008875283d3004472141e3802238020eec0111e4907560088d3283a70044a4c4181830200020e6ce7b0001072e0088a928393314c00041c380222d2a0e0c863000106f63f78000836f00442ce41b3802225c20d6c0110f0506a60088904834f358c00041a5802224c20cdc0110ee906561f580008327526c00041918022) (ReplayFast.packedGroup 6 0x4a7404182cf19660b2400e80d70559002e0fc8007002207f47f44007800e053c0238217008206fc0058049001a0b5c0128091026e00a46588625034207745af4025944a28241058093228100360a782170092053c10b857f001a01342c3802500763f8a012c091004a0d0c512404d9fda451c04880fe801b4f0400690b080932f145d68093029e275404880299c163f8a005c007008e010419c814f042e18342bf803b196e239c0918a2a800f053c0238217008218342bf8cb711ce28ac09b8091081e00a40ff8cb305fa001c7b5876500161dfc11b8c94805332dc515840f029e024409b8217005200347ce82071e422dd2023c60d0092011c5e64049808215fc7294047809201d42bf9373037e01047c1857f061a131402381cf0d7e3732023c4c5008e2252024c041029e06fc306857f00de32dc0b488e7032a28ac1058137061a16bc26287810fa6225435f834e8083054c0df860d0afe0c342e48c1a801b4f0474a800d215100a601493c1216100ce27f8e2c800f0954003402984a6001a009c16d000d004607e8006800b03640034003838201ac0244001800e000400881111c1603f40b74001800e004c00880fd0052000408886ff1c1605b42d984952556001404a8df1024208540e381fd0006086c91280252419001600380130022044411580fd092a4aac9648657021a1bfc70585b302ce094402b8315024200142cf8215038e07f4001821b209200949124029800e00440888013000203f437f816d08b6079c27b898b01be072c05f8f4312da022c4fa84948027001c0088115022200a42d980fd1c160494090804103ce10d422d803309ee1bfc009804d00860cbc028814f14122eb46588c75196e0244034827f168101360038111022a03f42d9804d029e01542078cd106f228c434c801509fa15ba02ac0071fbe024411c8a3122f20c04824404d800e044408a80fd029e2894025c091081e3f7a020c625191e0aa4658403596a62cac24c8e788053001c00881110456114400980291be21bfc7058015000e04440b680fd0b66048410a81c700b6010c0fe80930a324832019c007022203f435d860f03721842014c00700220444705811502da02540ee801501821f7436c4013800e0044088822b0dfe382c08a816d01fa070c01989d50132285c4ef8cd505de036c4d44011806a00442a2801302c608aa009c0290082291c01a80110a8a3e0c127801319aa093422184ab00e214f43bb87d31d9a151a014c035002215147c1824f00260934020877700e23b340eb4013806a00442a2822c8023001c00883030ca60104009803500aa0164018816727ae023c025818d0d5612ac05880151f06291c99681d68023001c01a8055049a0614009805900be023c020804b006206741b286ab095602b41218f83148e004452493dd009a1cc495e8029035a02ac069807e80bf059c925405980aa00c4016801187a60042016c2cf10ca066c0d7819e80534fbc0148215019200b40a7405382ae010c9f7404b8d320372009c007006a0154018832f030a093402080d90026058c705818d016a012c038862100a602cc131829103324fdc05481d502560e82009c05500624a2c02a8035008212ac009804d9976055c6558a471f0601840a7804d007b2ff410594d0802700d402a80410956291c7c1801300be1a64030803d181a322402c403d829e013401e8f7d071a082c319880a80c32ef41ac89ae80bf053c5188bd5026e0bec67b401380be053c6468ba31402004c0b0405f9c0a1a644129247014e0e0409b811313f501560b3805480b301ec1208128808301040c281f08083016401a8167032a382c0b38153032a22642558cd500be198c0a780610082277c0e381df27de0d44a2387810ebe52dc4df8509138101063318cd5021212ac0488063286e01042f693ef01ea511c7d88f171f09018e048813702ca1c5c38d875f0f0a1b144be406182ae0184048813702ca1c5c3af87b3281641fc284944702bd01864ef81c701de139c08e405f99aa27540688bad03c219843a2877f019e01e41548605173d016601a81670062093c02ac195009f382c008404382ae01060438b5e804f009c50640358082059c0b8816b006200d41ea404182d205c40b5822b01d900e60488f671eba103c02f4033822200cc93481fd024e086a019c111002100be0318bc4805b001c0e3823b010e17245b4802d04ae02440b581fd005e2d7c06a810f003207e4078402f826e0b82016c2ef066a00fc3714029810e2d0a010cbc519ee0b846084011800e05bc07e8084800f004400381731c1600440038173004100460188007002200b2010c1d1031d0046008811100421ac401481b1040900a61198011022200a40b4864b061d00a601782330052030c008934928c208bc019402f846605a4017809b061600a4061946100b100be00880290b3e00ba019c1690616026c02c402f87a60572016c1d1031e00a600880311c16044401a8020802305a4126802903a600441138185000e058c1448071046200bc01982f30b7e11dc016402982d20044003824d0366069495481b1018600bc02c81ef07a615c40a782311e71004600885610052176c705815c8053001c26e844300aa104c5e08073028a07d2008c007002213740218039005201040188cb3165100e6008804f007207e403081168073))) (q (ReplayFast.packedGroup 6 0xc00685b3005633dc51882fd004a1d8c0488b04802b053c00d80070afe0074011800d004a16cc0088015028e0cd44ef840f008100560068011004a15fc11280150966024400b4023803a006c007801f046a00a409b80228053003c5124023803e00fc5ae401d803a006c003801f004604dc09940238006003400885b3021200942bf801f004607fc10380ef081e024401e801500723ffc60e94292491008e0998003001a00442d98109004a15fc2078091007a005401c8f992852342c72a889c803b003c0a1401b829e007c00d8003090e007a00dc00302ae001c338919117f9003e001801f0036003c0a785b7041631d42ff803300c9003e0a780130006006c0ab801d000e19c400f85b704164644011800b012a2fec286833306620f6c00740238006006c0ab801d000e007c338820b2322000c0ab87a11675007600d80031975006e2b0801f029e008c0968137003626b401a89cb065e00a4500801d015e07740cf8fe1038a4bba014c01f029e082c2db8509005100d63008c7913bd006e00d80070ce2007c0118137029e082c4ef807f23221d8c9ce80ee8037004c01a8023025a0cbc01b8095015e006c0cf4037800e19c400f8023026e053c10585b713be01fc8c88763027a1de417340138026003201ac01f004604e409b89a8805317fc0324023803e053c01180290b6e082c2d7854d05fa1d943bf8a31106e1fa433880070d8216542338da88047007c0a780230053082c14040238416211200fc14f003e008c01a8029004a2f12014c029000e2f52014c57f006e275470580911ffe3b540148fd68083024401ec03d03520b247ff403da38a27bc0d1403b8bb6003201bc00d006e000c08189d5081e2eb201bcbc5006b000c5ea8bad006a001c5e581e100062eb400680110026092c04985b3133e2f3201ac00117aa2e240558bcb0ce2499a016c11100190096081800c8047004400640178c363ffa00acc311c16085400081c7001a040c00a80190006010c003814f001a0044259803f229d0056000861a801b000c00689d5004628c4504867313be0bbc19a801505f207dc3ae9247048a1b0c2f48a2a802b000c011800d1462005c01289df066a05ac0b48171139a0b5c01b89ff002a28ac2fd86e6804b00344e38a31004600944ea4017804600344ea8a31002e271c012c14f038e081c11089de802f000c00b800d146228745048a2b004a00247808112804b000c0068a1d141228c416b93ec804700340994017800600344ea8a31141228941bc801713fe374c28480c6802f00345128379029e005c0e3817d0002109a00bc00d13aa005c5188133064a277a00ec609015e0cbc0cf824d030a4b845d84017801a275400580170a1604e4512800d001627540b4814f003a06540184017935200360018169005a05ac0b88023001a005c09b82d7004a32dc01b8c75006a311c34c813125864cbc00a4037801207742a28036806b000ca3c40258006053c0068023002e04dc0128156806713fc00a402d8006008c34c8017001a04dc3318f83005a50dc029402d8006003416b8017026e055c7c180230d320cbc0168cb10c0e00245fe8c47019900b6001814f007a055a011c003002e008c0064029813e2f5200bcbd5013e000c00b8f83177a2f545d684c51b4d005e00b8bd5015619cc0649219000e007e0008bca802f2f540018bad179a19cc00b86c30002480a00bc4b3001a20dc3d9801702d206545cf85090479005e001883705ae505c3d980bb00290036001800d029e2f545d680ab1712005c048840f0e3252e200bcbd5015605a40ca85c917790036001801f001a05a40ab816b014a072400a400d8006007c0ab8029029e00340a1820b03150036001801f02ae00a42628f83001a00b400b817b02a200242b6814a805b000c00f8157005213147c181f3001900a6074801f805a00a400f80031f06397c606402d82d20654016402f8a16025a016c029002e00b41708029081e306c01786a30bf2195460881ff210100be0f0800c805b000c20782e116d63e140064029800601b400b402580862d7c103822117f9007e00b801f002e131446b401f800601b200ec20f0145005e0018cbb096630844eb8014801b0e0431786311cc9002e04c8003801a002c0c0800302ee005c0b18495002a3814096801d003e053c1058c130066324200fc00b0302000c0bb801d001a19cc00f814f041633ba00fc007029e01141059267028500765e58bd50ce6001c0559267171100360058181000605dc00b816302d2125400a8171025a053c70285b3001a520c34e802e801b003467c8c110d3a3ddc3d5400d8d4613fc17e87630ef200345f6818917d500360068189191d003667e82e102a9002e0b4800b034e0012005c011259200440278003000249a40868005001609440db81c322be08c400e88108017193c00280010022000c00581cd003d002e0278005038a06f400a9269000200440848035042a071c00c851903fa0172002c22b009d000e009816b0d5e00140018017036a08ac1dc400382d60614358801302d600149448f610062005401683d70005001e003860d0afe2f340058103029e046c037820b29a2306a005d3710c1a2f340058007002216cc2bf811b029e2dd404882cd040e091c39f875f05fa04b409b84951d11002e2bf9373001a053c048800a801b) (q (ReplayFast.packedGroup 4 0xb840038c168017001c67e4005804a0006000800d022a001c51380050002003408a80110b66007c0a780070122000c2078017155e0ff470581cd003204240d14003800632d2000c0010075002600f8143029e00342d980a514e2046a003c00f0016050c001800b02ae053c0128015000e00240a882a9001a00440998e0b0095001e003800f0016050a003c0130006007c00581570272003400880250afe052400e801b000e039200ec0030321004e001814f001a0044012800b02ae15fc09a81870292056c048840f000e3d9c4f790ba8017002c00e801f002a003c555857f001a00ec30d806f0026008467b40138026025442086d4804338140108c7b000632c2010c66304823042005c003003a00540128021004600a40058009143e116c01384ad1439002e00584c1134500a60128e0b00520e5400540298afe073430d93730da9008e010802503f90086001814f001a004400a8025003a007c01080910046382c35d81cd02923d9c09b800a804700540188025001a00440048e0b08b605ba010c013001a004401289a907fa1b9200ec003001e007c0a781830292007404c8139004100760018183013204e4012801d002e28c200ec025001a00442bf8007072a006e30d90ba802f12cc048802e802b00545be801f001e00540a78215040e) (ReplayFast.packedGroup 0 0x802d000e000c513801f026e0014004801f0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38562 : (runProg 6 (evenMask 217) (s38562,get4 s38562 0) p38562).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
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
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 54] [57] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h56 h64 h76 h80 h84 h90 h91 h93 h98 h99 h107 h109 h110 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s38562 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,Z6881,(R u1 Z4 1)⟩,⟨Z866,(R (R Z4858 u76 76) u127 127),(R (R Z7799 u98 98) u99 99),Z866⟩,⟨Z1928,(R (R Z5559 u93 93) u109 109),Z1928,Z1928⟩,⟨(R u62 Z2790 62),Z6272,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4091 u109 109),Z7050,(R (R Z191 u76 76) u84 84)⟩,⟨Z1112,Z5007,Z1112,Z1112⟩,⟨Z2151,(R (R (R Z5729 u56 56) u109 109) u120 120),Z2151,Z2151⟩,⟨(R (R Z3093 u28 28) u64 64),Z6484,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4397 u93 93),Z7337,(R u71 Z363 71)⟩,⟨(R u91 Z1372 91),(R Z5155 u84 84),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u62 Z2358 62),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3385,(R Z6628 u98 98),Z3385,Z3385⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4706 u127 127),(R Z7615 u99 99),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R Z1706 u98 98) u99 99),(R (R Z5327 u90 90) u93 93),(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨Z2619,Z6060,Z2619,Z2619⟩,⟨Z3615,Z6761,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3866,Z6899,(R u65 Z24 65)⟩,⟨Z917,(R (R Z4888 u76 76) u127 127),(R Z7825 u99 99),Z917⟩,⟨(R u7 Z1981 7),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6368,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z271,(R Z4172 u84 84),(R Z7134 u28 28),Z271⟩,⟨(R u7 Z1135 7),Z5036,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2206 43),(R Z5761 u109 109),(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨(R u62 Z3182 62),Z6518,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4460 u56 56) u120 120),(R Z7515 u99 99),(R u65 Z421 65)⟩,⟨Z1464,(R (R (R Z5189 u84 84) u117 117) u127 127),Z1464,Z1464⟩,⟨Z2425,Z5950,Z2425,Z2425⟩,⟨Z3446,Z6680,Z3446,Z3446⟩⟩,⟨⟨Z705,(R (R Z4743 u76 76) u109 109),Z7687,Z705⟩,⟨Z1820,(R Z5371 u90 90),Z1820,Z1820⟩,⟨Z2648,Z6114,Z2648,Z2648⟩,⟨Z3663,(R Z6808 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3903 u84 84),(R Z6974 u98 98),(R u1 Z40 1)⟩,⟨Z983,(R (R Z4920 u84 84) u127 127),Z983,Z983⟩,⟨(R Z2024 u99 99),(R (R (R Z5651 u56 56) u120 120) u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u121 Z2952 121),Z6406,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4239 u117 117),Z7202,(R u7 Z308 7)⟩,⟨(R u71 Z1172 71),(R Z5066 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2253,(R (R Z5819 u109 109) u117 117),Z2253,Z2253⟩,⟨(R Z3232 u64 64),(R Z6555 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z473,Z4562,(R Z7544 u98 98),Z473⟩,⟨(R Z1578 u27 27),(R (R Z5231 u93 93) u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u80 Z2487 80),(R Z5990 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3512,Z6713,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z751 71),(R Z4774 u76 76),Z7724,(R u71 Z751 71)⟩,⟨Z1836,(R (R Z5402 u90 90) u127 127),Z1836,Z1836⟩,⟨Z2681,Z6164,Z2681,Z2681⟩,⟨Z3733,(R Z6832 u99 99),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4022 u76 76),(R Z7015 u98 98),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4968 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2081 u120 120),(R (R Z5695 u56 56) u120 120),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6442,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4302 u56 56) u90 90) u120 120),(R (R Z7250 u28 28) u99 99),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),(R (R (R Z5111 u84 84) u93 93) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2292 u76 76) u107 107),Z5841,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3328,Z6592,Z3328,Z3328⟩⟩,⟨⟨Z561,(R (R Z4648 u109 109) u127 127),Z7584,Z561⟩,⟨(R u80 Z1642 80),(R Z5287 u109 109),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2560,Z6022,Z2560,Z2560⟩,⟨Z3566,(R Z6740 u98 98),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4825 u76 76) u93 93) u127 127),(R (R Z7752 u28 28) u99 99),(R u1 Z823 1)⟩,⟨Z1879,(R (R Z5524 u93 93) u109 109),Z1879,Z1879⟩,⟨Z2722,(R Z6208 u99 99),Z2722,Z2722⟩,⟨Z3778,(R Z6860 u98 98),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3835,Z6887,(R u1 Z11 1)⟩,⟨Z877,(R (R (R Z4865 u56 56) u76 76) u120 120),(R Z7809 u98 98),Z877⟩,⟨Z1937,(R (R (R (R Z5563 u56 56) u93 93) u109 109) u120 120),Z1937,Z1937⟩,⟨(R u126 Z2818 126),Z6288,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4121 u84 84),Z7084,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1116,(R Z5013 u109 109),Z1116,Z1116⟩,⟨Z2161,(R (R Z5735 u56 56) u120 120),Z2161,Z2161⟩,⟨Z3116,Z6492,Z3116,Z3116⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4408 u93 93) u117 117),(R Z7379 u99 99),(R u71 Z367 71)⟩,⟨(R u91 Z1384 91),(R (R (R Z5168 u84 84) u109 109) u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u62 Z2365 62),Z5875,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3413,(R Z6638 u99 99),Z3413,Z3413⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R (R Z4712 u56 56) u117 117) u120 120),Z7623,(R (R Z675 u16 16) u30 30)⟩,⟨Z1724,(R (R (R (R Z5337 u56 56) u90 90) u93 93) u120 120),Z1724,Z1724⟩,⟨Z2626,Z6068,Z2626,Z2626⟩,⟨Z3620,Z6793,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,Z6906,(R u65 Z28 65)⟩,⟨(R Z943 u27 27),(R (R Z4897 u76 76) u127 127),(R Z7829 u99 99),(R Z943 u27 27)⟩,⟨(R u7 Z1990 7),Z5603,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2939 57),Z6378,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z290,(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7150 u98 98),Z290⟩,⟨(R u7 Z1143 7),(R Z5041 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2212 43),Z5769,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 Z3197 126),Z6526,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4482 u109 109),Z7519,(R u65 Z428 65)⟩,⟨(R Z1472 u30 30),(R Z5195 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2451 u109 109) u127 127),Z5960,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3454,Z6688,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4748 u56 56) u76 76) u120 120),(R Z7693 u28 28),(R u7 Z722 7)⟩,⟨Z1824,(R Z5376 u90 90),Z1824,Z1824⟩,⟨Z2661,Z6124,Z2661,Z2661⟩,⟨Z3689,Z6814,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3978 u76 76) u84 84),Z6978,(R u1 Z45 1)⟩,⟨Z1023,Z4927,Z1023,Z1023⟩,⟨(R Z2053 u56 56),(R (R Z5660 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2956 121),Z6414,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4244 u56 56) u120 120),Z7212,(R u7 Z314 7)⟩,⟨Z1184,(R Z5071 u84 84),Z1184,Z1184⟩,⟨Z2257,(R (R Z5824 u109 109) u117 117),Z2257,Z2257⟩,⟨(R u126 Z3302 126),(R Z6562 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4582,(R Z7551 u99 99),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5241,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u80 Z2500 80),(R Z5998 u98 98),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3522,Z6719,Z3522,Z3522⟩⟩,⟨⟨(R u80 Z798 80),(R Z4782 u76 76),(R Z7736 u28 28),(R u80 Z798 80)⟩,⟨Z1862,(R (R Z5407 u90 90) u127 127),Z1862,Z1862⟩,⟨(R Z2689 u56 56),Z6180,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3739,(R (R Z6840 u28 28) u98 98),Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z141,(R (R (R Z4038 u56 56) u76 76) u120 120),(R Z7021 u99 99),Z141⟩,⟨Z1079,(R Z4974 u93 93),Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R (R Z5705 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6452,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4308 u90 90),(R (R Z7265 u98 98) u99 99),(R u71 Z331 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5121 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2304,(R (R Z5850 u56 56) u120 120),Z2304,Z2304⟩,⟨Z3351,(R (R Z6602 u98 98) u99 99),Z3351,Z3351⟩⟩,⟨⟨Z606,(R (R Z4663 u56 56) u120 120),(R (R Z7590 u28 28) u99 99),Z606⟩,⟨(R u80 Z1649 80),(R (R Z5295 u56 56) u120 120),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2582,Z6029,Z2582,Z2582⟩,⟨Z3589,Z6745,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z830 1),(R Z4831 u76 76),(R Z7758 u28 28),(R u1 Z830 1)⟩,⟨Z1894,(R Z5535 u93 93),Z1894,Z1894⟩,⟨Z2732,Z6218,Z2732,Z2732⟩,⟨Z3786,(R Z6865 u99 99),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3854,(R Z6891 u28 28),(R u1 Z16 1)⟩,⟨Z887,(R (R Z4877 u76 76) u109 109),(R Z7814 u98 98),Z887⟩,⟨Z1960,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1960,Z1960⟩,⟨Z2839,Z6354,Z2839,Z2839⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4128 u84 84) u90 90),(R Z7108 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,(R (R Z5018 u56 56) u120 120),Z1123,Z1123⟩,⟨(R Z2186 u98 98),(R Z5742 u127 127),(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨Z3120,Z6500,Z3120,Z3120⟩⟩,⟨⟨Z387,(R Z4414 u93 93),Z7496,Z387⟩,⟨(R u91 Z1391 91),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u43 Z2402 43),Z5899,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3425,(R Z6650 u99 99),Z3425,Z3425⟩⟩,⟨⟨(R u80 Z679 80),(R (R (R Z4725 u56 56) u120 120) u127 127),Z7639,(R u80 Z679 80)⟩,⟨Z1735,(R (R (R Z5349 u56 56) u90 90) u120 120),Z1735,Z1735⟩,⟨Z2632,Z6084,Z2632,Z2632⟩,⟨Z3641,Z6797,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,Z6953,(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R (R (R (R Z4902 u56 56) u76 76) u120 120) u127 127),Z7841,(R Z966 u84 84)⟩,⟨(R u7 Z1996 7),(R (R Z5628 u109 109) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2944 57),Z6390,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z294,(R (R Z4188 u84 84) u127 127),(R Z7156 u99 99),Z294⟩,⟨(R u7 Z1149 7),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2245 43),(R (R Z5776 u56 56) u120 120),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u126 Z3203 126),(R (R Z6538 u28 28) u98 98),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z452,(R Z4510 u127 127),(R (R Z7524 u28 28) u99 99),Z452⟩,⟨Z1553,(R (R Z5204 u90 90) u117 117),Z1553,Z1553⟩,⟨Z2456,Z5974,Z2456,Z2456⟩,⟨Z3498,Z6698,Z3498,Z3498⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z4752 u76 76) u84 84) u90 90),(R Z7698 u99 99),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1828,(R (R Z5390 u90 90) u109 109),Z1828,Z1828⟩,⟨(R Z2665 u99 99),(R Z6132 u28 28),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3707,Z6818,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3995 u76 76) u93 93),Z6990,(R u65 Z66 65)⟩,⟨Z1038,(R Z4941 u90 90),Z1038,Z1038⟩,⟨Z2058,Z5670,Z2058,Z2058⟩,⟨(R u121 Z2960 121),(R Z6422 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4258 u90 90) u93 93),(R Z7220 u99 99),(R u71 Z318 71)⟩,⟨Z1196,(R (R Z5077 u84 84) u90 90),Z1196,Z1196⟩,⟨Z2262,(R (R Z5831 u109 109) u127 127),Z2262,Z2262⟩,⟨Z3318,(R Z6572 u98 98),Z3318,Z3318⟩⟩,⟨⟨Z493,(R (R Z4636 u109 109) u117 117),Z7565,Z493⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5258,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2518 57),Z6006,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3534,(R Z6724 u99 99),Z3534,Z3534⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z4793 u76 76) u90 90),(R (R Z7742 u28 28) u98 98),(R u80 (R Z805 u76 76) 80)⟩,⟨(R (R Z1866 u98 98) u99 99),(R (R (R Z5414 u90 90) u117 117) u127 127),(R (R Z1866 u98 98) u99 99),(R (R Z1866 u98 98) u99 99)⟩,⟨Z2695,Z6190,Z2695,Z2695⟩,⟨Z3757,(R Z6845 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4046 u76 76) u127 127),Z7026,Z162⟩,⟨(R Z1100 u30 30),Z4981,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2102 57),Z5712,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3029 57),(R Z6464 u98 98),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4375 u93 93),(R Z7274 u99 99),(R u7 Z335 7)⟩,⟨(R u57 Z1245 57),(R Z5141 u84 84),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2316,(R Z5856 u127 127),Z2316,Z2316⟩,⟨Z3359,(R Z6610 u98 98),Z3359,Z3359⟩⟩,⟨⟨Z618,(R (R Z4684 u56 56) u120 120),(R Z7594 u28 28),Z618⟩,⟨Z1654,(R Z5302 u127 127),Z1654,Z1654⟩,⟨Z2590,Z6034,Z2590,Z2590⟩,⟨Z3595,Z6751,Z3595,Z3595⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4841 u76 76) u109 109),(R Z7763 u28 28),(R u65 Z847 65)⟩,⟨(R Z1920 u117 117),(R (R (R Z5539 u56 56) u93 93) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2741,Z6240,Z2741,Z2741⟩,⟨Z3800,Z6869,Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3861,Z6895,(R u65 Z20 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z4882 u76 76) u109 109) u127 127),(R Z7820 u99 99),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1974 u110 110),(R (R Z5580 u93 93) u127 127),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z2850 u56 56),Z6360,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨Z267,(R Z4140 u84 84),(R (R Z7130 u28 28) u99 99),Z267⟩,⟨Z1127,(R Z5031 u109 109),Z1127,Z1127⟩,⟨(R u43 Z2196 43),(R (R Z5749 u117 117) u127 127),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6508 u99 99),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z404 1),Z4448,Z7508,(R u1 Z404 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5182 u84 84) u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u43 Z2413 43),(R Z5926 u99 99),(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3434,Z6664,Z3434,Z3434⟩⟩,⟨⟨(R u80 Z689 80),(R Z4734 u76 76),(R Z7668 u99 99),(R u80 Z689 80)⟩,⟨(R u43 Z1779 43),(R (R Z5365 u90 90) u109 109),(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨Z2640,Z6100,Z2640,Z2640⟩,⟨Z3647,Z6802,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,Z6958,(R u1 Z36 1)⟩,⟨Z976,(R Z4911 u84 84),Z7846,Z976⟩,⟨(R u71 Z2013 71),(R (R Z5640 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2948 57),Z6398,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z298,Z4214,Z7168,Z298⟩,⟨(R u71 Z1165 71),(R (R Z5059 u84 84) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2249 43),(R (R Z5786 u56 56) u120 120),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u126 (R Z3210 u110 110) 126),(R Z6548 u28 28),(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z459,(R Z4540 u117 117),(R Z7529 u28 28),Z459⟩,⟨Z1568,(R Z5224 u93 93),Z1568,Z1568⟩,⟨(R (R Z2477 u16 16) u64 64),Z5982,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3505,Z6708,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4768 u76 76) u90 90),(R Z7714 u99 99),(R u71 Z745 71)⟩,⟨Z1832,(R (R (R Z5396 u90 90) u109 109) u127 127),Z1832,Z1832⟩,⟨Z2674,Z6148,Z2674,Z2674⟩,⟨Z3715,Z6826,Z3715,Z3715⟩⟩⟩,⟨⟨⟨Z88,(R Z4010 u76 76),(R Z6996 u28 28),Z88⟩,⟨Z1047,(R Z4946 u90 90),Z1047,Z1047⟩,⟨Z2074,(R (R Z5686 u109 109) u127 127),Z2074,Z2074⟩,⟨(R u121 Z2964 121),Z6432,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4282 u90 90) u109 109),(R Z7238 u28 28),(R u71 Z322 71)⟩,⟨(R Z1206 u56 56),(R (R Z5086 u84 84) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2285,(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),Z2285,Z2285⟩,⟨Z3322,Z6582,Z3322,Z3322⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4640 u56 56) u109 109) u120 120),Z7577,(R (R Z541 u76 76) u107 107)⟩,⟨Z1637,(R Z5267 u127 127),Z1637,Z1637⟩,⟨(R u121 Z2541 121),Z6014,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3550,Z6735,Z3550,Z3550⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R (R Z4818 u76 76) u93 93) u109 109),(R (R Z7746 u28 28) u98 98),(R u80 (R Z810 u76 76) 80)⟩,⟨(R Z1870 u98 98),(R (R Z5513 u93 93) u109 109),(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6200,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3763,(R (R Z6856 u98 98) u99 99),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z166,(R Z4067 u93 93),Z7039,Z166⟩,⟨Z1105,(R Z4994 u109 109),Z1105,Z1105⟩,⟨Z2136,(R Z5725 u109 109),Z2136,Z2136⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6472,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4383 u93 93),(R Z7322 u28 28),(R u7 Z341 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5149 u84 84) u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2321,(R (R (R Z5863 u56 56) u117 117) u120 120),Z2321,Z2321⟩,⟨Z3378,(R Z6618 u98 98),Z3378,Z3378⟩⟩,⟨⟨Z625,(R (R Z4699 u56 56) u120 120),(R Z7608 u98 98),Z625⟩,⟨(R u1 Z1672 1),(R (R Z5309 u117 117) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2610 u98 98),Z6050,(R Z2610 u98 98),(R Z2610 u98 98)⟩,⟨Z3610,(R Z6757 u99 99),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4851 u76 76) u109 109),(R Z7767 u28 28),(R u65 Z854 65)⟩,⟨Z1924,(R Z5544 u93 93),Z1924,Z1924⟩,⟨(R u62 Z2777 62),(R Z6256 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3806,Z6876,Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3824,Z6882,(R u1 Z5 1)⟩,⟨Z868,(R (R Z4860 u76 76) u109 109),(R (R Z7800 u98 98) u99 99),Z868⟩,⟨Z1929,(R (R Z5560 u93 93) u109 109),Z1929,Z1929⟩,⟨(R u62 Z2792 62),Z6276,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4111 u56 56) u120 120),(R Z7058 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1113,(R Z5008 u117 117),Z1113,Z1113⟩,⟨Z2157,(R (R Z5731 u109 109) u127 127),Z2157,Z2157⟩,⟨(R (R Z3094 u28 28) u64 64),Z6486,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4400 u93 93),Z7338,(R u71 Z364 71)⟩,⟨(R u91 Z1373 91),(R (R Z5156 u84 84) u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u62 Z2360 62),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3386,(R Z6632 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z652,(R Z4707 u127 127),(R Z7616 u99 99),Z652⟩,⟨Z1718,(R (R Z5329 u90 90) u93 93),Z1718,Z1718⟩,⟨Z2620,(R Z6062 u28 28),Z2620,Z2620⟩,⟨Z3616,Z6765,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3868,Z6900,(R u65 Z25 65)⟩,⟨(R Z938 u27 27),(R (R Z4890 u76 76) u117 117),(R Z7826 u99 99),(R Z938 u27 27)⟩,⟨(R u7 Z1984 7),(R (R Z5586 u93 93) u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6370 u98 98),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨Z287,(R (R Z4176 u84 84) u117 117),(R Z7135 u28 28),Z287⟩,⟨(R u7 Z1137 7),(R Z5038 u117 117),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2207 43),(R (R Z5764 u109 109) u117 117),(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R u62 Z3191 62),Z6520,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4471,Z7516,(R u65 Z422 65)⟩,⟨(R Z1469 u30 30),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),Z5954,(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3447,Z6682,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z716 7),(R Z4744 u76 76),(R (R Z7690 u28 28) u99 99),(R u7 Z716 7)⟩,⟨Z1821,(R (R Z5372 u90 90) u127 127),Z1821,Z1821⟩,⟨Z2652,Z6116,Z2652,Z2652⟩,⟨Z3665,Z6809,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z3962 u56 56) u120 120),(R Z6975 u99 99),(R u1 Z41 1)⟩,⟨Z986,(R Z4921 u90 90),Z986,Z986⟩,⟨Z2030,Z5653,Z2030,Z2030⟩,⟨(R u121 Z2953 121),Z6408,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4240 u117 117),Z7203,(R u7 Z309 7)⟩,⟨(R u71 Z1174 71),(R Z5068 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2254,(R (R (R Z5820 u56 56) u109 109) u120 120),Z2254,Z2254⟩,⟨(R Z3233 u64 64),(R Z6556 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z484,(R (R Z4578 u56 56) u120 120),(R Z7545 u98 98),Z484⟩,⟨(R Z1579 u27 27),(R (R (R Z5232 u56 56) u93 93) u120 120),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨(R u80 Z2489 80),(R Z5992 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3517,Z6714,Z3517,Z3517⟩⟩,⟨⟨(R u80 Z787 80),(R Z4777 u76 76),Z7727,(R u80 Z787 80)⟩,⟨Z1837,(R (R Z5404 u90 90) u117 117),Z1837,Z1837⟩,⟨Z2682,Z6168,Z2682,Z2682⟩,⟨Z3735,Z6834,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4033 u76 76) u117 117),(R Z7016 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4969 u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R Z2082 u120 120),(R (R Z5699 u56 56) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6446,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4303 u56 56) u90 90) u120 120),(R Z7252 u28 28),(R u71 Z328 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R (R Z5112 u56 56) u84 84) u93 93) u120 120),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z5844 u56 56) u120 120),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3333,Z6594,Z3333,Z3333⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),Z4652,Z7586,(R (R Z569 u16 16) u28 28)⟩,⟨Z1643,(R (R Z5288 u109 109) u117 117),Z1643,Z1643⟩,⟨Z2576,Z6024,Z2576,Z2576⟩,⟨Z3568,(R Z6741 u99 99),Z3568,Z3568⟩⟩,⟨⟨(R u1 Z825 1),(R Z4826 u76 76),(R (R Z7753 u28 28) u99 99),(R u1 Z825 1)⟩,⟨Z1885,(R Z5527 u93 93),Z1885,Z1885⟩,⟨Z2723,Z6212,Z2723,Z2723⟩,⟨Z3780,(R Z6861 u98 98),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,Z6888,(R u1 Z13 1)⟩,⟨Z879,(R Z4866 u76 76),(R Z7810 u98 98),Z879⟩,⟨Z1942,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1942,Z1942⟩,⟨Z2825,Z6292,Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4122 u84 84),(R Z7097 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,Z5015,Z1118,Z1118⟩,⟨Z2162,Z5736,Z2162,Z2162⟩,⟨Z3117,(R Z6494 u28 28),Z3117,Z3117⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z4409 u56 56) u93 93) u120 120),Z7392,(R u80 (R u71 Z368 71) 80)⟩,⟨(R u91 Z1388 91),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u62 Z2367 62),Z5878,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3415,(R Z6642 u99 99),Z3415,Z3415⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4722 u56 56) u120 120),Z7627,(R (R Z676 u16 16) u30 30)⟩,⟨Z1726,(R Z5341 u90 90),Z1726,Z1726⟩,⟨Z2629,(R Z6074 u99 99),Z2629,Z2629⟩,⟨Z3632,Z6794,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,Z6916,(R u65 Z29 65)⟩,⟨(R u91 Z954 91),(R (R (R (R Z4898 u56 56) u76 76) u117 117) u120 120),(R Z7830 u99 99),(R u91 Z954 91)⟩,⟨(R u7 Z1992 7),(R (R Z5605 u56 56) u120 120),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),Z6380,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z291,(R Z4182 u84 84),(R Z7153 u99 99),Z291⟩,⟨(R u7 Z1145 7),(R (R Z5044 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2242,(R (R Z5771 u56 56) u120 120),Z2242,Z2242⟩,⟨(R u126 Z3199 126),Z6530,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z436,Z4486,Z7520,Z436⟩,⟨(R u126 Z1541 126),(R Z5197 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2452 u107 107) u127 127),Z5962,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3456,Z6690,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z723 7),(R Z4749 u76 76),(R Z7694 u28 28),(R u7 Z723 7)⟩,⟨Z1825,(R (R Z5378 u90 90) u117 117),Z1825,Z1825⟩,⟨(R Z2662 u99 99),Z6126,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3690,Z6815,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z3980 u76 76) u84 84),Z6980,(R u65 Z62 65)⟩,⟨Z1027,(R Z4929 u109 109),Z1027,Z1027⟩,⟨(R Z2054 u56 56),Z5661,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2957 121),Z6416,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4248,Z7214,(R u7 Z315 7)⟩,⟨Z1187,(R (R Z5072 u84 84) u127 127),Z1187,Z1187⟩,⟨Z2258,(R (R (R Z5825 u56 56) u109 109) u120 120),Z2258,Z2258⟩,⟨(R u126 Z3303 126),(R Z6566 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4624 u109 109),Z7561,(R (R Z490 u76 76) u90 90)⟩,⟨Z1606,(R Z5243 u117 117),Z1606,Z1606⟩,⟨(R Z2501 u110 110),(R Z6000 u98 98),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3524,Z6720,Z3524,Z3524⟩⟩,⟨⟨(R u80 Z799 80),(R (R Z4783 u76 76) u127 127),(R Z7737 u28 28),(R u80 Z799 80)⟩,⟨Z1863,(R (R (R Z5409 u56 56) u90 90) u120 120),Z1863,Z1863⟩,⟨Z2690,Z6182,Z2690,Z2690⟩,⟨Z3741,(R (R Z6841 u28 28) u99 99),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z158,(R (R (R Z4039 u56 56) u76 76) u120 120),Z7022,Z158⟩,⟨Z1082,(R (R Z4975 u93 93) u117 117),Z1082,Z1082⟩,⟨(R u57 (R u43 Z2095 43) 57),(R (R (R Z5706 u56 56) u120 120) u127 127),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨(R u57 Z3019 57),(R Z6456 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4310 u90 90) u127 127),(R Z7267 u98 98),(R u71 Z332 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2308,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2308,Z2308⟩,⟨Z3352,(R (R Z6604 u98 98) u99 99),Z3352,Z3352⟩⟩,⟨⟨Z609,(R (R Z4664 u56 56) u120 120),(R Z7591 u28 28),Z609⟩,⟨Z1650,Z5296,Z1650,Z1650⟩,⟨Z2584,Z6030,Z2584,Z2584⟩,⟨Z3591,Z6746,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4834 u76 76) u117 117),(R Z7759 u28 28),(R u65 Z840 65)⟩,⟨Z1895,(R Z5536 u93 93),Z1895,Z1895⟩,⟨Z2735,Z6224,Z2735,Z2735⟩,⟨Z3787,(R Z6866 u99 99),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3858,Z6892,(R u1 Z17 1)⟩,⟨Z897,(R (R (R Z4879 u76 76) u109 109) u117 117),(R Z7817 u98 98),Z897⟩,⟨Z1966,(R (R Z5576 u93 93) u127 127),Z1966,Z1966⟩,⟨Z2842,Z6356,Z2842,Z2842⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4133 u84 84) u93 93),(R Z7118 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1124,Z5019,Z1124,Z1124⟩,⟨(R (R Z2187 u98 98) u110 110),(R (R Z5744 u56 56) u120 120),(R (R Z2187 u98 98) u110 110),(R (R Z2187 u98 98) u110 110)⟩,⟨Z3121,(R Z6502 u98 98),Z3121,Z3121⟩⟩,⟨⟨(R u1 Z389 1),(R Z4416 u93 93),Z7497,(R u1 Z389 1)⟩,⟨(R u91 Z1392 91),(R Z5176 u84 84),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2404,Z5902,Z2404,Z2404⟩,⟨Z3427,(R Z6652 u99 99),Z3427,Z3427⟩⟩,⟨⟨(R u80 Z680 80),(R (R (R Z4726 u56 56) u120 120) u127 127),Z7641,(R u80 Z680 80)⟩,⟨Z1736,(R Z5352 u90 90),Z1736,Z1736⟩,⟨Z2633,Z6092,Z2633,Z2633⟩,⟨Z3642,(R Z6798 u98 98),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,Z6955,(R u65 Z33 65)⟩,⟨Z971,(R (R Z4905 u84 84) u90 90),Z7842,Z971⟩,⟨(R u7 Z1997 7),(R (R (R Z5629 u56 56) u109 109) u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),Z6392,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z295,(R Z4197 u93 93),Z7163,Z295⟩,⟨(R u71 Z1158 71),(R (R Z5053 u117 117) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2246 43),Z5777,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u126 Z3204 126),(R (R Z6542 u28 28) u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z453,(R Z4523 u109 109),(R Z7526 u28 28),Z453⟩,⟨Z1556,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1556,Z1556⟩,⟨Z2459,Z5976,Z2459,Z2459⟩,⟨Z3500,Z6700,Z3500,Z3500⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4758 u76 76) u84 84),(R (R Z7705 u98 98) u99 99),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1829,(R (R (R Z5393 u90 90) u109 109) u117 117),Z1829,Z1829⟩,⟨Z2666,Z6136,Z2666,Z2666⟩,⟨Z3708,Z6820,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4002 u76 76),Z6991,(R u65 Z67 65)⟩,⟨Z1041,(R Z4942 u90 90),Z1041,Z1041⟩,⟨Z2061,(R Z5680 u109 109),Z2061,Z2061⟩,⟨(R u121 Z2961 121),(R Z6424 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4264 u90 90),Z7224,(R u71 Z319 71)⟩,⟨Z1199,(R (R Z5078 u84 84) u90 90),Z1199,Z1199⟩,⟨Z2279,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z2279,Z2279⟩,⟨Z3319,(R Z6574 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u43 Z500 43),(R (R (R Z4637 u56 56) u109 109) u120 120),Z7566,(R u43 Z500 43)⟩,⟨Z1633,(R Z5260 u109 109),Z1633,Z1633⟩,⟨(R u57 Z2521 57),Z6008,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3545,Z6725,Z3545,Z3545⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R (R Z4795 u76 76) u90 90) u117 117),(R (R Z7743 u28 28) u98 98),(R u80 (R Z806 u76 76) 80)⟩,⟨(R (R Z1867 u98 98) u99 99),(R (R (R Z5415 u56 56) u90 90) u120 120),(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨Z2700,Z6192,Z2700,Z2700⟩,⟨Z3759,(R Z6846 u28 28),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z163,(R Z4052 u84 84),Z7028,Z163⟩,⟨(R Z1101 u30 30),(R (R Z4988 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 Z2117 121),(R Z5713 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 (R u43 Z3030 43) 57),(R Z6466 u99 99),(R u57 (R u43 Z3030 43) 57),(R u57 (R u43 Z3030 43) 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4376 u93 93),(R Z7275 u99 99),(R u7 Z337 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5144 u84 84) u117 117),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2318,(R (R (R Z5857 u56 56) u117 117) u120 120),Z2318,Z2318⟩,⟨Z3372,(R Z6612 u98 98),Z3372,Z3372⟩⟩,⟨⟨Z620,Z4688,(R Z7595 u28 28),Z620⟩,⟨Z1659,(R (R Z5304 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2599,Z6036,Z2599,Z2599⟩,⟨Z3596,Z6753,Z3596,Z3596⟩⟩,⟨⟨(R u65 Z849 65),(R Z4842 u76 76),(R Z7764 u28 28),(R u65 Z849 65)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5540 u93 93),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨Z2744,Z6244,Z2744,Z2744⟩,⟨Z3801,Z6871,Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3862,Z6896,(R u65 Z21 65)⟩,⟨(R Z913 u84 84),(R (R Z4885 u76 76) u117 117),(R Z7822 u99 99),(R Z913 u84 84)⟩,⟨(R (R Z1975 u98 98) u110 110),(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),(R (R Z1975 u98 98) u110 110),(R (R Z1975 u98 98) u110 110)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6362 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z268,(R Z4148 u84 84),(R Z7131 u28 28),Z268⟩,⟨Z1128,(R (R (R Z5033 u56 56) u109 109) u120 120),Z1128,Z1128⟩,⟨(R u43 Z2198 43),(R (R Z5750 u56 56) u120 120),(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6512,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z405 1),Z4452,Z7510,(R u1 Z405 1)⟩,⟨Z1458,(R (R (R Z5184 u56 56) u84 84) u120 120),Z1458,Z1458⟩,⟨Z2415,Z5930,Z2415,Z2415⟩,⟨Z3437,Z6666,Z3437,Z3437⟩⟩,⟨⟨(R u80 Z690 80),(R (R Z4737 u76 76) u93 93),(R Z7669 u99 99),(R u80 Z690 80)⟩,⟨Z1788,(R Z5366 u90 90),Z1788,Z1788⟩,⟨Z2643,Z6102,Z2643,Z2643⟩,⟨Z3649,Z6803,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3885,(R Z6961 u28 28),(R u1 Z37 1)⟩,⟨Z977,(R (R Z4913 u84 84) u109 109),Z7848,Z977⟩,⟨(R u71 Z2018 71),(R (R Z5644 u56 56) u120 120),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2949 121),Z6400,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4223 u109 109),Z7169,(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R Z5060 u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2250 43),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3229,(R Z6550 u28 28),Z3229,Z3229⟩⟩,⟨⟨Z462,(R (R Z4543 u56 56) u120 120),(R (R Z7539 u98 98) u99 99),Z462⟩,⟨Z1569,(R Z5225 u93 93),Z1569,Z1569⟩,⟨(R (R Z2478 u16 16) u64 64),Z5984,(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3506,Z6709,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z746 71),(R Z4771 u76 76),(R Z7715 u99 99),(R u71 Z746 71)⟩,⟨Z1833,(R Z5397 u90 90),Z1833,Z1833⟩,⟨Z2675,Z6152,Z2675,Z2675⟩,⟨Z3716,(R Z6829 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4017 u76 76) u109 109),(R Z6998 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,(R (R Z4948 u90 90) u117 117),Z1049,Z1049⟩,⟨(R Z2077 u120 120),(R (R Z5690 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨Z2965,Z6434,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4283 u90 90) u109 109),(R Z7241 u99 99),(R u71 Z324 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5087 u84 84) u90 90) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2289 u107 107),(R (R Z5837 u109 109) u127 127),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3324,Z6584,Z3324,Z3324⟩⟩,⟨⟨Z548,(R (R Z4645 u109 109) u127 127),(R Z7578 u28 28),Z548⟩,⟨(R u80 Z1638 80),Z5270,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 Z2542 121),Z6016,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3551,Z6736,Z3551,Z3551⟩⟩,⟨⟨Z811,(R (R Z4819 u76 76) u93 93),(R (R Z7749 u28 28) u99 99),Z811⟩,⟨Z1871,(R (R Z5517 u93 93) u117 117),Z1871,Z1871⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6202 u98 98),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3764,(R Z6857 u98 98),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4068 u93 93),Z7040,(R (R Z188 u76 76) u84 84)⟩,⟨Z1106,(R (R Z4999 u56 56) u120 120),Z1106,Z1106⟩,⟨Z2143,(R Z5726 u109 109),Z2143,Z2143⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6476,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4390 u93 93) u109 109),(R Z7325 u99 99),(R u7 Z344 7)⟩,⟨(R Z1312 u28 28),(R Z5150 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2351 62),(R (R Z5866 u56 56) u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3380,(R Z6620 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4700 u56 56) u120 120),(R Z7612 u99 99),(R Z646 u93 93)⟩,⟨(R u1 Z1674 1),(R (R Z5310 u56 56) u120 120),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2611 u98 98),Z6052,(R Z2611 u98 98),(R Z2611 u98 98)⟩,⟨Z3611,Z6758,Z3611,Z3611⟩⟩,⟨⟨(R u65 Z856 65),(R Z4852 u76 76),(R Z7772 u98 98),(R u65 Z856 65)⟩,⟨Z1925,(R (R Z5547 u93 93) u117 117),Z1925,Z1925⟩,⟨(R u62 Z2780 62),Z6260,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3809,Z6878,Z3809,Z3809⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,Z6884,(R u1 Z6 1)⟩,⟨Z869,(R Z4862 u76 76),(R (R Z7801 u98 98) u99 99),Z869⟩,⟨Z1931,(R (R Z5561 u93 93) u109 109),Z1931,Z1931⟩,⟨(R u126 Z2815 126),Z6280,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z194,(R (R Z4112 u56 56) u120 120),Z7082,Z194⟩,⟨Z1114,(R (R Z5009 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2159,Z5733,Z2159,Z2159⟩,⟨(R (R Z3097 u28 28) u64 64),Z6488,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4402 u93 93),Z7339,(R u80 (R u71 Z365 71) 80)⟩,⟨(R u91 Z1375 91),(R (R Z5165 u84 84) u109 109),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u62 Z2362 62),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3388,(R Z6634 u99 99),Z3388,Z3388⟩⟩,⟨⟨Z657,(R Z4708 u127 127),(R Z7617 u99 99),Z657⟩,⟨Z1720,(R (R Z5330 u90 90) u93 93),Z1720,Z1720⟩,⟨Z2623,(R Z6064 u28 28),Z2623,Z2623⟩,⟨Z3618,Z6766,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3873,Z6903,(R u65 Z26 65)⟩,⟨Z940,(R (R (R Z4891 u56 56) u76 76) u120 120),(R Z7827 u99 99),Z940⟩,⟨(R u7 Z1986 7),Z5588,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6374 u99 99),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z288,(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R Z7145 u98 98) u99 99),Z288⟩,⟨(R u7 Z1139 7),(R (R Z5039 u56 56) u120 120),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2209 43),(R (R (R Z5765 u56 56) u109 109) u120 120),(R u43 Z2209 43),(R u43 Z2209 43)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z6522,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4474,Z7517,(R u65 Z424 65)⟩,⟨(R Z1470 u30 30),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2449 u107 107) u109 109),Z5956,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3449,Z6684,Z3449,Z3449⟩⟩,⟨⟨(R u7 Z719 7),(R Z4745 u76 76),(R Z7691 u28 28),(R u7 Z719 7)⟩,⟨Z1822,(R (R Z5374 u90 90) u109 109),Z1822,Z1822⟩,⟨Z2657,Z6118,Z2657,Z2657⟩,⟨Z3666,(R Z6811 u99 99),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3974 u76 76),Z6976,(R u1 Z42 1)⟩,⟨Z989,(R Z4923 u93 93),Z989,Z989⟩,⟨Z2041,(R Z5655 u109 109),Z2041,Z2041⟩,⟨(R u121 Z2954 121),(R Z6410 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4242 u56 56) u120 120),Z7204,(R u7 Z310 7)⟩,⟨(R u71 Z1175 71),(R (R Z5069 u84 84) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2255,(R Z5821 u109 109),Z2255,Z2255⟩,⟨(R Z3234 u64 64),(R Z6558 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4579 u56 56) u120 120),(R Z7547 u99 99),(R (R Z487 u76 76) u90 90)⟩,⟨(R u91 Z1584 91),(R Z5233 u93 93),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u80 Z2498 80),Z5994,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3519,Z6717,Z3519,Z3519⟩⟩,⟨⟨(R u80 Z788 80),(R (R Z4780 u76 76) u117 117),Z7729,(R u80 Z788 80)⟩,⟨Z1838,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1838,Z1838⟩,⟨Z2686,Z6172,Z2686,Z2686⟩,⟨Z3737,Z6835,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4035 u76 76) u117 117),(R Z7017 u99 99),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R (R Z4971 u93 93) u109 109),Z1076,Z1076⟩,⟨Z2083,(R (R (R Z5702 u56 56) u117 117) u120 120),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6448,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4304 u56 56) u90 90) u120 120),(R Z7253 u28 28),(R u71 Z329 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5113 u84 84) u93 93),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2294 u76 76),(R Z5846 u127 127),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3337,Z6596,Z3337,Z3337⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R (R Z4661 u56 56) u120 120),(R Z7588 u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨(R u80 Z1644 80),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2579,Z6026,Z2579,Z2579⟩,⟨Z3569,Z6743,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z827 1),(R Z4827 u76 76),(R Z7754 u28 28),(R u1 Z827 1)⟩,⟨Z1888,(R (R (R Z5529 u56 56) u93 93) u120 120),Z1888,Z1888⟩,⟨Z2729,Z6214,Z2729,Z2729⟩,⟨Z3782,(R Z6862 u98 98),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3839,Z6889,(R u1 Z14 1)⟩,⟨Z882,(R (R Z4867 u76 76) u127 127),(R Z7812 u98 98),Z882⟩,⟨Z1953,(R (R (R Z5569 u56 56) u93 93) u120 120),Z1953,Z1953⟩,⟨Z2836,Z6350,Z2836,Z2836⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4123 u84 84),Z7104,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,Z5016,Z1119,Z1119⟩,⟨Z2166,(R Z5737 u127 127),Z2166,Z2166⟩,⟨Z3118,(R Z6496 u28 28),Z3118,Z3118⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R (R Z4411 u56 56) u93 93) u120 120),Z7490,(R u80 (R u71 Z369 71) 80)⟩,⟨(R u91 Z1389 91),(R (R (R Z5171 u84 84) u109 109) u127 127),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u62 Z2368 62),Z5890,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3420,(R Z6644 u99 99),Z3420,Z3420⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4723 u56 56) u120 120),Z7630,(R Z677 u30 30)⟩,⟨Z1729,(R Z5346 u90 90),Z1729,Z1729⟩,⟨Z2630,(R Z6076 u99 99),Z2630,Z2630⟩,⟨Z3633,Z6795,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,Z6926,(R u65 Z30 65)⟩,⟨(R u91 Z958 91),(R (R (R Z4900 u76 76) u117 117) u127 127),(R Z7831 u99 99),(R u91 Z958 91)⟩,⟨(R u7 Z1993 7),(R Z5607 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2941 57),Z6384,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z292,(R Z4184 u84 84),(R Z7154 u99 99),Z292⟩,⟨(R u7 Z1146 7),(R Z5046 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2243 43),Z5772,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u126 Z3200 126),Z6532,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z440,Z4491,Z7521,Z440⟩,⟨(R u126 Z1542 126),(R Z5198 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z5964,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3458,Z6694,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4750 u76 76) u127 127),(R Z7695 u28 28),(R u7 Z725 7)⟩,⟨Z1826,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1826,Z1826⟩,⟨(R Z2663 u99 99),Z6128,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3691,Z6816,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z3986 u76 76) u90 90),Z6986,(R u65 Z63 65)⟩,⟨Z1030,(R Z4933 u117 117),Z1030,Z1030⟩,⟨(R Z2055 u56 56),Z5665,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2958 121),(R Z6418 u98 98),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4250 u127 127),Z7216,(R u7 Z316 7)⟩,⟨Z1193,(R (R Z5075 u84 84) u90 90),Z1193,Z1193⟩,⟨Z2260,(R (R Z5828 u109 109) u117 117),Z2260,Z2260⟩,⟨(R u126 Z3306 126),(R Z6568 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4627 u109 109),Z7562,(R Z491 u90 90)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5244 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2509 57),(R Z6002 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3528,Z6722,Z3528,Z3528⟩⟩,⟨⟨(R u80 Z800 80),(R (R Z4789 u76 76) u90 90),(R Z7738 u28 28),(R u80 Z800 80)⟩,⟨Z1864,(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),Z1864,Z1864⟩,⟨(R Z2691 u56 56),Z6184,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3754,(R Z6843 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨Z160,(R (R (R Z4040 u56 56) u76 76) u120 120),Z7023,Z160⟩,⟨Z1088,(R (R (R Z4976 u56 56) u93 93) u120 120),Z1088,Z1088⟩,⟨(R u57 (R u43 Z2099 43) 57),(R Z5709 u109 109),(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z2099 43) 57)⟩,⟨(R u57 Z3020 57),Z6460,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4311 u90 90) u127 127),(R Z7268 u98 98),(R u71 Z333 71)⟩,⟨Z1235,(R Z5128 u84 84),Z1235,Z1235⟩,⟨Z2310,(R Z5852 u127 127),Z2310,Z2310⟩,⟨Z3353,(R Z6606 u98 98),Z3353,Z3353⟩⟩,⟨⟨Z612,Z4666,(R Z7592 u28 28),Z612⟩,⟨(R u80 Z1651 80),(R (R Z5300 u56 56) u120 120),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2585,Z6031,Z2585,Z2585⟩,⟨Z3593,Z6748,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4835 u56 56) u76 76) u120 120),(R Z7760 u28 28),(R u65 Z843 65)⟩,⟨Z1897,(R Z5537 u93 93),Z1897,Z1897⟩,⟨Z2738,Z6226,Z2738,Z2738⟩,⟨Z3789,(R Z6867 u99 99),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3859,(R Z6893 u98 98),(R u1 Z18 1)⟩,⟨Z909,(R (R (R (R Z4880 u56 56) u76 76) u109 109) u120 120),(R Z7818 u99 99),Z909⟩,⟨(R (R Z1971 u98 98) u110 110),(R (R Z5577 u93 93) u117 117),(R (R Z1971 u98 98) u110 110),(R (R Z1971 u98 98) u110 110)⟩,⟨(R Z2848 u56 56),Z6358,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4134 u84 84) u93 93),(R Z7128 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1125,(R Z5020 u127 127),Z1125,Z1125⟩,⟨(R (R Z2188 u98 98) u110 110),(R (R (R Z5747 u56 56) u117 117) u120 120),(R (R Z2188 u98 98) u110 110),(R (R Z2188 u98 98) u110 110)⟩,⟨Z3123,(R Z6504 u98 98),Z3123,Z3123⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4418 u93 93) u127 127),Z7499,(R u1 Z392 1)⟩,⟨(R u91 Z1393 91),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u43 Z2407 43),Z5906,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3428,Z6656,Z3428,Z3428⟩⟩,⟨⟨(R u80 Z681 80),(R (R (R Z4727 u56 56) u120 120) u127 127),(R Z7648 u28 28),(R u80 Z681 80)⟩,⟨Z1738,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1738,Z1738⟩,⟨Z2634,Z6094,Z2634,Z2634⟩,⟨Z3644,(R Z6799 u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,Z6956,(R u65 Z34 65)⟩,⟨Z973,(R (R Z4907 u84 84) u93 93),Z7843,Z973⟩,⟨(R u71 Z2007 71),(R (R Z5635 u56 56) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),Z6394,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z296,(R Z4199 u93 93),Z7165,Z296⟩,⟨(R u71 Z1161 71),(R (R Z5054 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2247 43),(R (R Z5780 u56 56) u120 120),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u126 Z3206 126),(R (R Z6544 u28 28) u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z454,(R Z4524 u109 109),(R Z7527 u28 28),Z454⟩,⟨Z1557,(R Z5206 u90 90),Z1557,Z1557⟩,⟨Z2465,Z5978,Z2465,Z2465⟩,⟨Z3501,Z6702,Z3501,Z3501⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R (R Z4765 u56 56) u76 76) u84 84) u120 120),(R Z7708 u98 98),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1830,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),Z1830,Z1830⟩,⟨Z2668,(R Z6138 u98 98),Z2668,Z2668⟩,⟨Z3710,(R Z6821 u98 98),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4003 u76 76),(R (R Z6993 u28 28) u98 98),(R u65 Z69 65)⟩,⟨Z1044,(R (R Z4944 u90 90) u109 109),Z1044,Z1044⟩,⟨Z2067,(R (R Z5683 u109 109) u117 117),Z2067,Z2067⟩,⟨(R u121 Z2962 121),Z6428,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4266 u90 90),Z7227,(R u71 Z320 71)⟩,⟨Z1203,(R (R Z5081 u84 84) u90 90),Z1203,Z1203⟩,⟨Z2280,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2280,Z2280⟩,⟨Z3320,(R Z6576 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R Z514 u27 27),(R (R (R Z4638 u56 56) u109 109) u120 120),(R Z7568 u28 28),(R Z514 u27 27)⟩,⟨Z1634,(R (R Z5265 u56 56) u120 120),Z1634,Z1634⟩,⟨(R u57 Z2522 57),Z6010,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3546,Z6726,Z3546,Z3546⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R (R (R (R Z4796 u56 56) u76 76) u90 90) u120 120),(R (R Z7744 u28 28) u98 98),(R u80 (R Z807 u76 76) 80)⟩,⟨(R (R Z1868 u98 98) u99 99),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R (R Z1868 u98 98) u99 99),(R (R Z1868 u98 98) u99 99)⟩,⟨Z2706,(R Z6194 u28 28),Z2706,Z2706⟩,⟨Z3760,(R Z6847 u28 28),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z164,Z4054,Z7035,Z164⟩,⟨(R Z1102 u30 30),(R Z4990 u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2119 121),(R (R Z5714 u56 56) u120 120),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z6468 u99 99),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4380 u93 93),Z7287,(R u7 Z338 7)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5145 u56 56) u84 84) u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2319,(R (R Z5860 u56 56) u120 120),Z2319,Z2319⟩,⟨Z3373,(R Z6614 u98 98),Z3373,Z3373⟩⟩,⟨⟨Z621,(R Z4690 u127 127),(R Z7596 u28 28),Z621⟩,⟨(R u1 Z1663 1),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2607 u98 98),Z6040,(R Z2607 u98 98),(R Z2607 u98 98)⟩,⟨Z3608,(R Z6754 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4846 u56 56) u76 76) u120 120),(R Z7765 u28 28),(R u65 Z851 65)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5541 u93 93) u127 127),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2745,Z6248,Z2745,Z2745⟩,⟨Z3803,Z6874,Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3863,Z6897,(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4886 u56 56) u76 76) u120 120),(R Z7823 u99 99),(R (R Z914 u84 84) u90 90)⟩,⟨(R (R Z1976 u98 98) u110 110),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R Z1976 u98 98) u110 110),(R (R Z1976 u98 98) u110 110)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z6364 u28 28),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z269,(R Z4170 u84 84),(R Z7132 u28 28),Z269⟩,⟨Z1129,(R Z5034 u109 109),Z1129,Z1129⟩,⟨(R u43 Z2200 43),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6514,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4458 u56 56) u120 120),(R Z7512 u28 28),(R u65 Z415 65)⟩,⟨Z1459,(R (R Z5186 u84 84) u127 127),Z1459,Z1459⟩,⟨Z2417,Z5934,Z2417,Z2417⟩,⟨Z3439,Z6672,Z3439,Z3439⟩⟩,⟨⟨(R u80 Z692 80),(R Z4738 u76 76),(R Z7671 u99 99),(R u80 Z692 80)⟩,⟨Z1818,(R (R Z5369 u90 90) u117 117),Z1818,Z1818⟩,⟨Z2644,Z6104,Z2644,Z2644⟩,⟨Z3651,Z6804,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3886,(R Z6964 u99 99),(R u1 Z38 1)⟩,⟨Z980,(R Z4914 u84 84),Z7852,Z980⟩,⟨(R u71 Z2019 71),(R (R (R Z5647 u56 56) u117 117) u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2950 121),Z6402,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4228,Z7170,(R u7 Z305 7)⟩,⟨(R u71 Z1169 71),(R Z5063 u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2251 43),(R Z5817 u109 109),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3230,(R Z6552 u28 28),Z3230,Z3230⟩⟩,⟨⟨Z464,(R (R Z4544 u56 56) u120 120),(R Z7542 u98 98),Z464⟩,⟨(R Z1574 u27 27),(R (R Z5227 u93 93) u109 109),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R Z2480 u16 16) u64 64),Z5986,(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3508,Z6710,Z3508,Z3508⟩⟩,⟨⟨(R u71 Z748 71),(R Z4772 u76 76),(R Z7716 u99 99),(R u71 Z748 71)⟩,⟨Z1834,(R (R (R Z5400 u56 56) u90 90) u120 120),Z1834,Z1834⟩,⟨Z2676,Z6160,Z2676,Z2676⟩,⟨Z3719,Z6830,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4019 u76 76) u109 109),(R Z6999 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1072 u117 117),(R (R (R Z4949 u56 56) u90 90) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2079 u120 120),Z5691,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6438,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4286 u90 90),Z7244,(R u71 Z325 71)⟩,⟨Z1210,(R (R (R Z5107 u84 84) u93 93) u109 109),Z1210,Z1210⟩,⟨(R (R Z2290 u76 76) u107 107),Z5838,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3325,Z6586,Z3325,Z3325⟩⟩,⟨⟨Z550,(R (R Z4646 u109 109) u127 127),(R Z7581 u99 99),Z550⟩,⟨Z1639,(R Z5273 u117 117),Z1639,Z1639⟩,⟨(R u121 Z2547 121),Z6018,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3563,Z6737,Z3563,Z3563⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4822 u76 76) u93 93) u117 117),(R (R Z7750 u28 28) u99 99),(R u1 Z814 1)⟩,⟨Z1873,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1873,Z1873⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6204 u98 98),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3775,(R Z6858 u98 98),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4074,(R Z7043 u28 28),(R Z189 u76 76)⟩,⟨Z1108,(R Z5004 u109 109),Z1108,Z1108⟩,⟨Z2145,(R Z5727 u109 109),Z2145,Z2145⟩,⟨Z3071,Z6480,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4391 u93 93) u109 109),(R Z7335 u98 98),(R u71 Z361 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5151 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2354 62),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,(R Z6622 u98 98),Z3382,Z3382⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4702,(R Z7613 u99 99),(R (R Z649 u93 93) u109 109)⟩,⟨(R u65 Z1703 65),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2612 u98 98),Z6056,(R Z2612 u98 98),(R Z2612 u98 98)⟩,⟨Z3613,Z6759,Z3613,Z3613⟩⟩,⟨⟨Z859,(R (R Z4855 u76 76) u117 117),Z7787,Z859⟩,⟨Z1926,(R (R (R Z5548 u56 56) u93 93) u120 120),Z1926,Z1926⟩,⟨(R u62 Z2781 62),(R Z6264 u98 98),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3818,Z6879,Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,Z6885,(R u1 Z7 1)⟩,⟨Z875,(R (R Z4864 u76 76) u117 117),(R Z7808 u98 98),Z875⟩,⟨Z1935,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1935,Z1935⟩,⟨(R u126 Z2816 126),Z6284,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4119 u127 127),Z7083,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1115,(R Z5011 u127 127),Z1115,Z1115⟩,⟨Z2160,(R Z5734 u117 117),Z2160,Z2160⟩,⟨Z3115,Z6490,Z3115,Z3115⟩⟩,⟨⟨(R u71 Z366 71),(R Z4404 u93 93),(R Z7357 u28 28),(R u71 Z366 71)⟩,⟨(R u91 Z1378 91),(R (R Z5167 u84 84) u109 109),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u62 Z2364 62),Z5874,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3390,(R Z6636 u99 99),Z3390,Z3390⟩⟩,⟨⟨Z661,(R (R (R Z4711 u56 56) u117 117) u120 120),Z7622,Z661⟩,⟨Z1723,(R (R (R Z5336 u90 90) u93 93) u117 117),Z1723,Z1723⟩,⟨Z2625,Z6066,Z2625,Z2625⟩,⟨Z3619,Z6767,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,Z6905,(R u65 Z27 65)⟩,⟨(R Z942 u27 27),(R (R (R Z4895 u56 56) u76 76) u120 120),(R Z7828 u99 99),(R Z942 u27 27)⟩,⟨(R u7 Z1987 7),(R (R Z5595 u56 56) u120 120),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2938 57),(R Z6376 u99 99),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z289,(R (R (R Z4179 u56 56) u84 84) u120 120),(R Z7148 u98 98),Z289⟩,⟨(R u7 Z1141 7),Z5040,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2210 43),Z5768,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u126 Z3195 126),Z6524,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4475,Z7518,(R u65 Z427 65)⟩,⟨(R Z1471 u30 30),(R (R Z5194 u90 90) u93 93),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z5958,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3451,Z6686,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4747 u76 76) u117 117),(R Z7692 u28 28),(R u7 Z720 7)⟩,⟨Z1823,(R Z5375 u90 90),Z1823,Z1823⟩,⟨(R Z2660 u99 99),Z6120,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3668,Z6813,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3975 u76 76),Z6977,(R u1 Z44 1)⟩,⟨(R Z996 u28 28),Z4926,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2052,Z5656,Z2052,Z2052⟩,⟨(R u121 Z2955 121),(R Z6412 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z311 7),(R (R Z4243 u56 56) u120 120),(R Z7205 u28 28),(R u7 Z311 7)⟩,⟨Z1182,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1182,Z1182⟩,⟨Z2256,(R (R Z5822 u109 109) u127 127),Z2256,Z2256⟩,⟨(R Z3235 u64 64),(R Z6560 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4580 u56 56) u120 120),(R Z7550 u99 99),(R Z488 u76 76)⟩,⟨(R u91 Z1585 91),(R (R Z5234 u93 93) u127 127),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u80 Z2499 80),Z5996,(R u80 Z2499 80),(R u80 Z2499 80)⟩,⟨Z3521,Z6718,Z3521,Z3521⟩⟩,⟨⟨(R u80 Z794 80),(R (R (R Z4781 u56 56) u76 76) u120 120),Z7732,(R u80 Z794 80)⟩,⟨Z1861,(R Z5406 u90 90),Z1861,Z1861⟩,⟨(R Z2687 u56 56),Z6178,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3738,Z6837,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4036 u76 76) u117 117),(R Z7018 u99 99),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,(R Z4972 u93 93),Z1077,Z1077⟩,⟨(R u57 (R u43 Z2086 43) 57),(R (R Z5704 u117 117) u127 127),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6450,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4306 u90 90),(R Z7254 u28 28),(R u71 Z330 71)⟩,⟨(R Z1232 u120 120),(R (R (R Z5114 u84 84) u93 93) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2299,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2299,Z2299⟩,⟨Z3341,Z6600,Z3341,Z3341⟩⟩,⟨⟨Z599,(R (R Z4662 u56 56) u120 120),(R (R Z7589 u28 28) u98 98),Z599⟩,⟨(R u80 Z1646 80),Z5292,(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2581,Z6028,Z2581,Z2581⟩,⟨Z3570,Z6744,Z3570,Z3570⟩⟩,⟨⟨(R u1 Z828 1),(R Z4828 u76 76),(R Z7755 u28 28),(R u1 Z828 1)⟩,⟨Z1893,(R (R Z5534 u93 93) u109 109),Z1893,Z1893⟩,⟨Z2731,Z6216,Z2731,Z2731⟩,⟨Z3783,(R Z6864 u99 99),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3841,Z6890,(R u1 Z15 1)⟩,⟨Z884,(R (R Z4876 u76 76) u109 109),(R Z7813 u98 98),Z884⟩,⟨Z1954,(R Z5572 u93 93),Z1954,Z1954⟩,⟨Z2837,Z6352,Z2837,Z2837⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4124 u84 84),Z7107,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,(R Z5017 u117 117),Z1121,Z1121⟩,⟨(R (R Z2183 u98 98) u110 110),(R (R Z5740 u56 56) u120 120),(R (R Z2183 u98 98) u110 110),(R (R Z2183 u98 98) u110 110)⟩,⟨Z3119,Z6498,Z3119,Z3119⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z4412 u56 56) u93 93) u120 120),(R Z7491 u28 28),(R u71 Z370 71)⟩,⟨(R u91 Z1390 91),(R Z5172 u84 84),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2401,Z5898,Z2401,Z2401⟩,⟨Z3422,(R Z6646 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R (R Z4724 u56 56) u120 120),Z7631,(R (R Z678 u16 16) u30 30)⟩,⟨Z1734,(R (R Z5348 u90 90) u117 117),Z1734,Z1734⟩,⟨Z2631,Z6080,Z2631,Z2631⟩,⟨Z3635,(R Z6796 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,Z6948,(R u65 Z31 65)⟩,⟨(R u91 Z961 91),(R (R (R Z4901 u56 56) u76 76) u120 120),Z7834,(R u91 Z961 91)⟩,⟨(R u7 Z1995 7),(R (R Z5614 u56 56) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2943 57),Z6386,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z293,(R (R Z4186 u84 84) u127 127),(R Z7155 u99 99),Z293⟩,⟨(R u7 Z1148 7),(R (R Z5048 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2244 43),(R Z5773 u127 127),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u126 Z3201 126),(R Z6536 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z443,(R (R Z4502 u56 56) u120 120),(R (R Z7523 u28 28) u98 98),Z443⟩,⟨(R u126 Z1546 126),(R Z5201 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2454,Z5968,Z2454,Z2454⟩,⟨Z3491,Z6695,Z3491,Z3491⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4751 u76 76) u84 84),(R Z7696 u28 28),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1827,(R Z5380 u90 90),Z1827,Z1827⟩,⟨(R Z2664 u99 99),(R Z6130 u28 28),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3696,Z6817,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3994 u76 76) u93 93),Z6988,(R u65 Z64 65)⟩,⟨Z1032,(R Z4939 u90 90),Z1032,Z1032⟩,⟨Z2057,(R (R Z5669 u56 56) u120 120),Z2057,Z2057⟩,⟨(R u121 Z2959 121),(R Z6420 u98 98),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4251 u127 127),(R Z7217 u28 28),(R u7 Z317 7)⟩,⟨Z1194,(R (R Z5076 u84 84) u90 90),Z1194,Z1194⟩,⟨Z2261,(R (R (R Z5829 u56 56) u109 109) u120 120),Z2261,Z2261⟩,⟨Z3317,(R Z6570 u98 98),Z3317,Z3317⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4635 u109 109) u117 117),Z7563,(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5255 u56 56) u120 120),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),(R Z6004 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3531,(R Z6723 u98 98),Z3531,Z3531⟩⟩,⟨⟨(R u80 Z804 80),(R (R (R Z4791 u76 76) u90 90) u109 109),(R (R (R Z7741 u28 28) u98 98) u99 99),(R u80 Z804 80)⟩,⟨(R (R Z1865 u98 98) u99 99),(R (R Z5413 u90 90) u117 117),(R (R Z1865 u98 98) u99 99),(R (R Z1865 u98 98) u99 99)⟩,⟨Z2694,Z6188,Z2694,Z2694⟩,⟨Z3756,(R Z6844 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z161,(R Z4042 u76 76),Z7024,Z161⟩,⟨(R Z1098 u30 30),(R (R Z4978 u93 93) u127 127),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u57 Z2100 57),Z5710,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 (R u43 Z3021 43) 57),(R Z6462 u98 98),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩⟩,⟨⟨Z334,(R (R Z4312 u90 90) u127 127),(R Z7273 u99 99),Z334⟩,⟨(R u57 Z1242 57),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2313,(R (R Z5854 u56 56) u120 120),Z2313,Z2313⟩,⟨Z3357,(R Z6608 u98 98),Z3357,Z3357⟩⟩,⟨⟨Z615,(R (R Z4683 u56 56) u120 120),(R Z7593 u28 28),Z615⟩,⟨(R u80 Z1652 80),Z5301,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨Z2586,Z6032,Z2586,Z2586⟩,⟨Z3594,Z6750,Z3594,Z3594⟩⟩,⟨⟨(R u65 Z845 65),(R Z4839 u76 76),(R Z7761 u28 28),(R u65 Z845 65)⟩,⟨Z1898,(R (R Z5538 u93 93) u117 117),Z1898,Z1898⟩,⟨Z2740,Z6232,Z2740,Z2740⟩,⟨Z3799,(R Z6868 u99 99),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3860,(R Z6894 u99 99),(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4881 u76 76) u109 109),(R Z7819 u99 99),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1972 u98 98) u110 110),(R (R (R Z5578 u56 56) u93 93) u120 120),(R (R Z1972 u98 98) u110 110),(R (R Z1972 u98 98) u110 110)⟩,⟨(R Z2849 u56 56),Z6359,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z247,(R (R Z4136 u84 84) u93 93),(R (R Z7129 u28 28) u98 98),Z247⟩,⟨Z1126,(R Z5030 u109 109),Z1126,Z1126⟩,⟨(R u43 Z2194 43),(R Z5748 u117 117),(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3124,(R Z6506 u99 99),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4420 u93 93) u127 127),Z7501,(R u1 Z398 1)⟩,⟨(R u91 Z1427 91),(R Z5181 u84 84),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2411,Z5918,Z2411,Z2411⟩,⟨Z3433,Z6660,Z3433,Z3433⟩⟩,⟨⟨Z683,(R Z4730 u127 127),(R (R Z7660 u98 98) u99 99),Z683⟩,⟨(R u43 Z1773 43),(R Z5363 u90 90),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨Z2635,Z6098,Z2635,Z2635⟩,⟨Z3645,Z6801,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,Z3882,Z6957,Z35⟩,⟨Z974,(R Z4910 u84 84),Z7844,Z974⟩,⟨(R u71 Z2012 71),Z5638,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2947 57),Z6397,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z297,(R Z4200 u93 93),Z7167,Z297⟩,⟨(R u71 Z1163 71),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2248 43),(R (R (R Z5783 u56 56) u117 117) u120 120),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u126 Z3208 126),(R Z6546 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z456,Z4528,(R Z7528 u28 28),Z456⟩,⟨Z1563,(R (R Z5207 u90 90) u127 127),Z1563,Z1563⟩,⟨(R Z2475 u64 64),Z5980,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3503,Z6705,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4766 u76 76) u84 84),(R Z7713 u99 99),(R u71 Z742 71)⟩,⟨Z1831,(R (R Z5395 u90 90) u109 109),Z1831,Z1831⟩,⟨Z2670,(R Z6144 u99 99),Z2670,Z2670⟩,⟨Z3713,(R Z6822 u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),(R Z4008 u76 76),(R Z6995 u28 28),(R Z87 u98 98)⟩,⟨Z1046,(R Z4945 u90 90),Z1046,Z1046⟩,⟨Z2069,(R (R (R Z5684 u56 56) u109 109) u120 120),Z2069,Z2069⟩,⟨(R u121 Z2963 121),Z6430,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4274 u90 90),Z7237,(R u71 Z321 71)⟩,⟨(R Z1205 u56 56),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2282,(R (R (R Z5835 u56 56) u109 109) u120 120),Z2282,Z2282⟩,⟨Z3321,Z6580,Z3321,Z3321⟩⟩,⟨⟨(R u91 Z531 91),(R (R (R Z4639 u56 56) u109 109) u120 120),(R Z7571 u99 99),(R u91 Z531 91)⟩,⟨(R u80 Z1635 80),Z5266,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u121 Z2535 121),Z6012,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3547,Z6734,Z3547,Z3547⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z4797 u76 76) u90 90),(R (R Z7745 u28 28) u98 98),(R u80 (R Z809 u76 76) 80)⟩,⟨(R Z1869 u99 99),(R Z5510 u93 93),(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R Z2713 u120 120),(R Z6196 u28 28),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3762,Z6852,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z165,(R Z4058 u90 90),Z7036,Z165⟩,⟨Z1103,Z4991,Z1103,Z1103⟩,⟨(R (R Z2131 u107 107) u109 109),(R Z5716 u127 127),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R u121 Z3046 121),Z6470,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4382 u93 93),Z7309,(R u7 Z340 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5146 u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2320,(R (R (R Z5861 u56 56) u120 120) u127 127),Z2320,Z2320⟩,⟨Z3375,(R Z6616 u98 98),Z3375,Z3375⟩⟩,⟨⟨Z623,(R Z4692 u127 127),(R (R Z7605 u98 98) u99 99),Z623⟩,⟨(R u1 Z1666 1),(R Z5308 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2608,Z6048,Z2608,Z2608⟩,⟨Z3609,(R Z6756 u98 98),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z853 65),(R Z4847 u76 76),(R Z7766 u28 28),(R u65 Z853 65)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5543 u93 93) u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨Z2772,Z6252,Z2772,Z2772⟩,⟨Z3805,Z6875,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3864,Z6898,(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4887 u76 76),(R Z7824 u99 99),(R (R Z916 u84 84) u90 90)⟩,⟨Z1977,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1977,Z1977⟩,⟨(R (R Z2874 u117 117) u120 120),Z6366,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z270,(R Z4171 u84 84),(R Z7133 u28 28),Z270⟩,⟨(R u7 Z1132 7),(R (R Z5035 u109 109) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2204 43),(R Z5752 u127 127),(R u43 Z2204 43),(R u43 Z2204 43)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6516,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4459 u56 56) u120 120),Z7513,(R u65 Z418 65)⟩,⟨Z1461,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z1461,Z1461⟩,⟨(R u43 Z2420 43),Z5942,(R u43 Z2420 43),(R u43 Z2420 43)⟩,⟨Z3443,Z6674,Z3443,Z3443⟩⟩,⟨⟨(R Z703 u110 110),(R Z4739 u76 76),(R Z7672 u99 99),(R Z703 u110 110)⟩,⟨Z1819,(R (R (R Z5370 u56 56) u90 90) u120 120),Z1819,Z1819⟩,⟨Z2646,Z6108,Z2646,Z2646⟩,⟨Z3661,Z6807,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3895 u76 76),Z6965,(R u1 Z39 1)⟩,⟨Z982,(R (R (R Z4918 u56 56) u84 84) u120 120),Z982,Z982⟩,⟨(R u71 Z2023 71),(R (R Z5650 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z2951 121),Z6404,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4230,Z7176,(R u7 Z306 7)⟩,⟨(R u71 Z1171 71),(R (R Z5065 u84 84) u109 109),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2252 43),(R Z5818 u109 109),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3231,(R Z6554 u28 28),Z3231,Z3231⟩⟩,⟨⟨Z465,(R Z4559 u109 109),(R Z7543 u98 98),Z465⟩,⟨Z1577,(R Z5229 u93 93),Z1577,Z1577⟩,⟨Z2485,Z5988,Z2485,Z2485⟩,⟨Z3509,Z6712,Z3509,Z3509⟩⟩,⟨⟨(R u71 Z749 71),(R Z4773 u76 76),Z7723,(R u71 Z749 71)⟩,⟨Z1835,(R Z5401 u90 90),Z1835,Z1835⟩,⟨Z2680,Z6162,Z2680,Z2680⟩,⟨Z3722,(R Z6831 u98 98),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4020 u76 76) u109 109),(R (R Z7009 u98 98) u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4950 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R Z2080 u120 120),(R Z5692 u127 127),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6440,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4291 u90 90),Z7245,(R u71 Z326 71)⟩,⟨Z1222,(R (R Z5110 u84 84) u93 93),Z1222,Z1222⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z5840 u56 56) u120 120),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3326,Z6589,Z3326,Z3326⟩⟩,⟨⟨Z555,(R (R Z4647 u109 109) u127 127),Z7583,Z555⟩,⟨(R u80 Z1640 80),(R (R Z5274 u56 56) u120 120),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2548 121),Z6020,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3564,(R Z6738 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R (R Z4823 u56 56) u76 76) u93 93) u120 120),(R (R Z7751 u28 28) u99 99),(R u1 Z817 1)⟩,⟨Z1876,(R Z5521 u93 93),Z1876,Z1876⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6206 u99 99),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3776,(R Z6859 u98 98),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4082,(R Z7046 u99 99),(R Z190 u84 84)⟩,⟨Z1109,Z5005,Z1109,Z1109⟩,⟨Z2147,(R (R Z5728 u109 109) u117 117),Z2147,Z2147⟩,⟨(R Z3092 u64 64),Z6482,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z4392 u93 93) u109 109),(R Z7336 u99 99),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u91 Z1369 91),(R (R (R Z5154 u56 56) u84 84) u120 120),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u62 Z2356 62),(R Z5868 u127 127),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3384,(R Z6626 u98 98),Z3384,Z3384⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4704,(R Z7614 u99 99),(R (R Z650 u93 93) u109 109)⟩,⟨(R u65 Z1704 65),(R Z5312 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6058,Z2613,Z2613⟩,⟨Z3614,Z6760,Z3614,Z3614⟩⟩,⟨⟨Z864,(R (R (R Z4856 u56 56) u76 76) u120 120),(R (R Z7798 u98 98) u99 99),Z864⟩,⟨Z1927,(R (R Z5550 u93 93) u127 127),Z1927,Z1927⟩,⟨(R u62 Z2789 62),(R Z6268 u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3821,Z6880,Z3821,Z3821⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38562 ok38562)
