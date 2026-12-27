import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s29255 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035911486239457304) (lf 8781695136252470034526) (lf 90117)) (node (lf 10846928735012479320070) (lf 1035913683047972892) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6510207053) (lf 102260219150394) (lf 6510207053) (lf 6510207053)) (node (lf 206716307144808) (lf 8191120057635816423436) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 221195) (lf 5100699659) (lf 221195) (lf 221195)) (node (lf 12819226795) (lf 622664) (lf 12819226795) (lf 12819226795)) (node (lf 105784551419033653416149022) (lf 1144037459110920264) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3514795) (lf 8560181045397803286550) (lf 3514795) (lf 3514795))) (node (node (lf 1812127763) (lf 119852807913483) (lf 1812127763) (lf 1812127763)) (node (lf 1564735) (lf 1026915279751970860) (lf 1564735) (lf 1564735)) (node (lf 135805726957799) (lf 1103509462390210586) (lf 135805726957799) (lf 135805726957799)) (node (lf 3391797) (lf 122060286967840) (lf 3391797) (lf 3391797))) (node (node (lf 1279039888305635340) (lf 1026904284635758616) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 15302435010) (lf 864793387331960886) (lf 15302435010) (lf 15302435010)) (node (lf 17114718415) (lf 7231889363602151653384) (lf 17114718415) (lf 17114718415)) (node (lf 3277151) (lf 8560172049193664806954) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1138823) (lf 1026906483658555403) (lf 1138823) (lf 1138823)) (node (lf 12550774955) (lf 119858310889516) (lf 12550774955) (lf 12550774955)) (node (lf 6107586627) (lf 9372062984415078187066) (lf 6107586627) (lf 6107586627)) (node (lf 1040507) (lf 8191210129628363997196) (lf 1040507) (lf 1040507))) (node (node (lf 95118293049477) (lf 123151745204235) (lf 95118293049477) (lf 95118293049477)) (node (lf 105564995944592) (lf 14630469716) (lf 105564995944592) (lf 105564995944592)) (node (lf 193520556818464) (lf 1026943867054456908) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244303) (lf 7453232287984164061210) (lf 3244303) (lf 3244303))) (node (node (lf 10182981046451145162756) (lf 1117012563684425818) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 140200551866527) (lf 125351036895284) (lf 140200551866527) (lf 140200551866527)) (node (lf 66527500755045) (lf 101166881923120) (lf 66527500755045) (lf 66527500755045)) (node (lf 3277119) (lf 909828290805055524) (lf 3277119) (lf 3277119))) (node (node (lf 6375596059) (lf 139648446742556) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 1026926274868150326) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 958547) (lf 8560172030501967134728) (lf 958547) (lf 958547)) (node (lf 3441009) (lf 8191264192615101841456) (lf 3441009) (lf 3441009)))) (node (node (node (lf 106501) (lf 704523) (lf 106501) (lf 106501)) (node (lf 11068532859376786243596) (lf 16643981364) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16644776088) (lf 8412697187890150195264) (lf 16644776088) (lf 16644776088)) (node (lf 14093884496544902529118) (lf 8781650055176219508748) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 1187975) (lf 105558888153099) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578646) (lf 136354475212896) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15369789635) (lf 1117018059967332436) (lf 15369789635) (lf 15369789635)) (node (lf 3293467) (lf 972888580521803802) (lf 3293467) (lf 3293467))) (node (node (lf 119307280507017) (lf 8412417942723020161048) (lf 119307280507017) (lf 119307280507017)) (node (lf 869299194305118384) (lf 1144019866924613684) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040960171) (lf 118760544362566) (lf 16040960171) (lf 16040960171)) (node (lf 3293511) (lf 855785095410728998) (lf 3293511) (lf 3293511))) (node (node (lf 87046201075363972785569808) (lf 85767007682588) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 12101532526851584983048) (lf 123151745450038) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 2023651) (lf 6051225687487578062860) (lf 2023651) (lf 2023651)) (node (lf 3375485) (lf 999910180299456586) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1122439) (lf 94567328743468) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 12482936890) (lf 1433647) (lf 1433647)) (node (lf 999920078253867162) (lf 123151745450056) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 17249067233) (lf 7305658333195195957270) (lf 17249067233) (lf 17249067233))) (node (node (lf 2214731789) (lf 139647037456456) (lf 2214731789) (lf 2214731789)) (node (lf 105016045559963) (lf 94563637575724) (lf 105016045559963) (lf 105016045559963)) (node (lf 128108474179749) (lf 16443179131) (lf 128108474179749) (lf 128108474179749)) (node (lf 3162411) (lf 104465953177632) (lf 3162411) (lf 3162411))) (node (node (lf 102815008792731) (lf 1035911484024455192) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161600707) (lf 125351037141044) (lf 14161600707) (lf 14161600707)) (node (lf 7315693613) (lf 693629111553441800) (lf 7315693613) (lf 7315693613)) (node (lf 3391829) (lf 8191246172719034187814) (lf 3391829) (lf 3391829))) (node (node (lf 15235113123) (lf 9150449837458353291292) (lf 15235113123) (lf 15235113123)) (node (lf 1695823) (lf 1144050653250650166) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 882782497342226444) (lf 8121147479) (lf 8121147479)) (node (lf 702645114081869848) (lf 1044953873557291070) (lf 702645114081869848) (lf 702645114081869848))))) (node (node (node (node (lf 548871) (lf 774704907143184412) (lf 548871) (lf 548871)) (node (lf 1035923583015338118) (lf 8412724189696705167388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 794703) (lf 981886979388637242) (lf 794703) (lf 794703)) (node (lf 136905775456473) (lf 7453277316283856453644) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1269899) (lf 5771788299) (lf 1269899) (lf 1269899)) (node (lf 16040583343) (lf 15033172040) (lf 16040583343) (lf 16040583343)) (node (lf 140202833862863) (lf 123151745450060) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211529) (lf 765696601867157530) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 125351037141003) (lf 14161207443) (lf 14161207443)) (node (lf 35738356211743) (lf 1026915279752036396) (lf 35738356211743) (lf 35738356211743)) (node (lf 135805324288167) (lf 909817292534661156) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522869) (lf 828753601907441700) (lf 3522869) (lf 3522869))) (node (node (lf 120956816408716) (lf 94568469331996) (lf 120956816408716) (lf 120956816408716)) (node (lf 125357547602052) (lf 102260353220662) (lf 125357547602052) (lf 125357547602052)) (node (lf 1144045712428351662) (lf 7305703361494888349704) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3514795) (lf 999917875941326890) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 11543085067) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 139649520484396) (lf 1417261) (lf 1417261)) (node (lf 5704933445) (lf 1144019866924679232) (lf 5704933445) (lf 5704933445)) (node (lf 208915397509228) (lf 8191237151226128269324) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 774704907479523466) (lf 864793387331960843) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 3557187619) (lf 16643981396) (lf 3557187619) (lf 3557187619)) (node (lf 123709958095064) (lf 1117018059967332428) (lf 123709958095064) (lf 123709958095064)) (node (lf 3178773) (lf 7305676349792728727578) (lf 3178773) (lf 3178773))) (node (node (lf 84023517438318590189256710) (lf 1117015862219309152) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9371810785588751483038) (lf 102259682132020) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 8121032805) (lf 108864000188486) (lf 8121032805) (lf 8121032805)) (node (lf 3440961) (lf 7305793448880598712356) (lf 3440961) (lf 3440961))) (node (node (lf 10671579287) (lf 774704902915325980) (lf 10671579287) (lf 10671579287)) (node (lf 126457663250566) (lf 5637734454) (lf 126457663250566) (lf 126457663250566)) (node (lf 974899) (lf 8560181037701221892104) (lf 974899) (lf 974899)) (node (lf 3391859) (lf 891817192172601406) (lf 3391859) (lf 3391859)))) (node (node (node (lf 565253) (lf 15435874315) (lf 565253) (lf 565253)) (node (lf 95119232770189) (lf 589878) (lf 95119232770189) (lf 95119232770189)) (node (lf 12765696389844703002650) (lf 9371981922920320254016) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141304358887647) (lf 7453178242589612261398) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1302667) (lf 1026926274868150283) (lf 1302667) (lf 1302667)) (node (lf 16644571321) (lf 139653278580836) (lf 16644571321) (lf 16644571321)) (node (lf 15504007331) (lf 1026940568519524438) (lf 15504007331) (lf 15504007331)) (node (lf 3244321) (lf 891802890870751264) (lf 3244321) (lf 3244321))) (node (node (lf 118757524684936) (lf 10201137176) (lf 118757524684936) (lf 118757524684936)) (node (lf 1153027620096901296) (lf 119852807815220) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040681643) (lf 1103509466953613406) (lf 16040681643) (lf 16040681643)) (node (lf 3195211) (lf 118759605190694) (lf 3195211) (lf 3195211))) (node (node (lf 2886000675) (lf 1026906483658768412) (lf 2886000675) (lf 2886000675)) (node (lf 12175202411205714526218) (lf 139646433132598) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1859763) (lf 828747003226963980) (lf 1859763) (lf 1859763)) (node (lf 3473789) (lf 130856380727406) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1122313) (lf 94567328825388) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 136351925076026) (lf 7449485359) (lf 7449485359)) (node (lf 14832853149) (lf 119852807929928) (lf 14832853149) (lf 14832853149)) (node (lf 17248821441) (lf 7305703369191469744150) (lf 17248821441) (lf 17248821441))) (node (node (lf 3288473609) (lf 5771984907) (lf 3288473609) (lf 3288473609)) (node (lf 102816351084699) (lf 1116987273641377836) (lf 102816351084699) (lf 102816351084699)) (node (lf 9003074083391570215076) (lf 909801899774525448) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309867) (lf 14497021984) (lf 3309867) (lf 3309867))) (node (node (lf 120409073885339) (lf 1026904284635512856) (lf 120409073885339) (lf 120409073885339)) (node (lf 1613893) (lf 119852807929908) (lf 1613893) (lf 1613893)) (node (lf 15906676909) (lf 747672307484590088) (lf 15906676909) (lf 15906676909)) (node (lf 3539285) (lf 8781559997477323096102) (lf 3539285) (lf 3539285))) (node (node (lf 55528894341157) (lf 85767678918684) (lf 55528894341157) (lf 55528894341157)) (node (lf 909391) (lf 864793388808405050) (lf 909391) (lf 909391)) (node (lf 8523800631) (lf 1071933684510359564) (lf 8523800631) (lf 8523800631)) (node (lf 837753097467133963) (lf 972888583340376132) (lf 837753097467133963) (lf 837753097467133963))))) (node (node (node (node (lf 548883) (lf 85766739034123) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 9371972895929856196636) (lf 1400875) (lf 1400875)) (node (lf 794697) (lf 1026922976333447226) (lf 794697) (lf 794697)) (node (lf 141303956185273) (lf 855785093665898508) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 42334217805837) (lf 126452897726516) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477585) (lf 17046683720) (lf 4362477585) (lf 4362477585)) (node (lf 1144037465621479630) (lf 139646433132620) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3178765) (lf 891797393312579610) (lf 3178765) (lf 3178765))) (node (node (lf 3557007379) (lf 139646433132555) (lf 3557007379) (lf 3557007379)) (node (lf 96111964126363120197550110) (lf 8412697176895033917484) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 9076870068535266394310) (lf 134702523793446) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3522871) (lf 8560054952304818077732) (lf 3522871) (lf 3522871))) (node (node (lf 120958896808076) (lf 10469572636) (lf 120958896808076) (lf 120958896808076)) (node (lf 56629748359235) (lf 1035930175722176566) (lf 56629748359235) (lf 56629748359235)) (node (lf 909417) (lf 891813890416492552) (lf 909417) (lf 909417)) (node (lf 3457381) (lf 7453340386469849055280) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1597587) (lf 1138742) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 589876) (lf 24741897609229) (lf 24741897609229)) (node (lf 47834326425623) (lf 1144019866924712000) (lf 47834326425623) (lf 47834326425623)) (node (lf 2007277) (lf 8191246158425383026700) (lf 2007277) (lf 2007277))) (node (node (lf 385041) (lf 102260219002891) (lf 385041) (lf 385041)) (node (lf 102266595197074) (lf 16643981398) (lf 102266595197074) (lf 102266595197074)) (node (lf 140752589652184) (lf 136347495612500) (lf 140752589652184) (lf 140752589652184)) (node (lf 3211543) (lf 7453277323980437848090) (lf 3211543) (lf 3211543))) (node (node (lf 86871620378758) (lf 1144050653854679160) (lf 86871620378758) (lf 86871620378758)) (node (lf 35738356162593) (lf 1035930175722176564) (lf 35738356162593) (lf 35738356162593)) (node (lf 136904835916005) (lf 14497022075) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457347) (lf 7453376408669798318116) (lf 3457347) (lf 3457347))) (node (node (lf 14966579351) (lf 9150359765465805717532) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 5637767222) (lf 40136939708425) (lf 40136939708425)) (node (lf 811091) (lf 5682272791614206427148) (lf 811091) (lf 811091)) (node (lf 3408249) (lf 1071961177267748926) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074117765) (lf 16644137080) (lf 11074117765) (lf 11074117765)) (node (lf 103915460010125) (lf 15033172022) (lf 103915460010125) (lf 103915460010125)) (node (lf 122610379350219) (lf 119852807848008) (lf 122610379350219) (lf 122610379350219)) (node (lf 140204310257855) (lf 891795194289324054) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1433735) (lf 9328754760) (lf 1433735) (lf 1433735)) (node (lf 34638576050203) (lf 94562832252972) (lf 34638576050203) (lf 34638576050203)) (node (lf 59930162520101) (lf 1144039658134208598) (lf 59930162520101) (lf 59930162520101)) (node (lf 3195173) (lf 909818389160312864) (lf 3195173) (lf 3195173))) (node (node (lf 32437673631771) (lf 119856968712216) (lf 32437673631771) (lf 32437673631771)) (node (lf 6644342851) (lf 136347495497780) (lf 6644342851) (lf 6644342851)) (node (lf 130857723052202) (lf 7305541231908302716936) (lf 130857723052202) (lf 130857723052202)) (node (lf 3490125) (lf 7305766428382346068006) (lf 3490125) (lf 3490125))) (node (node (lf 11208532131) (lf 7084387479601361141788) (lf 11208532131) (lf 11208532131)) (node (lf 981897982089117834) (lf 136347495612470) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 958565) (lf 7453178237092054122508) (lf 958565) (lf 958565)) (node (lf 3383707) (lf 972885284402790462) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205143287027277830) (lf 1026915279751708683) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 4228243495) (lf 12885590080) (lf 4228243495) (lf 4228243495)) (node (lf 53332690034775) (lf 139646433149000) (lf 53332690034775) (lf 53332690034775)) (node (lf 3195139) (lf 882806692101259286) (lf 3195139) (lf 3195139))) (node (node (lf 9731940489) (lf 123151745384459) (lf 9731940489) (lf 9731940489)) (node (lf 846779546229620890) (lf 9150449846254446313516) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 61029942616103) (lf 101165137092630) (lf 61029942616103) (lf 61029942616103)) (node (lf 3457325) (lf 118760006991904) (lf 3457325) (lf 3457325))) (node (node (lf 8043618172539944263818) (lf 83567984574488) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 55530505150531) (lf 1026940568519524404) (lf 55530505150531) (lf 55530505150531)) (node (lf 8523735119) (lf 909801896485847048) (lf 8523735119) (lf 8523735119)) (node (lf 3490135) (lf 828759099868315690) (lf 3490135) (lf 3490135))) (node (node (lf 125905692565667) (lf 1035913683047874588) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731143) (lf 102259682246714) (lf 7449731143) (lf 7449731143)) (node (lf 17114800375) (lf 8560027917512914272268) (lf 17114800375) (lf 17114800375)) (node (lf 83567984181259) (lf 8781695121958818873412) (lf 83567984181259) (lf 83567984181259))))) (node (node (node (node (lf 1138821) (lf 85767544340491) (lf 1138821) (lf 1138821)) (node (lf 10994520702001000833034) (lf 105564659515436) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 6107603027) (lf 9371927876426256826426) (lf 6107603027) (lf 6107603027)) (node (lf 9445854497302812360888) (lf 1044936278015803404) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 81000834017453136398098442) (lf 9060286518) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 864788446912544912) (lf 15301640268) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1144037465621381278) (lf 1008926169741606988) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3293453) (lf 6493992588950267789338) (lf 3293453) (lf 3293453))) (node (node (lf 5704687641) (lf 125351037157387) (lf 5704687641) (lf 5704687641)) (node (lf 140200686117051) (lf 105557411676212) (lf 140200686117051) (lf 140200686117051)) (node (lf 9076870068535266164902) (lf 118758396878886) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3473723) (lf 972874287541518372) (lf 3473723) (lf 3473723))) (node (node (lf 4228128799) (lf 123155772080156) (lf 4228128799) (lf 4228128799)) (node (lf 56630151012419) (lf 105558217064502) (lf 56630151012419) (lf 56630151012419)) (node (lf 7315726385) (lf 7231979435594699227144) (lf 7315726385) (lf 7315726385)) (node (lf 3211631) (lf 7453376415266868084784) (lf 3211631) (lf 3211631)))) (node (node (node (lf 872488965) (lf 1105992) (lf 872488965) (lf 872488965)) (node (lf 59926672416781) (lf 14630469684) (lf 59926672416781) (lf 59926672416781)) (node (lf 12618104422856248672278) (lf 1116998268757901376) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1810621) (lf 8191264172823892541452) (lf 1810621) (lf 1810621))) (node (node (lf 385055) (lf 1144016568389681163) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 136354072559706) (lf 34638307581975) (lf 34638307581975)) (node (lf 6913024067) (lf 1144034160575987796) (lf 6913024067) (lf 6913024067)) (node (lf 3162395) (lf 7453340374375221149722) (lf 3162395) (lf 3162395))) (node (node (lf 1677910025) (lf 702645108377616408) (lf 1677910025) (lf 1677910025)) (node (lf 106115691421873) (lf 981890277923356724) (lf 106115691421873) (lf 106115691421873)) (node (lf 16644907238) (lf 909831586185822270) (lf 16644907238) (lf 16644907238)) (node (lf 3342661) (lf 828755801064947750) (lf 3342661) (lf 3342661))) (node (node (lf 87045020344130017658339344) (lf 1026906483658752028) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 7047028805) (lf 125351037075510) (lf 7047028805) (lf 7047028805)) (node (lf 2023669) (lf 7453160222693544607756) (lf 2023669) (lf 2023669)) (node (lf 3506553) (lf 999906881764573252) (lf 3506553) (lf 3506553)))) (node (node (node (lf 73735) (lf 94561624227851) (lf 73735) (lf 73735)) (node (lf 8707655931444491223180) (lf 17046683702) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122610245066907) (lf 136347495530568) (lf 122610245066907) (lf 122610245066907)) (node (lf 1153061708849987774) (lf 7305649325995941199894) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1695919) (lf 119852807815179) (lf 1695919) (lf 1695919)) (node (lf 11585104751532957843482) (lf 1026915279751774252) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 107598678076773038304280612) (lf 9150593986731289870426) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211559) (lf 909823886718533664) (lf 3211559) (lf 3211559))) (node (node (lf 85231410240267290920763402) (lf 774702703623634968) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624713411) (lf 125351037075508) (lf 13624713411) (lf 13624713411)) (node (lf 893029) (lf 7305586267904576503816) (lf 893029) (lf 893029)) (node (lf 3244369) (lf 7453367402570055188518) (lf 3244369) (lf 3244369))) (node (node (lf 11476983971) (lf 9371783744745506291740) (lf 11476983971) (lf 11476983971)) (node (lf 7315497029) (lf 1144037459110920246) (lf 7315497029) (lf 7315497029)) (node (lf 2007269) (lf 765688905285763084) (lf 2007269) (lf 2007269)) (node (lf 3539327) (lf 8560181067388035842110) (lf 3539327) (lf 3539327)))) (node (node (node (lf 83572078723204) (lf 102258474123275) (lf 83572078723204) (lf 83572078723204)) (node (lf 11879702695) (lf 125357211287616) (lf 11879702695) (lf 11879702695)) (node (lf 52232909938767) (lf 1144034160575987784) (lf 52232909938767) (lf 52232909938767)) (node (lf 3318163) (lf 7305793441184017317910) (lf 3318163) (lf 3318163))) (node (node (lf 1204243) (lf 136348770959436) (lf 1204243) (lf 1204243)) (node (lf 12685107357) (lf 94563637755948) (lf 12685107357) (lf 12685107357)) (node (lf 61029808136231) (lf 765696607303057434) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211569) (lf 118760812396576) (lf 3211569) (lf 3211569))) (node (node (lf 2214830107) (lf 1026904284635660312) (lf 2214830107) (lf 2214830107)) (node (lf 55531042054213) (lf 1035953265466703924) (lf 55531042054213) (lf 55531042054213)) (node (lf 13503584176538181550126) (lf 828753600028393480) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3490139) (lf 1044936280029069354) (lf 3490139) (lf 3490139))) (node (node (lf 1026915284114751620) (lf 1026906483658948636) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714443) (lf 1026922976333332538) (lf 16040714443) (lf 16040714443)) (node (lf 2039929) (lf 828755799320117260) (lf 2039929) (lf 2039929)) (node (lf 83571944112152) (lf 999917878088810570) (lf 83571944112152) (lf 83571944112152)))))) (node (node (node (node (node (lf 155653) (lf 1116976279532273688) (lf 155653) (lf 155653)) (node (lf 10847144907794593103878) (lf 1116978477548601372) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 647245) (lf 981886979388571706) (lf 647245) (lf 647245)) (node (lf 141303956300009) (lf 8560054939110678544396) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 352267) (lf 9328754740) (lf 352267) (lf 352267)) (node (lf 16040452267) (lf 688200) (lf 16040452267) (lf 16040452267)) (node (lf 105785658228184424664121374) (lf 1035953265466703944) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3547567) (lf 8191264178321450680342) (lf 3547567) (lf 3547567))) (node (node (lf 5570256915) (lf 119856096297044) (lf 5570256915) (lf 5570256915)) (node (lf 35738356244535) (lf 1116987273641558060) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407277777095) (lf 134703462531104) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424565) (lf 127557845188640) (lf 3424565) (lf 3424565))) (node (node (lf 103914386186381) (lf 1035911484024717336) (lf 103914386186381) (lf 103914386186381)) (node (lf 13222035588) (lf 102259413696566) (lf 13222035588) (lf 13222035588)) (node (lf 17114718383) (lf 7453250292487068925960) (lf 17114718383) (lf 17114718383)) (node (lf 3318163) (lf 972886382572257322) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1204359) (lf 1026906486276390940) (lf 1204359) (lf 1204359)) (node (lf 11745452195) (lf 123156845821996) (lf 11745452195) (lf 11745452195)) (node (lf 14698569923) (lf 105558217130048) (lf 14698569923) (lf 14698569923)) (node (lf 1007707) (lf 7305793435686459179020) (lf 1007707) (lf 1007707))) (node (node (lf 6346382602072256233604) (lf 125351036895243) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 15033172052) (lf 1466419) (lf 1466419)) (node (lf 123710025212121) (lf 1117015860944044108) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260687) (lf 6494019610548032061466) (lf 3260687) (lf 3260687))) (node (node (lf 1237015) (lf 1144034160575987723) (lf 1237015) (lf 1237015)) (node (lf 864796144299262110) (lf 136347495350324) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 8121032807) (lf 909823889604427824) (lf 8121032807) (lf 8121032807)) (node (lf 3350935) (lf 118759605174308) (lf 3350935) (lf 3350935))) (node (node (lf 4228112407) (lf 774704901304713244) (lf 4228112407) (lf 4228112407)) (node (lf 113263053914246) (lf 1035933474257109046) (lf 113263053914246) (lf 113263053914246)) (node (lf 1007735) (lf 7453376393276635529224) (lf 1007735) (lf 1007735)) (node (lf 3457393) (lf 8781560002974881234992) (lf 3457393) (lf 3457393)))) (node (node (node (lf 2483134469) (lf 14630469643) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 17046683700) (lf 97318390292645) (lf 97318390292645)) (node (lf 1794139) (lf 9150593972437638709312) (lf 1794139) (lf 1794139)) (node (lf 14093884496544902529086) (lf 693636808134836246) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1302673) (lf 981890277923356683) (lf 1302673) (lf 1302673)) (node (lf 11437512780695877238806) (lf 139653010145376) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15369789603) (lf 1144039658134208596) (lf 15369789603) (lf 15369789603)) (node (lf 3391773) (lf 8560199061995336056858) (lf 3391773) (lf 3391773))) (node (node (lf 119309428007063) (lf 8486204919017992585240) (lf 119309428007063) (lf 119309428007063)) (node (lf 1153027620231151800) (lf 5100863540) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15906463915) (lf 1103509465611436106) (lf 15906463915) (lf 15906463915)) (node (lf 3342663) (lf 882806693175001126) (lf 3342663) (lf 3342663))) (node (node (lf 1335331) (lf 85767678771228) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 125351037141046) (lf 1663051) (lf 1663051)) (node (lf 2023635) (lf 6125012663782550487052) (lf 2023635) (lf 2023635)) (node (lf 3391869) (lf 1071967774337515594) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1237127) (lf 94563637493771) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 123157785346106) (lf 3288719403) (lf 3288719403)) (node (lf 999920078253801626) (lf 125351037141064) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17249067201) (lf 7453232285785140805654) (lf 17249067201) (lf 17249067201))) (node (node (lf 3288473613) (lf 139646433034251) (lf 3288473613) (lf 3288473613)) (node (lf 105015911276715) (lf 94563771793452) (lf 105015911276715) (lf 105015911276715)) (node (lf 9003074085041039229124) (lf 891787500862357512) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3195179) (lf 107764488110112) (lf 3195179) (lf 3195179))) (node (node (lf 120407194837147) (lf 1143997876691959832) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235342531) (lf 126450682986548) (lf 15235342531) (lf 15235342531)) (node (lf 7315497005) (lf 7231817306008113594376) (lf 7315497005) (lf 7315497005)) (node (lf 3424597) (lf 972888581327110182) (lf 3424597) (lf 3424597))) (node (node (lf 8338730055520019054755) (lf 9371810766343270563868) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 647243) (lf 864793387868880954) (lf 647243) (lf 647243)) (node (lf 8121147447) (lf 891789696731185164) (lf 8121147447) (lf 8121147447)) (node (lf 10201653272) (lf 8781695118660283990078) (lf 10201653272) (lf 10201653272))))) (node (node (node (node (lf 286731) (lf 85771235524636) (lf 286731) (lf 286731)) (node (lf 126455045701766) (lf 8486511165991677591580) (lf 126455045701766) (lf 126455045701766)) (node (lf 6510190665) (lf 1035930175722389562) (lf 6510190665) (lf 6510190665)) (node (lf 136905775456441) (lf 972874285930905612) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1400971) (lf 119852807651339) (lf 1400971) (lf 1400971)) (node (lf 1450033) (lf 15301640264) (lf 1450033) (lf 1450033)) (node (lf 140202833862815) (lf 125351037141068) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227913) (lf 101165404782618) (lf 3227913) (lf 3227913))) (node (node (lf 12013756563) (lf 126452897726548) (lf 12013756563) (lf 12013756563)) (node (lf 69823350956087) (lf 1116987273641623596) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407143526599) (lf 909817292937314340) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359031) (lf 7453232293481722200100) (lf 3359031) (lf 3359031))) (node (node (lf 120958896808090) (lf 10469408796) (lf 120958896808090) (lf 120958896808090)) (node (lf 15302434948) (lf 981886979388424246) (lf 15302434948) (lf 15302434948)) (node (lf 7449976937) (lf 7453277314084833198088) (lf 7449976937) (lf 7449976937)) (node (lf 3375461) (lf 1044953872215113770) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1335435) (lf 425995) (lf 1335435) (lf 1335435)) (node (lf 26941055131685) (lf 442420) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531287650685304900) (lf 1008911876090331200) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2105581) (lf 8560172032700990390284) (lf 2105581) (lf 2105581))) (node (node (lf 774704907278172292) (lf 102263641669690) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3959873587) (lf 17046683732) (lf 3959873587) (lf 3959873587)) (node (lf 1153045214564942040) (lf 1144039658134208588) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3195157) (lf 7453250302382673575962) (lf 3195157) (lf 3195157))) (node (node (lf 711652314142883974) (lf 1144037459110920203) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1144019871287591070) (lf 102260353220660) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 7047258185) (lf 111063023394890) (lf 7047258185) (lf 7047258185)) (node (lf 3473729) (lf 7453367401470543560740) (lf 3473729) (lf 3473729))) (node (node (lf 12819095707) (lf 774704903452196892) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177349128326) (lf 5771952182) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1007715) (lf 8191264170624869285896) (lf 1007715) (lf 1007715)) (node (lf 3424627) (lf 909831590682116158) (lf 3424627) (lf 3424627)))) (node (node (node (lf 9463472261) (lf 15436177510) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 622646) (lf 97318390243469) (lf 97318390243469)) (node (lf 12765696389844702937114) (lf 9372062987713613070400) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304358887615) (lf 101165136347158) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1433739) (lf 1116998269764829248) (lf 1433739) (lf 1433739)) (node (lf 16644513944) (lf 136354877866086) (lf 16644513944) (lf 16644513944)) (node (lf 1859779) (lf 1026943867054456918) (lf 1859779) (lf 1859779)) (node (lf 3277089) (lf 909817289648668704) (lf 3277089) (lf 3277089))) (node (node (lf 118759605084310) (lf 10201169944) (lf 118759605084310) (lf 118759605084310)) (node (lf 1597507) (lf 123151745351732) (lf 1597507) (lf 1597507)) (node (lf 15235375275) (lf 5682227753418909384712) (lf 15235375275) (lf 15235375275)) (node (lf 3244363) (lf 999900283486847014) (lf 3244363) (lf 3244363))) (node (node (lf 3422871587) (lf 1035913683047727132) (lf 3422871587) (lf 3422871587)) (node (lf 13893198019) (lf 119852807929910) (lf 13893198019) (lf 13893198019)) (node (lf 1728691) (lf 7010456379322219577356) (lf 1728691) (lf 1728691)) (node (lf 3506557) (lf 1044957171689521246) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9739988966106397196292) (lf 981879282806915083) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 3154468903) (lf 139650460008506) (lf 3154468903) (lf 3154468903)) (node (lf 15101304989) (lf 123151745466440) (lf 15101304989) (lf 15101304989)) (node (lf 1157564758855778496) (lf 7453277321781414592534) (lf 1157564758855778496) (lf 1157564758855778496))) (node (node (lf 139273) (lf 9328836684) (lf 139273) (lf 139273)) (node (lf 855787295844221098) (lf 8043618180232095678508) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 9003074085041038983332) (lf 909804098395127820) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3375405) (lf 127555697704992) (lf 3375405) (lf 3375405))) (node (node (lf 120409073868947) (lf 1035911484024471576) (lf 120409073868947) (lf 120409073868947)) (node (lf 42336097181763) (lf 125351037157428) (lf 42336097181763) (lf 42336097181763)) (node (lf 1957999) (lf 101164196823048) (lf 1957999) (lf 1957999)) (node (lf 3359063) (lf 1044953871946678310) (lf 3359063) (lf 3359063))) (node (node (lf 55528894275589) (lf 981870486714122268) (lf 55528894275589) (lf 55528894275589)) (node (lf 5302214727) (lf 8412580091001303466042) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 828752500785184780) (lf 7986798679) (lf 7986798679)) (node (lf 864774695634010123) (lf 8560199085085080240196) (lf 864774695634010123) (lf 864774695634010123))))) (node (node (node (node (lf 548899) (lf 85771235688476) (lf 548899) (lf 548899)) (node (lf 32438747504683) (lf 11543150636) (lf 32438747504683) (lf 32438747504683)) (node (lf 12396644405983100600336) (lf 1116994970223034426) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 141303956054201) (lf 882806691430170636) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 80999653353768227677749252) (lf 139646432870411) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11215908654132681342992) (lf 688204) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1008928926708908190) (lf 119852807929932) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3195149) (lf 909811792090497050) (lf 3195149) (lf 3195149))) (node (node (lf 5704687635) (lf 119852807929867) (lf 5704687635) (lf 5704687635)) (node (lf 96114251527134608856825886) (lf 9150593961442522431532) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9076870068535266394278) (lf 101166210834470) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359035) (lf 828759099465662500) (lf 3359035) (lf 3359035))) (node (node (lf 1302559) (lf 10469605404) (lf 1302559) (lf 1302559)) (node (lf 47834058006599) (lf 1116994970222805046) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449944113) (lf 909828288926007304) (lf 7449944113) (lf 7449944113)) (node (lf 3506533) (lf 8560145030894435418160) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597603) (lf 12482723851) (lf 1597603) (lf 1597603)) (node (lf 59926403964965) (lf 622644) (lf 59926403964965) (lf 59926403964965)) (node (lf 52232641372183) (lf 105558888316992) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007261) (lf 8560181039900245147660) (lf 2007261) (lf 2007261))) (node (node (lf 90119) (lf 102260353220619) (lf 90119) (lf 90119)) (node (lf 3557187621) (lf 17046683734) (lf 3557187621) (lf 3557187621)) (node (lf 1859683) (lf 139646433149012) (lf 1859683) (lf 1859683)) (node (lf 3227927) (lf 8191147086930162090010) (lf 3227927) (lf 3227927))) (node (node (lf 86871553228934) (lf 1144050654123114616) (lf 86871553228934) (lf 86871553228934)) (node (lf 175926223028272) (lf 1116994970222805044) (lf 175926223028272) (lf 175926223028272)) (node (lf 136355080093924) (lf 122058139721822) (lf 136355080093924) (lf 136355080093924)) (node (lf 3178821) (lf 972886382169604132) (lf 3178821) (lf 3178821))) (node (node (lf 14966841503) (lf 85766739230748) (lf 14966841503) (lf 14966841503)) (node (lf 7047028807) (lf 5771984950) (lf 7047028807) (lf 7047028807)) (node (lf 811059) (lf 6272568601973985820684) (lf 811059) (lf 811059)) (node (lf 3424633) (lf 891820490707484740) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221601413) (lf 17046683659) (lf 13221601413) (lf 13221601413)) (node (lf 130303739076749) (lf 15301640246) (lf 130303739076749) (lf 130303739076749)) (node (lf 122610379350171) (lf 123151745384520) (lf 122610379350171) (lf 122610379350171)) (node (lf 140203773386943) (lf 909809593067241494) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1695879) (lf 5637734411) (lf 1695879) (lf 1695879)) (node (lf 32439015923739) (lf 94563100688428) (lf 32439015923739) (lf 32439015923739)) (node (lf 55531981545509) (lf 1144040757645852758) (lf 55531981545509) (lf 55531981545509)) (node (lf 3227941) (lf 891806189405683744) (lf 3227941) (lf 3227941))) (node (node (lf 50031738724379) (lf 125354526933016) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033746499) (lf 5637767220) (lf 5033746499) (lf 5033746499)) (node (lf 129757540335786) (lf 7453115184498247565320) (lf 129757540335786) (lf 129757540335786)) (node (lf 3539277) (lf 7453340380972290916390) (lf 3539277) (lf 3539277))) (node (node (lf 11476967587) (lf 837755297430192156) (lf 11476967587) (lf 11476967587)) (node (lf 5167996997) (lf 139646433148982) (lf 5167996997) (lf 5167996997)) (node (lf 958549) (lf 972862191302819852) (lf 958549) (lf 958549)) (node (lf 3408255) (lf 8560172060188781084734) (lf 3408255) (lf 3408255)))) (node (node (node (lf 84122371432581) (lf 1116987274916986924) (lf 84122371432581) (lf 84122371432581)) (node (lf 7449468967) (lf 12885606464) (lf 7449468967) (lf 7449468967)) (node (lf 53332690034767) (lf 1008926169741606984) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227907) (lf 909828289865531414) (lf 3227907) (lf 3227907))) (node (node (lf 11879456909) (lf 125351037075463) (lf 11879456909) (lf 11879456909)) (node (lf 855786745484361882) (lf 94563100852268) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 57731273252903) (lf 909809595953266710) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506477) (lf 891820483057057824) (lf 3506477) (lf 3506477))) (node (node (lf 8043618171440365453450) (lf 83568521445400) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55531042021443) (lf 1035947767908483124) (lf 55531042021443) (lf 55531042021443)) (node (lf 8523735087) (lf 118756382867464) (lf 8523735087) (lf 8523735087)) (node (lf 3359067) (lf 7453277332776530870314) (lf 3359067) (lf 3359067))) (node (node (lf 125905692565637) (lf 85767544733724) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449862223) (lf 102260219117626) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 828753600296828940) (lf 16712130791) (lf 16712130791)) (node (lf 83571944095768) (lf 1044953874094161990) (lf 83571944095768) (lf 83571944095768))))) (node (node (node (node (lf 1204357) (lf 85771235786780) (lf 1204357) (lf 1204357)) (node (lf 10994520702000933650442) (lf 11543347244) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5704933443) (lf 8486529196882861523002) (lf 5704933443) (lf 5704933443)) (node (lf 9445854497302812229816) (lf 7231979437793722482700) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 86321394720901) (lf 5637586955) (lf 86321394720901) (lf 86321394720901)) (node (lf 105564995961004) (lf 16643981388) (lf 105564995961004) (lf 105564995961004)) (node (lf 1144036915530023070) (lf 1026940568519524428) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3326221) (lf 7453223280784909303834) (lf 3326221) (lf 3326221))) (node (node (lf 5704687645) (lf 139646433148939) (lf 5704687645) (lf 5704687645)) (node (lf 140200686117039) (lf 5100716084) (lf 140200686117039) (lf 140200686117039)) (node (lf 9076870067985174806694) (lf 909820591069544490) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506491) (lf 8560081973902582349860) (lf 3506491) (lf 3506491))) (node (node (lf 6375612447) (lf 125354795368476) (lf 6375612447) (lf 6375612447)) (node (lf 56630687883331) (lf 105558753935414) (lf 56630687883331) (lf 56630687883331)) (node (lf 892977) (lf 7453340364479616499720) (lf 892977) (lf 892977)) (node (lf 3285391) (lf 972886382974910512) (lf 3285391) (lf 3285391)))) (node (node (node (lf 73733) (lf 1105996) (lf 73733) (lf 73733)) (node (lf 11068532859376786292772) (lf 15033172020) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 136904298930329) (lf 1144019866924777536) (lf 136904298930329) (lf 136904298930329)) (node (lf 1153055660864929980) (lf 8560199054298754662412) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 647199) (lf 105557948629003) (lf 647199) (lf 647199)) (node (lf 65425170161687) (lf 139652607492186) (lf 65425170161687) (lf 65425170161687)) (node (lf 6913024035) (lf 1026943867054456916) (lf 6913024035) (lf 6913024035)) (node (lf 3195163) (lf 8560172040397571784730) (lf 3195163) (lf 3195163))) (node (node (lf 18143619768329) (lf 702645109854011416) (lf 18143619768329) (lf 18143619768329)) (node (lf 106115691389105) (lf 1026926274868150324) (lf 106115691389105) (lf 106115691389105)) (node (lf 16644907236) (lf 909831586588475454) (lf 16644907236) (lf 16644907236)) (node (lf 3162439) (lf 7453250308979743342630) (lf 3162439) (lf 3162439))) (node (node (lf 87046200935750735069642768) (lf 1035913683047710748) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4899512329) (lf 136347495530550) (lf 4899512329) (lf 4899512329)) (node (lf 2007267) (lf 972859992279531532) (lf 2007267) (lf 2007267)) (node (lf 3539321) (lf 118760544862278) (lf 3539321) (lf 3539321)))) (node (node (node (lf 188423) (lf 837764092583575563) (lf 188423) (lf 188423)) (node (lf 8707709976289488486540) (lf 105565599039546) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 122610245001371) (lf 139646433067080) (lf 122610245001371) (lf 122610245001371)) (node (lf 1153061708313116862) (lf 7453223278585886048278) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 7600842271574581133446) (lf 123151745351691) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11585104749883086422042) (lf 1116987273641361452) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 107598678076771388835266596) (lf 9371972930014716657754) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227943) (lf 118759067353120) (lf 3227943) (lf 3227943))) (node (node (lf 85232590831888008332066826) (lf 774702703892070424) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161584323) (lf 136347495530548) (lf 14161584323) (lf 14161584323)) (node (lf 893005) (lf 7453160220494521352200) (lf 893005) (lf 893005)) (node (lf 3260753) (lf 972885282792177702) (lf 3260753) (lf 3260753))) (node (node (lf 12013854883) (lf 864776895194464284) (lf 12013854883) (lf 12013854883)) (node (lf 5167947789) (lf 1035953265466703926) (lf 5167947789) (lf 5167947789)) (node (lf 2023543) (lf 792710503452639244) (lf 2023543) (lf 2023543)) (node (lf 9060319243) (lf 8781541996272953114686) (lf 9060319243) (lf 9060319243)))) (node (node (node (lf 83572548509830) (lf 105557411659787) (lf 83572548509830) (lf 83572548509830)) (node (lf 12819243183) (lf 126456722931776) (lf 12819243183) (lf 12819243183)) (node (lf 69825364451415) (lf 1026943867054456904) (lf 69825364451415) (lf 69825364451415)) (node (lf 3350935) (lf 972885281718435862) (lf 3350935) (lf 3350935))) (node (node (lf 188435) (lf 139646433067019) (lf 188435) (lf 188435)) (node (lf 12953559213) (lf 94563771973676) (lf 12953559213) (lf 12953559213)) (node (lf 108203214782563847118798918) (lf 101165405528090) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244337) (lf 999910174259494944) (lf 3244337) (lf 3244337))) (node (node (lf 18143888236557) (lf 83568521478168) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 1117018059967332404) (lf 55531042086981) (lf 55531042086981)) (node (lf 17114718439) (lf 7231871349203642138632) (lf 17114718439) (lf 17114718439)) (node (lf 3539291) (lf 7453340383171314171946) (lf 3539291) (lf 3539291))) (node (node (lf 125355399856260) (lf 1035913683047907356) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972615) (lf 1035930175722291258) (lf 14966972615) (lf 14966972615)) (node (lf 1693419988264583272) (lf 7010528436916257636364) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 981868287690473483) (lf 1044953874362597450) (lf 981868287690473483) (lf 981868287690473483)))))) (node (node (node (node (node (lf 286725) (lf 10469212171) (lf 286725) (lf 286725)) (node (lf 88859811120685952352403462) (lf 1026906483659030556) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6510207049) (lf 1026922976333365306) (lf 6510207049) (lf 6510207049)) (node (lf 141303956299993) (lf 8781415867995595816972) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 614411) (lf 5637570571) (lf 614411) (lf 614411)) (node (lf 12819226791) (lf 704584) (lf 12819226791) (lf 12819226791)) (node (lf 140202833862875) (lf 1117018059967332424) (lf 140202833862875) (lf 140202833862875)) (node (lf 3383707) (lf 8781559988681230073878) (lf 3383707) (lf 3383707))) (node (node (lf 10403111059) (lf 123151745449995) (lf 10403111059) (lf 10403111059)) (node (lf 35738356244527) (lf 94563772039212) (lf 35738356244527) (lf 35738356244527)) (node (lf 131407277777063) (lf 111058526748704) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473717) (lf 130856380121120) (lf 3473717) (lf 3473717))) (node (node (lf 121506572230797) (lf 8486511163792654336024) (lf 121506572230797) (lf 121506572230797)) (node (lf 125357547602052) (lf 102259682132022) (lf 125357547602052) (lf 125357547602052)) (node (lf 140203773452495) (lf 972870987127537672) (lf 140203773452495) (lf 140203773452495)) (node (lf 3440993) (lf 972888581595545642) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1335431) (lf 1116978478823964700) (lf 1335431) (lf 1335431)) (node (lf 12550758563) (lf 125355869110316) (lf 12550758563) (lf 12550758563)) (node (lf 14698569875) (lf 1008911876090298432) (lf 14698569875) (lf 14698569875)) (node (lf 1007675) (lf 7453367388276404027404) (lf 1007675) (lf 1007675))) (node (node (lf 702640716170477700) (lf 125353654517814) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 3691421747) (lf 15301640276) (lf 3691421747) (lf 3691421747)) (node (lf 141302345490649) (lf 1144037459110920268) (lf 141302345490649) (lf 141302345490649)) (node (lf 3293455) (lf 7010528444612839030810) (lf 3293455) (lf 3293455))) (node (node (lf 47832447000599) (lf 1026943867054456843) (lf 47832447000599) (lf 47832447000599)) (node (lf 1144019871287689390) (lf 139646432886836) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 7047274569) (lf 909823890007081008) (lf 7047274569) (lf 7047274569)) (node (lf 3375425) (lf 1044936279626416164) (lf 3375425) (lf 3375425))) (node (node (lf 6375596055) (lf 774704901438930972) (lf 6375596055) (lf 6375596055)) (node (lf 1035941177349128326) (lf 1116998268757737526) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 974947) (lf 972886380290555912) (lf 974947) (lf 974947)) (node (lf 3482023) (lf 999917876343980080) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 15033491552) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 12482723894) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232909840411) (lf 8486529200181396406336) (lf 52232909840411) (lf 52232909840411)) (node (lf 14093884496544902398014) (lf 6272586621870053474326) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1433745) (lf 1008911876090232843) (lf 1433745) (lf 1433745)) (node (lf 136902151184537) (lf 126459138850916) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892579) (lf 1144050653250650196) (lf 1892579) (lf 1892579)) (node (lf 3178785) (lf 1044953871141371930) (lf 3178785) (lf 3178785))) (node (node (lf 119309428007049) (lf 94568200896536) (lf 119309428007049) (lf 119309428007049)) (node (lf 1153027620231151792) (lf 5637734452) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 16040878283) (lf 122060287205470) (lf 16040878283) (lf 16040878283)) (node (lf 3424585) (lf 891813892429758502) (lf 3424585) (lf 3424585))) (node (node (lf 2617548835) (lf 981870486713974812) (lf 2617548835) (lf 2617548835)) (node (lf 50033081294923) (lf 126450682986550) (lf 50033081294923) (lf 50033081294923)) (node (lf 2023603) (lf 6272586616372495335436) (lf 2023603) (lf 2023603)) (node (lf 3416479) (lf 122060287705182) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1368199) (lf 94567328809004) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 125356808634426) (lf 3288719399) (lf 3288719399)) (node (lf 990912328639266970) (lf 126450682986568) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 17249018081) (lf 972868789043773462) (lf 17249018081) (lf 17249018081))) (node (node (lf 139277) (lf 5637767179) (lf 139277) (lf 139277)) (node (lf 105015911276699) (lf 981879282806997036) (lf 105015911276699) (lf 105015911276699)) (node (lf 9003074085041039229092) (lf 891787501265010696) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244331) (lf 108863999754272) (lf 3244331) (lf 3244331))) (node (node (lf 102814874558611) (lf 83568655515672) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161633475) (lf 136347495596084) (lf 14161633475) (lf 14161633475)) (node (lf 1941733) (lf 7305604282303086018568) (lf 1941733) (lf 1941733)) (node (lf 3473749) (lf 8191264187117543702566) (lf 3473749) (lf 3473749))) (node (node (lf 1351717) (lf 85767007830044) (lf 1351717) (lf 1351717)) (node (lf 647239) (lf 864793388137316410) (lf 647239) (lf 647239)) (node (lf 8523800679) (lf 909804095509102604) (lf 8523800679) (lf 8523800679)) (node (lf 774702701744422923) (lf 972886384317087812) (lf 774702701744422923) (lf 774702701744422923))))) (node (node (node (node (lf 548875) (lf 85765531074571) (lf 548875) (lf 548875)) (node (lf 126455515504774) (lf 9150593952646429409308) (lf 126455515504774) (lf 126455515504774)) (node (lf 630857) (lf 1116994970223018042) (lf 630857) (lf 630857)) (node (lf 136905775325369) (lf 8191147079233580695564) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1663115) (lf 125351036878855) (lf 1663115) (lf 1663115)) (node (lf 4362477615) (lf 15435874376) (lf 4362477615) (lf 4362477615)) (node (lf 140202699612367) (lf 126450682986572) (lf 140202699612367) (lf 140202699612367)) (node (lf 3260681) (lf 855768595756744730) (lf 3260681) (lf 3260681))) (node (node (lf 14161240211) (lf 136347495596039) (lf 14161240211) (lf 14161240211)) (node (lf 34638576148527) (lf 1116987273641639980) (lf 34638576148527) (lf 34638576148527)) (node (lf 135805726941383) (lf 118758262661156) (lf 135805726941383) (lf 135805726941383)) (node (lf 3408183) (lf 828755800930730020) (lf 3408183) (lf 3408183))) (node (node (lf 990895282651873420) (lf 10469425180) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1630279) (lf 1008908577555300406) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 855785093397463048) (lf 909421) (lf 909421)) (node (lf 3391845) (lf 909828291610361904) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597579) (lf 1138740) (lf 1597579) (lf 1597579)) (node (lf 26941055131661) (lf 12482723892) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232641470535) (lf 1026926274868248640) (lf 52232641470535) (lf 52232641470535)) (node (lf 2105565) (lf 7453376395475658784780) (lf 2105565) (lf 2105565))) (node (node (lf 139275) (lf 102259413696523) (lf 139275) (lf 139275)) (node (lf 12550824099) (lf 15033172054) (lf 12550824099) (lf 12550824099)) (node (lf 140752589668572) (lf 1144050653250650188) (lf 140752589668572) (lf 140752589668572)) (node (lf 3227925) (lf 8191120065332397817882) (lf 3227925) (lf 3227925))) (node (node (lf 711652314142883974) (lf 1117018061242564708) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1144019321196232862) (lf 981886979388424244) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 66527500738633) (lf 111063023444042) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522881) (lf 972885282657959972) (lf 3522881) (lf 3522881))) (node (node (lf 14966579355) (lf 774704903586414620) (lf 14966579355) (lf 14966579355)) (node (lf 4899528773) (lf 125351037042742) (lf 4899528773) (lf 4899528773)) (node (lf 1007699) (lf 8781559980984648679432) (lf 1007699) (lf 1007699)) (node (lf 3252619) (lf 118760007991358) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074084997) (lf 16644104312) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577765) (lf 688182) (lf 130304007577765) (lf 130304007577765)) (node (lf 12765696388194831515674) (lf 5637767240) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 140204310388959) (lf 855766396733489174) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1695883) (lf 1144019866924613643) (lf 1695883) (lf 1695883)) (node (lf 136352328261784) (lf 139654620758136) (lf 136352328261784) (lf 136352328261784)) (node (lf 1859747) (lf 1117015860944044118) (lf 1859747) (lf 1859747)) (node (lf 3326241) (lf 101166210138144) (lf 3326241) (lf 3326241))) (node (node (lf 118759605084296) (lf 10201235480) (lf 118759605084296) (lf 118759605084296)) (node (lf 4765294659) (lf 125351037042740) (lf 4765294659) (lf 4765294659)) (node (lf 130857723248842) (lf 630578716770140168) (lf 130857723248842) (lf 130857723248842)) (node (lf 3391821) (lf 1044936279760633894) (lf 3391821) (lf 3391821))) (node (node (lf 6644097059) (lf 1116978477548355612) (lf 6644097059) (lf 6644097059)) (node (lf 14698537163) (lf 123151745466422) (lf 14698537163) (lf 14698537163)) (node (lf 1108019663920054450) (lf 7231817308207136849932) (lf 1108019663920054450) (lf 1108019663920054450)) (node (lf 3539325) (lf 1071984267011932264) (lf 3539325) (lf 3539325)))) (node (node (node (lf 79791760533807327459983364) (lf 1008900880973791243) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 4228243499) (lf 12885491776) (lf 4228243499) (lf 4228243499)) (node (lf 123160135155868) (lf 125351037157448) (lf 123160135155868) (lf 123160135155868)) (node (lf 3162371) (lf 972874286601994262) (lf 3162371) (lf 3162371))) (node (node (lf 3288604689) (lf 119852807847947) (lf 3288604689) (lf 3288604689)) (node (lf 855787295844221082) (lf 8043645201829859950636) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1892455) (lf 909804098797781004) (lf 1892455) (lf 1892455)) (node (lf 3391789) (lf 891817184522125344) (lf 3391789) (lf 3391789))) (node (node (lf 6862900449933387776138) (lf 1143997876691976216) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 46734143692867) (lf 126450683002932) (lf 46734143692867) (lf 46734143692867)) (node (lf 8523735143) (lf 882780298318970888) (lf 8523735143) (lf 8523735143)) (node (lf 3408215) (lf 8560289140584953397286) (lf 3408215) (lf 3408215))) (node (node (lf 10773132750418740527108) (lf 1008892084880998428) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6375989323) (lf 8486367067296275890234) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 7453223273088327909388) (lf 7986798647) (lf 7986798647)) (node (lf 83571943997464) (lf 1044953873959944260) (lf 83571943997464) (lf 83571943997464))))) (node (node (node (node (lf 77978150488493595035746308) (lf 85767007469579) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 11543167020) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1728595) (lf 1144016568389910586) (lf 1728595) (lf 1728595)) (node (lf 136904835801273) (lf 909828289194442764) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 81000833945388945089052676) (lf 102258474139659) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106114751783085) (lf 14630469708) (lf 106114751783085) (lf 106114751783085)) (node (lf 1144037465621479582) (lf 125351037157452) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3244301) (lf 118757590827034) (lf 3244301) (lf 3244301))) (node (node (lf 3557007385) (lf 119856096297046) (lf 3557007385) (lf 3557007385)) (node (lf 106115691405487) (lf 9372062976718496792620) (lf 106115691405487) (lf 106115691405487)) (node (lf 8781695141208057757862) (lf 909818392046288934) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391803) (lf 7010555471708161441828) (lf 3391803) (lf 3391803))) (node (node (lf 2214846491) (lf 10469670940) (lf 2214846491) (lf 2214846491)) (node (lf 56630151028807) (lf 1144016568389681206) (lf 56630151028807) (lf 56630151028807)) (node (lf 909361) (lf 118759604944904) (lf 909361) (lf 909361)) (node (lf 3539301) (lf 7305793455477668479024) (lf 3539301) (lf 3539301)))) (node (node (node (lf 7158066364012550996100) (lf 12483387450) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926403964941) (lf 688180) (lf 59926403964941) (lf 59926403964941)) (node (lf 65427317907479) (lf 981890277923520576) (lf 65427317907479) (lf 65427317907479)) (node (lf 1941725) (lf 8781541968785162420236) (lf 1941725) (lf 1941725))) (node (node (lf 253963) (lf 981886979388424203) (lf 253963) (lf 253963)) (node (lf 1387172460461703204) (lf 123159932829786) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6913040483) (lf 1026940568519524436) (lf 6913040483) (lf 6913040483)) (node (lf 3277079) (lf 855785094605422618) (lf 3277079) (lf 3277079))) (node (node (lf 1253401) (lf 85772107743256) (lf 1253401) (lf 1253401)) (node (lf 175926223028256) (lf 1144016568389681204) (lf 175926223028256) (lf 175926223028256)) (node (lf 136355080093924) (lf 134705745166440) (lf 136355080093924) (lf 136355080093924)) (node (lf 3195205) (lf 8560181053094384680996) (lf 3195205) (lf 3195205))) (node (node (lf 35736342732825) (lf 85767007666204) (lf 35736342732825) (lf 35736342732825)) (node (lf 4899528713) (lf 119852807847990) (lf 4899528713) (lf 4899528713)) (node (lf 679987) (lf 7010438364923710062604) (lf 679987) (lf 679987)) (node (lf 3449251) (lf 909834889216999492) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221798021) (lf 94561490010123) (lf 13221798021) (lf 13221798021)) (node (lf 6936768500368374268044) (lf 15435874358) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121510733373595) (lf 125351037075528) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153061708850118878) (lf 118757322391574) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1433759) (lf 9328820296) (lf 1433759) (lf 1433759)) (node (lf 11585104751532957909034) (lf 94563637559340) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 57731139018789) (lf 1144050653250650198) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309861) (lf 909820588183601184) (lf 3309861) (lf 3309861))) (node (node (lf 32437673615379) (lf 139648178307096) (lf 32437673615379) (lf 32437673615379)) (node (lf 97322144410151951708749891) (lf 5771984948) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 130857051963562) (lf 828744803935240200) (lf 130857051963562) (lf 130857051963562)) (node (lf 3178833) (lf 8560145025396877279270) (lf 3178833) (lf 3178833))) (node (node (lf 12013838499) (lf 837755297698627612) (lf 12013838499) (lf 12013838499)) (node (lf 5167996941) (lf 1026940568519524406) (lf 5167996941) (lf 5167996941)) (node (lf 958517) (lf 8191048000041778364428) (lf 958517) (lf 958517)) (node (lf 3441023) (lf 7453376422963449479230) (lf 3441023) (lf 3441023)))) (node (node (node (lf 684626317392527492) (lf 1144008871808172043) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449600047) (lf 119859653066816) (lf 7449600047) (lf 7449600047)) (node (lf 69825498701915) (lf 1026940568519524424) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260675) (lf 118759605059606) (lf 3260675) (lf 3260675))) (node (node (lf 11879456905) (lf 125351037075467) (lf 11879456905) (lf 11879456905)) (node (lf 12953559227) (lf 1026915279751938092) (lf 12953559227) (lf 12953559227)) (node (lf 56631493189671) (lf 118757323137046) (lf 56631493189671) (lf 56631493189671)) (node (lf 3522861) (lf 909835981346619424) (lf 3522861) (lf 3522861))) (node (node (lf 8043618172539877081226) (lf 83568655663128) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 46734412161093) (lf 1144034160575987764) (lf 46734412161093) (lf 46734412161093)) (node (lf 69826438291535) (lf 1044909887320227848) (lf 69826438291535) (lf 69826438291535)) (node (lf 3391835) (lf 8560081977201117233194) (lf 3391835) (lf 3391835))) (node (node (lf 94569074278532) (lf 85767678951452) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893198023) (lf 102260353335354) (lf 13893198023) (lf 13893198023)) (node (lf 17114783975) (lf 7453232280287582666764) (lf 17114783975) (lf 17114783975)) (node (lf 83568521052171) (lf 8560289158177139441734) (lf 83568521052171) (lf 83568521052171))))) (node (node (node (node (lf 1335429) (lf 85771235803164) (lf 1335429) (lf 1335429)) (node (lf 11745468587) (lf 11543412780) (lf 11745468587) (lf 11745468587)) (node (lf 6107619411) (lf 9371972912422530613306) (lf 6107619411) (lf 6107619411)) (node (lf 9187586568371679461560) (lf 7305766414088694906892) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 95117487743109) (lf 5771804683) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318457409680) (lf 17046683724) (lf 97318457409680) (lf 97318457409680)) (node (lf 1843297) (lf 1117012562409111628) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 6272640667264605274138) (lf 3162383) (lf 3162383))) (node (node (lf 5704687621) (lf 1008926169741606923) (lf 5704687621) (lf 5704687621)) (node (lf 140200686117023) (lf 5637586996) (lf 140200686117023) (lf 140200686117023)) (node (lf 1908841) (lf 909820591472197674) (lf 1908841) (lf 1908841)) (node (lf 3522875) (lf 855785095276511268) (lf 3522875) (lf 3522875))) (node (node (lf 2080595991) (lf 126454307012636) (lf 2080595991) (lf 2080595991)) (node (lf 56630687948871) (lf 105558888153142) (lf 56630687948871) (lf 56630687948871)) (node (lf 860209) (lf 7305793433487435923464) (lf 860209) (lf 860209)) (node (lf 3309935) (lf 8560181059691454447664) (lf 3309935) (lf 3309935)))) (node (node (node (lf 2483101701) (lf 622603) (lf 2483101701) (lf 2483101701)) (node (lf 11068532859376786292748) (lf 15301640244) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16644833497) (lf 981890277923536960) (lf 16644833497) (lf 16644833497)) (node (lf 2089087) (lf 8781559983183671934988) (lf 2089087) (lf 2089087))) (node (node (lf 81605370723245044590002182) (lf 105558217064459) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 65424633159703) (lf 125359358771296) (lf 65424633159703) (lf 65424633159703)) (node (lf 15504023779) (lf 1117015860944044116) (lf 15504023779) (lf 15504023779)) (node (lf 3244315) (lf 7453376403172240179226) (lf 3244315) (lf 3244315))) (node (node (lf 2214797321) (lf 702645110390882328) (lf 2214797321) (lf 2214797321)) (node (lf 106115557171377) (lf 1035933474257109044) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040960227) (lf 118760007491646) (lf 16040960227) (lf 16040960227)) (node (lf 3211591) (lf 828759099599880230) (lf 3211591) (lf 3211591))) (node (node (lf 87046201075363972919820304) (lf 837755296490635292) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 57729259970569) (lf 139646433067062) (lf 57729259970569) (lf 57729259970569)) (node (lf 2007251) (lf 8191029985643268849676) (lf 2007251) (lf 2007251)) (node (lf 3187075) (lf 1044943977549987910) (lf 3187075) (lf 3187075)))) (node (node (node (lf 319495) (lf 864785690750451723) (lf 319495) (lf 319495)) (node (lf 8707709974640019669132) (lf 12482838586) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 120410684874907) (lf 5772050504) (lf 120410684874907) (lf 120410684874907)) (node (lf 1148553160883421374) (lf 972867689532129302) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 1187857) (lf 125351037042699) (lf 1187857) (lf 1187857)) (node (lf 94905178124557991190806554) (lf 837764092583657516) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 107598678076773038304034852) (lf 9371972933313251541088) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3260711) (lf 1044931877552914464) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957989897477251082) (lf 774702704428941336) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 15235326147) (lf 139646433067060) (lf 15235326147) (lf 15235326147)) (node (lf 892973) (lf 972859992011096072) (lf 892973) (lf 892973)) (node (lf 3342673) (lf 7453376409769309945894) (lf 3342673) (lf 3342673))) (node (node (lf 15235080355) (lf 8412580074508629049372) (lf 15235080355) (lf 15235080355)) (node (lf 7315496973) (lf 1144039658134208566) (lf 7315496973) (lf 7315496973)) (node (lf 8523817079) (lf 101164465258508) (lf 8523817079) (lf 8523817079)) (node (lf 136348502523915) (lf 972888582937722942) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1138699) (lf 4832264203) (lf 1138699) (lf 1138699)) (node (lf 16040468655) (lf 136352327729216) (lf 16040468655) (lf 16040468655)) (node (lf 69825364451407) (lf 1035951066443415624) (lf 69825364451407) (lf 69825364451407)) (node (lf 3449251) (lf 8560172038198548529174) (lf 3449251) (lf 3449251))) (node (node (lf 221203) (lf 5772050443) (lf 221203) (lf 221203)) (node (lf 12953559197) (lf 981879282807177260) (lf 12953559197) (lf 12953559197)) (node (lf 108203214782563847118798886) (lf 909811794976522266) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260721) (lf 1044946171204288544) (lf 3260721) (lf 3260721))) (node (node (lf 1946378253) (lf 1008889885857775640) (lf 1946378253) (lf 1946378253)) (node (lf 97926090784102505085681668) (lf 1144039658134208564) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16040911055) (lf 7305658325498614562824) (lf 16040911055) (lf 16040911055)) (node (lf 3162463) (lf 8191210146121038413866) (lf 3162463) (lf 3162463))) (node (node (lf 125355869642884) (lf 1116978477548535836) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040714439) (lf 1116994970222919738) (lf 16040714439) (lf 16040714439)) (node (lf 1693419988264583272) (lf 7305676342096147333132) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 981868290979348504) (lf 1044957173837004894) (lf 981868290979348504) (lf 981868290979348504)))))) (node (node (node (node (node (lf 548869) (lf 10470121500) (lf 548869) (lf 548869)) (node (lf 95668720124038) (lf 8412697168098940895260) (lf 95668720124038) (lf 95668720124038)) (node (lf 647241) (lf 1144016568389828666) (lf 647241) (lf 647241)) (node (lf 141303956299961) (lf 828759097855049740) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 1155211) (lf 9328820276) (lf 1155211) (lf 1155211)) (node (lf 16040452263) (lf 14630469704) (lf 16040452263) (lf 16040452263)) (node (lf 123710025195679) (lf 1117019159478976584) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178761) (lf 747682203089240090) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 123154631229524) (lf 12013723795) (lf 12013723795)) (node (lf 69823350956091) (lf 981879282807242796) (lf 69823350956091) (lf 69823350956091)) (node (lf 135805324288199) (lf 111058929401888) (lf 135805324288199) (lf 135805324288199)) (node (lf 3506485) (lf 1071984262045827104) (lf 3506485) (lf 3506485))) (node (node (lf 103364630364300) (lf 9371972893730832941080) (lf 103364630364300) (lf 103364630364300)) (node (lf 125357547602052) (lf 102260219002934) (lf 125357547602052) (lf 125357547602052)) (node (lf 140203773452463) (lf 7231916385199915925512) (lf 140203773452463) (lf 140203773452463)) (node (lf 3490145) (lf 8191264189316566958122) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1597575) (lf 11543085063) (lf 1597575) (lf 1597575)) (node (lf 6862972516324592599178) (lf 136350985551916) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 119860928987282) (lf 1026926274868215872) (lf 119860928987282) (lf 119860928987282)) (node (lf 1007725) (lf 972885281047347212) (lf 1007725) (lf 1007725))) (node (node (lf 774698310208405636) (lf 139646432886795) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3959857203) (lf 15435874388) (lf 3959857203) (lf 3959857203)) (node (lf 1153045214564942040) (lf 1035953265466703948) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326223) (lf 7231889373497756303386) (lf 3326223) (lf 3326223))) (node (node (lf 84022336846697872777953286) (lf 1117015860944044043) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1144019871287689374) (lf 864793387331960884) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 66527500755017) (lf 118759067967536) (lf 66527500755017) (lf 66527500755017)) (node (lf 3408193) (lf 7453340379872779288612) (lf 3408193) (lf 3408193))) (node (node (lf 6375858207) (lf 774704902646890524) (lf 6375858207) (lf 6375858207)) (node (lf 126457193447558) (lf 5100863542) (lf 126457193447558) (lf 126457193447558)) (node (lf 974931) (lf 8191246156226359771144) (lf 974931) (lf 974931)) (node (lf 3359091) (lf 1044953872617766960) (lf 3359091) (lf 3359091)))) (node (node (node (lf 303109) (lf 15301959780) (lf 303109) (lf 303109)) (node (lf 103915460059301) (lf 12885426230) (lf 103915460059301) (lf 103915460059301)) (node (lf 12765696389844703002698) (lf 9371972915721065496640) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 14093884496544365527102) (lf 7010456384819777716246) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1695889) (lf 1026926274868150279) (lf 1695889) (lf 1695889)) (node (lf 12886417560) (lf 136354743648356) (lf 12886417560) (lf 12886417560)) (node (lf 15504007363) (lf 1008926169741606998) (lf 15504007363) (lf 15504007363)) (node (lf 3211553) (lf 8781650062872800903194) (lf 3211553) (lf 3211553))) (node (node (lf 101165338640520) (lf 10200973336) (lf 101165338640520) (lf 101165338640520)) (node (lf 1153027620231119024) (lf 5771952180) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16040878251) (lf 127557845344360) (lf 16040878251) (lf 16040878251)) (node (lf 3162443) (lf 909828290939273254) (lf 3162443) (lf 3162443))) (node (node (lf 2885984291) (lf 1008892084880850972) (lf 2885984291) (lf 2885984291)) (node (lf 99739700883462732043010058) (lf 136347495596086) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1859795) (lf 6493947545257412608012) (lf 1859795) (lf 1859795)) (node (lf 3441021) (lf 127557845844072) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1630343) (lf 94563771711499) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 126456320278586) (lf 4228259887) (lf 4228259887)) (node (lf 15101305051) (lf 136347495596104) (lf 15101305051) (lf 15101305051)) (node (lf 17249018049) (lf 7453250300183650320406) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214731785) (lf 9328820300) (lf 2214731785) (lf 2214731785)) (node (lf 105015911211163) (lf 1026915279751790636) (lf 105015911211163) (lf 105015911211163)) (node (lf 9003056068993060733092) (lf 909801899371872264) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260715) (lf 111063023042592) (lf 3260715) (lf 3260715))) (node (node (lf 120407060603027) (lf 1008889885857595416) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235375299) (lf 139646433132596) (lf 15235375299) (lf 15235375299)) (node (lf 1941677) (lf 7453178234893030866952) (lf 1941677) (lf 1941677)) (node (lf 3490133) (lf 8560199068592405823526) (lf 3490133) (lf 3490133))) (node (node (lf 55528894275619) (lf 85767544700956) (lf 55528894275619) (lf 55528894275619)) (node (lf 778319) (lf 864793388674187322) (lf 778319) (lf 778319)) (node (lf 8523800663) (lf 118756651302924) (lf 8523800663) (lf 8523800663)) (node (lf 83572212269080) (lf 8560181070686570725444) (lf 83572212269080) (lf 83572212269080))))) (node (node (node (node (lf 286739) (lf 837755296490422283) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 8486529180390187106332) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 794701) (lf 1144016568389894202) (lf 794701) (lf 794701)) (node (lf 141303956185305) (lf 8560081960708442816524) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1155085) (lf 125351036878859) (lf 1155085) (lf 1155085)) (node (lf 4362477613) (lf 16643981384) (lf 4362477613) (lf 4362477613)) (node (lf 140202699612319) (lf 136347495596108) (lf 140202699612319) (lf 140202699612319)) (node (lf 3293449) (lf 882790193923620890) (lf 3293449) (lf 3293449))) (node (node (lf 945853788618670227) (lf 136348770959444) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 69823216705591) (lf 8265123224305089069100) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407143297191) (lf 101166210785318) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424567) (lf 7453250307880231714852) (lf 3424567) (lf 3424567))) (node (node (lf 990895282651873420) (lf 105563585773596) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 43435608825923) (lf 1026922976333217846) (lf 43435608825923) (lf 43435608825923)) (node (lf 7449976881) (lf 882806691161735176) (lf 7449976881) (lf 7449976881)) (node (lf 3424613) (lf 118759605272624) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1335443) (lf 442379) (lf 1335443) (lf 1335443)) (node (lf 59926672416811) (lf 12885426228) (lf 59926672416811) (lf 59926672416811)) (node (lf 52232641470487) (lf 1116998268757835840) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105533) (lf 972886380558991372) (lf 2105533) (lf 2105533))) (node (node (lf 253969) (lf 102259682131979) (lf 253969) (lf 253969)) (node (lf 12550824083) (lf 15435874390) (lf 12550824083) (lf 12550824083)) (node (lf 140752589668568) (lf 123151745466452) (lf 140752589668568) (lf 140752589668568)) (node (lf 3162391) (lf 8781415875692177211418) (lf 3162391) (lf 3162391))) (node (node (lf 83573018345606) (lf 1144039658134208523) (lf 83573018345606) (lf 83573018345606)) (node (lf 1581121) (lf 1026922976333217844) (lf 1581121) (lf 1581121)) (node (lf 8121032777) (lf 14497022069) (lf 8121032777) (lf 8121032777)) (node (lf 3547567) (lf 8560172045895129923620) (lf 3547567) (lf 3547567))) (node (node (lf 12819095703) (lf 8412490002516081475612) (lf 12819095703) (lf 12819095703)) (node (lf 57729259987013) (lf 139646433034294) (lf 57729259987013) (lf 57729259987013)) (node (lf 1007667) (lf 1044953869933412360) (lf 1007667) (lf 1007667)) (node (lf 3375481) (lf 999903583229689918) (lf 3375481) (lf 3375481)))) (node (node (node (lf 13221568645) (lf 16643981323) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577741) (lf 704566) (lf 130304007577741) (lf 130304007577741)) (node (lf 104576584825607806998102042) (lf 5771984968) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140204310388927) (lf 882787994900365334) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1302663) (lf 5100863499) (lf 1302663) (lf 1302663)) (node (lf 1531963) (lf 864785690750517292) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 1144037459110920278) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 891803990382395424) (lf 3178789) (lf 3178789))) (node (node (lf 1269787) (lf 10201251864) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 126450682888244) (lf 5033730115) (lf 5033730115)) (node (lf 130857723248810) (lf 7231754255613330292744) (lf 130857723248810) (lf 130857723248810)) (node (lf 3457357) (lf 1071957877524906022) (lf 3457357) (lf 3457357))) (node (node (lf 3422904355) (lf 1144000075715231772) (lf 3422904355) (lf 3422904355)) (node (lf 14698504387) (lf 125351037157430) (lf 14698504387) (lf 14698504387)) (node (lf 991349) (lf 7305604284502109274124) (lf 991349) (lf 991349)) (node (lf 3359103) (lf 7453367415764194721854) (lf 3359103) (lf 3359103)))) (node (node (node (lf 9740205138888510980100) (lf 1008900883859898412) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449468971) (lf 12885524544) (lf 7449468971) (lf 7449468971)) (node (lf 1826911) (lf 136347495612488) (lf 1826911) (lf 1826911)) (node (lf 3187075) (lf 855785094336987158) (lf 3187075) (lf 3187075))) (node (node (lf 270353) (lf 119856096297036) (lf 270353) (lf 270353)) (node (lf 855787295844155546) (lf 8412580083304722071596) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 61029942616135) (lf 999876090942701580) (lf 61029942616135) (lf 61029942616135)) (node (lf 3440941) (lf 909831583300042784) (lf 3440941) (lf 3440941))) (node (node (lf 8043492070650799079562) (lf 8412580072309605793816) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 46734412128323) (lf 136347495612468) (lf 46734412128323) (lf 46734412128323)) (node (lf 7449927727) (lf 891787497707929608) (lf 7449927727) (lf 7449927727)) (node (lf 3424599) (lf 8781650069469870669862) (lf 3424599) (lf 3424599))) (node (node (lf 10773348923200854310916) (lf 1026906483658915868) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6375989319) (lf 9150449853951027707962) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 972867688861040652) (lf 7986667575) (lf 7986667575)) (node (lf 83571944030232) (lf 8560289157077627813956) (lf 83571944030232) (lf 83571944030232))))) (node (node (node (node (lf 1106053) (lf 85771235721244) (lf 1106053) (lf 1106053)) (node (lf 10994466657705893576714) (lf 102266124582956) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5839167571) (lf 8412697184591615311930) (lf 5839167571) (lf 5839167571)) (node (lf 9445854497302812360920) (lf 118759604977676) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 81000834017446539126980612) (lf 105557411676171) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106114751766673) (lf 15033172044) (lf 106114751766673) (lf 106114751766673)) (node (lf 9371954918371161129118) (lf 136347495612492) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3260685) (lf 6272631660065350516762) (lf 3260685) (lf 3260685))) (node (node (lf 5704491033) (lf 123151745466379) (lf 5704491033) (lf 5704491033)) (node (lf 106115691405471) (lf 102258474139700) (lf 106115691405471) (lf 106115691405471)) (node (lf 9076843046387410583718) (lf 909818392448942118) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440955) (lf 7453277329477995986980) (lf 3440955) (lf 3440955))) (node (node (lf 2214846487) (lf 10469687324) (lf 2214846487) (lf 2214846487)) (node (lf 56630687899719) (lf 105557948629046) (lf 56630687899719) (lf 56630687899719)) (node (lf 893033) (lf 1044936277747367944) (lf 893033) (lf 893033)) (node (lf 3424615) (lf 8560172052492199690288) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1089541) (lf 12885426187) (lf 1089541) (lf 1089541)) (node (lf 26941055082509) (lf 704564) (lf 26941055082509) (lf 26941055082509)) (node (lf 12618104422856248672326) (lf 1026926274868314176) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1941693) (lf 972888579582279692) (lf 1941693) (lf 1941693))) (node (node (lf 385035) (lf 1026922976333217803) (lf 385035) (lf 385035)) (node (lf 30239992635415) (lf 125358956118106) (lf 30239992635415) (lf 30239992635415)) (node (lf 6778806339) (lf 1117012562409111636) (lf 6778806339) (lf 6778806339)) (node (lf 3293463) (lf 909828290133966874) (lf 3293463) (lf 3293463))) (node (node (lf 2214797335) (lf 6346382606463792283672) (lf 2214797335) (lf 2214797335)) (node (lf 175926222913568) (lf 105558888153140) (lf 175926222913568) (lf 175926222913568)) (node (lf 15638249700) (lf 127555697860712) (lf 15638249700) (lf 15638249700)) (node (lf 3227973) (lf 972888581192892452) (lf 3227973) (lf 3227973))) (node (node (lf 53330676293661) (lf 85767678754844) (lf 53330676293661) (lf 53330676293661)) (node (lf 57729259986953) (lf 123151745384502) (lf 57729259986953) (lf 57729259986953)) (node (lf 111830139851395718072385586) (lf 7231799293808627335180) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3473785) (lf 118760410644548) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1105927) (lf 94567328546860) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486564) (lf 16643981366) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 122610245066955) (lf 126450682921032) (lf 122610245066955) (lf 122610245066955)) (node (lf 1153061708850118846) (lf 1044917583901622294) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 1695903) (lf 9328836680) (lf 1695903) (lf 1695903)) (node (lf 11585104751532957909018) (lf 981879282806980652) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 107598678076773038304280644) (lf 8412724223781565628506) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162407) (lf 891809487940616224) (lf 3162407) (lf 3162407))) (node (node (lf 50031738740763) (lf 774702702281457688) (lf 50031738740763) (lf 50031738740763)) (node (lf 13356277955) (lf 119852807847988) (lf 13356277955) (lf 13356277955)) (node (lf 1941613) (lf 7231799291609604079624) (lf 1941613) (lf 1941613)) (node (lf 3211601) (lf 8781505954281794551846) (lf 3211601) (lf 3211601))) (node (node (lf 15235063971) (lf 9150422815860589019164) (lf 15235063971) (lf 15235063971)) (node (lf 42336231399437) (lf 1117015860944044086) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040053) (lf 8781343810401557757964) (lf 2040053) (lf 2040053)) (node (lf 3506559) (lf 972886383914434622) (lf 3506559) (lf 3506559)))) (node (node (node (lf 79174032212100) (lf 3624304651) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879702699) (lf 123158187999296) (lf 11879702699) (lf 11879702699)) (node (lf 69825498701911) (lf 1035947767908483144) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293443) (lf 7453340372176197894166) (lf 3293443) (lf 3293443))) (node (node (lf 96766755176584) (lf 125353654517836) (lf 96766755176584) (lf 96766755176584)) (node (lf 12685107373) (lf 1035922479140896812) (lf 12685107373) (lf 12685107373)) (node (lf 65428391780423) (lf 765696606900404250) (lf 65428391780423) (lf 65428391780423)) (node (lf 3178801) (lf 1044943972181000224) (lf 3178801) (lf 3178801))) (node (node (lf 1286173) (lf 1008889885857742872) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 1026943867054456884) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826438291503) (lf 7453223270889304653832) (lf 69826438291503) (lf 69826438291503)) (node (lf 3440987) (lf 909828291207708714) (lf 3440987) (lf 3440987))) (node (node (lf 125355869642914) (lf 981870486714155036) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972619) (lf 981886979388538938) (lf 14966972619) (lf 14966972619)) (node (lf 139654621749478) (lf 8191102043237306908684) (lf 139654621749478) (lf 139654621749478)) (node (lf 83572212531224) (lf 8781650087062056714310) (lf 83572212531224) (lf 83572212531224))))) (node (node (node (node (lf 1597573) (lf 1008892084880637963) (lf 1597573) (lf 1597573)) (node (lf 11611234467) (lf 11543429164) (lf 11611234467) (lf 11611234467)) (node (lf 5839151123) (lf 9371981919621785370682) (lf 5839151123) (lf 5839151123)) (node (lf 9445854496202495295672) (lf 7453340366678639755276) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 95118293082253) (lf 9328836662) (lf 95118293082253) (lf 95118293082253)) (node (lf 105564995960976) (lf 704596) (lf 105564995960976) (lf 105564995960976)) (node (lf 6510338081) (lf 1144034160575987788) (lf 6510338081) (lf 6510338081)) (node (lf 3211535) (lf 828753601236353050) (lf 3211535) (lf 3211535))) (node (node (lf 10182836931263069306884) (lf 1026940568519524363) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 140200551866543) (lf 5771804724) (lf 140200551866543) (lf 140200551866543)) (node (lf 7047274597) (lf 101166881873968) (lf 7047274597) (lf 7047274597)) (node (lf 3211583) (lf 882806693040783396) (lf 3211583) (lf 3211583))) (node (node (lf 4228112411) (lf 136349911810076) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 981890277923356726) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1657385143260479536) (lf 972885280778911752) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3408241) (lf 972888581998198832) (lf 3408241) (lf 3408241)))) (node (node (node (lf 4630585349) (lf 688139) (lf 4630585349) (lf 4630585349)) (node (lf 11068532857727317475340) (lf 15435874356) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15034163352) (lf 1144019866924793920) (lf 15034163352) (lf 15034163352)) (node (lf 69826438225983) (lf 1044953870201847820) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187979) (lf 105558753935371) (lf 1187979) (lf 1187979)) (node (lf 11437512784544503578662) (lf 126458870415456) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1876195) (lf 1035953265466703956) (lf 1876195) (lf 1876195)) (node (lf 3277083) (lf 972886381498515482) (lf 3277083) (lf 3277083))) (node (node (lf 101715094462601) (lf 702645110525100056) (lf 101715094462601) (lf 101715094462601)) (node (lf 141300197695665) (lf 1116998268757737524) (lf 141300197695665) (lf 141300197695665)) (node (lf 16040960203) (lf 1103509465208782916) (lf 16040960203) (lf 16040960203)) (node (lf 3227975) (lf 7453277330577507614758) (lf 3227975) (lf 3227975))) (node (node (lf 87046201075363972919787536) (lf 864776894657511452) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 7047028745) (lf 5772050486) (lf 7047028745) (lf 7047028745)) (node (lf 2007219) (lf 8781325796003048243212) (lf 2007219) (lf 2007219)) (node (lf 3219847) (lf 1071965575314260038) (lf 3219847) (lf 3219847)))) (node (node (node (lf 581639) (lf 94563100622859) (lf 581639) (lf 581639)) (node (lf 8707709976289488437388) (lf 12482871354) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 999920078253867210) (lf 119852807913544) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17249067257) (lf 828753600967917590) (lf 17249067257) (lf 17249067257))) (node (node (lf 1140957193) (lf 136348502523976) (lf 1140957193) (lf 1140957193)) (node (lf 105016045559979) (lf 94563100704812) (lf 105016045559979) (lf 105016045559979)) (node (lf 128108474425541) (lf 9372063005305799114848) (lf 128108474425541) (lf 128108474425541)) (node (lf 3309863) (lf 1071953475719790624) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897410068490) (lf 1026904284635496472) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 13624729795) (lf 5772050484) (lf 13624729795) (lf 13624729795)) (node (lf 7315693645) (lf 8559964864919107715080) (lf 7315693645) (lf 7315693645)) (node (lf 3375445) (lf 972886382303821862) (lf 3375445) (lf 3375445))) (node (node (lf 12013887651) (lf 8486367050803601473564) (lf 12013887651) (lf 12013887651)) (node (lf 12249124496039062568972) (lf 1144040757645852726) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8121147495) (lf 855760899175350284) (lf 8121147495) (lf 8121147495)) (node (lf 702645106632753163) (lf 999917877283504190) (lf 702645106632753163) (lf 702645106632753163)))) (node (node (node (lf 106507) (lf 9328721972) (lf 106507) (lf 106507)) (node (lf 11745452199) (lf 139650862661696) (lf 11745452199) (lf 11745452199)) (node (lf 69825364418639) (lf 1117015860944044104) (lf 69825364418639) (lf 69825364418639)) (node (lf 3482023) (lf 972886381230080022) (lf 3482023) (lf 3482023))) (node (node (lf 679955) (lf 9328836692) (lf 679955) (lf 679955)) (node (lf 12684992669) (lf 1008900880974053420) (lf 12684992669) (lf 12684992669)) (node (lf 128108608643271) (lf 909811795379175450) (lf 128108608643271) (lf 128108608643271)) (node (lf 3375413) (lf 1071967769371164704) (lf 3375413) (lf 3375413))) (node (node (lf 2214830093) (lf 1035911484024651800) (lf 2214830093) (lf 2214830093)) (node (lf 97926681079912863791333380) (lf 1144050653250650164) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16040911023) (lf 7453232278088559411208) (lf 16040911023) (lf 16040911023)) (node (lf 3244383) (lf 972885283060613162) (lf 3244383) (lf 3244383))) (node (node (lf 1368103) (lf 1026906483659014172) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 1144016568389795898) (lf 16040845519) (lf 16040845519)) (node (lf 206716307161204) (lf 7453250294686092181516) (lf 206716307161204) (lf 206716307161204)) (node (lf 1008889885857349643) (lf 1071984269159415912) (lf 1008889885857349643) (lf 1008889885857349643)))))))
set_option maxRecDepth 524288 in
private def p29255 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a28c5c3bb0825462606380d90539276e19889daa1730ae485c51878436003c0ac420d80ca08328c2c039012d460e063829ea303440c372517d87c601641a9917ca2ff01648bec3b5074145ee12590dca2f308a414e51778186035414e5175860606e28b9d1030eb145c61179022a2df1a7405e41fd83fa080a8b6c303061629aa3d4c7c50f5216da8b5c307148945a61ab8382a2c701648b1431185a20c42851d0a300e1459e073916580b201c28b1c03d00d5458609d80e704ca42e2875c32f053d42e602c90eb0f061b7c100800f000a42e2875c0590d1e1adc87547218f361c8285fc0bd217e06fa8afc32f22bb08a414c515b84960a828acc101033a020c16882b902b244fc8abd0e50d7945563c186e8a2a7018c0d8812c8e6f1eb439b515183a6096a097c063025d453e19d829e8d4f1a9c05e514d80a209248a5c1d303e9452634f80bca18f0b4405e90c702b11aae01d805901ce05e403686ab023d451e0798298a28b44140dc514380b2037c049806d2283440c34a513f8202049a89ec47119b944ce06a9132842b020c10a511d8b9e447289dc307066544e63e987158f8a1c5289bd0e50d9144d63cd86e6a267030c14f513181e6448a897c75d0e461a6a1d1c357074544b637487830d3144ae079824b053144a613c829ea24f021c079824b21e944963d98728a247092c14e420784f2081a2fec5fd224318a43d887c50f85447e30a82ca8d031a043b347858f0a128288ec5dd0bf9446e3e987758f8a1dd23d9c7b50f65446635280bca22f1dc43c487d68ec31f143b0505b8dc2416c14950f18392423687890a68e270ccc84687128c8b179c23b8644a22b0a9c15a509785560c3c16b47cf8fa21f3c84b46ab8d561efc344511383560cb2888c0f10cf543fe2ea90fe8257018c0d7812aa1ff0a9c87f510f842e431605e90c50dc544363de86e0a21703c403a5109809a01e2883c7ad0db5441636491038f5a1a2a87dc05d21f5440624e81bca1ff0ad40ee82d6a1fb1f4438950958baa0ad484a85fca1f700ec03546938f7e1a4a811c5b70c52408c3d341578d3a1b8405e8157043543e634286448f17404c3c550f789b242be2db90af0f1543d602880a2a1e7020c02e81c921da43c610b86d921bf1efc371474380ba43b2353c69d0f7a1a4233dc0870096028a33cc743017a19ec353466f8dae1b7c33786790d0e1d0486f46a18d4202f286fd0df00dd1cfe3d6873ea1df1b5c876c1c9040543ae0358003024d43a60269032a1cf024c14986930f7e1be2870d0e1017943963d686b2a1c71acc3d686a0a1c31a8c8268126a1bf001c1d050dd80a207d286dc7bd0d5d436609a8074a1af01ac851c0bd21461a1a86ac28521a7019410350d18f361afa85ad0b50dad433e0ce8126a19b1ef436b50cb80c201d2864c3f709351cee3de873aa18f1aec862c7bf0d3d430e36281baa1830cbc1f081b9017a42fe85186c482e302240b850bd865a09ec1a450bb81860a6235ac6b50f361b7285cc12700d642de35790b58f7a1a1a859c6c721631efc35550af8fa21e9a856c6790dbd42ae0258074a15309ec079829c83fb1b7c05e86790d4907de0fb801d03f905d60448174a14f07241004175820a05d2852c293017a1bdc851c7bd0d3942860e882068f47167c33fc67f0f45427e2ee8643213b40542fd509b80ce0d5c1d35099803e00cc0fa50818c861a163e786850f831f04314501781ea0a72388c08902e9129e2ee9016864f0fec2534325864e035419246838d061c420eed0810e25076e0ed81dd0b991a0634087b8a12f17748425079a0f21c4a84ac7b10e031f14380467d8f6619f4849c729066542462f58397086d423e06c8498a11b1a14392508b8bd21912844c7250e171f443855087836e0cd2842c6210c891c0e38183350cfa1ca2841c7cf21031f4437f50438c52410c38145ff8b9e17fa3d5c7ab0b6d1d8e3da8762a0ff17c432b507d8ef21e2438d475f8ebe1dce3e88772a0f71dcc83cc7d10f5d41de33e870f058141d62db87770f6a1eaa3b5c7d10ed541ce3da8702a0e317bc0928438a0df0bf431d506d8502089a3c2c7b30f6a1e12835c65f0c3141a62f4830b057d419e2e984170855419600d80310705418e0ea81d305e1418618c82eca0bf018407a807480f3018403c502b86be40aa82ec3b31b49187e332861ea0b71ef437b505985ee0bc282bc0c3018e124a82ac3fb0362124a829c66320a30bec31d504f80ce0e8a826c79b0d6913fe27f85070b99412e06680d3006941262ac90478ba21374822c6290f1e410e3da87c6a08307540eb85cca07f019c1fa83a2a07b17c4248503b87fe036a81cc5f30c391df63de877ca06f175c30f50358bae17c430d407780c203d403b503380c201da818c4130e761ef43aa502f8be217d4299502d84fa1622815c08d07ea0f4224ac06706ae0e92248c49501ae1242814c62906661f0c3e28726a04f111c812c6290ee6408e3e887c0a0430764113478d8f8a1e3280fc23b203b18a437887a50f91406e086818aa033173c2ee86210a2e146c28e856b202f17f432190158f5e404e3e887cea023173c2f085fea01f04340b7500d8b9e178c2ff500b8b9e17fc2d482b4a0131894155830305a9083e0ec827f041d401e3118471083a111a802c28f0aba08ea2fdc5cf0bf5400e20684111945) (ReplayFast.packedGroup 6 0x6d47bb46b380ba46b4372407584ce020c0e486b300ea3744749822d042e1b8c3df86f90cf501d60e4826700ea385477380e3045a05ec37b471f81f20eac357c17902fa379203ac13f04ce020c0e482d104361b8c3df871f0d3e1b943d686db033e0174031820309da39dc116822b1bca37b40768331009a02f4189856d00ea0f8431e86af1c7939de133808305a2086c37187bf0df219ec6f280e302fa1bde04182d104361ba43c186990756000c049467b84ce19ea359c6b3036a3ada359c1c904ce1acc35dc0fd07551ace0da86a582f23b9a33dc0ed06620a4a1d5c083033e0b448db8158873b099c79d8ea10106067c1688ed101da0e746fa822d02f6086437487830d321b0437b439d836a3d1a15dc0830d961b1c3cd87bf0dce1aec8c341b58096018c8ce415782ae06d47a98f911d723dec73b82650102072477780ed05760c4670f822d02f6085c37487830d32010404942bb9d723bbc080819d01020c4402580f101da018486c82ba862303c411590e91e4d0aee0e4826500ba018410b90f30dca1b8c27687ad0f7e1acc34f8129017a0e741f090f4836b0aec7588f3f1ee639ac040819f05a2040413881c90572086c37286e30dd21eb43df87830d661c7c3608347062205640da8ed88577099c15d83ab0cf63aac7338dff0102067c15c80e30d4a3c3c0268ed5066205ec36f8e5b826a01e236fc19f068e44dc0dc46a581c601740e282370086080436f87830d4a1a6405e8403012d19ee1338083039219ec7248db9033e0b44071822d04361ba43c186990d82394c0bd86f78126000c0ac46af818a162233dc2b90392020c02e82670cf63744116908c8cf70ae40e4808300ba099c16891c08757099c79d8ea11cc637d4041819f05a2040411682190dd21e0c36091bf02b10aee03080f100960aec1d58eab1cce43640cf80f104ce0d1c35787bd0d8a1bdc76a80ed066206e40bb91910cf50eae1d58e491f9e396c0768e929f9f012c078806121b1396e15c81a30392099c74983311f9e1eb472d4fcf810603c436486e50372085c0bb82290cf5396e02e86b323550eae0e4808300ba099c168821b0dca1b8c3d687bf0d661b6c36383ab01da465472943ab809603c403090d9033e0d1c729833102f206e21a3c19f00ba0ae489f42bb9d420aec0768ed08577012c078806121b2398c080805b033e3cec16880831a2e03c4133834702ee437437286e30dd21eb43df87830d661a7c38f86c1227e04a405e815f0576107423c84470ef21e243eb8ed106620c4c2b88640868f398c080819f05a2020c0ac86bb0f7e1b1c8cb8ed082af0d1c7a98f911d723dec6cd8e7702ae04ec777415782ae0eaa203c35709c20e121d1c0870452029a0abc10101d20724040826500ba00ec87d86870f7a19b436b8157002a080c1f0834b07323f5403383a2875703a41328eef02f2396a038c2170dca1b8c3d687bf0d161a7c2038070874701741d183ab0d0e13b43de90ee874701ac01f83a31f9d43d61d48fd49cb704ec080819d010201740ad86bd0d761eb43df868b0d3e1b1c03880bd080a06ea35fc08123710d1e1a38e5b1e7e3cec7508e6301060b440cf81010d7e0564878c1791da143760418087043608640e3822921ea3c2a741c6e50dc61eb43df86b30d3e46f409446bf85a2020c13386bf0f361b9c10d82190386071c11490dd1e15396e1a3808700ba09c487882b91c9239ac6ad8e670102067c07482d10392086c37286e30dd21eb43df87830db61a7c36386f90e3e1b0410180bd09da0f848dd844323863a0c729833106260a4c2b8863d045208ac7428e5b0b12014406280d50146125c0bb9100a38703a405e847d06260cc472951bb810203f40af50f1a1e2359c7588e490346458474950f184e2017404091c321e146d609a82c6a1e3067c8da8f72868f46ec87883471e7e3cec6bf8ea11bea099c04182d101d200e411682190dd21e0c34c8093237f05ec768434785720d1c72450f1a37643c48dd8081033e46fc79f8f3b1afe398c6fa826705a2016411682190dca1eb4359913f02763b428dfc19f0102017413891bf1b163dcc7358e0905a2072408080df0072086c37286e30f5a1efc33986db0d3e005410280bd238f0d2c1cc84ed07c23e648e2c067075546fe138805d010246fc8e1c2d10392470610d86e50f5a1b6c85351bf833e46d673391b51b0546f623c80bca3773d4c7c88eb91ef6366c73b8e1f00ba099404081c901d2067401c822d042e1b9437187ad0f7e1a2c34f806f080f101c05e50f19d423ac46e88eab00ba09c403f822d21e146e60af91b7a26a086a8dad1611da944d689a86be868f020402e8271057239ac6ad8e671b7203a416881c9007208b410d86e50dc61ba43d687bf0f061a2c37c869900d60a4c04981b51ca50d061a3862f0681417e026905ea3671a448d8c7bd0d7146be03f80e3046e010c04951ad8f5a1b4c36d81ef0a3e080a8d5c0fb026e049a8d4c25d234f03cc14f50a180ca42828d2c1d123470a1c86951a183a207ea8cfc0c3018e126a862d0c504351a8e35180bca33b04fc885515980ba4562353c6a7012d27464de830b13a1466e13e829ea33309ec1965197866206e28cac2b9214d464e39d86868cf30164042867922f946461148292a31f09ac85347498f7e1d228c6c08b04ee036a871c0bd21c6)) (q (ReplayFast.packedGroup 6 0xf9477a51438512195289bc1311ab5433e86780e3226e379289fc34d074144de6b88ee71cee051477c512d8ace095a867cf650392098c8678de5045a085c8aa869904b3379435780410125095612c863704a9433e7b28075219e35c286cc1f503ae154a867c3011a0a341c8678ecb01e243a2867c1c904c608ac02390d9219e085a1b9c1c904c608ac3d58373042d1b4e17e818a8d67194c144832a86e7072413186e5220e08042f686d30d5a455402e8083008e1acc1b95115a08a136a1b9c047002a07b40f7812109720acc2ac837309ae106c857510b835e04c2880c093000a085a87fc101032a1a4434b91b10d9605640dc82cf065e0c8a86ec77308e6111a7b2ced100ea43747b28d7ea1f7440c03550f9832a05e401d869ca1eb071c01e821721e746040354f6580b203b40ca8d171a2a098c0418179027a03f401d806b0d3a1a1c344868d065e46c43a390b10d9602f40ad812103760b3c20c8473064a111c7b287730ca61f042c78f68a1bb3b4486e8df502f63d1c7b182631da203b46fa822d21da442478550ef8ace096a876c043038e439e049912d042d437673b8f471ec705147b150d9810608ac0e386baa19f1b9436981ef0ab242de31490ab8e5a0cd21aec35d06b61732853c05104a6029a84fc1a10e8d3f5603590b71fa9425e144864b065540d632f9034a11b1c2c37f508b8da61b92836c6850c8141ae0be8e82a0b709940718043046e1f3281fc7510f8540e620c837508553a0e07e83aa8fa3069474146bb84c61aea37bc26d0ded1f3603f90e68d4f01fc35341fd80ba07f23e5c62121f119e61f586788cdf017c33743ab84da0eaa3e4c0eb23151aae07e86aa8f8f01fc8a144a78c42129a3e2c19723551efe07a90aa8f7b065c8b047b587ca45fa3d6c07f23091eae13590f28f4f189487f47a58c4a425a3cec621213d1e6e310908a80df0164037406b80b201aa036c05900d9113e311844e8897188c22544478c46111a26dc5d109b50566040815884030174100409780fe025a10bc083042d056e040815a82bf02040af43a180be0e82049c07f01250f2604283c8873f017c1cf415d81020572102c05d0409080e02e82028253016c094412780b6049a1e3c085078d025603f8094813301fc04c42b58baa0ad210dc08304351906310864085ab189416a444d8c461132224c62308910b7631282dc85b7189416d42d98c4a0b6216bc62505ad18062e786008857174c21546438c42190a323c6210c8d0866041821889bb174426e44d78ba2135a26cc5d109b11e5e3da87aa8f231ed43cb476f8f6a1dba3a2c7b50e891c3e3da870e8f1f1ed43c747898f8a1e9a3a6c7c50e991bb63e286ec8d871f1436146738f5a19ca369c7ad0da51ab63d686ac8e8f1ef48b7466d8f7a19b2397c7bd0e8d1cb6397872c8e3b1cbc38e47098e5e1c2237ac72f0de91e1e3c487868ef31e243bc47718f121dc23b3c7890ecd1d463c4875086ab1e941aa474f8f4a1d3a3aec7a50f2116de3e885b68e471c8c3ae47398e461ce23c1c7830f391b563c186d48f031e6c3c046cb8f361b2a338c7bf0ce11cd63df87348da31efc36846298f9a18a23e1c7cb0c511e9e3e186288e631f2431446778f8e18a22dbc7a70b6d0d563988354802b19dc00a46758cea0052339c673002919c633880148cdb19b400a469d81ce016434e502180b20654074813d007605e434e500f80ba463a7eac10100b6433a05ec195017939de07886f98096432a103c065040d1bc62ea91148c8b188432246e9811641b2371c5d720d5187e2eb861e8dc3175c81c43d1811a0f42055c0870155029e04380a689cb1764272420b80ca082a104c0650411089e04582268db7022c81046178bae185a099c063026501ee030807a814b021c05240a3810e028a054c087015104b6031812c89c7176427144eb8bb213aa273c5d909cd13a62ec84e88c33175c30c461d8bae187230dc5d70c351a7e044900e82df02240b7416d811205b20b9c08902e50e9e03383a68753019c1d4431186be40fa03bc04d00ed083e032820e82af198431d407582ae01d47a98f911d723dec132808103923bbc07683111f223bbc75c8f7b1a7634e434f86b91b351b5e36481b88d77416c10b46b981da06540e4808104ca017407e813d02f200ec87d86870f7a19b435c86d70dc2005405e815b21da429c10b84b908420b4c2f691708d3f1a7c09f8faa8d3f012c031910a8d3b451403543a5845207d203ac0751d623cfc7b98081033e0b4413881c904361ba43c186c11db202f604080fd02f2056203ac075017a3aac79d8d83033e3b5419883a48d17132c01a43a581d204f40bc914521f50e7638283918f4a1bc205ec07502ae0e741c88d671d260cc40cc80e900ba020c133813d21f61a1c34587bd0f5a1a7436480bd081206fa1c8c06304ce020c0e482d104361b8c3df869f0dca1eb436d868b0ce6067c02e80fd075605e46b880e9007602f4876801500de0f84276834b07220e9477a439d84ce35fc7508ed101d2067c1688331027a05e40dac2bb0371062607490fa8263018c098407582ae01d47588f3f1ee609c40e481891c123b640bd86ba831306d47c6407582ae099c1ce80751d56020476a80ed06621be46ff817b1faa39dc7bb4187831218e40c34fd5806e0134787823721cd39de09f80788df3) (ReplayFast.packedGroup 6 0x1847b187be80e301c403a8f8c9cb704b4018904e9b1706ec04a8d2d8d261b1a03ac07100ea3dda692c03902f61a7211cc3ff0471348e1fd91c49a170a2481d438f87f60ea2128c4bf0aa50546262851680eb01c475b838f026a09440e4826500ea08b4038815102f64084675803700f2364a1c7c0711d6e09440e4826500ea08b410b91550d321b9c36580e3010601740a8819502f606ec88c8401013101d60388eb700e238540a8825100e201d41c78d928d7344140dd447986ae0e8e1fd904e871f34ac69686b88473194c37c407581e20e8a038c07500e208e479f8eb11ee6382476c84791b1609ac0e4817b19d608d401c813d01c2346c0ca808100ba3494691830101fa3b2c1698d0b0cda1d1c1a583e11cb601b41c78f989cb7038434686cb205206e223cce091e7e09ac7588ed902f6038468d8f17009a010472d8f3f04d606540e480fd1d960b4c040805d0602342c86d91b10e8e056c23c81291cd606bc09f813088f3110c1f084791f4206cc24d865307d23e8a68dc23121d933ae01c80df21cd08e6038807504a2099479b82391d5637440e480ed02fe01047b242399f3e33ac6ff813d007205ec68d8d1d01da0c0403586870d1246c434990b1012608e4314871d01fa02f408f911f854e0b52675c265039233ac01c902099d733ac67686b89f3f3e7c6c1911f026a04dc733812b003601e28a1c3db0129447e7cf8dff02f6360c7c28ff89f3f3e7c8a180371cb6447a8a1c135039209948108137221636e2867c0c52147030c1914f9f9f3e428c867911f8082354a867c6af030e01046dc813f1269428e7cf81c904ca40846a98db9027e1abc7fcc18712693e7e0e4826500ba3fe47cf8101010203b46a9822d02f6447c10b4f9f8d5e061c0208f9e9ff3072413290211ff2354a810c0ed02f63d927fcc1c901da099435781871eca3e7e49a81451c6d3d9611690e69e6f3a4c0a88ed484a33a847b28f3a80e301d479b80711e7e3ac47b98d8b1db204f41284f99a09e3e62685c6a90d8a047c0dc8373856a1c04393833284a3039c0ca808706e639ac0d7803b01ce0654040826b21f201ac197868704a2031477c47a78a0647121b9c101010200ec13581c900ba01ac34390cd0e8e19b48e3874284a704a4826867484a303ac135805d00d61a1c77c874701a2433a038cf3700ea01c479d8d8301d23aac040826500ba0c0407e803b1daa06540bc813d03121a1c344868d23621d1c85886cb017a056c08f812103760a9c16a841908e61c6c3bc8446845f094c128863a80e3450c79b80751f3e01c467e8cff1ace07241318301027a062434390cd221a080410b821b045e0aac16b90fd0f8101c63d38f9f228601d41b98071026a030c0628263204206241978ef90d0d34261ab904e880700cc1c24071827a065406e81c900ba098c0418d0900e208a4685894b080606ec200840b2145100e06e805d04c6020c36284030e8d342e028817701551e9e8a18f3700ea0c047cf8ff91ace0724131813d0076062468586870d123a6c866910d216201441008743042e086c2f682290f4e0aac05182d702ee1c5c08f870f01f60b027fccf9f22860dcc7fc8051027a3422038c263010601c27fcc13d0392098c8b78ff89a1305e46844f9f82a23a4a79bcf9f009603c479b8f8521953cde02580f11e6e432c0a28ec0a2873d947504f9f9cee05147cf50cf87ce433c0d98fa0a19f0f841f480db05123e8a7c2c1451f09430e3a390c29e6f01a41b946f9851216221d1c1511eca1be409a81c9009601741d180ed032a098c041821721be45240bc80ed04c6085c37386cb081206ea1b9c1511eca0dcc03a47ada0c607d21b9c1950392098c3d6813506e603c40bc80fd230a433a1b9c7ad026a03b40e4805d04c6020c79b8ce719d205e407e83731aee014488f8ff8a26f04a48ab815aa23f065437390df21a21b2c8a4815b03760f842218473093a36ac0d984929ff30e8c10b4f37826a072413181451ff2085c11590e91e6d3fe6076819500ba098c04186e721be4344365914907c205e407e81bb02b612742218473223e124c7fc511f83663fe23d6c1950392098c3d680c301e205e407e8ecb059e433c09b9136a19f030c06280ed032a0174131808306460cb419781b90d8a1d1c2ca83e71b5a194c6d547ad8f5a39dc09b910b1ab53bf68a183228f5b072413187ad042e08ac1148e771aee341e02880a68f5b03b40ca805d04c6020c37390df21a21b2c8a48e7719ce33a40bc80fd017a06ec0ad81b906e60b3c239832f1aee0c946d590a70ca6154235dc02503e905467b281c904c6020c03a8301219e03a40a88d051a0e379411682170d76455434c87ad0ab642da77cc1c9221a086c167832282a3054409a8ee71df2167488f8efca30b0b3c765c159226a086a0a8d0cf1a163b2c0288d071a0a03a47b281c900ba098c041807501fa062401d86870d124334886866d216208043a18217043612e42f6822905a645c4167817702a2028c3a380c501860cb41f483e71dfe194c77d5181a20601ba8bfc3fd092945c608f917f0241342e0748263045643d2684c1c900ba098c04191710456342468580fd031200ec3438689219a443433690b104021d0c10d84b9023e04842f682d322ff1bc420d85b70dfd45c60e48263042e45be37291030311458602690caa28b))) (q (q (ReplayFast.packedGroup 6 0x40a224ac1c904d60e5410b822904360b3c13d833b21460a62081c26b092a1a1c0e4910d043618942b88ee71a56040a34cc063035e036a2b8c4950d0e09ac0e4910d042e08a4079827b06760a6224ac0f304f6458c8d3833b22463c82007c00f1d7215c4001800f00e2001424a8eb91ba200e413581c9072a01ac10d8687219a403c1818e9302fe1a7224aceb9092a15c60cc8e92892b3ae4749826b039212542b886870d1a433488686cb201e45d410d457181e6458c0358e9b006e092c85390d8892b03cc1358177224e3a6c87a822901510cf619e863a884300e41dd83db00da106e8a08094801f084c002800304d60724041805d001e0e5410d82d11c3e00e403586870d121a343a386930d963bbc0bd8f8c872b09ac041805d0dca437c8819107229201ac8b2874307c200fc01c839509da389424a8e2c801f01c40028003001e3bbc69d8d39020508668448332820709ac0e4808300ba03f401d817900d63b2c34386890d1a0b4c8d890cd0cda42c4365815b201e1d0c25c81bb084217b43609170801f09ac0e4808300ba0b4410c821b02ee1b9486f91272206441c8a4916300d645943a183e1007e0e542768f2b092a3cc2001c00500e2000c00781031acd10062c08654820703d413d829f06763ada007c26b0392003c06180f501e6354c6b8817b032a040c1cccd5b1b260d5416780fd1d95040e0ca827b04d607240808ecb059e0c8c19d8d92801f003c081425986aa0b3c10d86e721a202f46b84103874a364a04cc1030531003e13d800f013204ac12c8399032a3b9a1ccc26b1a360724790804d1dce0e6436281b9065e3d8c14c4399a21a0e6212cc259025704fc095836f8036432a04cc26b039201740da809904b2346c03b8f20857712fc271425982f63b9a04cc08f04f6020c19d82990d5e08a410b86e721be455436591490d3209643548098801f09ac0e482bb001e37940ca86af01fa3b2c1678e1506ab06bc13d833b0645003e0d7806104f609ac0e4808300ba021c3d380db07c23b9c0ca800f22321a8c0bb91550d9606e48af8216857709ac0e4805d036a0d546dc8e15020209ec041833b053208a410b86af1d960aec1678f731c710d560da83a506de39cc043806104f609ac0e4808300ba040476582cf06aa06cc7e082bb073345e410b435584d6020c02e83551dcd0dbe1d286a486ab036c860832285771b9c86881010fa2056a0dac195033a394a081c229042d003e0308083010e444406d822907c2443a001c00504d60724041805d00e2040c07a80f31ace366c6b88d5304260b440bd82bb1d96086c00781bb0006437c348914908020252081c00504d601c40818eb91ace3a4c0da8dd106aa39240bf8d1b1d36417c09f8eb686ab06d46e88e93033233fc67e826b0392020c02e82b9008205fc3e280fb0d621adc82686750d2642c486f90ad0d46440404a8121040a08d41b7841b09720e641aa8730836b06d474982b900ba1f1435b90ad201d06d672487a71d6d040e002826b0392020c02e8071036a084c2b887c719ce33a46cd8d7105a20eac37b82bb0436040c11a81bb0dce437c86891490f8243740ae47c784d6346c68a8f2720be1f1c7d54d15839241aa2b8c08f0d5d11ce13e829c836b001413581c90106017403881b5042615c46cd8d531ae20b448ac80870576086c6ad81bb0dce437c031849d21a245240ae83e1088611cc6d581b120aa036c6d1827d07e236b22b8c005039215c40028071080b10147d580610f7e1f1e0a28fdc8f4f018409f87be8ae33a0c70f440583923a0a0dac071000a06d403a86af042605dc13581c9010601748888229042e437c8a4829f039209ac0bb91110452085c37387210dca43941278213065e39dc202840782f23bba202c3e104d60b441a383130c7a3c5c2b88e85027e3f0a0dac07104fa101c6a984050369101e357827d02ee4444202c24f0aa1084e0cf81951ddd06d60bb911100eb05e46b8400580e234547508d171e7601d46bf80051bea00e406f81b504f646fc7688195080a101c1378f69053e031c3d3806d0f8e1a1c3468235042646c4365815902ba06ec081849f204d1e9e1df83bb076a3d9c7ac8f5d06ae1e9a203cea11e7601d46bf80051bea3b440ca91bf01be00e402c80811a363c2c203806d0d0e1a2434687470d261b2c7c6c0950d5310040dd4407877e0eec1da8f671eb23d7402a8406880b0cec7a341b580ea35fc0028df501be00e479d8ea11ea609b40da8d1b001e3c2c3488687012602540368229001e1aa407e906b0242070c1ba81f500aa3d620dacea1000a46fc6fa400580e203cc002827b229e3d1a002cf8d1e763a847a980051d423cec7688f5304da3e3403a8d7f01ce0b440da832f032a0aec0dd800f0d0e01c4079808100da10148ad8f0a880b01640e3821b21be10148a44f8da1e23a827b9c1b306451b0602c874721ea11cc11990268433003c343806b000b000c00283aa801f0b4413691b1221a0864007821a84330b440cf815880eb3a8403880751e8e37d407a8f3b04323d4c1d2c33b1ec908660be80fd04da0b440cf906b02b2070c0e386c11e16455402683a504313d9613d829e80eb01c403a8f46862f0c5c06d4f63849a154c0eb84bf03f53cfe0d98d0a9e6f071c10b908b03dd3c5e2c48ed9898a154a0dac195036939ae1a6839e80eb) (ReplayFast.packedGroup 6 0x3e1e0ef81e10b993e16041826322313dde0e882089ed301740e2866c9ecf02141f687469ec703cc12280a69ebb06ac173816c9eb317943214f5387763eda79dc3fd07513cc613b829c9e5709dc1218f2783a6089a6a9c5591aa51f3e3e787ae9e43173c890900c9e1f0a3c8144f0b8b3e19fc3db4effa236112277dc3d10aa93be6163861a9deb00e41ea80949ddf11141e34ee7877639ea76ad0d10d2e0252768c27b06453b2e3c387c29d0b03ac8b14e8381160a0406d4e7382161c42733c05b21c5398e11681c90429394e3308654838f098c0e3822b042d39260d48dad820a04ca1c5c3f5071536ae0d582e705020c8a6cdc2e70dd1364e2d385fa9b070c0410882ea9aff093c150c0f3014d0a6e15080c5053535de83987289ae314a451e4d5b869206bc8cc4d53896a136269dc4b50b6d34e625a90f69a5b10ec23584aa9a57199c31d4d2586020d0a68dc3071a2f18a438e82d89a2b0a041954cfd87fe1622674c2c50c350e2e1af91c487030e0400f838a99cf014c3e8c35907051f1e152870905691efe3b387c28f4f1d843c684d70b6210aa3a1c37b07bd113e23d844e8e43105c3b0842a8e3f0c1c16c46f780fe020c11e46e78ab619da36fc2a506160b021adc5c709ca138c02a835b07051b0611090588d7f12fc2a646b788d205a423046af8b221902354c47508951a963b387b90bfd1a2e2ee85fe8cdf1ec42ff45718986130401a450d85ee18ea285d125066908f6147823c895f08842a744a98ef2113224ac6290b4617fa203c7c1054e43f416d440584420baa1d5c2a705b50e9689085fe873b19441764399810201fc0c0c1b703010b76155830f05b90d8e20c844c86ab0a0417391128697006c0fa4347837234b4049431380a6029214cc5d903f50966262854c84a311ac0c8423b807e0ec41d0919300d908d671e84f91c59086e02580a48427116434f4201895e18b425441c384f60a720dac0931a5a06ea0aac0f50163013c819407183460ae409340058aca0942001c071000600140588d83027a3b52058c13500eb03d403d4005800a03ac00280ef000a000c09a80711ae202c403087be800b000c03a8005027a3a4a007c0c30539001603a80050006003c038412b899a1a2a081c443092503e6285850d0b99003e02e81c904d6003c8da80f8801f03e419d800e81f304f4773400f865e040c09a821302560b4400780f9043606c43738721062603f409e86bf08fa3bea095c13d1ddd03e6031800f07c204b4014801b01f21c7c1d580f302ee036c14a80a2820704e409e8e5280eb001413581c9000601c40958d671ae2065403a81370732040a095c00504d6000c03881b5026a417c13581c902aa04d482f80f500c21efc3578e83074a04aa0dac13520be3a4c74d81371c923adc3d38dd102fe346a0aacfcf0d5e385468d8f208257387c68d8f26800b000c0028d7f027a3b4205dc36306c21732057c08304da431a007c08304da0b44862400580e2000c09a905f1e16071c07a8ea101fa3b4409b81791e8e398c1d5812b1ea5000e0018005001e360c0738ed4801f001400180711daa03846ff800f1eed001600180eb000902661ae8382800b000c0028d67036a37440708e92800b000c0028071017602640aa80ae816303bc0728de4815f38540708ee6813306d403a8d93016202bc05680fd03923b2c167827b00ba0cec12c912b1ab635dc023832301ae06cc6d5809921ca19cc094834b0866413c6d14099816203743728098836b0374025903282ab09ec06e914e817700140e48003016201c405d8103080a03f41d58e1f01c23bba081ce831b3502ee0e486af080e0b4410d86e521ca0d1c05d80750f4e1a9205dc1791ca5000e0028071000602ec08181551eed056620c844682ab3aac01d806b0d0e46c40aa8dff02fa06d47338fd5056e05620aac03b00d61a24858868723623aac07e833b04f644ac7878155023e0acc0ac8e67036b0d5476a82cf0179056601d806b0d1a1b2c34391b121b603f4180819d025205640ad82d50e361de476a90070375040e0018005017601c47558f7b038637fc01c806b0d121a4c11a8093012a158c035868921621a1c8d88271033e0a2c07e81b5023e05641818201020508d60bd8ed483873dec0e18eaa840307148b190b50401070e138819f02aa03f401d806b0d0e46c48668159036a0c0c10081c3038a45ec78741b5a1f23b520aac1791da902ee0018eab00e2360c05d8f7704f603d419d812b001e0a647338dff04520674080804102fa3b5404986950d221a5c87f90e523621b2c0d9812902b606ec2388f8682071bc41ce823a8177000c7bd80711b0600147bb80f501760a7c07a827d0aa2159c15040bb9d56003c6ff817d065e3b547fc86df027e399a007c0611f0a1efa001c00500e2000c00780bb0206374401c806b0d0e3adc0e4826b221a085c114827b067642ec77c410381763adc079827b067644ac74d827b04d6457487a40bb820606840ca819304f609ac0e4808300ba02ec6f28efb007201ac34390cd221a1d0c10d84ed059e0554196866d0ca60d2c77f84f91a463bd205dc10301e6021c0d081950176064c13d826b036a3bec03186991a160fec77f8ef509f20ed433787428207040c11a439587ce1d1a11ac1c904d60e5410b849504360c04312828b1c2a3b9c69282351a56)) (q (ReplayFast.packedGroup 6 0x3fca86cc3b1076e3fb2863c06700c2369403083ad214e367a862c5f10c2d43062b2853aa1770344060829ca1730efc7f950b588b623e2853c027002e0e0a851c4bd09c9422e29d8539097a13a2835c0d1018214ec2b4829c8a3309c485c45158a32170428a402589c20092748d0fb0d29373e6e78e9102fa378a6e7c17f02f2373a828c06700c604e47284d6185f20ca26a6c7b10e020ad26a5cd4b1a9a05f46b04d4b82fe05e46a544dd83d2158426e4d919f663642371c5f10dc5386e17c8e1aa043105c8484f6d80c63db27d9c3b507763eca800c56920a53fde2b4863a9feb2114208883886e70a941b94d89853e362211dc34d04751c166a9870505693dbe06980cf09313db67258f6d00c601846aac1371aa93db60318e4b00c235aa725c13d0272392a7b0cff51eda3d842778f6e9feb40047fa84f11fed400627984f920013f762b686409f470cbc4c04ed986161e6c74bc3331ce31cb43ec4e1b88d237e60b4818a9b6f257c1c3498181a2030414f480185ea0d123fcc4690c751fb640087ed072e1fe24afc06700ca250625e8516804b005c01281fa83fb09940fe41e38b8e172c0f149338216062a496c2f705d924a60d48141025923de07281a102fa11148a191b311ed24862348190922b07141398202921f104c8c08758920f013c03c49038e6e1d2a47fc3fd238923e61ac83d091ef03f40be815a91df116438841db83b6434a475c3670b99239e22d902a91af06740808179026e44da46ac0f12065229617f8250910f053c16b487390e6221c4a0811913fd221e08a811b130121ce4af89b9022e2d82428c06300c20522425c2f50c75211e2fa8654906b19a4828482d88d612b2412c6370c560d12411c3790f4d20762d8842909b5206e3a88792902f139427180550fa1204e25f821d0a9d202623a84468ffb0c2c19a40ab80a602aa3fbc08d01163b62239c5d52085000e239800305f60234043808b000a159c2a9884704b609742a884b30ab20a2c0f2856b0b3e13643c787a088e71f9c28e87f70ffa11cc40488508ffb1fdc3fe88098a46212a3fec82d10a11fde3fb85f310a2023404587fc8fef023404587f70ffb14a400288468fef1f9c28e847310a11f862f984738cce1862014c5cf0749000e41a883108e620243f386691b8200a4001881d011a00b400c808b000a20b4411861b0876206c3f08813070e04941bc8e7080071f9c00181532041000e3f38669102e02340458089000620b430d843b011a022c0028029010e00b400c8387104a119c48a88ef0ffa04943fb482d819a032c046808b0b8217cc2f88886904b10ec4128903022e1ff2412c0290196032447b832d105920262398dc1106220243f38873104a0234043808b011223e4048800511aa229449048d5925a23e406580c9010e00b400c846711ee243c1c4832d12660dec1878e1a914b054c6e448838602195a434c2371bf111ce40484731252103c47c44739d2e11cc40e84730fce021c016801910d223fc46b88eb01220dd41c18e1290df12d42e8902290c30234044846908c51fde1ea83d31b6d11ce3fb82fd0fce199c06680c9017e21842f8886f09261954239834890df0bf4043808908d20632430c2fd0fce199c06580c91149205e065802b21a51fde3fb886f081e21823fbc7f7120e239c20588d48fef1fdc31285d30f7e205a43fc2b10b99205e20b842b10fe046c40b8375102521fe441837510fd3b2e76584a0914b0cb41a1489f8ece10aa3fbc5630fed221e2c4855490af124c32d48099012173c31288570bc617fc3d8855d0f1121962b5864290af173c45287890f6217fc2f0889e8fcf00a43f38835110e202674b88651012046c42b4ddf8e121eec2ff488790623e8c065802b21a60cec0438089030e201c416c8871bbe0b444164fa385f63a66043808b04b609542b4905e9b8f1364382c75d0e091f9e3f388349b830bf47ee4db18f0644623f3ce970fce3a62253c5cf061e129a3f3c0cb045202fc14e87e6905b021c0448db11bbd1f9e3f38851005608a40468019011620b46e3906b1b8120b6046808b05a6001441686250452173c7d187b1201a20c27d1c7010f120ad47d1506b800a07e2821d0430de13a6644388069bb31ec438086f09b8f021c04482310456371a416c82d03d2211a47bc08d011212142314887a0d605f48358087011605e46ec480b8a3a13923fbc08d0116158447b47e79d2e0b1440588870fce046c3fb4887822e0454443480b8fc2202c08c881a9d2f021c04481869b83021c04580891b823a5c1168e989d0f021c045808904ba18d40c64dc3803200ac0fa4db19b860ae4721817f1b6100a606480290265370e04380891d0e05fc6e1429985f6021c00c808b0056414c14c825c8f471e8c39850778e621d7426b506b810e022c0448dc502fe3a2282fc019005607ea47bc00511ed415631287889f47157442b4ddf810e02247d1817902fa377a81dd0770fa93e8e7d18e8ca01f403c1604fab8e123eaa810c08701123a2c0bf8dc8a01f1a0c3dd48a5811a022c2b088a49ff311d422448a5800a22927eec087011211ac0c64fd5819602fc14e4fcf8f7e10aa7e1c63906913f062e785fb0f621e343c485ab09b13eae3dd85fa9f4705fc6e54fa182fa379a7bbc2791eed3e7e02980a69f332a94549837715053e362d285b1086d) (ReplayFast.packedGroup 6 0x103c3794da38baa1cc43108da29b33159c2ea85570e6218942b28d989b4f17141754da380fe020c43a8905125d366603f8083116e216c482c1e9047d1a0634090108ea3159c2b288708de720f42ab808500fe020c2b3856510da24940f4823f0de61d441ef837b1209362e242886a9b131ecc2fd4d879b0e249246ec5310a26144414283fb1a12428427348d391ba0dec4694d87890a247a6c0c279041935f6017801b03f5082e0e8820a9af712fc2b284e49ad305340984d6587fe06cc32984969ac7198432c4c1b8a52148c60d433d867a3e8474a4d519c9636524c0c52b1301353e1da80709a17148c5464ce399c64172681c0f5053d33966d78ce3876a42e2643ca8b130314bc563493186f60de4540490b8a3e14ac2948c8691df043447748f780c203c4685421b81e2086a0fcc1d303f1232e07283e90d4d2246264803490a3177484e8640909b0d3c1e983c6908b0cb419582f505e120ee28188fe9007043422e87108fe706ac6d647ef8a0a08323f6c3f708b6125a3f1c989133607a44c547db835e0caa34ec22104ad13f62b686430faa1c3c3c882bf0b6613f22cdc6630685146602790ca86d701ec03c80c7003e413a15ec55f09ad0096152902280471a4439783c8802f009400b90a7004508561a983c880470ed48784017804a0ed400b802306d60af40128215026e110403086150d3a0ebc6b64215802e008c1b582bd004a018410a88030c2a43d210ac02306d617e4220401786d60af410a8016870f1064215401780460dac15e80250b36146409c8027002e0e1c3ed895f0c1a11023edc06500c21a743ed84f31ad11f6e485811911211a760308d748b3704dc28cc02306d60af40128027002e14643068db70fd91466011844106d50e4e32090150bfd0d1e020884c842b1854011844083fb07140fe40cfa15a080a011d0a70045030622d816e80af065c0768e668047009428c859b00c20d1c6c3826506d60af487c80ed21ee18540cb813501f6015c34e8d4f00460eb420881bf0726020c6c090c1229a422a011c02507ca018428c8347004a361c87c8331065e1a746a7859b04ca03b40cb8135019e030402b8023002e0eb42088d990fb606ec0bb81790146358c114816d1eba0b3c6c081c9042a45547c247db832e03ec03080570726020c0408d811b56358a34ec0250a32166c03083471b0e099487c80ed032e04d407d805700fe05fc1c9841103750e4e36486c521ca1d1c1c98128868f14641b582bd026a009403090f921ee065c30a906b217626048458229065e092c6a7804102fe03841a3459b80ca01841d68d7a8a330ed40124435884e17321b5c851218e04e43f1433d82fe05e46e94337848a0a7215ecf6d00c2018c0a387e283831b540f74189834a10cc09440d3851e0cda038c3bb077e3f9a012c0d300ce009477280711dae062485d824f0182005c05280671a060cf441d846b081621120c4c06700c6394407d80651d9e414401d8057004e005c6f1807f01be06240e0869501260254114859b1d92458c0e286890ce20dac1c18ef28383019c6f180df20a200ec87d418980ce378c06f80631ca201947679051007605dc6e781891dda068c28c41898046033c0b682cf01a20304033833b1eba3b4c8ae806500ce3b3c0e4826b01be43cc10a407180ce018c0128e5101f6019476780d320a2033c011818904ca1a1c88690db00e23bb40e08177057a378c6e78f5d02da3b4c1678e62857b034c012843503810ade2ac86288383019c0318e5101f641440328ecf03121a1c34490b10d2603a401d80570242429c779837506da025415e8de31da6453476487db1ed10096069803b00ce019403180e7027a0adc34e87ef032e398473483bb077e10440c48e791d021a2434686d10d960704031806700ca39840138017004a0e1c72c84cf038a0a3c0f747ef81a604f4073803b0822438a34ec0d3056e0eec3f78fa30d391fbe0338063004e005c1c18e788d3b04f401d81970d390ade0bb80d3077605fc03382b7214e388a3eec69301251aee0cb80e721cd166e00b86ba886b05dc15bc0c1002e0292069c06700c2034c6b78ff5093a018403380631ab2065c07d81370252439436480c1002e03bc15b81ba839b05fc0e642bd8106072433841cd81c20252069c06100ce3694030806700c6356406981371add034e3f7806100ce3fd406980cf0182009c011801708760af40e684a308ce11ac6d3816f07060f440528d651b3a368c6a8804911ed0af603080671fea35bc0318d59087612946d384351fea1984334806100ce339467180d1018236242cd8595074a1e2446589310fa60cc432141cd80c2019c7fa8d6f0182005c256846f0fe6429c28e8d9d039a0ade0bb817f014a35420e6c04900c2019c07780631ab2065c7fa849d01f601946be8ce519c6015c0dd86c90d5a439409087c5082e0db415b82bd086e1db43b887a90f72073430087dd0ce521360bf8d8a8fe7019c0308da90a5e21323f7c7f300ce018401380170fde0e0c1ba8d9ca1f3019c0308d6d075a35ba87bc06700c243d46ce83b91b5143d61d98da1875a36826a7c3ad1a9d361e1d68d869b1f0eb46c750f180c601841d68d56a1db18ac31a84ac8f7b0ae43de50e78276438e35c806a812f08dc04b433f897a138a19ec981067e0cf286ec56d06163d621decfe5077a)))) (q (q (q (ReplayFast.packedGroup 6 0x4ba904c5f50cad481e2b5830119d948161478a70a407450c8035201826e12826d1c5cf1b4547fe14787a2a3fb1dcc22451fb887e40da8fcc4771dad47de029818ea0e310742389070a3eb0dd47e751f3854643ea68ad1cb05e2345417651f1851e167a693c28f1a4d47be0178033084d47b6511828f14ed47ae06384988c8f1e243e98646a3d30dd483347338cda1ccc1bf51e7897a139a352c3750d4a0e1a8f2c01d00660e0a805c3750ebd3fe62d38fce892b125438482b50b5e16a41d247b988323fe23b4c42b0ed21d9c38487b92015478e2ae85fca3c3178c2ef8bc4a3bf17a432144fd8bd213f28eec2a50bc60afa010c0890042473a8edcf03093e3ff2774d1cb05d51ef673a8f491b2a3e3c77487bd1f59334e2ee8cd2a3b3103c2088b42a3af0fdc1fc881aa3ab178c2f08b1ea3a70fdc24c51d196ae11c45aa4d998b9e36628e7c2ed05de022c8e551cd8112022c1774ef19de2127c7ef51cb855a0abc01a51c98bc617845ce50f7a1ee46ea8e3c319068512563dd8494a3870a3c1994ef98cbe3be28e0c62b0cad46fe17591bd8a8e1732859c121216606ea8ddc6630632196230ec5310c393a5e15182b498573a5c3214bb7985641ec5db51b99e16447228bc5170a2646de1fe904ea36b41ec1858e96a36741040fa51ad83d245ee8bd8fc0a2b3188c8ac51ab87de08ea8cec14f031546560f49046a2871dbc3bb481b8cbe206a6e9c2f51ba6198c8a151938abe1f0a8c8c41d088d438e23a90e2a31f0c2c322518b83d2288a264c4c90b99461e0f48a26999b11ec23a8ccc99a7177c2f08cd28bfb173c2fe51858b920baa3c2c7850bfd46061888514a2f716a47c2517981da07f23e3c5d50f8d45d61859028a2e341cc8904b05883a2c1233ec67d0bf545be1858372a2c71074658489f913e1e4a8afc63908d605bc178515d83d228623c1c18504b91d063c18740a29f1c248a7515b86f210aa812c5d32049456620c8fce8cdf0a943d4866ea2af0dec3d3515588f6332a8a7c5a90569450e18c8da6a28311dc3205137854a17b42db512b88ba17327e7c5d31f9d43c6878900c9a9b0a946a685fea2330be40b49118a24f0a2c814481b8be219521efc3df1036136a892c56b20f5448e0f49121854a0ad23a9c46905f21d4a475c36511d534ae17a8d2aa23311842de863a8f8f1f1c3145113a03a08fa888c0510149440615290faa1ff0a2c12b50fb83ca0ad287cc42502d6118287bc5c519fd3f5e2ea83a49d9711dc7654fd19fae0eb47e850aba1561f626d3cda70cb1408e20e9022a1eb416417581ab02dd43ce82284d8a1e30a946a650ed8be6146a293c5271589439e06b832aa1c711dc66450d985f634aa5bdc5cf0ba22dea863c3030a15431632f8dac91bf005c46f50c18616142a85dc5e1074942e614090ad83560ca2853c5eb20453db62ac8f6ca13b00bc388508b8bae199431d507f8e0216d415a507b8bd20c2c321506b8ef21f5c32050618cc619520eec1dd223d4176183911d20f2447a828c7670f2540fe2fa851a9feb0d9c1ac84e29fbb420c3214fa38ada148c3ce4fa183ca0da42744f859a9a18026e9c3191ba53db62948d989ed31ec43004f598a6212f46724f53896a147c2ac9076867f14c419f4ed78bca3f72672c5f30a21202620c88090bba3b5a671cce319c91d7e20c83630ebe10aa779c7a70f613bb67a98d949dcb007c0fd4ed7a0f617ea769c5b90c753b3e14b825e9ba7198c6e94d2b8bae34aa764c3ab03ba1bc23e7c7cf0bfd3a562f585b69cd30de48334e67a09e146a69dc5eb1a75142e285900c96cb173c2e98b649cc715b47ac4e618c421e243d8911c9cb31ec42fd4e519bb217fa6e9c5490cb536b62f886589b5744e432144078c4a101a6d1c6210bba0e926ccd1210c01362e23b88508e0b147c382490f81d6243a0dac0e1036902be0cf80ae8f9b038c3e6434781c20d1a33cc0eb0cf123de04388f68d3b159c34e40978086025a1ded0d90779361e0729142889f1074227442181ca1082355c13d0d55234e23488d2909b0f8c42647ef84f21fba3f6c1ad0fd903060d680c0839b01040e648138ace204a494c1051251354e28f8d529a3b0c2c3cd46b383661aca3e2c05b0f8933fe17a90608d7f159435f48ef835a23ba67cc65f2189235602588d4842706b41094ced8cbe41fa36dc27f0db5234e0b484628ea705a43a7c4610b960bc237bc08101060eaa379c3ff0dd70a0c06d40a9905620f42ab808500fe020c2b385650dee188c054886b123e24040f4837b047e1d4c1ef40a9905636b437b8cf90c4a18842b386eb0c6e18ac042807f0106116c3a78d1d19da1bcc0548d9901e60b9c1a247538dea1d4a3a7c83d19fe36aa37bc82b0baa155c81f86f38aae20f42b2807f010a0f7c20688d28dd720f42ea8557010a01fc37585670de618a439886f50e9e1bdc1ef8e510ea11bce2ab883d0dd6159c20786f30aca021403f86210c46362c1ef8d87125e0dec4884d87890a374c6c34d8b8ea61d3c37a8da30dee362a728c37b10c5374e1bd890099ff12140b488b899f30204042808319fe150c67c46eb88de20f42ea8557010202142b385651ba61bac1c887730896103c46186f3090a23346f1c6210e6136663a9874f0dea36626e9c07f0106217448288c89b6f188431189229b5b20ac41e90ed1b57) (ReplayFast.packedGroup 6 0x19403348e18ab618a246fc09f0319229606d8851813e22923d0c42508c11ace1838a2c86e7156c2fe406785fe097412b809f23350196013856705fe11ac84584bf0aa60fe40f281f103e60194271835907a21d3c35980670bb61e842ea88511156237c1b983030616308246fcbe11776237c5c948ab8baa30bc6258bef0ab618848214851915621448b6837290a3292c2ad8850915729bc2ad88aa8f432d943d08b33167e2d6c5bf88df8c4a0c1c2ad90288f4328cc521855b0f411d3e1fc808d0b86109401a80d112be1622359c2ff0ace12fc2a9802708d6422c2ec81f103e6019427183590d6613b42bf90d30e9d22ae52d88998c4a00a2428ca590f431884014474f859208a42ce8f4d0f563de224bcb19061e2c9a033c46b0bb21d3a032c3f9011a12fc24b83cf0f42170c212803500ca019c06880170b12237c470889911560c3c80c47a1879e11ac25f85d90d6614043a7c5cd12660ac2359c46b07f202342c480d1006a17dc49985cc892f0fe425f85d907a200c41b282b10b9a14042fb402785fe12fc2b382210a9e2f44013816908d21d3c35982ee804f214425f85670442153c2a983f907a20d64271851d004e023417f84971932027c12d828b0f4215ac4b18b5788222ad62078a8092c7188c51d8a970baa156c3d147a1956a10442078c50892f214425f85670442153c2a983f907a20d6401387a120562f44046896316ae0cfc21e849696bf0c2c88d4b5785fe162437c80c519260bba24bc2ff05922ae45668b5704b609f4681902d053e13b406180dd092e327a5abc2ff013e06141778f3f199a3f124b1c85117a2176425f85670442153c2a983f907a20d6427184e9003e0bfc31d866b067e183c308820b0b1240b437c80c505de40cc72487bc90a3176425f85670442153c2a983f907a20d6427487a117a20f0c2b582ff08d6422c31d866110a2092c0c6814f15722b3477f8c9d1962402c63748518f42159c25f82210aa6153c1fc83d10bb20bfc235908b0c761984013808d04b6027c55c8acd08d6214406d8161031521462b5828905de053c77f8ab08f4312fc2b382210a9e154c1fc82ff07a20d6427487a110a2092c1284851844212fc2b3854f17a217642a983f907a20d6427182ff0f4211ac31d8b570546198427481e5004e02341e1825b013e0bfc4b1885096af0bfc82c82eb02c2425a4b1c46b0316147430087b10eea053c0b0836301b615fc6698963089e2d7c6a68bbe92c73e145b348518a3a15ac11082ff12c6036c0b0905905de0a8c180879d10a1258e28e828905d60a8c5ab855b1b4621467c28b748f43159c25f82210aa6153c1fc83d106b213a45e884e30a3a07941b2801f004e0f0c2b582ff0bb2258c04f825b05161e8430087b10f6e1c0433f88510546167c2ad82b514652146175864f0b991e8617f809f04b60a2c28e856b24760bac17782a3029e32bc3d0859f10a2156c62d84111949214688e885108ea1ebc809855b176d1e863cf87a10eea1ecc6c9844c995f32bc2ad8b579f0a2d5a657c5cf237212545ba4c9f9ad235447dd8fb71f8a46ac6ca496397a212fc2b382210a9e154c1fc808d05fe258c64cc58301b60c8492149638bf20b2428e856b05fe1764335850d19260bbc18082890fb640cc21e879d029235444b690f112c5324e17f8161030a036c13e825a97a312fc2b382210a9e154c04685d9106a3dbc2ec8835044212fc2b385530a9e0fe465b82ff011a0f0c2b58c9307a2009c922831705de053c0b080db052a096c0c290d91932458c22687790fae32745e8840f19bd2f465e88ccd0c81327664b8eff1959326666c840f1939324e11084bf0ace154c2a783f9011a0f0c2ec83d1004e0d64271822105fe159c65b9245062e0bbc0b080db0afe334c28e85fb0f621dd40a788350ad6324c2268363083a32bc3548cb29927324c2078ab49927326464f8d8b19250c5e18a83169edf32dc17f816908d21d3c17790531ede3cfa922c5830632036c921c16105dd20d62b3846b106932de17f809f052e096a658cbc7198a30e41858cb7198a487c658524188d612c291fc16908c948f67c785951f9148ee06280c3065548e613d832aa46f17842fe523586160cca61ec419082e30f2917c37b245d48ce8fe87c0a22f179c88b864097a3179c2f48bd092eb2d1c08c8974889310742244eff8bce11ec20e8eff0c8133a6332843b19d148c62f390808d0b0c2c3428e62a45f0de462c522d86f60de46284b0588322c12915ccf90dc648a621d82c6a2c710648b150bb8b9e42ea913cd83066522462638890a22f445c21c47cf8bba1f3a5e5c5e10bc62f2a3cbc2a50bd21e5a912c6ed0e4d446e23a87b922361e6a8a1c5d10ac2450a897d12f0825488e2e884950f12456426a8f68a28707a424a466f8bc619ba1d2c5d1074911262f78125228611226e3cdc719f14886180921f8bce107423d8eff21091e3e3c78d52a43b07a4514517183d245c290dc5a7089148662f385e915c5485e68e9083a10644823cac5e70bd22c7a26ec1e909ba08fc37a8794a42b0a0c6765143a28610e2909c3f70925371e15a851d1b8d448e5798ba722462d0a77cc5f11df148461bd91589fd302ec8e24e2786ea3fa41ea8e26a41f138c02a81f4a41b17fc80a86428e5719fc39548dd897a237242bc0d90506198c42b520b8212)) (q (ReplayFast.packedGroup 6 0x46c4c64b798a52148c5bc41cb838a072c15a4fab8bc63eac890518ba3162af22d9c5b305694a0e2ac917aa35b15848d650afa15e135a940c1c524ff0994101527d8ab212d483b4fdf81d63f7a93dca0d023632f293cc11b133149de2b39275898a153a939c4c50af6153a87fc30320120ccc10890fea4e30c0c937c625205139660ec851a91070ccc2b588828f4f1e9c72c526da4d6146a288c57b0a21100e00e8402a4d70a140ed52698c4619da90dc56909c9237667688dd103544ae2bd881aa1670ffc1fb82589ae706b46b94f0d8bea15ec2894e8f893e06f2745c05901d2098c3514e718c6a18dc0c64a0f8a52283a6f0c0fb032e42ca6eec46708d605ba6e4c6350c72096a481c34f0792240c1bf4c4980963c3216ac30f05560b525f6d12b05e112de2b3822105de0bac2e4810b0182154a04bcbed1d163722003c2370026001c36c86930da2025c0f78559096e0dc483b4bed82fe37225d1cc4917da0c3c5d14713a0120c0c389464188ea404c3b9921b0c8137363318f710cb11ff673887fc82fb37340be81791bc137366e6817f1d1d05460a885889b9337740bc8dc8a4cf00c40994e8b82fa3a2a932d263158e147c5655187958e461c52052638a52148c5625261809a46ca37ec6cb0df9497e17e818ca4bb3e1c11350b587ee42d292dc3f711f149667c386e8a4af17e429d525584ce42fa723c1991c8d494e1a983eb0741494601c806ca49f0aac16b524d836204c258cc0830102371239cc03300622c6234dc7390d35492e2b484e2a4930bfc2b38932a48f1994258427f897a14c427241d983b209fc869512981ea44a21b7c131025e030c1b7524584fa460c81644d18aca1342161c05b00ba0b0a921c467090a118291fc287041919be2ea866ea41f14a4879c5591f8317447e085a50b4643ca906c3f707a1354e1e7845e8f17398c3c58d52a107015465746af8fa61aba082d0830d15018e03191cf020a00d25f7c5e917dd3ef627c84f11f7940ee2f4903b0f35471e1f58353073d46e607e819502b5078611381e10a99134625f854e846709ac11984d11e6d46ae26284aea2db179c81d8644873b17142e181690d6e0be41ce441f81f6107c21c516b85f20bb288dcdd308bd441615382d6872715ac1c950e181ce06e4882806ca1b3411415e509d827204dc6ba508d85560c0c15f50838e421ec2202c2f70809410e2578221230912be2b384ae993f04dc64f4ecf8cc63b3a80cc469247d403e334882c91ef06cc47b469d85ee1a7204bc0e3012d34b63328d2c9b5b197c6d647a188d21e8276dc5691db530663108c1896f717545bd40258baa0092805c05b21c123762f988dc993f065c64f4fdf877600fc0364fdd852e0a5406d4f6f8cc2119c7b744c7898e413a6d6c5f10caa0a246d645878bea161c32b4fb7891612b27d2c52306e53dc618e831b01b52096330831b0cae09f44124f6f890a12b2767c2f5238d0ef60db84a0875f027c767432b8112023423240c9877a367c1d78dae80430be406480cb06560082786c0f1014d13ae27584e509820e0a780c2fd04a13bfe23784aa9db7130c0f884e497c32f846254e61806a05948e74e4b860e3f743784d6ba06605226aace4b1aaa35aa72ac2a71ad136ae11583329833188c3128c189b27084488f48699ee221a47864d87a13a089a657c08d195d35ce0d982ec9ad30c1c16b4d4d86062c923d0c1670f41340e13b827d0a9d0b361668fac972b12fc2728b9519b301542714cd3893e3b6a663c0451b0d07562e481d5241d32ce0d48105025932c60d58710869700bc1a54caf86b200d2652c5cf1cc1327e07d8128993b32746ae813d1ca9327609b81391ae50d961b283d080cb12fc03247038e060ad25b2c5d516c9326614282088dbf17a436f4be198420c0c5f04c93860e0cd262dcf011fbe0cc47d243af875e36925f7d121211a1b7a5f3c16308c12dd62ee900f0d15258e4b18b7497070c1c5c14bd194b229ac1818a7e977f20e48b58a46976f04242e64b9b818a030c1944b95897e154c8a584e480cb01942a7483986160c3c52d4017802e20e25c9c28704112dfe2ee920c872717741c94b7597de0c3c5d24b67860e421489c82d896b710ac1c38417198d2cce1838dab05b1101e2ea8406964f0c1c1858b8896330ac41ae4ab997ce0c3c5cd496386160c1c5c9495f8e1e1f52499c46b211522ae2ad8c008e9f11a422f41dd8de20c1c0ee40d19bb24472033d08320f501962b384bf00ce13940f884e300aa154c1ac8065011a0bfc2ec887f08d21d3c31d866b01a211a425f85d90be6257c2e68933006903460328567097e154c03384e309ca01540f8887f08d20d643a783f9011a162406880d5006a059c455487f86b21ef61fc83d080cf159c0338065097e159c2a983f909c21ef419f8501004e17642b382ff0cd618ec25f855308d20f4401881f106ca21fa3dec4bf0ace154c1fc858903e607c403284bf0ace154c1fc808d01a2031406a827d050e0a243de8469079e00d40b384251157126423047bd8ace12fc2a983c3004e0f4401883650f7920261838e628f7b07cc0f8851d0bb20ac42e685db10121824305903302661ef2404c1e512c6202455c8acd1156295c5608475242d20262fd87b10e021bc48908b8d17162e544048b8692c7290451d8a391486202451a40658ace) (ReplayFast.packedGroup 6 0x395a76fc59d0b223b7a984c5d30baa28d2983c55915314c165bb89b9036e2cea737cee1026e39ba136c27104da3ce2649c68900d530e60bc8c9297bb30e45ee52fd820e2eda4c1c98308c919161878644a5270c3c3cd4bd38bc617745e95251832a4a4a8f8c55d23e1488e26292fca2af157c8ab51418bce45026d0c3b31b4112de17b84b69d17020c74540e981d245921d7c2fd075d1e5e310879690af035442b434f87a60d3a735c3e51cd53c362628f0ca373037c9284b1982f246e2010c02d0041161633085848577159415d41a980fe2c620bac1a902e9398617c8e60892b175424a515f8c46488a1efc55f07bd399e2f98e668f2f17543cb44dd8ac21372482c5611209215e18d8856a233119c8af402180320082296c4692231149e296852698f331a463c847718e51bae2a6855307fa1baa96ec1f703f6074c6e452ab88b64b72949c0e12525369602992aa983f06ac7414671983e36947f2420d850a0832290c4b50a4219c23d3c37b0f4d4c0e20c87c322b21de4223c3d3088d3bce77986009f4b177c7d2459f851a15bc2cf5051896a35cc28f905105794a5638782be88b3172c2e191bb08b233fa399c4b509761cca8d2c34505163c2a851c47725291dae29085610bf91b5e2f98f591282469485146718ce2419a20fc4170bc217fc3c287b10f5e1d843b590670872107c0248197026e047c07786ad0dad49063349240a603054c9194f0b9e1617ea8d7c58f06653fde2ae86768e0b17647fb4671a0a2135a0f6c1e90e09001e0e2805d046e010c03f86d9000e1a4c3688671235e04440f652ff8482036c2478dcc848312342c090608123024480e8240a5fb15ec12c85550ace1b6a97dc5d10ba6318a97cc2830b11443e041910e82773b3472f813b1af1422684482bea5ef178c2fe52c18aca4b0234dc62505561ea2342c6210d090df6022837d0d36025226cc5d50e6218a43ae870909b14bd62b081e90f1a1c0426cc5b309b1219625985a510ca153a979c3070c8935960a18cb29ac30a240d986531aca358432981b305120ffc196c49b02d20cb292fc197037535860c6925f1ac13596234846b1ac948fe282923e8b0b17d424485850ca9260e0b68173035a117a4b0c96113062a62978c08f045a21a2977c0bb209d3e661428f7296c72d345a1837b1689260e7cc896106ea2a2a4b0c9311f31250e4a18983022e046c4b04983930604545b152ed8cd2212a962c24325894bae2fa86589dfb3bf432c4c2986060c3c6144eef87da3bba974c051031d4b9e33b85ab09ad43d617b822102d6009c87a52e581760e9a5cecb2717394b8e43f8552951b2a3428f852515152a36546852b1589121e2438be69dab0114070817b1daa056a970c2e711dd47d62b3822105ee0972788c5d520510af61bd82bc9c1f0bfc0c54e038ab647d26f8cf111c1e37c41158e02a5bf18e41a152dd835a484a96dcb930a9d4b6633482fd0685369660f83bb1b494b5e17e82f502d94b5626284bf0a65444e2b1809122254b4e2b484e8a5a315ac26851d385fe05941788249030d1ade17c86b6a26b1c242ae8628a0330b543d28217226a056a6b9c41706f610aa35bc6b7203235cc8e952cf83661262966c5670442154a961c0ed25853dd617e83449e233c447ba82311e353c4611b822d1e214b2e0d58186872b03bc1ca52c980a632ba963c58907f2154a798c0f3048a3cc27aec2e71eba366c3888469254d1b5616382c90c2a0522037c3b500dd1a3e0e2803d00de07bc36a868ea58b01348a5529784ee4a5a961c2690d4144fe1f283ad227d4b0625f84e8a57f0d5c41d52bd8ace097a7b3c19b1ecd4aee329919ea573031c82751bd8c9e46f295bc6550b82153295ac01f219539ae1d68e6aa5670d7c41d529784860a725dbc1af02650d3e1f1834f07911ad60838bb6840706cc3298549252e126a009c011002604a435a820280c3018407a80daa563090c14d52af8332099c3a350eb810609b43504103a1d606fa075c103109901be075806e85bf0b7c17f86e8a54f0bfc04f8190983f0eb41da8d9e97bf0c1c5304ba39746307c1818bde97bb2f746238303183930e661c8ba1061e2faa61cc30b060e2e3a5f0cba306160c1c5c8496392c62f824d5d00d17b9268e17b92a692bb30e44f0811b167d255e4ab895d135604644d1495d822a045c56a495792ba24dc08d895697cf11a45f3500b81f6402a956c05507114aae1ac8388926b251c4a6811b126934d62eb82c91a694aa6008839ea453185c9148618a54f41640d582eaa54b0d941e8928d0b99250e4a18a01023226ea229c1ad08a605c2951c1d503ed2e36183830b171930fe085816c97070c2c5c14c3b9792303c1818c3a982b30545e98303187d4576517915d14f14a862b1823e9b430ed46d0525b88a2496a893c301224d4a7e046808b01120bbc17986390b96119283cd00d20f2402294ec46b02ad1ff63fe8d1ca537171c2a952998ace1fda787d07d08990ede2ae8f0e80e314741db80709e2f3c5c2a852978932119c2325295861e1f2a949c17b03754a46045808905ee0bba947c2f505dd14462fa84c50a214a3601980310561396625e8e58899317d426449df93c6398c4ef416b897e00c411082af095e001482c83f902d60f42945c08b011a0012944c22105ee1a7412e80f301494a1e1fc86f8a50b))) (q (q (ReplayFast.packedGroup 6 0x192a5a5c567262e49945a589eb98b2315462b855913d52d2e2b3931705c22d2c5b1cc7518be31dc9168f529697159c98b8b630ab614cc932838125f62d2c5a34b6385c24c8417f8fa513e12d2e2b3931705c22d2c5a8cc6713d631925a5c56706f634fc4d9863b0c921534259904505792d1e2ad8ab5a4ca321464189eb8bbe132617085fc85bf084418082df0992175c2f892590ace4c5c4f58a9198a22fc462a933d168527ae97d855b152231d44f58c5e9523156c97d89d313d62a1e5f9933b168927ae1bd82e10f823d4c87e8bfb223e2d3a4e9c55b17f24cec5a644c985be0a04180821125f60b844e98a87044e077c2648a9113d513262648631262d2a461408227099a077c2ad838125f60b84932853315221534318925d0bb619444d98d45156a2ea45f98c6318ca317415584b520452ad6170837b1f4a320a548c653237a34046a184451a912a1e97d830113a60b842b393170c9627ae63a8c5f18ee0dec7a9464b8ab6192c08d933b17e5274e1708c5117e231540a985591a2d0b7e140838105be18c431b856724ba17d42f8902f0ca249940c589eb13ce27bc4f2837b13673fbc7f584451d75192e5a88b45169e2d8c5a68521168d0b7e140838105be089c0f081df0ca615ec8de85d7150d0b7e180821125f60b8410f864b0bae197c31d82df13a627944d9911f21fa4c7a325c3810c9616ec2a686530af62a1e93285331a8634046a48d3f088a31d49168c5e8c97087c1808211150e192c12c82e11522314462c8bf1189a315c62a8b4308320a9c2ef931895234bec1708a910ab61f0487e911f17f22fcc5fb915f17f92a461708b511f4a2d3a543c2e10c760b7c99089ef13d2156485d4a6d85ee4d124acc221230a4b3246bcd03228d0b861708621152114b617c87f885c314b41708a87090a235a296d3591c362a1a170ca87156a4d6432f852d05c2235e63088d70236264246bd1d916950b8655a881b22563cec72984bf0aca43145369359064215ac543865f0a5a175c31184670956422c87c850d08760b84099895908c6205c28e86151a5233c46998cfb0866235c3954c6198c2103c6264e53956a4d64543865f0a5a44ac7298c651cb327c408d8b4e9ca72a0c55a9359150e197c2968e5302362d1c5a690511685394e4f489ef20a227926a9c57b0d7e13441888e589a8b319c9178c8491a7005c2128d53006912ae23384aa8a5b234c29685430ea504ae00b812a956b2ad41648a871a623dbc21e4c7f98fe103c62c4d418b260cca536cab514d934f62bd91aa96931214729431f863e160c32b472b81a61cac8f84ab596922a242428a878c462a1a544cab51511346610892d099eb198c2fa857b0cad2d269ac862319ea446c8078c5f13d6046c5a44cf5a6b20c6433190c50cb64bac79d90f71c920bd46d3820f087a351469e8d191a8233d421982b91755446e8dd85c308ce446a9aec57b108d12ae24284aaa6b7159c31d53598c4a29729abc4c50af6153c3158846a04f188c813535585ce05c235ac6b502594d4e26285670aaa1b6c87653518ace153a7f1c1011fc54d3e1f2839e9fc7110c0ad4fdb814e061a7abcfe31eae13cc7ed4dab860636ac80443a58ab20e92904c66124111e9e2af87a68d031a0483350d98abe12d486c534d833606ea9a5c5f30c3540fe2bd903e8e6712e43995349896a147c26b53478b96109411282f0a68b159c11086c105de16fc2e481b30c76425c2574f538ba23d4a9a1c5cd05d249722cdcf710b3536a62ef85e314a936862a68553050649726a7cd4f1b4236a246ec57b11b94d06926910b21894cfe26181d109c9462e8c58a3aa67b156499dc153080d109e2338426990f1eec88e4981930214a4643498193022a3a6f5c22b1bd54ae61ab92b8a67318942ad84729ba301fc0428dd0a66f173499ac45707ee0d92999c2f705d51ac6358873506fd2f4e2f08bd2986b107461a51a1a342124a93ec5cd084b10942118034a343126c3308656a2ab074402681d921a60a1c26891a0a1df289c1478a7c9d1b01340fd44ab8cc212aa726c62324f9391e96683f9095d390e02881fa984318843128c208347157c203419f8ace133410f854e833b067c0ce819703463a320cfce43032a067c7264e439c8e390a84fc2f7044243ba379c08b0de52766040909e937f06ac1728c3e8dfb1bf44df89d899bb455466e4c7188ea11c46384dd99bb217ea998c319243b0bd41755015a01a405483d4ad18c421f1a4d3d21d148525664ac8ad1022a269a997cfcd1f7a3d3268acd1506494cae9958186a65b061c0c88469196101ae01d80e7027a01aa995c92102e94ca604182630d414c9e31a862b096137f6041807f1bf94c9611084d0a15742ac73153238b8a1724289532185fe267a98fc55b0f814c762f59318a113422419a531b8a720aea98cc55910dd2cb63118625165941f60d681708d5341f43544bff97062ffa1dec46f07794c5e2bd8258a62b436c64f5313810e0952985c28906510c9e31c862f064d303e1089276966b15642ad8c04962f2c5c4f1c9bd02362e1a4e8cb3513b2046c60749cf939e046c5e446fd937e2742149c0ed05261bf40df49bfa616278c18789be9a9b353459a4c0b8a46302a2d4c3070c421f043e590fd0b5235a2988c6251b314c3e181924ea61b14a48bd530b860e0c0c4e74e57a13a) (ReplayFast.packedGroup 6 0x2eba12cc2d104b12a362e89076951717d42bd865c950f156c2ac8c54950305843b241c383860d0a52ec0f70e8127c64f883d507a6384a4f8cfb507b638524f7ccb10e22122c6b149ed85960d222dac31b0b6927ae77e92cb0cb127a68d4825693cf32cc0c549d3a51a4bba109c21302de0abc8df42df88d60b7a00bc017268d1bce00b86f29367005c93e4425802e10924bac0171a291bae00b86ea91a3005c60f48a5802e4bfa448c0171121221e00b92c88edb005c8414571802e15c23b5c0171b991d9e00b8ee88ecb005c7ee4741802e3dc2319c0171cc116f600b8cae862f005c18b45b5802e22922cdc017239514b600b91ce8a37005c8c644b3802e3a0a255c0171e7d036e00b80da806b005c01a42bd95060af44c8811b14610af62558a8b0ab24bec17082bd0f8619dc3b390730b6a448a15ec6330bae0af432f84ab151615642b3852d15020dec207915918e512ae31982bd15160be497d846b0f2624cc2ab876b05c21f0c3b38d7312e90f161bd8970871b04ac25742df8cc212c2168c3110a350af65418887078a18cc16882df091a1d0425586e30a3a0af41c689e502362d0a1c6c01711a2197c23482fd0b360d240798190857b156c8ab876d06f611bc2f885d7081e16d463587650eba0af49a484b31f1a31f42bd838d19da43b49369335244512ae16285bc85bf26cc319888714ba0b842558c4f05be2e9c2ac84170bde21bc8958c568957156c255837b1ae61d943ae9349081e44ac63e49b3910e1d063a08c54910f0f143198a830be233a42de43c595062a2c16883c5090a4bec17085590cee1d8c54085b59ae612ae2078c6a878b2a0c97d82d114ba18cc54583c50956308c2078c2489570b4452e863315164bec1e284ab189e156417087c121fa4314180837b1f9e10542da82d7029e118423490b7081e05e44f644ab85c2156433b87631ae62a021e2c2e1095610ec4d98c4d18ba4c7c87e83c5218a0c0444382e122564c7463249b3a18a0c042ac82e10f8243f44438fcf06f626cc6274887882a16d4443924293670b8433b87631ae61daa319c63315051efe7e785a7005118ce31992fb0f7e156497d82e118b219dc3b18d7318dd1efe17085290ab24bdc33b8763174e35cc5d5463398aa156c64282e10c651e4e21d92468c6742ec63645bd9292046451844c986020eda1e2c2a716890b7e1538b4285a32a04541855b05a20b7c1e285bd06f6132463b93490f261d9c6b98c68899313242dec55b05a2053c97d8c7505c21f048ac877307a60d8a1e2c5f10bae44ac26288ef035a39cc2e642df8a42499416f89ea85a30b442de85c30b8e172c1e2865f080218cc895857b262e488c9a980bb07f6399a319c63315011dae4b88119168518ce541855b05a2105497d8a8b06f626cc63b889f26910f161e285218a7613da288d1571ed113de2888f0d2056488a1e2c2e124ca1dac932855b078a2d42200c5c306ca4cd420043c585a2156c20a8b4706f60b847e742d185a218d41e28521098a4c5c81584f68a432a045418a8b06f6156c2908c7726921e4c3b3906718d1148654584c986f6156c8ac43c585a218cc3168635078a17d4262857b262e195c815926c878b0b84932876b24ca0b442ad8b510ab614cc932838105c22d1c1bd8ebb09920dec290815313ce0f12264cf5318ed0f164f8846b081e31f2168c2d1078a17c48eb84c889ef175c2f8857b21da49ac67644c987a20d9c2eb92a4878b0b4481584f718b2315429485590992177c1e28c5689ef0b4481582df078b14ec28842df85c22d8c932855b05c22fdc2ad9211168d0b4697d82df05a60b4432f83c509ee31446268af30aba25843df44f785a6197c1e282e116c64bec27b8a831367156c1bd87bf85c21efc1c344f78ab617c416992fb18c62bd427b8c27169a04644bc8ce90e83103c63d464b8b02206a27bca8d05c21e243cf87c30ece10648f8856b103611bc636902707a6419a1e2c5d705c2159c2a9863b09660bfc1e28c5117e2313462a8c571686313c20c8559054e17ac43743c5878a31d462f922d09ed0f162ad92fb05c20f143258bf318ca2d1462e931f054e107474a464b86f613de4f38e58878b4bec1708bf918c6320c5a68c6d08320a9c85342d185be0b4c170864b24ca0b4462c8af318ae15745a742d185a60e0417082d116c50b4e262857b0aa90b462ad92fb05c249942998b4717ee18f4170841906f63e044d98ebb1fd60f1429082d105a63f4c32985551fe212cc265826f215e348c7f384f70e82494a290c37b17fa2fec2908bf48c970b842b393170aa24994325876b98b2315462b85df0ab217f2325c2e116c6156c299926507024bec1708ab517ee0dec7c089b31d76194c7e982d115210b7e10882df18c2192c2eb865f0be233b48628f870b0615042a3846f044e18ec2e682ff05461dac6288bf118aa2d0c99e89e48ed70b845b1855b25f61dac4e98a8708320dec4f382e126022fea4f3c2e11ea5274e17089e913ce27c498f84171a751dae4e989ee8c970b7c63082e10c962d2c62c8af318aa315c2ef876a96970b7c3258b4b18c317d42bd91c1262d2d2e2ad82e124ca2d1c5a58bf798ce31945a7c5df0bf92d2e1bd8b4a8e831d042bc4b4b85c23d4c8238af703d22d3a548ce4d17f5192e1088b4b15222d2c2b3931705c22d8c2b393170422)) (q (ReplayFast.packedGroup 6 0x17043288af31e6235fc00f8efa95f315742ad8af88b0f198c18d8586983715ec0ec927718353f6e2ad855918593f4e2ad93069f7f0f0c0024f878bea159c2bd8f87262d3ed633185f50ace15ec98b935d0cae0fdc18e84929f0f3e1c8294c698bc231a27d9c55b17613e961bd90d89f3317ec2fe87b10c4a16b43b0842b14c13e3609981489f0f11448304a5d8cc629741a24f818a3a0aea581c55d0ab62c0a7b8c55d0ab6286a42bc8571e4d32f665e837b1945135e29584d69e7f19842bd927726ba482410e8f3e9edb306c7864f698bea159c262935d266e4c5a7afc55d23fd35161ae84e88f1f1e3c33b40bf817e432a61dcc3b1a893d762e891149eb7154c2a685831e4d3d46612835900093cfe24583229dd3483432a4e83844e1ba406a80d90b06468432e4e5799621c440d6865a9aaf153c2a884cb07a105c60b881ab035a1962649c6d119252f9e2478be692fb0f2c4b8c5810a9910d609b8d5680df25f44b8403d807a01ba1aec35d086932e6326920d0a99032606482bc983713142bd85f50db64d5c2a78f99238130262918bda9807188c31285a3182e302460d87a7180530561ce8169002e1732577c55d0ab22bba5f2c6770f7e32e25ccc0a7259525e65ef8b270d02258a4bbc38b22fe15324b9ce5712ed0f164b983c512f111962668464864f0c9c1d4453d8a7a0c3c1858be48a7b2e141838b9888cb04ac29e808b1b211186430842508c1108e0b4846908460f3c23244f181b2439a277c4f109de3d4240ec7311f9e1d7440e4be9818a031c2c4453d8256151c29e80cb1d052c9e5938c14973b17a432192950fa92c9e5ce830f164e2fa2660c62120d932e63108623197132a6147809098773ba46548cc097bf30ec55ccbdf15713bde294851099530dd41bc8ca89dd30ddc1bc8c8e98ff400c63f4ee78ab21a1275dc55b0ab232a274ac52f1b31305e3118625182d3a3e89e8cda93070f3c4c14e83899636448258588960315742ad8559160139f61fb90609ceb39f41d68e809ccf0ed477b4e57827a395a671cce322d23202375c4bf0aca1baa730c411081a2a5a6aecee71ab9320664083b9077636ba6afc3fd20c125de84e8d5e92e325c4207897692fb1044206897c9cb3076491f84d09c87390c6bc4e558cce4d2a729ce5309e213cc7df4e539e8a13bc7a74e4d9ebe0eb47ad4e43876a3d1270dd2c70a9d385618885030d7d0a0e14182269b3f364481692c70996412a6c8c54f0aa202340954c819fda0efc6cf4207840e43541a240e181c242fa63ccda90bf9141e28392ee98e332945554b43968631e46388c809a9f039c0df407180e2353a2d8c5b11b21384e1c78f3b1035363e5268125153d1f8629887e08b633ecc6c744d78ba61cc43ae837909ae16c47e7400f86920d0c8cc827b001d37862348704987330e472a4dd19392046c5e14dcd8de22e2a66ec5fb0f621ecc3c68cdc9b3b119c0ab4d778116021c12e4d4991aa35e26a1c1e51f5531d646a815504bd30f620e8c74986730f46194d3b88b606b48644985930a103c4bf4d33991632ee2078cba9a5339dc0c84d238ac60dd43df4d17826239240618fda91bf0bec46f4c7381de31ca68ac1ab26a9342e2ac93489a0311ac3c9495985ee256267dc0811ba133c6971854e99bb17449734cd780b2435a657c1ab1eb93216332922884070ffc10146d78a621b5a641c2af23a531f614592f098f703b4957439583360e5263bc567251131d62ea913698e7066c7474063a39a018a239c62508e52e562b28b9480cb159c0324767a39a1d9a61ac37523d20e1c664497b86f20ddc4bd48838f761cb43db867f051e220c8f84c33986a30ca637d0bb149d31b617c8190854318ac31782568497092c1504c6ba40a2872634c5e3149d319e291899c941f148c5074c6397862c8408d89c8979f17842f18bce98c3164c5bf4c5f8d5e266a62ec1ab212d076e2e585c503b64c8a5f1d0e317c530c62f185df17b52f863789121171d2e8e5f08ba292db04644b64c0798620c0c6034bd1977e2f425f9cbf304ad2a1e2fc8a86842706b4109407180e20ecc1dc8d9c98b317743214a49a1e229223dfcc510f7d315e39c838298ab29648788a4298a316b4215498388ce260a448c6df026e4302289c8910a25313e1db8a1298530bfc3824b6d8bc2177c5b64c2791fe348c32a4c2589a200142c083d0983f01440c84941897a25041ab851697ff188c1db4bfd88d619a48374bfb8a4628fa5fcc52314f52a9e2918aa697ef14bc6854b93841e4b6a409c2091726204a5fac1ab26152a9e51f899d02362a9a5f9d11104b507562e481d509c92fc6233863a97c7337466b41e183c215425d7d2791545248617e8920975b030c8f547218e421f4a4e8c62513a12eae1ab91b68a2b12640d68464898f145428983fb098d2e9e12b8e4304b52e5e00d80a1265902462b1809097071bc46bb913a96c7156c934459788ee173c2cb46af82362a922cbc6af0b2e1e225a8c62121012d3617b9042950f26045434b4b85963f1a5a3c1371bc12d169268e74968731e423a847b18d52bd623a87ca956b054c55a4af38cd23dd255ac7c121fa1e92543cab50bc62a1c2fd4ab5a5f60b847b68bac950f1ec497d82e1150e1e22548c57d0afe036a168c2d115222e5a35dc03d0d752a461688c2917c50b465ff83031706) (ReplayFast.packedGroup 6 0x260c3188b4f06323f723dfc7bf0c4a28b25a7c983002e18c42888f6f0cc63dd433186570b82196c23482fd1242062c79892ab0aa918c633185f924ca400c2fa857b098a076432b90430a9e18c493545118a22260c00b8fd3169e36643128ef6969f0bec3318b4986322a02594c55909b12c2600182fb0cc6196c244848b15ff1d941a24a81844212dc6d347bf969e28fa288ca810f7e46b450d851114392b4e15282a7148928868d685fd0c462882540c01718be28f252fc31905ea27de331834493eb15ec90449839306005c2fc89809307260c4fa8a9d0a222aaa4fac983002e2b224e8c5670d3a47d41d78087014225d418b8e470b9204ac0b286c093834b3472383d09353046c6454983802e3f4c6524975844225649478b4d07f22a0244cc529159120e62948a248f7f28cc35bc511146914b65848ad9023626ba284d28d11d5121e044808d08c5108e17e87f886e7467c10042db85fe3782166c5cf059a1ec42fd85a31ff10b363b08c5082e74cd42a64017a08e0b6c9608369090e005c0b98c71004e0b3460c8423223a17743d8876106e62ec41c38bb4894f188c3128b8a859b17e46bd8e590a72041625f904b207d005e24381730bf211a40828017059a30a200bc17305b6121c00b9047094e0b8496083691af6411c72c8ff11b523e62082c17305b6121c23492c106d215942ec82fd0c76198c2118509081e2f040828bcc8a132ec40828bb2894f0b84652842397b2103c5de401788d212fc960928b0bb20be40b4842323ee166c00b8c150d6d121e25f92c10aca0b6c0b990470bb22ff42438509094e0bfc678929d042214b2253c2db094e142616d856502e6176482382f9004e4a747b88ca514b1121e2b281730bb22ff428482ff253a0194108928b2582121c16d90470a5b291c5228a2b20ba2962284c5d902e60b6c2b2928b2582121c253c2e1148a189463742db894e4b0416d904706d2178c29644a78a120b6c253817305fe37842fc82cc894f05cc2848469208e178c2fd80270ad20b6c2ec9053094d142684185088d7717e4280452d8bf61ec43b0906f081e2d6c5514509a08e0b6c7b88ca50a59129e3d887150a12129c296cac3081e2a72284ca63081e297a16dc52d0a1215a42ec817305fe4a7482385e30bf605dc96084bf004e33c45fe82da8a5b14242b485d902e60bfc94e90470bc617ec0bb844100ca4b0401382db84220b6c1528325093a17e41648bf118ea20e478e8d8d16ea1aec77042db945e41e451642ab85560b6a284c5f90aca35ec960852d0a1214e2296c52d25820da47b890470bc617ec3d987b10ec2173c5f2452d8aca05cc2ec90470bc64a2c960848706d23dc47cc44a7894e346416a448797fa11ac17c8169084636748fb852d002e121c4ba42cd9af63964166866a85c315742ad8ade82e705cc823860114561ec43b092c106d20b8463b88990ab636643df8625170d22665d8811b138114262c2857b0bea4c5c5a488f882e717e46bd853902e6260c28488990bc6411c2fd92c118ee1ec43b083690bb226a47c389f50bc617f465289d093eb156c4fb9067023627d24fbcc89082231324d4d2c118ee0da42b284bf208e17642368cf120a626a244cd2c10a1231dc2f189b7113228b24dbc55b14650b866bd8e5925820da42fc8539208e0b824c1d0470bf235ec29c92c120ca47941b48565097e05cc2ec86691306142417d8c7708820ac46788f691353084460c85e30bf61ec42fe87610e2a156c4d4811b070e27da4d4cc9105aa3002284d0470bc617ec3d885f91af614e496083691cb20b8628482e09307178c2b281730bb226a417d84410aca12fc9608cf11af617e429c904b18ee2cb482385e30bf61ec438a85f91af614e472c84bf1b32156c4c149a9a5820da482385fb0f6235ec2fc85391cb24204170cff105c1260e1088221207e2ca416a8b5c92f3156c2ae8afe8bef2da40a989b68b7b189453542e18ec2173c3c48ca50b5a0b84215840d1921142657c855b0aba26a408d8ad28a033964166cff10a710a4e1338331052505ce0b985f918e2306c9608c77064a08a41b48d7b2516411c2678bd3059239642fd87b10ec214247d6843d0a02013c02982cc8a132f7c8338b26859b0b3478e8f41026a011c0e28d8d1c2207bc06f8c928a0341948f28383084a260a0b9cc1b258231c463b8c190bf20c9411483691af612fc82385d917a6479483282b102e635142fb85090a020b2435f897906b2483467385bd1f5e38447a08eb51f6217f401b81a100ba0f7413988ca9c2b18e412f4c1ba58231c460d8c7798ee014c8fa4c1b9af612fc8368e15183640fa84ec26b1e6d31c69608d7b20da39647f88369208e18043d887611ee231c2841d06d1af639647f84c718f7e31c2840ca330ac6284a837ca93070e2a52836cd7b0bf214e2628cc510f11412e281902b0d7d2fc63dd872d0f621c5452c8a6b21fe29fa2fbc5f706b911063348bf0859b110416650478a3a35ea822c071057935162b284bf1a89410e9ab933505a540be2bd84d0a0474aac6e94259898a0962801c51d1e1a498a7f8c4bf0aca17d42bd82589fdf286c2078a2291ff0e2c47f85509fdb128c0a44feba05601c45434fdd9fba3bda7f3c5830b02036a7eecb0126213bde5308a651dee297a77dc1d91cc9092e028824a9aff156c6504af38912))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32ee2e6904102161db265bc13506de39ba003c1c5000e49fa613c6671ee9146e317862b053644cc28d825c97c73a0c9394975984e2f8c668478f8ab21e3a3ebc2f70cc60c644ba8a808f8b1b042e492cc8d63105c70144a1882e179423b91410e42445c3ea87d70ede1e1c21b84a100921f141cd86b0996b11dc20b9141222e1f5c3c392009017157480f8f5f03ca202a4e9c9d3209d324e1ed9031227d32462818f3a8f930f8c1e987c899170b947394c89a1b61cec21983ef25520622638d1ef208131a66558bb9061630b2613cbe31d1d02ee05d8c2697b32f649774c5f943e0a3c53943b19b0a3e0c1d88f7e98a315ec12c4c4d81b2460a475c8eb07a12d862e88b60986f29440928aac8c173204338860b25c9306e13d8cec9833352c1da8dce982b0ea41d380c72569300e6848fba97ff0e3c79d865497e315945d84be58c5a3f0a5efc5310c3128961478a2497b30fec2564bd39dbe3c1c2ca8edc82fb05f41d68dce898715a426181f109d1163631092370b1a362a5e0c5650a992ed62b28bfc9767115c2494bb1897e386a5cbc6210c46336a5c9c1d117251b0e3618a10970f046c6614b618ba617545b04b779a06367a5b4c11b15512c2e585811b13612d762f28af38bce2aba26dc5d109b516f631085bc928b2bcc4a24b5b8c5618dc1a4489f8ba23e9240ec5e708f633022d6c5d10ab216b226bc55909ad1c8639091408b5b17ac2b68b5a89b720742d585ad113e136a5adc47719812d3e31692de9613123406d4af383d2251a55dc5d11a712ade2b09194956b087c0874a8b8116021c12d4a21a4ee154c2be8364941f022c9894a079352133c2fc853b0a520b2469b8a06821f11a43d0810e941342f41a1497592ea427a503c5591b31277624f918a935f00cc7724317996e0c5a4d4c04303ca483a452d19d220918ce4528632930707dc021497d9fb213e47aa497ba4e6076478648a5844a1d9a44ccb2d1b3114b62b591aa890b133c24244c98c42188c55d44858a5212140af81e525051216519815f03ca157c9868d710abe057c0f28fc082bf121400b815f13f226a45ac44858992005c0af84850a5a046c65d452d802e057c242840f1411132600b815f090a103c5bb448592f6057c021801712fa260c4d7811b114a226424284c90c462ada264c5cf0a4632fc1cc89f5099214b2242c6610bf212149ae9264914b25f44d7801702be156c08d89dd25ee188c65a801702be156c4be8f6f114927760af8017178526be4c180170086057c4bd855b0b9e2c845be8661135e2de41cc935d13ea2b64242830117fe2dc24d7c01702be4bdc3118f6f16e1260e2ad8da292fb25ec0af80171392010c2ad85cf1b462844330897d141e0e649ae89f5135e12141808bff140d25f60af801725ee188c7b78a0692f7005c021815f11a7277459d811b186d229665286c39986046c5be46b7860249ba33ac44320550e6669e8f3e82bf057c161c99314660ace08d8a9282bf14a435b855f073245ec0f381eb235a010c2fc82c9194a22941bd83710566265452685e325ee17ec311862519c21ebc38582c302be29845518aab1542287433084670ace14321ccc6b700860c264c7811b14e1060623783011515057e2f185fb0f761cb43d886c302220e648438675061243440af83db030122962e78cdd0b4a168c83b47dd91062b5a3ccc6210ced1bae2ac86ea878b25ec1e246eb8ab62d62318c6611f6d118623484608b2f4a2c3754579899625f2290c5e70b2d14463128ab48797188c91943af8bce428a16bc2ff172d050e3128f52821f121c46940c9832a3b52021c98300070b5c29083190192010c14b831d00063f9a064c5211306010c00b86310a220bf416b8e99021e0c747f3404393060b5c29080c90cc6010c18e88470ace4a6485987648087260c33180170c62144416b852106322294064833b063a05dc2fc8535041a000c7928f4d1dd61d941f08fcd04e608a431e856702860fdc1fd85511f7a091407785791c321e6402187dc82870f847e6827300ba18f47e592b7033640ac7de88490af203bc6d840c9802e260c318851105ae148445282fd0bf23a640878741002e03245108fb50a69043e17e83af013e18d40c840c985fa17e474c8663002e159c1d7825f0e8202841e583f707f615342e385c90b76132c0959053071206141a4810f0596050c09f80c8879702842b3819f05fa17e474c866320c24adc2e185c50b720f2c8298035071206141a48feb021e04fc1654a21906a12242dc9060914b260c29080170c62144416b831b08d2159c1d79053053216e445247bf98d200a2369c5c30e9d148616b8983002e18c428886631eea0a5414b89d10a4215ec0018fe71b521b4c6018fd300511b4e5f385c3114914862b386631eea2c2432b865b0b8215342a792ab048a061a16bc2d70a42005c58089830c6215ec369831914411b4e29089830af6005c2b58b010c6214443318f75051636a478542d7802e260c318851108d214842bd8af306020c64329900f160236a43df8ad30bf61ec438a86d31fde053c97a82d714c92bce00b858308d20bf431886631eea0a74079818d02d23f72290c5f91306005c3188511169e2bcc18c8b010a4228866d48b5b14421efa5adcb01182e17f2579c2fd0cc63dd432b865b22ee46242dc84931e022bcc94e4b4f802e) (ReplayFast.packedGroup 6 0x3d479e80b900be0f941ed82391e82032495d42399d9a03d479e807f18f61a440e640c9808a0f6c1a689290886032474f845b1e8e21343a587370472380c1bf40c987b63b3407e80c8838f07e407a8f3d007a3d142ca8f4f0b3a071c7a642399d9a0f9449480dd175a1274131841283f303a401e8f45001a3b340aecdf31af20f9449480dd03f203dc6d886950d7a1b243ac828b23721a1c11c8f4302ba104c92883d502f73a7c85a8f4682bb01fc1f2805f01ba343c24e9057088607341ea83dd1e8e116c74f817b032a06e40ae8747060a49ba11cc3db039903a649480f101e635e479e8db101d21a1c39d800d007a03c46d8806b1e863b340798f3d1af23d141f2805f125216547a780f91e8208e4276917d19ce3d1a07cc301066231ec1a088ba80d73b340798f3d01e235e47a283e500be24a406e803f047601b4276868722061cbc2ca8f4f04723d040cc90eb069e0f2479c403d801a031c688806b1e9a00f46f980f30b3a3cf201ecd11018e00340358f4d08f23d0c1ed803d1e7a0d642c88f4f01f23fa4326902c81f33d0c1ed800d1252037468880f9266a3d1c1f18413093a15ec5d643599d9a098e3ab8693039900f60068d11018e00f4035c507071d00367a5800d093e3b3201ec59d1e9900367a5806b1e8a00346f98ecd007a01fc02f83e7125203740cd8263072a1a848a4875503f2437c2098d7907aa0f6c07a8f471e863cf4027859d06b23d32131c03d07ce24a41cf8d7901ea3cf413382631e823ce422287590eae1cfc3a485491e8e0d4c1ea91c71dde0f1c2198e9f0886397c1738174888b24a406e841307aa0f262a48f46873f066c01e856b07ce24a406e80c71a1e344c0fc87590efe104c1ea83dd07b63d1c7a188f90a92110c13684832462120201ec3e71252037401e8f4706a60f5420987570e920f2201ecf4f0b2a3cf407a805f007a165479e8ecd033603d46bc83e712520374063856f0ae6324c7a181f90efe120c22188f883f324a48818dd2807b3b3403f8929072a1a1c6f0400d80d63d147a580f31e7a003401e80b98b2a3d3a01ecf4701e235e47a58929017200f47a140b987ce00fc1e9890e807b3d1c766819b01e63cf40788d79125200f479c82630cf213b45f48005057900f60298f471d9a03cc79e80f11af202e401e824903f213845ca403d9af200f478440b986a602140cd805f07ce24a406e80c31a221a1c346873b1ece31ec365917d073e3d042768433051a2fa472f81bf0c9e151c09a86b4801b3b340cd80f31e7a017c1f380dd0b3a16547a68f4f0a923ce41319329001a1cfc05c400d81e63cf402f80dd001a0d348a48f4321be014c1ac40b9925203cc79e85951e9e0f9c766819b01e235e406380c3073e1ed421984ed1cbe15245f48f390c7a3a2c3c084830886499c1e8406b9e963a040358f47017237cc0798e791e7902e67a58e8100d63d1c05c8d7901ea3cf413482631e9e152479c40b9817224a406e8ecd027a05fc35c91b880d70f9c73a87590eae440c3a4869300d63cf40798df31d9a0f540e6406b84ce098c7a08f3900d637cc22292b91e8511164268cc7088611140bb8d151d3d01ae0788d7900d63b3273ac92901ba104c1ea83d31be63d0c0798f3d04d239d2740cf4b001237cc07880f31af23cf474085950b3a39e47a78f4d1e8e4afc3e48f429d0335e402c8ecd07ce24a406e87551d02276409a813b19663a7a740c0590eb21d548818395000201b273cc5950b3a3d3c9598f4c801300247664e758b3a3d3c95f8f4c801301fc7a583e71cea1cbc1ca800906223d1c1ea83c89ceb24a406e80c70eaa104c1ed8e74925324a47a44e6780b6397a494c0c71252399c7a683b91ce9399e4948c911252031c7a78e671ceb34247a14e67877635e407a85951e7924a606e8e431e8a03d4078805f07ca0eb41d98f3d1be63b347a18f4d00fe399c34981c71e9e09a41c2d149032a065c10ace9f1252397a0e3c0f51e7a017c1f28ecd01e237cc73386910e5e4434349804f070a071c10a8f46838f03d479e8ecd01e237cc03f80dd0a923ce413181c722923c240cb91091cdf050472f41c7a21a071a1c2c3d51e8e0d661ac8549070a3ce427081c71e11399e02781cd07aa38463e88f469c07133c15e4de19af23b346e9c13d2371373e7248e5e9b633b3409e8d789b3f4cfc8d14c2b8cbe17c440d8f730cad17b62f6830b0ada30aa3a9c16904421d4a6cec6151f35130e8f284c2956b159c17f825f225a028455a4d8b8be6185a6c2c995146a04544a64d8389661bcc8d04a6d9a062fca3a9ca6d0ea522962ea8625263e43f44524d758c5a4a9a25bc2fb0ace08845a68959096e374c1fc8be9205a2fca5dac5d9176935c61088fbf089935be31091749abb2af42078a989a97039c86147f78fee2a426a2c45b2419305660a83b31ce9305674083b91cf10e9e60a909b074e00c40978d5c997f32fc1d983bf1add23de47b8d6098ef45dc1a2461d8be618720c7d14d031d2f7e314914f0bf9257e2f98bde8a2f009c63b92c0857f17a415f895f0f350a1e25e85310be6145c85080d9050e413c7ac4d3986320bd40138a8099e3079482349c1935e2702670c5d520a933761db8d83203d09662b3927703b2096266dd23b1ec933461da9164944b289453c40bf803202fa61cc72d0e3a30e265fce671ae9)) (q (ReplayFast.packedGroup 6 0x23c7a1834d00be02e4060846f1d9a03bc02483c3007a343c6898fdf04761a1c39d91b11cd617ac053849d25563a7c04080fd032a05e4355815b017a19b48c8841d054e12ec83a40a7807a023c7a18fdf0d1a1b2c1f2805f01823b340778f49011a002409d80db04c2037c74f92ab08b63514252849b0062007c1b38fe71cae12bc05340df810206540bc8d4a81833b34077808f1e8600f47a5819b093e03240dd817702f2086c74f8d7907763f7c34380c102f63d12060c08f01823d0a064c095007a023c7a186c922063f7c6bc873f1e9639ac006c15d001902e60478f43075a02561888f44811f339c01fcdf303720042011c0b91e79004600880fb1cbe03f407540119e920394020803d004635e40088f471d223bd2008c0231af20394020803d06223d147218cd10d0e1a248d890b102423b3401e804101f20f740088369034e037c7a5849d2556456458c8e9e80470044027803f1e8a38441f280e500820f541a98023012900fe0088ecd120e050472f8197007a11e47a58311093e3d1c1ea834680233d0c66386910e5e00441d680c880233d0c66386910e5e1a54356803d084235e41ed8041011e344c7a48011085200fc08f81bd1e8a04b41888a851e8e213462989e508e2061c0748f4a837b331c34a87370e7e1a441ed807f00be0d34735913f06fe19b42f581e70a3e15641548aba807f03ec07e82148023331c34a86ad01ca010401f80110241069e0bf849f01bd05ee6448dce82db03b48cb415d886639bc7a4412d825a0d5c188904f01ae00242cb8380827700f40d881ad1cbe3b3474f817924bd030601e80c0825b3d247a1849d007a3b340968d7901830404060412d862204b472f8141001904b67a18f4707a603bc24e803d032e0d1c6f9821b02ee497c3638749069d04067ef91730f9103ae7248e9e81bf037c01e91b901d61a347a586cb269903e68dc80df083503ae077803d23721a2434686930d963bd4928817a81d30fec95581ad01d63d1a064cf4506220d3c7a340c186223d1a01ec03d1d9901ae2b78f4e807f0f6c1be403d827a35e409a800d80f6002601f8df301e236c401f8df301e235e402c80f31e7a00f47a58ecd0336127c00483e7001a24a406e80c301823ce4035822922ce0a4c343868d1e821b2c64581bf1d3e0a344ec40c180b2066c1f393292206459a035c03f1be603c46bc805901e63cf401e8f4b1d9a066c24f83e7001a17242e285cb01ba031468881df044e4d0c1718e9f1e8202041989254807f00f47a58ecd093e0f9c49480dd008205fc0348f43007e44bc04a403f8012031c1ea88f91e8d0026221803f1d3e00240bc8ecc807f00240bb803d1e960f9c00680c3021626fc0b68f4105d2069c79c803f1be603c40798d791e7a3b34745849f06621b2c6d88d4e807f06e4004cecd007e37cc01e8f4b07ce003449480dd093e066c0048f4125fa397c0348f4300d612043bf90e5193d01ae01e8f4b018e10cc6848f4480d30f6c8978cc6801300f47a5819b093e00fc6f9800d01ba030c00481bb18e604d41988f3d01ea04ec083812c801300f47a5819b093e01fc1f3892901ba1b14366877d0e46120c209863f07aa3d3c7a3854904da00243a3805f1e8900fe01e8f4b07ce003449480f101e635e479e8ecd00b200fc97e8f41066231cc07c86c4807f00f47a58ecd093e03c406e8e5f0276497c3649103019100f6006892901ba3b340ae803d1e8603a46bc8db11fbe00fc34386890d1a46c434986cb00d63a7c0608cc721c206ec6f9849d01e6415c79e84430662056c7a0810100d10306766806b02f23a7a035c03d1e8603a46d88d791fbe1a1c397806b001a030c085816f0182071a0dcc17f1d9903a676680f11be605fc01e8f4301e237cc07a8f3d00d60034766815d198e1a448d885951e9e03a497e89bf2576397c7f18e9e81d303d4035892903f101ae01e8f431d9a24a403580f501e23cf46f983db0b2a3d3c47b8f4106820cc4611406b80d63a7c0bb803d1e860034766815d125203746bc8db11fbe00fc21086870d1a43846f991b10d9603cc0dd8f3d093a0cc482b8f4108864bf40ad81011cbd01ae0bb803d1e860034766815d0b9217142e580dd018a34440748d791b6201647ef8421220637cc079806b013e3cf49a188e71e723d1c1f1932881d305dc01e8f43001a3b340ae85c90b8a03740618d1101ea03c479e8df3008a0f6c66380e90d2e1b2c2ca8f4f11ee3d041988267037a06e409a84090d6a399c353403d801a3b340ae892901ba00f46bc80f501e23cf46f9807f08f23d1402f83e502fe080c0c3804101d2024c34880f90e8e3d041348d611e9d080e766803d1af203c46f9817f125226420fccf3d1d9a3d041a089da82bb06640cb8f4100d34bf472f403d9d9a07e472f819700d236c402c800d01ba11e47a283e502ba03cc79e803d22064ca479c81df040602140408f471d3e042c4434203801a01a476684791e8a05740798f3d00b207e472f819707ca03746d8803d22064ca479c81df0b9608b47a092c31e9e080c0858cae845b01a476684791e8a05740798f3d07ca36c402c8c7b0d0e03220fcc00d0186041c09941c78886071a074c00d0b9217142e580c51a2208a411680e8838f21347a340e9a6863ce2064cd79007b24a48b3400d9e92003401e8f4501d237cc0fc81c71e86) (ReplayFast.packedGroup 6 0x186c2e29035037e0d240a5809504f639240d7801b030e3d8c42244458ada104420785ad094110e62088ba8812b199c04a8342886b359c1da8ebc8853173c3c487b10bf609848ea44218a52302220dc3a31035104e13e8c1a881325cc03743ed8b6209b21f5ca1b051e29ba1f4c3bf077210d21f3c3e3228904e672781391ad90f863148f5d0e1216ca1eec6f114c50f6e57389a915d10f4e0bb841104e90f2624e8c7e878f1884290858c878b12fc9a88bb117d229b21ddc2ff0c6a1e0a1d0d0730f66448467885fa873f173c5b18203802e41cc880406d897a14c42c3806d09ce080c8f290d28737175478884730c520a2c0f2871d1b26095a1cac4750c8d0e1618791de86ff361408b811913150dde439837706f20f144f9811516a50df66a8806e845b18843c487d30e4e19dc387830b1ade0cd4148822c86df0bfc9ad43678a5609b21acc46b185101be4a5806f06ce25547b789510c460d621b3c94b0c420d664a7894d0d6209b21a9c55b09290d3e20e847b1dae1f4c3c68775088e342a1a6c6631a7106e694581b8814f17ac053416d833205b2047c2ff011d0d1e91f8d9e828305041b743419ede27ba196c2ff1d0d0c360d58c8a8427084c83e40e180fe0382182c5c1197104160828f0c847b157411e42e9898a1192154c53123cd0a4e2ae8e9484ff0464551826d08162a4a136ca89146209b413f894884db09d4680826c837f0b140df427f82322a0a13aca311322046c541426d951e09b40f28017150d09b61368a3084df156c130426d94922a3a131cd3d229640ba130c5cf17bd091e2f1916f06160794123406d850e01b484c4247a08e19f211dcce9190908e61568ba6845b0a9483d8d1d15a241a41f9819b03f905ae25f92cd02d61db210ac1531e1e1c7a101c5f30a62250427341f98c463fda0e7c523039b17ec3d887b70dda19fc0e3d0051a3247c20e1c5591afd06fe3338342837b188c314871d0b5235a438f847d039e443a0ddc5d9200106e60588516834f0a3c53f419582362a8a072cdf10a5621ca034c0e500d106267f3838c82ff0bec9ad417ba40641c20bcc3fb1abd05762988d8a82b7188c3c4413b9a06469a096d10b0689049e09b8d5882430dd4542411f99b21392081c4c109d10406123914a81fb394c99740f9945628540f48a5281df269c56440eb928a254a074c63b0b7e0baa06fca91235503262e985d5163903062f38477082e18842e98ecb0f8633043e5819901de1dc41f48275201610e205ec1b3065902e622e869e816312fc96681f103e605ac1e78034815f261c08c8cc2814f0e6c25c84fa814b15b44e54095976e052a047c0a104b501b62b4833f04fe1b5c02a916880d7159c4b8405988d21d4a01fc28f145d008e02c806b007e43cc0114059a2ba0164147806b0046287c80887b10ec20a3c50d8d73143901ae5128059807e008c14d82c91a422c046cc404988d6057a01fc023059220e414d8529144a34842948a53007b15747904023853643bc0fb918705923c4a008c5af1b8d003631b862b03862d6a004cecd002237cc00480591a91002601f849f01de008c7a383ed0336021401e800d218605dc0088df300d63d0c0048312801b01ac7a1806d1cbe023c0068bab1e9e09a404a8f3c801b00446f98f45001a390c0248e76801b008c7a3835322061cfc077803d269e00348b28d78811f00446f9806b1e8600fc24f80ef033600f400486c9037605dc189406d84c200fc24f80ef033600f4004806d1e7a02547a7808f21ca1b24081408f81f601ac7a1803f007a023a04ac0111be601ac7a1805304de3d8c79c406d8b2a01b47a7408f83122eac7a2406d81f601ac7a1803f093e03bc0cd803d0b3a0a347a681bf257e1b247a290e5031101ae0088df3007e127c0118f47007a04046a4400d801a00fa024c1411e9100fe7a48f4b007e01240088e4311aa37ca024c03d1e9601246bc803b01ce01b434391b121b6008c7a3803f1e8a0fac02f8085002237cc0478e5f01f6065c093874700d606b40d98e9f1e820c3405e408f9e9600446f9803f1e8a00f40248d790076039c0368687036201ac0ca80ea80d7021c0118f4707d60d4c39d83a100be0214004874704c2036c1ff806a8093012400480b08093008c7a3803f1e8a0fac1a98f43014a023c34480950742017c042803d1fbe03bc1e98d79070a13b402480231e8e09842b78f4f07fe162415e84cf120502967a180231e8e00fc7a283eb007a127407783d30202104c6bc87570eb61a4c36581cd1be6086c73b81770282497c72f409580463d1c01f8f4506a60fac39e873f0eb2023c24e80ef07a6104a047c04900463d1c39a874907a621341bf8443099e0af4248404ba09a327a01fc12d07f6413c1b0801f071e002423c8f43004610f401f804b0cbe257c15e9033077635e2025c515092100fe31a8f43007a002419f806f206635e40a383bb03620af424c4023804600fa008c17f0021008e766808f1e8600f400480ef0046035c1f083f507ee0fe47a28f4b01923d3c0cd849f037605dc0bc821b014a3a7c6bc801b1fbe08ec0b7868708861df42b68482804702540608f491a22029c6bc821b18920bfc01184a509464d6a011c0a71af2312410d817700960f9402f80c11d9a03bc9558e9f1c1e03f4234849303663d040578f390a923d8c01140a787ca))) (q (q (ReplayFast.packedGroup 6 0x1126054863a864f49241934143923222cc47488fd06f6050a1bccdf71c8213e47184327822a20ac24084490cca01fc04182f908fa34b423784a1094a22c445683270be6057430b88b70a3a0de426e44a59a5a11bc332807f01061bdc38b87190ede0e4448284a51182232445d88bf2042057442444a580fe020c22744a181020214041885d10c6219c42d88590dee17bc38d8b670ef221d41b18f6f10d5120e42c85e916cd0c9e17c88ad1166020403f8849064e0e5c71781831d7d120621d844908fb0be441f847d10f6215443c86250ba601fc041823d0aba407223ec11900fe020c3f587e50fd2113e37b81218e32045e1c8823c81a708f491280d2822b048442780370876045c44287f5089e045440c4117905600dc21d811702321f7c227c2fd089302a449941178236045c4a34437a04a0d8a205ce47062f159c1108316837f24148b886ee82f720d42df8404824311f421b884f024206fc20587f50816021447e817b1135102e2058947010a22240bd88768817046420787f0837f04843fd888b02322402090c12111b2102c476412181520b143338081010a113c0df88fd02421d7a0dfc2c50cce11243bd871d0dee120476782f5010206fc4888d25243d06fe238841d058a199c224877b0e3a1bdc2408ecf05ea1ddc3b78763010202143af83690906212484888e3244206fa241c33f0906126620788ce8907456c8f488f4889f11243bb876f0ec6222443e8885083a11c48ad9021089e223a240c4490eee1dbc3b188b1116622b420c847122b6408445b844f92be2122224c081010a0d8c80388fc886f11f40408085124e247448b841d086e28ec054844d1a561dec531871d0ded10de48b841d010202142268a3b0ef61c7437b8a63086e22842f88ecf23760b1423784490ffd10de49588a1122e17a431a8081010a107423d844f0eee1d8c3b7843711b62a8c1cb90671cd221241b4833f124911f642785d70cce11f451d8aa30152108c08d881e88fb199c2eb847d0152108c240447d8906046c23e4121824223a2241c881081621f2240c40f102911f620788e488cb02a43fc44478442159c4ac87c518ba1542222c6231fad10e62fc8022880740243d5908c87af2ad410e809f091e2c221eac2ff08d22ad460f810e87a7157456c40cd881a2d62065c08b011a032c0668f1685a30c941688fac86e700641b9425fa2a2097a1d3cffb07aa38fa1bac03306290dce015928b061d0cde31485fd0e1210848908b78862b159c266831483af159c0fd81d7062b087c178430f8c6a07ec6bb42f18a9e1ef42a9427f8c5a18bc97440eb86fe03aa04ac1d91b02095a022c623187900de04a82c500de0dfc333803702ba0254162806f05e2011413f8a2b147e28d4092826d06ea0e9c1cb8fe51cfe4194097427f812a0b14037924104fd04b608c806e808b011404a4037812a00dc022c2c5146601bc08c8a92806f0bf404a82c50cce00dc8858e49025e04c44f3924d025a061c01887a101aa035c31a90c51e620f4478b4037861e05dc04a82c5065e0c5419d8373006e39741e98e77066d00de1978095058a0c3c19d803722c20cda01bc2291cda05dc062809f1b760f4c72e90a11cca09943e68037008a07ec2018e7a87a736ec73681e520b63bec12a4373861e0dca18ac30f062a0dce0fb8e5d2482103c8c54315812a0b1418a8a3d00de04645524315984e0a5c18a830f012a0b1403782f1066e39dc28c8dbb1cf62484780837b07ae2a840bd8aa2866f02541628c9d00dd0c561878095058a0c5452586670bae05fc235840f14a10c560fb80f91cba04bc00d8d16861f490404a82f1058a01bc0928a4b081e30da178c095146e0b140378119153d052e79983ad1e59048e262850320561532052ceed04d902560528e55147e0c3c0528e550246052c551809507a628020a5c11b02460c3c0528e55012a0cdc20789fa82470c3c333861b0b8a40d4920814b029a392410d87930c72119c5a78be506e6048c18a82f1258a47d414e4337832a282a187c0a51caa0c3c646811912fd0c3e0528e55128649044c28119081e2a8a052c439153e10e481a8aab0cce02941a180a5087211140bb8d8502460c54333861b0b8a052c0a683491c9203d404b833705e1048e81a86671ab6052a052c0a5087211140bb8a35054a361431c82f514c20c3c0a58793024645b45514445888a111c21c8994888f10e49208095154611dc4a68d8f088d111621c9035155510e62228119023610e481a8955012a2682222c439206a290a21cc439088a49044c5811700de05340a58e4904360cf2222c4390236046492086670c36170481a806f100e052c3c9863908ce2d3c5f28373035e09ec50486991c8e0a7221cc439146e046408d8439088a265a223cb451f8910e620b856d087228ec65a8477128e445c091814a88730294333861b0bb6046c089811d023210e4222c09500dd10e615289990ada105c31085d308ee47e42088721222e1f4c207805b0f52204439940a5888e28ac2328439149a046c4e180a5088a271a052c447087228ac526811b1386105c08c89391caa02940a581230f26119c88b847b138910e6920847d08722a8a23ed241012a1194515844702322594222896688cb28ac72a8bc5023604644e5809512d5111e81a8b25139e40d4592809512da2f2204ac2fd0cce) (ReplayFast.packedGroup 6 0x2de000800b010202140418ced016e3aac75c85410a8e235c7498eb1066220da05bc0010016197c2eb80b583060614224400b8be2175c042807f010637fc67d800b218a33b447785410a8e3682005c65f0be201fc04280831bfe33ec2eb86e924b2077c9708e39225602ec3f98e2d1b7210cc42040018bae021403f8083000202d40de81a3028637fc67d800b218a206c658830d021a46f2005c1c30002050c67d807f010a020c6ff81bd0016387c5cd88d0801702140a1807f0002002c71e80b5037a068c10f8e388017000403f8085028606f467d8bf51c3e070c05a81751b72068c71c822901be10cc7168d091c4a02dc0058975040b15a419f40b780fe021404192f91bfd002e03f8085010637fc00580b709da143c2818df51c760ae426a82051bda441c79586fb1c1219ec6f241c3816a06f400081430346192c03f808501b233ec0ba8db91c7242b470f81c307fa0b9471641c3810a01fc71c821f1c79050e0d181bd016a00042eb807f0286036406b91d707f20fd41948235038605d473988030a9617342f982891092083c16883788287068c0de80b50002175c0a181a9046a0ba42f890c5061a23aa174c1a900fe020c5fa8dfb010601fc0d481751b6638048158dfd05cb10cc06f4235834606f440d832500fe00040418e050346206c70081bd016a087c6fd41c38346206c0de80b50002020403f8dd51bae087c6e541438a92068c40d81bd016a000403f902b11f20f44018823502ea32c414480df05a233bc6de8e311c5210c40e181431189070e04281c311f6248c1ec902685a3037c03f821f1c6a10cc6df428980fe388470e8db50866245c48d8475122508d60d1881b037a02d4000808100fe37546eb821f064a372a10fc63f01be24ac2388922834702d4000808100fe020c0d181ad036633ec6e2854919da12420d1c0b5037a0004909903d0bae33ec3888e7311de00bc2e6849300fe021406c83ff07f613140d18848837b02d400085d7037a08d42f891d711d6088410f82e5035108d60008235259648e484f4235800202d40de821fa3ea009c5a68545138106f6000807f010a020c1108dfe834708d41048df482a3197c2324143971a24aa06fc8c112360c1c45940b588d2000417f819080030bfc2eb80010cbe119405a80df0102020c0a8814311da22d40d1888a82870204042862302860d8a0a8c0810106239445881a31109050e2e887790286464c44041438ef61c743bc85d10dee464c45740df816a020404280df116e247c44786f70e361de41b1890881bf000406f82ff0452020404285690986237425f8813028609249608c7519ce25dc6b384351d421a3c74d41438102020c0028f5120563a9c75483ad0932236a05ac00101be027c05082ff00fa02ce3608221055e0bbc1908188815b22a437b887a800308a405680b3016a02dc04080850106050c0a8800103862314478891d14c6156c38f81bd0e36168425441c381020214041840f05a222f20a8c1511255000617f80df0286027c05081c311e2027c05082ff02ee02b4000807d0102020c36085670f8a0dd401382210b920abc44389251b220bbc7538e4706f60a2434c8e89168e39120e1c07d0102020c360856704420abc6c882ef09563a2424f8eac8287050c02c81670102020c20788fb115e1c7c38e87d925e623a20b3c081010622f4454855b080e21ea0a1c0df014223c42ad80591256188446280810106298c38f871d0fb2050c230846f252622820a1c0810106087c67b862881bf11f4315865f01be050c0b18167013e0284174854d0aa6087c379810e8287037c23e865f045205dc04080850106050c0ba81c3081e22f447d82d1915e23b4354871e838702b400080b3016a02dc0408085118a23c4495891d14c6156c0de85d31a0a2d1c679414381be11f432f862b01420594085c2e92599037e085824908fa197c3f6862b013e02842eb81c301be1e840b4816308ba043c6c890410fee180c30386051092476c29282d081bf070c23e865f0216092403281e5013e028406f814302a3103c47d41438102050c46488b7123e2464183921e828705d481582490cbe1fb431585d70106050c42485f3098a288493b8cbb0afa15fc0a88d6b0761054632f86130c1e05448aa81470761050e0f285e50102020c0a1831508ee22f45b388ae81bf027c03e816101be21241a788c9117a0c54466434f96c236dc1a7878f125d0d3e5b0878f0102228c4848b5f123d0c56042807f096a0f7c1bd88fd069e24020e1c47d0cbe042c12480650fda18ac04f80a10452175c05680b3016a02dc03e8081118a23c449581c3124a174418a891d037a298c0b080df10920d3c48b4315918a020404187a102d211740878d9114c641042b585db1665042e23e865f0c5601f4040808309020a8408588c51256070c4928a630c42174468d42a1813e028402c816102ca088434e80df06ea0ba45bb410b88fa120404f80a11b4a042c01884cb079e0d7c38881750542152418a88d50a6e01c4136431599ca184430788d51ad60df2150d1330541042e03e847d0cbe1fb431580a102160a8418a810f189a0f4218ac09f062a067c0b183cd0fee40b2085c65f030a028417f85d7043e08742a58035215a406c08585cd0c0a2f44778448181421f4496043b19cee10fc1d88b431f1111f60c285d706dd)) (q (ReplayFast.packedGroup 6 0x2c658b86f1015b28ec2078b1a81530794836408394ae02062918a5480ff0c6417e86630fae08846d38b4d013e0bbc0d68fe680fb174c314400b8a3a3d7a000c07d0f620004040882f0bc617ec28e85290a462124262807f0ea2020c823811f04c6214c005882f00fa020c03f80810fa641ec2b593251051020e03f8001001620bc03e87b10bc617ec29188490a5202043e988711a7a46ac892892e80ff0004417807d0f62178c2fd852901520004005882f00fe020c11e86ef040620aa040c0ad106601f43d8870d0002002c04085e3211a17ec0ff851d10a63c342918848810301f43d88001010204342fd408190ee020c0408ec903ca00048238529114502b603e87b1000202b488e80810106002c00085dd166601f43938593227502b603e87b10002002c44a911d0fa641ec3938593246902a68088918810b06e487a407d80fa239403e80a9010a02043ba83630e2a002c19788ed11021bdc08d88af00b22052054c85f00fe02dc005407d8dda0004005807f010603a403e80a9002e08f443840a98e021bb40f28117028501f604280810eea04841b187150152079403e40a980160cbc000801702be247c02c80de80fb1c54380807d22421bdc05688a3004e225203ec7750e2a002c03e8083111e21dc0549009016221e2090c7010002242400b81e5110a448444d411780fe020c95040e98e9a03a441f400b8002002c2f1810d8bc22272005c001001617fa074c08500fe157c3a140df911e1bdc45b40ad81be2032054c081010a0432005c7b10eea1c540568001010202144d4812104521d44005866301d20d34054811705b61bdc08640a98e2a020404180a910ee0aac43c40e98cc608a43a882fb00fa223c37b88b706321f5c1108a81251e0614074400b8f62048400089a90f5e404c38a800b114624bc2f18183116e08840ba8167060205ec492840f11e9059e3218e6302cd060e040808305b905d6410888f023624220b3c56b24ee2122005c00b000226a409082290f621d4438a86f702ce009c08b41678f6202a4380807d0a2e02c40f28e9721e902a638a86f70151054611083c48287050c42c4121800226a4090887110b2005c3d8870103ca050e8908854824320ac2ae800113521ec4376807f010608fc0f2812102861bb42ae808300fe08fc0f287150dee00044d4815f002e0bf42348df9116d050e000891f0aca12fc82384e912020da4166412180021ec42e7815a815302a440741178bb22ff44578115881e298a056c87b112e000403f8083015a217408a855d1192080c377823f03ca005a056c8970002045c46482030e2e02b445e81b9073e230a08bc001112e178c0408085090a14a42fd87b10e2a1dd405680591186113420e88c0822b01fc04181be8003000441f811b1055043644583631109037e08d889a8003000440240d3832a28ea05dc3bd218902d62e882b68153046c458400b90fa10344404001909e0454193800b1086000405486230102021442a8881110a158c21b40a9800220fc2ea8623010202141b187790f8602a42ad885e8153158c41e400b80160be42eb8151000220dc0548aa3125621b445085d312f20a3c6b740a98152103c42f40a98152157420788fb110217546f140a980fe020c08b400b8152002c000808500fe020c19280b50176216c45c889506163dec70f828f1f2209dc8a340bb8002002c05a808100fe020c05d8875114e0c0c090924e816b020445488cd118a225c3d2871d0fb2191446040a9810202a423780b501a622a444b87a522724a4a069c001015211bc05a80df01a620ca06fc0810106120c42d40b781061bb411e40b58002002c05a40a98016000405a8083015202dc00580bb11520c9444a830b1ef902ee000800b016e020c06f8081021a179c5b380ba821b23040058001016e037c069c30701a5037e040808310ba216c241887481a7020404182d90e320e4403f823c816b01fc04188cd10ea22e422788928153002c05a80010a921b6c05480d301be4604424838b1ec1037e0c185430bae061431d854b11ae42e43078c5b02cd034e0008549015201fc720859505363832054c0df01a6000414d8001001602a403f849f0b2a376a06fc0d30a96150c0008549016a002c2eb8183030a18ec05488d7093e037c3078bd281bf165466940d3816a000400580a901a6152403f849f1bd1034e000800b0152152c2a185490bae060c0c2863b11ae127c5e9860f1e0902d605a8549016a0004040807f0a86152c05b8dd51d8e235c2ca8eb2816f000400580a9093e103c42f88bd00fe020c06940b58102020c756800b000202a40408083093e3a22054c08100fe020c462892b14c621b4090871e801700040408083001602d4054881b0a8a15247568e8903520204041853f11ae3a8c24f88c5051e21b2054c0b50016000405b80a919da020c0408ea5035214fc2a288d71d123a8c198885d115202ee43d855d080d02a60058001016a02dc329808301023abc05d80a90a9d02ee0408083098a1334424838b1d5213e464c8e9c816f475c2f885d70a9233b40d98bb324b102d600592ab218a36b40d583228017197c00085d7001602d405b8001010202140418eab050202ec05481e08177021404080831d56000405b86e903be1b6c750857b1d6e3b04424865f0be2175c04080850176185475e84f31d85) (ReplayFast.packedGroup 6 0x38fc7f98f6b066e3ff4135805f026a0fbc0a68fe123b63c0c0cc80e0829b0cec0a641a380e6037c2b485f9047a01cc06f85690b8217d408682fb03f2153492581f120ca1db2086c5f9021906360d180df81be01cc2ec80b10cc6005c0c68565097e3d6c200850920823a0c612418d8cc6037c0398017031a074c18f8319237602c47ba90570539074e0398017031a198c2ec80b10aca11b4425418d81be198c18c865723763b3c03985d905ea02c42fc8bb50916084c67f85cb055e1594930813325da3fb416540df80e6198c2e28017031a074c17a831919fe090463b801b01bd074e03980b1049a007c0e98c24849b01cc00b85c10162159484c914b05e106360398bb50319074e03980170162198c79381d305060c6c2b2825e8483452c998418d831a01cc2fa80b120da426442b8c2483f3193c4fb418d80e615942e285f919fe408c11e8b9480e7198c0fc8073063a3dd406182410162260c0219297135e093495689af1f6a075c47f8537009a4112039c98300e6063213ac65907fe195a0c6c1f90162198c2b3818d1eea1d942c085790cae097e182865a80e707e4331818d00e6097c063836f1fce16e42dd82bc84bf07e413a80a1031a01cc058863504be0a6215ec65507ee01aa14cc375053109d60fc8275030d0a662bc803484eb02c418c8cb104bf35f4021418d85fa02240158019010e0c3c0c6407383f21d943a0809f01ee07e417e85f904be01cc02192dd032109060fc82fd0cc637044c18241201e12243b285b506890906235863083f3198c0fc82fb169202c44d482410bf249940af81e5182e096c6cc41f9816209044d48c310b9e17fc3d981f916e20ba493441f9848226a461882bd0bfe1ecc2938275016226a42fc85cf17aa07e41ed427593523eac35787e281c71d9414b80e2848302c467a831924ae13da071c48b0ed502c60718241016226a45e7815f03ca173c2ff825b0f62125482a8b2e84bf0bf433189ec848311a417e8241091e123412f82750cc6159c14c8ed31fce1d0432b427581c6260a12fc0e304be159c4c14265a556062a12fc2410cc6038c12f8f750ca611a47b784230b76153495588df1305097e14b89828483038c132824104ea260c061886105fa159c3b2809f04be0f5213ac24110c2198c3a0876b0cb6170c5f38fe684830f34369824084cb198c9ae80e302be02c40f289a91862045e08b825b8dd643c4124c55b177102c6071898305ea0c6494f80b12376123c24686630eca2002071cf6f0bf210f40718016847b396429c85f518a1038e7b786630bb2159421181e501c608f451d840f136908f61a9899281c7038c28e8f6f0cc617642b2842303ca18043d88701047a090e8ec8a3a847b046c378826115f2156c0dc82d081c7038c2b2904703ca3e0402a86630bb2108c4bd823d05ea0c6422c834d016246ca11ecbfb18ce36a408d8e511815038e6a38d7b03ca04846bd84bf0aca1764331822905f606ec76d8f8703722e4c12d824304920d1425f811f2516109433185d908460c740718ec508aa30fc0d0d1bd0d7d038e7d38e3f01c63dac132805d097e047c945842505761764197822d136646f43288fff1ffa0fcc0d0823c84b717642b284bf0cc606e408f84230672050c17d825b0436338c13a433985f6198c0588fc70cb21f9c246848f15fd0cde2fc8b4a865344843788b84824f01bc093826c862b0c547ab40638fb6018a193ca5514f62abc53381e50452448437f90fd0e1617bc20143218ad212fc1108817000907f683d8d1d07e60c2c152872d0e121a0c1998335224241a4076819b03f90c56277897c861b0be484542e5897e0b9213bc2f90c65099e29885f3190905b60cc826702da1b2c13b412792e632fc1df83b3024d0c0e08f914a85d7157456e42e98ab20f4a172c2f70bb2088472392cd17da23aa16ec119056d0b662ad802885a3300408d89d4859b442448384e8857307cc00b426184c2168c2d79094845b41948f282b08003000411642538002094a060c00101810ade00090c2855700048bc428980021cca140c00119ad07f600081fc80af000402b427780021a8a131c0010e8d00560008014847f0004339423d800242920d3c1a7145108d6268853a846312246c1421fa1fa1dcc0a98d71075502561058094841f49d456541ff85ce4caa0f6c2f525460baa0f0c56109b1077e0d581ad2189070e30a85b0837f17c42458201058e185411d41bd9b3a3e720d9c0371df100463138010835344846e641a386324a4403fc31900fe34f425b4195851e202a0c1c6f11f562e2a0bfc2f7150105ee4348c7d04623c4a0bac25f1d19050e19c831d0cc605fc2b3829706e61d047f393510aa2170473e40e98bea0834074410d8a72486a06fc16f25ae037a074c6630bea36041a240df8be203a405880df0cc616e4234935a81633dbc074804303ca043423485db0bfe1ec4380814302ce103c05890f11465059e1ee8a3a8287010c33185c5243a090c1a241178b9e125419b8625165d04362dc80e90086198c31d824d068903a607486630bea16e402181e503ee15943fc8aa70b72198c08685db022e050a086c10d0cb5050e331856b234904866cc811785c23eac84040e98be2198c2fa85b901d22b2a086c5650d7e114431d40e994ae290451382a503da2b1c2b287f901bf267c05bcb691481)))) (q (q (q (ReplayFast.packedGroup 6 0x2062fc805f0046063428e904709ee07942918a3f21e202020c6c60116ae1ec43b087010aca12fc0548aa314c6059c31281e509d20da41c3826d05262c3a06cc0030b0603640c684d104463a0a0c6c05f0b0610e406cc0d90ace08746ab41839476447c531415b85fe44b41eb92bc81d3156c5a940a980be056c05480e90cc211ac1b78399185217e42998d3481d31984235805f073230a493140a982b63dbc02f800301d22f2c13681d30bf61ec40c1818d034602a40e08b110ab2208a0e0c05f1ede2f2c2fd86612286220c62041a38cc23dbc0fc418d80be3dbc07481d3179617ec33081c0830719847b78b9f11062b92054cf6f0152017c5e585fb0f621c040c184cf0f761cb43d7870b0e2a04740d18aeb031a2bb20d1cf6f0cc2220c53a40e98426188c0748af9005103a610986230052081c02f855d01d2147429785231eda2bda074cb010bb2155c109805f040e3dbc00185fb0f621d841c38369258207946388be301d2068a109c20700be173c2f085e3239236a45718b8913ea157414786b6840f188c10383a50bc2178c8ea914315c5081e0ad80a9179e2c0401440a98bb2159405441f98fba2ce20e7c05f087107060018a7111062c1a0d0c1c10029056e0af81e500be056c7b781a1039e42040e984290c46168c59c81cd15ad074e297826c839f12140af81e500be173c5b88ad9167626e45ac8623195106860ad81a102bd070e04b89f11aaa24ea0bdca71186610aa0adc15b00be17e41cc817b24ca12146188f6f0b9e17ec3d981c316e22d8c5ac41c39f5606c60f2815e82f7056c2428c6282b7017c1cc81b1038605ec5b685fb02b61ec20e1c1b100be0e6483681e50bc617ec3d88fab02b726dc7b785cf02b628e20d8c05f07322fda0bdc05f073241b40f2817b0e121eec52a85f90bbe020c2fd417b8de20ad458b82a3010901165fc8fab148d000e2dc85f116ca000c7b78661008a06c402f81c302f6050c4db8b2d0f821e2487e87b120222c7c59b8b2b0bee4c3a0e1c1b100be000c7b780450bea176c0e181a3002d070e0d880031ede01142fa85db16f22c042fe8623147106ee59d8b2120f22cba0d8c5f1008a29020d1c1a3167a2ce456785230c46478a0d1c1e50346188c840802883472dcc0e78ad6831b42346d5909d20f103a687884a718f237641754045831a03a400186610bb616e4022817b028612140af81e51bbe2f82022c18d01d201140018f6f0be22d942ed8b01092a17fc3d887610f662c040d186770c46326c61a826c834714a40f487a71de62bec57e8adf09a6105c311866e831b03a40018661031a0d6400b81a183ca04320c6c0e9008a17d42ed85c5002e0794086801703ca021408d90f118ce37644de410da1e20b8424a40e98be2000c7b780e90aca17d402286610b8214e415d8d7b023e3d448a583590236267a022c5f1008a2aa2054c2f925390116086805f008a29c42fa85db019a17ec3d887b70dda19fc054818c833317ec3d887b70dda19fc0c6c18d038e2b520c6cfab04c21574570410d800601147b785f50bb6043402f817b20da07940cc85fb0f621c040c6862303062cb20ccd06d17f6148c193418d8bf617f43d887010ab60ca45a940458be20114554414388d60dba022ca071549000e0a18003008a281c69940458286000c02285db0bfe1ec4380801703ca44847d98494819b148c2978c64808b28d4001c143140e063400180cd04d9000e2f88b650286281c0c680030ab6176c2228143140e063408d85db0be217fc3d88b650006156c6708045199230441ce8a04808b050c503818d0bb617c42ff87b116ca000c3b091e904d9000e00185db0bea17fc3d7870b0f621c045dc8ca7194223cc64a8c2d0236047420b868122420684089804519360e7460280df20f2066434d4045808a1044144418d8486050c2ed85ff0f621d840d1842b06d206320d1c01703ca41fc3d841a182be44044e44199846642320c6c5f10bea4c6a0bdc5c10b8a101432784ae828717c40a18ac0829b18942398fa11f9d050e2f883c8821b17c455440e981d217c456340e98be217d45658ab11552414454d40e1870201c60e1807081bf30146708b5881633984136407390d205ec6f58e0680d70dfc037405f80e6037c0dd8003009207c433182fb0162017c103810480bf01cc06f85f90a7202c40c6805f0ad20d6c2ec84bf0576205c7a8822d0341017e039866301be000c2fc85390376012417d80b1068a0a5c94b8f510575000e00181e500bd000e02f800322aa01ac070851d1e1a2fda070c18d0c021ec438086f121e22912035c0b100e6037c0dd8a3b081e11b4058832f02ee2d545a991d1083d017e06f807301623ed4836403991aa01dc6e4400380e6037c2ec805f00720a5c0019297028500e606f8073037602c423680730cc6037c17d805f0ad22a2c01c80b1097e01ac3a0809f14b901ae2c085791dd201aa02fc5f9087a037c01c86630cb209d403981bb016217e42498b4f03620524165403981be01cc2fc85f50b8200e429c924a807301cc06f85c10bea043427081a3052a44c414b929705f603a40dd82290bf22fdc03b909b087a3e2c71f8ff31ed60cdc6d780e104d6017c0a680390c9a496c7f08fff074e3c0c0cc88ca81c301cc06f85c10bea04340d1807717ee0a548988297252e0bec074832f1f16) (ReplayFast.packedGroup 6 0x33430541f9819a31c20f8c0cd13a5078e066935a83b7033422041d9819a0d720ebc0cd2539075606681da83a703345fe4157819a055a0e7c0cd17d90736066926c8397033439c41c1819a49820ddc0cd24b906c6066926a8133033404c41a9819a3fa20d1c0cd0a190666066822e831b03348294121819a410208ec0cd0c75044e06685cc819f4c9451640af802e016204fc0cd06220e8c1b084ff05c60b4a00ac0cf002901665038049809209b404f80590242318a02cc135005205dc0578a71118e2e8459d8c47054a06343d887af0226047438087150ec21c2c02c8bdd17d647743e78b7f16ea09cc0e581a5033101660c687af20261ec462386210b9e01645778788833306641c3847b06da094a0ccd0191a4630b2057c177026a00a4057888d16422df4185900d0a161f3c5bf87af0f76066c1f990130e5a48d40768269056e463c5b540af815e10e20c7c3f3056d02be014856705fe02bc5ee818d0f621ebc3dd87010e2a404c3968be10666079414582570422447c5c78083183902be014818d0f621ebc3dd901300b22f0c0418cc280b31d8402c8b97030208842b38419207232ac5dc8c6910ca19ba04fc029009202bc5be8049015e2c8402480af167600a40c6830b013d02be014818d0f5e1c2c057818f02322f0c4488a70831f06343dd87af202625a4041896e815f00a4057418d8d1626aa024c983009226a46ae4049819a20d40244189819a20d2024c0cd05f606244d4805f04da159c2208181031a177402489ff0d4a27e2024c0cd0cd20bec9ad804903ca06244d485f902362f0c4c08faa831b2e1c5084189935228f2082c565068e04120c0c151152905ee01b82c6804b18842ea802482d714941364163854a0c2c381415f860e0e6a068c30701a241720adc56b0ada083a0a8c40d04d9027e31085cf0f621ebc3dd878920261cb48d78c58804b009404f414d8ba23b9a0a2c4d704d904de38488e082431214469811780521214361811702420c2c6304121a46a121439686210b9e238454c4117890a178c2e785fb0f6618843738a98822b1bfc38090130e4e3504321410f9706164c72540d18bba1e74068867d0ae6011c1158f36821b148c08687ab23ba2e7438785932125043688f87130e3a164c3ec8c58820b076493a40ff828a39da06fc3b504d9033606680de81d3008c4c1918681bf17642eb853b01be258469f40df8bb20e0206cc9af209d03362ec85d7130102ce1bd84da815311ac18640a180ce163c8b7409f8f1218a43e981fc81170bdc013815080af0bdc0a840258ba21e243e9870d0bca12d4012907b06161b7c68e90b71ade03fc2bb8575026e10bc02b4089876e481c7af4087901230e43ec4083a1ba07f2000c5d50d0a0002022c3771e3d00a60228083154a011404180870052046c4cd4087808a28f4041c0290909011602f80870052022483681e50116020c0228a2e811728b487889e28107021c83681e50bf2022c87882a701063e12045c625015200a40438a3b16da0b6458d90c7036e262a044c0890052017c00182ad05ca17e4043815f03ca0b24045809f021a2fea04fcd370241022602f84bf0006159494585d9010e022400286bb1af6047c2718ff503ca0da40b5859b1b5217344d984150bfe1ec43b0817b085603340cc4089810e0884044408b83ca017c043851d021a2db451781cd142502262b284bf0bf241b429c8302810f000c6a98029090a021c6e88087005206c4878408780be00a424280a914764c145908b3b0bc6142c0c08784805300a4043800300be17e4011808900be17e428080228113159425f85d905f20aec6bd811f03aa2e541a5914b1b222fb42c088f8810f0be40bb805f0bf208a42b3802700b2088469e8081213e09747bb853524c60b244d78f791c32002413581c919d6365c02681d681030be4043809f014202cc0b28161031100a606f82ff140e02045e78567005202243d08469090e017c040800301160f3c06c927301d204140f2825d02b6027c0508fe7071200d45f3838b03c61fbc8949044820b281c08b40e98ace1e8432e854f1b22171c0478be71da103662348549043a197419181ab0315022e2b38469090e017c231874f02c6171c77e854d1aea3f9a044c02908d2022495380de81130204054802900be12342478469011603a47f38089010e02341958e712535022e04580d901b503a6054802908d2037c17f856704ca154206fc081039d03665038bcf0bfe1ec4108821d03762c0406f8ce10229020601484bf0aca000c0548081002e3d6c02f85d908d2036400e904108ae11740c5862f1dfa19640618b9881b30d2c0fa82b100a2173422b845d04fe27aa040c46905fe0b6c15c801703e2043c32484d10d7e4aac0c7402981b202040c6801706ea434c0f28105005203a40a686010bfe3e045fd85a706d21da20a6c9b70f621c043d985cf06522d8c0d440e99156478472880e880530634040837501b2434c0828567002e07940148495146900a600b81e5005243c45fd8898805312fc25380290b4e177c5b6814d172106365038c17034614740c6802909ee30c20c6c05f1fb6068c28e818d0f6207020c6c1a30a3a02042b3818d0e521ecc0e0d00d09ee10820c6ca070319068e0408a07182e017c2b387bf0c021ec43dd872d1fb60636124871505fe096c0f290ff1669)) (q (ReplayFast.packedGroup 6 0x8a41858fa3015228fc08280090f564054034c56b00d2033a054c203048e1f5483d858f000102660298a3b14a2080c3ea80291586020e00082470b1e41ea038c09900e2014c0418a2b013f263408d8a4c8107173c04f8a13007e1574041409f8052027c63582471555027e04f811b1311027e14782470236268204cc071061228ba038c071012728bc523826d015e14bc6a1407180a617e4164829b00e228542ae828f1a4231ba038c071142600fc2ae85cf010700a46b78a4280e30a6c0bb85cf040600a40388a29034e1574690867680e3080c3ea87290616091c68e907b23860cd41488c6b051a0fcc0cd882705b9014e50385f9147a2af45298023054a281c53c81170bc608a417f81430cc22b24029830b24c6045408684c5056a29940f282210ace095c09d825c80df117c0c0406d8a7a301a034c5e320121c4c38b85931b1101862f187d30faa1f6438a870f0e5a470c2014053a23a1ebc80980830f75013e0738280808b016461d40418c4211d457a87c10b4e47f201cc1650442042c9668551011e1314922402d8baa1f0200fc08123e90066016826d009e01040388041009e00b401c8489091610ec00c838f0746396c019801f008a07d4154826d081201bc4b083e902710116016843b0072122c2448e5b0466010601c8489091600b421d80bf0082104c0304041805a10ec73b804f0072128c245826d00323dbc02086152212014c03d8073018a01a4960804480d339dc694818705f2361a029c02d087639dc00c8052808300b421d8e77009e09b400c86e3221201a4020805380f2006c029818712ad01a6016843b06d5010602083b9075a38cc79a82370379010604c8041076638ac11b8f2e809f0e048f280a9005a10ec01c906522a611e448380da807300e41c0802d087600e4483934100da426c027900f01b5013e01680390876241c9a082c7045d00e6016843b04da17c43328039009e01c40368bfe809f44249604039805a10ec13680190cca07dc01c8615105a01160758044807300b421d9341103617c46b1826d00323dbc33286e3190a46ec807833b02e2013c038807900720074741404f87fa07c201cc1f704da39dc1b5817d01ca305449b89ad024a2692016c02d006240d401b8039036606fc7b78d0102de00640c0862301560cf467c851d006e4c244c48089131d00b60348039036640d401b80191a0206fc1c180ab009e00b2034c03919f24afc1ab841a807340d401c817a80833ca411b8e22807300e481a8037037e080402083a300623e3201cccf90be2199401c8c9117fe33b440d8585013e07c2029cf6f0be2077c6ee834118da05ba01cc039012633e400c803701b245749238b6108d6080423780691ede00c49068053189214740c0862316020cf40a7808916c22c141e540d980724b02029c0191892014c1364093829609b2034c03700324c9c923846b189240d40df8039093a3774049833d02061f8c0a587e31e5a37bc79983e500d1024e7b792470402483481a8037037e37742358019189209b419e8053932a389c4c9403999f200642f8834b213207dc2708093008207042139246803300e4029801919f2024c4d783a31076206a049c66502ba384a01cc0530072010400c805500a633e427081fb1ede17c40fc40418ce209b201cc01900a640d467c82291ede17c4332849d22aa0134923820108d6086c0fc81fb02ba13845ff826d221201dc8748039026a04fc84f80dd018a00dc2298c2b219e15240be8fd1033a393402e82710082382c6f38e3707c605b2020c041012606d434883e704c5014e00c843b2212014c70985851a12081400c80531c26161406c409d85fe06640c8406d80da099a029c26d01c210ec00c826d00e21384093843b2681006604e843b00a6006407980f5052e031c06180e31a120c448278e5b0062214421d8f6f02de48ac30a81c281c702741368053003210ec07a80c30cca01c41c0906506b204cc06dc249024d0276029801901e603d406380c305be4c9c0168e131a12048a016c26d248e3dbc0c086230ce241946ee81331832052464e893b127a1ac449f401980a6104c00c8037053d006602980190946192c31a86391aee104c2f8876b2266036a00cc0190cca1224256401984da10ec04e8019005a02fc827838300e1027620985f101b6038c89940538be2199402982550446027425680f79ede122c118409d813a00dc1cc809d19f200dc0628053044609547b785f10cca14dc2b481a31856151c960822d20ca076204ec09d00a603da04ec43b018e014c1118f6f0be2241c03c801f07a2159c0c69317258214dc64240999f2e0ecc7ca405380a640d401b823d0c6a18e412b8a0f037e02641268489040102660298037206a08f40df86350c72095c235821b048217c404e809919da081c09981070212151c0894207847a11ac10d8053006e40d436a8cf8813333e481a80370daa40d42f892fd04da0264103424d81b612cc90a42418cca05741c0812384da33e47b781230ce1014e11e846b0c6a090421d826d043617c43328bff00e2014c189838120ca13ac0618133049318546aa8934848308f4251912a847b491c924843b00d508ce30a822f9aaa01ba111c6351c2902a62f8856524923dbc0548e831ea108767b78180819b033462b4143819a050a109c0cd06dd083e0668bd8840f) (ReplayFast.packedGroup 6 0x572013c08303f2033c5b280270c464c0a013c02708d607e4020813f08e2052a020c55b0c5a11bc001865906022d9423581f90c4618d4012863900820234238816d14c60e6c51d408d83f2188c31a80250c7205bc0b8839b14e5010631186290e121f0487e804108e205b40c18167021208ac814404182de29cc05f828f1e21009e23580e503f1009601281d30371009604c80410aba024c01281990106174c6b78027021901fe147872d0dea01fa040c0410386027c0f48561019e02cc041407fa44e4012030c28f19b9010601280a880730dec118402785f2075c0dc4025804a009c11482f902ee159c69e801f0442020493280950a6a417c03f82c900123de470c826b039233ac02c8d96804b00940c4804102c2059401c80610286159c0109239212e023a01cc405004a01040b4814f031202343bb87d50ace00e45a683c30ad60d8c0708a7120f60452046d073004a027c1518041031243ec2b38021054247d2020c02508d6383a012c02503f205a417c82210f8a084c177808d03020c5c3354025821a009c0e18559008218842e882f90ace088436080cb05de056c2e483010816027c1ca80248083043c04f810d029e188401381b300822d342b580e28083009c0d9810d029e070c2e883010081038e320802c811f023c1c6402581c605b401280ec81d3000c32b409b833a03ac0c683b6808b011404d80bd019b02dc09d40bd887600da04dc06b008b403c23582fd03163c043348045018a031c0798f750136006405e409b9e02011433480f31eea026c07880c7018a11ac17e818b031202f40018a5f0ca603340f888ef03762ed411a9044808b11ac17e818b1e0203fc08e8dc109560624683804511a212241aa404583122ed411a898101d23e7c022411d85fa3c042358669001a11ac17e92411a0234a40c58cb31b8212ac33486150c1a049c10681b1050a07542e3820f19c903fe920846b05fa062c0c48f010cd24b641a28d65053a09e413e80ff023a340430a860d024f131c1c78126823b0bf4235818b1e02062433482fd068a0a740d6918903a60474103820303120a7413e8f310aaa08cc0c4824b1f3e2ed496a80e9008b0114797411d80062092006c349023a03cc127800c846705ac4c084bd038108c62e883e082eb295428f8a5281cb05d4071847101c908b61e0826c84370e5c13642078886126a0c0c3cd030108161e781808407116c0c041fb88a206020b4c169030107e6234818083db119c0c0408b8aca022a0efc5d10f1d07762e9881c83b729cc55981d98616293a0b9c5c702e5073e17b8238802f005c93d41c3802e2b1a0adc01702b502de00b80b68383005c56541bf802e2c2a0dec017197906e600b8c7e836b005c58141b3802e3aea0cec0171841066600b90ee831f005c990418d802e258a0bec01712b905ee00b916282eb005c6664171802e304a0b7c01716dd05b600b8c4282bb005c6474157802e2eea0a5c017192d052600b8c2e827f005c651413b802e267a09cc01713f904de00b8a0c8267005c4d84125802e2cfa091c0171645045e00b8ba4822b005c5e3410f802e2b02086c0171599042600b8b12820b005c5784103802e2c52076c01717ad03ae00b8c4a81cf005c65640e5802e3352071c01719bd038600b8cc481bb005c60640db802e278206cc01713ad034600b8a68819f005c54d40bf802e2c32057c017156102ae00b8ada8153005c513409f802e290204cc01714f9024e00b8a568123005c4e64083802e2aa2038c017140501a600b890c80c30b9c85c405f81da09a40c7405991aa01dc0ba4053a2421bc458b4049a2421bc456e403d8226391c966836505ee4b3411081ce8053320413640178052005c05781e518a9005e02c8017009206e402c8049002e00f40c0847507264c92024c03d1b4615741e38a1e802f005c5038029159229942ee862505b22a6200bc01703ca0124029855b21e2292a029c495009300a42de8a430bba0b64519404385f24ba43d6403d8086014c02f80490b7a0184515803d1425018602f8ad304da02bc29781e5056a3eac3848c8714b1010e0248053140e0184041804300d228f2021c2fb00be173c2b481db008606040f280711456290c4c58a33145a156c28840718b9e2b4c15a907316c601c2041c061175e28ea030c04900a6062451d8a6300862a5c0f293388093014c5038049010605dc0c480611579020e024805300be010c03281e500d20244525855b01062962048cfab0a3a0c82034c04303ca017c50385cf14a62b2454c91210c4204da024c053140e01a4024805f0b9e010c7b881e50586024c5218a13131618848898091194a0844630851d0aca0c040f64093810602ac4d04083813e173c101879880e30acc4c9406980a6017c50385cf00d228ec55e8a2314a22b0c2f1862107423fda034ca07176a0122032c1511465018601381511325014e049807100a6159404182ff004e005c0f2809908d6055c0328bd1042201845218a9d114a29aa030c0611456077452240619f4602a4516806900c20e12054c5dd224204547d5408380a602a44c5898d04061f540148083134102a603880530bf20b2401480cf015202fa067c4c9037216f205fca430157046c55540a9940e17740548a2b015629140688cf1021d02ae25f8517095e4b340dc81e510fe292c7c0826e8153))) (q (q (ReplayFast.packedGroup 6 0x2e0848037026604240878f8f007a11bc10d816102ca0034045800b0345003608480cd026e3eb2005c63917d207e40068221001500f623781090c5618d42b285670a7e027c01e81610b8611ec0374167821200da099cfc9021215b401b40df800a33f205fc0a5008a426c7dd404581be3652019c0451a9a02fa015c0330056007413b412b805e00ac00e812b044a153a036c06d02662ef20b2c475155902562ad8a96801b003404a4019801a076a001c019000501b6006806c80c7003403140898112000a008c011000505860068c5e82bb0034223415b801a47b20acc00d07d5055e11d800282a71e4c001403f801a00fa0a6c00d2471052e006851a829300345124147850e000a0a1c00d189904fe0068bd0827718740014139801a13c209bc00d164d04ce006853c825b4d0400141279a02000a092c00d177d048e00686fc823b1b5c0014119801a2e8a08bc00d23350456006915c822300344ef410f801a4912086d2490005042681a8002804300340104105801a48ea081c00d157103fe499800281ef0cfc00140f38c3e000a078c6e1000503be21d800281db40dc00140eb8c22000a074c6650005039e304800281cb181400140e38be6000a070c00d148d03760068a7881b7003453840d9801a29ba068c00d1859033e006898e819b003419240cb801a0a7a060c00d167902fe0068b40817b003462240bb8a62000a05bc00d174102ce006829a815f003453b40ab801a29ea054c6150005028630c8002813f186c001409b801a2b3a04cc00d1431024e3098002812300345c0408f801a296a046c00d058d02160068cda810702845684081801a29ca038c00d256101a6515830b00b300345174045801a1acc24b404180b207da01ec00d03ee03bc0d3829b1e3100de0a88a9c805b156c2ac8bb8804f000c15281b722421c0c38383010f0e02ea007c003001a0bdc32f85f10442159c18f89e8801b008c001800d058a04b4013400d801a0544011800f1325008e0a88a92801f046c013400d8006003417e86670692092c78080b0801b000c01b800f031210fc0018023001e0bf43338349052e0cb41a1827b005a09140068185028e06bc34c92fd20b200f450485f102f20fb201ed065176d00b60018023001e0bf433383430322061c0a381ff0775008e00182fd0cce0d24007829706862354819802d03220b5c17383ba801f000c33382fd06860d2413d90170006199c17e83492312003c1c080230be6010401e8ecf03e20fb2020c00305fa199c1a48343215200dc128843e807b000c007838105fa199c1a49189068602f496789610079008e1c08022801f000c33382fd06860d24854827b0fc201148f29065001e09440c88187265a47ec31a8d9b1d9e137c70d400f80060bf43338349068609ec14e87e120ca3f54020857107061f440078ecf17d22f02007c00305fa199c00785f10395011600187e100060bf433383492312008a020c0030036199c17e8343176e051a01ec1f71e3e3b8c4ee8fb8805b23540c340278006009c05e8242804f000c01b8045087d008e1d483ec803f05a48b5401785f247342b3801f044247d44e882a105dd002e0018037064a29cc5578b271de2332c5e6814d199d001606a908e8007027c0418003023604ea001c003002e043400580450baa0234041810f01a2046400280ae801702dc09d8017013e0234001800b01c229c400081148017023404f80d10006002c049818d00461754000809b0205008e08b80eb020a17a40a486250baa01f45a8871d0ad6447c10884d103860dec2c88ab68017000c0c680d10c4a027c2ea808d0016045c07585e900fa2d4438e856b0ada447c60781c08017000c0c680d1013e009c005815705fe009c452400b85fe023400088a501cd00161d780c08007033c207810f0006159c330821d000a17d42bd89f5098a211c98b81730cea0732002c09f0006002c002818f005a070410e808d054e175431280cf015e4c7c2f5841d10de087c0e140058cc208a400281e28007000c005c045021d000e016808d000602ac092828f05360b240918d1f24e1000e0878099011a008c05485d5005a189423981e51af6000c005402d81a2005c0664025897e021496682050b35000e012856b059e134433080e90006433c07b8654804b15ac2688211036a08745da933b0275005e040856500490016020800516f6070c0468027002e07b4311802d007a04e200bc027002d00b6013802d0ee606fc047806903be0702034c1e703d6079401387310cfe1d7401687730c5a023c0e0890b1a16227c2cf8371037a01c403481ed022208fc3728217267603740bf91270d39023e3168635262e4d7469e83c308de07ec047815901b90106013817c800b001404f403d82360572002c005004e02cc08d8040800b07b404c817b013e024400181ed011a00143118b65004e18a4384803d01b2046c06e403d897e00f48f98516800b027c0468b6503da188c001862d000a196418083b7004e06fa002c02703da188c25f846f204e0f0c00286bf042215ac0df86350329024604f81ed0c46023401386390c6a02fc06d807100fa11cc396871d019604cc6d58090819711cc0f290ff012102fe0f6862316ca02343e0817b043d02ce09b840f027102568cd8bf2811f0564225815300e1009e013808d8ab6033a020caa3081e) (ReplayFast.packedGroup 6 0x240f285590ab60034016808301a10036006855b0062007c00481e5005e00a4194400d8062006c00f807b00120794310807503ee0d2c84c8dc3001a00d42ae80490dfe00a480980e3097a047c0fa81d10a2615ac90c8642806b175431484730e12448402483b7012100362ea86210aae1e243e98147001900c6092807a80531bfc809807b1cc601d4066802915e6190a014c6ff202601ec7318621003e175438486290e021c9c05a80090ad6162c2c78f93066601c426880bc801b398c5ae8aaf001a421200dc01f00f600240f2800b00ea055c07185db006a11ac0f6801b0062014c37f9013210a398c039401b806a00a400581570b8a038c00480750116006a01ac029001603a400f807b0012079403a803f006a0bdc0f1403582ae176c0778031006900fe074809c806b03a402986ff20263bfc84240318206049c08d8122805300240f28029003e00c402987090baa01ec3108f710c5100c6093800a805300c4004800b03ee055c0718029229601d409c86f909a100c6004800b213200a48a580ef01d21d9c31c84b0803b006400e8031019d00a602680550051007e00f800b23b228ec0ab80e30012079403d8035147a1e2c51f40358016476451d807b02ae038c51a879500ea002401a856b0c86404c2e9862100774c7c5194035857601542b2820b01d2134435f82110202452c11083c307161c1407f80cd062a07b406089bb1662106410a4033805e0022010d063004201440c340218042320c01a402f83e615a407b91690239002600483671af600fc019807b005e00243108b6102ea2b1473185ed00761f4a01fc00b01c6055c05840339af60372017c07b005e0d9c004402f9af6016a00fc06900f50026004800b0066055c2e080e300f628d45158059147e17b486e802f0fa6486c3c68a3d1262342a004c00b0066055c2e280e300f635ec01f8301024a001c020856d00b6156402f81dd003e046c004405f81b60c2c526405b81ba0c2c529404194aa0c2c055403f9af6002c0198157024e3f4c03a85d50bb6038c03d8621004618a43c48b510fa601ac2b6811b03fa0442019cd7b00de00cc15285d5007e01ec2f4807f00ea18847e980010f321e243e0870f0fa643f42b380410f962d44160856b00be016c2db886504220b5404740418602005c09f40339af61bac0198d7b16c228ec01f807b00de17a403f807516a22bd42b581f90426016c020807c806700fc03f80750602005c019403f80f601bc05980811af6188401f830b00f100fe08a809b007e3c6a040c0811af62c02040c5d500de01ec3cc800120e644846bd811480df01ec3108d7b00de02cc07c8f1b0292156426c8a2a80df01ec6bd806b019201fc31082ff0ace00b43d1828b0d3a02b403780e080ff008c03f807b023602046bd898d000215646ae408180fe046c067407f804601ec3108d7b028a28f203ec0cd1fc101ee03a803680f34c246278058802b071400a407796ae02ba03ac003016101ce23d8aae80d701ac2b6856b14aa038431e807301f202cc0fb80cd027e28541478f1480e7038c12c406f82be2912035c56d0c4215ac0358bdb016e2c848d580f915ce2f0c2ae811b13920be403e87091d2e01fa035c56b06ce01aa036c56d14a901ae51585590c4201ac07c84d880d718f4033c19f0ace0bdc1108b4d010a2e9a031ce850459017e217808080b71a745a684af044205342e489a2809f04d4005400581d60012022c0a9000901060498004807b07e4109403b8b321e22018c163242e2fbc033916f0336016c02f402981de00a2017c28f1425006e3608405044235f40d59118801702340024009931a0c2c0674005800a00f4005812f0012041c002920b01ce044c262800b025e00c409880d70012413c00281072416039c08980410a6e137c1f64009801604bc0838005241600ec0728113098a002c0978031003600bc09880d5000a04b401d862f00c6039488580d7020e064c02082090b1206a4004403b801604bc0838031003600bc098819301ae030c06a910b025a392402080a101c608242c491c5001224b417682f901460112004c00901fa04647d88d8d1f523b841f88273007604f40274045801604c406b812f0062028407191c5025a03542c4802f0412392404b80fd133901060058141000900f607780b0803b046c011400b801602c200cd2851455002e00280ef00d611ac00280ef000603a400588d500ea01ec483910900f234a44168187018a0414953801d05f234ec11389f100e601b465b895a80170014077822e800f07640404005800a02cc0a881591f1d0016003810900322354005800501d203cc04f85370b8215a4166815303da088c87480c3018e081c100400b801601dc0aa809f01da170496985368033001c05f400b82860062003c0e3013e03a4002c007247a0014071809f0286002c00cc0f500ee23540a5400b808a300c0524007800a03c42818fbb000e045c07a8044800f001407885031f76141400480e3013e18bc315851d027613b47c780451a6234bc46a80411c2e001c79140058212002c7e28bad000a037c065923c801704240058aaf001b00dc23b8abe801704cc0058f3b1f75002e0b58fc7026604240878f8f247e0024005816709ea00f4037800d003205749438fac80df10b423b8a3b14a202bc3cb87d521b900f60b0847702b5)) (q (ReplayFast.packedGroup 5 0x401b81e50a3a002452a856d21561cac0928a15001a145c529400d949a00dc310851d113e292a004c0070006002c0008a4d006e188498481e50176294c07c85590236263485b8301002e0492000c0370c4204d4984851d054a17a41858001066a1ff485590890e521c9402e870f0e8a404c36f907b008e069407d8573122a005486680130d0e10bc21985b706a2018a000c30b054a188409a851d076e00042ac8009001a003c5ce90690b1e0862007c559038a003c48a86d90da2011c0f7400f83360c2c2f48643236a1f5415592810e1e11fc36e804b0dbd0036185856d09fa398c02e81c50faa1c3c3c886df008e03ec0f781a10d9e029c98a40098ab20c2c1528ed90f360afc81d858f0faa01740e281970f22011c07d81ef03421b3c86d90cd0252029c93f40038012000c01b80050106000c01b8621000e147451a800d003228f2006d3090012000c01b80050616188400380bb147e398c809803a800b054406c4003800a000c03b400580060024003800d16ae00140078998800b000c51d80950009003e5ab800301a500163e380050c4600f2006c003261200240038045016600345098a2322421c24839802713123dc4934862908e607e46868a1702d2010a006c0450a3a003a004c007008a147400480b3001a4c240708a15001f349c044400d806e188400480070a3a003406d8a1d0aba4c2451a87890c5207843cf86f5038e2a92006c0370012001c2e986210a3a03845158a15001a3d7c05d806c8013002400380450c42188c2d58625006e20c45158a450022003c52981f3004900260048a2a803324c48244009801200dc0018b5714a10026003851d001200365948a52801318f400380bb0ad202c408680e114aa263404380571489001e03d86210012079400f8007001a00642ac855d0036294c0198a14803701ec310800903ca007c00680190ab2001c041802300660372006c007001a006c00f807b0012079431080750042020c0118033135e14b400e40238baa026489a91208043003417c801f0baa01ec00481e50c42038401081f7142a15942ae92a300c1008600f8a4d000e01ec00481e50c4200cc5298fd30072292a00ec1e50bd2020c06d8021015d006601185d50c521c248908018800f003400f85d500f600240f2804f00ea00a40458565097e0aec1a58b952546047c3b6914b02562fc42b5928701aa00ac17980b9004604842ed8f7116a2330400e8477000d00a6006800900ea07dc6be85670442019c087909f039e014499992870215008617b802102d2053c23a906b0f71003600f85d500f600240f28621001a18a4239870922422912006c01f00f6) (ReplayFast.packedGroup 2 0x19403a8005006e188400593090006001c0008009001a003c52980bb14aa398c809931f1495003e52680370c424c2428e84cf0ab201ac5a885a512622a32006c0370c424c240f2851d024a0cc4006806b14a615643d1400d806e188428e80bb14aa15b428b8f5f1429002600380030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29255 : (runProg 6 (evenMask 217) (s29255,get4 s29255 0) p29255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 36] [60] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 36] [57] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6387 := (m.poolC false [17, 43] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 36] [57] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6579 := (m.poolC false [30, 36] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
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
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h10 h20 h28 h30 h40 h44 h46 h56 h64 h80 h84 h90 h91 h100 h102 h106 h107 h117 h120
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u74 := (R u10 Z440 10)
  have u104 := (R u40 Z2030 40)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29255 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4030,Z7852,(R u1 Z4 1)⟩,⟨(R Z938 u20 20),(R Z5016 u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u40 Z2032 40),(R (R Z5532 u102 102) u106 106),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6979,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4271 u90 90) u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1169 71),(R (R (R (R Z5127 u20 20) u84 84) u100 100) u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2423,(R Z5692 u100 100),Z2423,Z2423⟩,⟨Z3337,Z7276,Z3337,Z3337⟩⟩,⟨⟨(R u1 Z398 1),(R Z4559 u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1553,(R Z5262 u102 102),Z1553,Z1553⟩,⟨Z2644,Z6286,Z2644,Z2644⟩,⟨Z3564,(R (R Z7483 u44 44) u80 80),Z3564,Z3564⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4862 u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R (R (R Z1759 u100 100) u102 102) u106 106),(R Z5418 u91 91),(R (R (R Z1759 u100 100) u102 102) u106 106),(R (R (R Z1759 u100 100) u102 102) u106 106)⟩,⟨(R u117 Z2865 117),Z6821,(R u117 Z2865 117),(R u117 Z2865 117)⟩,⟨Z3754,Z7665,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4099,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1058 117),(R (R Z5065 u20 20) u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u57 Z2100 57),Z5586,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7006,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z290,(R Z4343 u91 91),Z290,Z290⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R (R Z5149 u20 20) u84 84) u106 106),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5732 u102 102),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3385,Z7326,Z3385,Z3385⟩⟩,⟨⟨(R u10 Z462 10),Z4644,(R u10 Z462 10),(R u10 Z462 10)⟩,⟨Z1595,(R (R Z5321 u90 90) u91 91),Z1595,Z1595⟩,⟨Z2668,(R Z6495 u28 28),Z2668,Z2668⟩,⟨Z3610,(R Z7525 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4920 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,(R Z5437 u91 91),Z1788,Z1788⟩,⟨(R u57 Z2936 57),Z6861,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3828,Z7720,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z40 1) 10),(R (R (R Z4155 u20 20) u84 84) u107 107),(R u10 (R u1 Z40 1) 10),(R u10 (R u1 Z40 1) 10)⟩,⟨(R Z1102 u30 30),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R (R Z2292 u100 100) u106 106) u107 107),Z5626,(R (R (R Z2292 u100 100) u106 106) u107 107),(R (R (R Z2292 u100 100) u106 106) u107 107)⟩,⟨(R Z3232 u64 64),Z7035,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4435 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1364 u28 28),(R (R Z5176 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u121 Z2541 121),(R Z5777 u106 106),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3447,(R Z7384 u44 44),Z3447,Z3447⟩⟩,⟨⟨Z581,Z4745,Z581,Z581⟩,⟨(R Z1653 u80 80),(R Z5351 u90 90),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u117 Z2749 117),(R Z6639 u44 44),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3649,(R Z7588 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z784,(R (R Z4955 u91 91) u102 102),Z784,Z784⟩,⟨(R Z1842 u44 44),(R (R Z5466 u91 91) u106 106),(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R u121 Z2955 121),Z6918,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3873,(R Z7756 u28 28),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4212 u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,(R (R (R Z5105 u20 20) u84 84) u106 106),Z1129,Z1129⟩,⟨(R Z2344 u125 125),(R (R Z5665 u100 100) u106 106),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3293 126),Z7220,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4510 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1476,(R (R Z5212 u91 91) u106 106),Z1476,Z1476⟩,⟨Z2602,(R Z5915 u28 28),Z2602,Z2602⟩,⟨Z3517,(R (R Z7444 u28 28) u80 80),Z3517,Z3517⟩⟩,⟨⟨Z628,(R Z4794 u90 90),Z628,Z628⟩,⟨(R u65 Z1700 65),(R (R Z5376 u90 90) u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2790 62),(R Z6764 u80 80),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3708,Z7615,Z3708,Z3708⟩⟩,⟨⟨(R u65 Z856 65),Z4989,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1977,(R Z5508 u91 91),Z1977,Z1977⟩,⟨(R u57 Z3021 57),(R Z6938 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨Z3976,(R Z7792 u44 44),Z3976,Z3976⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4056,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z966 u84 84),Z5036,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u56 (R u40 Z2038 40) 56),(R Z5543 u106 106),(R u56 (R u40 Z2038 40) 56),(R u56 (R u40 Z2038 40) 56)⟩,⟨Z3105,Z6986,Z3105,Z3105⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4279 u90 90) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1175 71),(R (R (R Z5131 u20 20) u84 84) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2435,(R (R Z5710 u102 102) u106 106),Z2435,Z2435⟩,⟨Z3352,(R Z7295 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z428 65),(R Z4567 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1559,(R Z5271 u106 106),Z1559,Z1559⟩,⟨Z2648,Z6377,Z2648,Z2648⟩,⟨Z3570,(R Z7491 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R (R Z700 u74 74) u80 80),(R (R Z4904 u20 20) u84 84),(R (R Z700 u74 74) u80 80),(R (R Z700 u74 74) u80 80)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R Z5422 u91 91) u107 107),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2876 u120 120),Z6832,(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨Z3763,(R Z7682 u44 44),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4123 u20 20) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1076,(R (R Z5072 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u10 Z2145 10),(R Z5597 u100 100),(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7013,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R Z297 u102 102),Z4371,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u57 Z1244 57),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2502 u80 80) u104 104),(R Z5741 u102 102),(R (R Z2502 u80 80) u104 104),(R (R Z2502 u80 80) u104 104)⟩,⟨Z3412,Z7336,Z3412,Z3412⟩⟩,⟨⟨Z515,Z4668,Z515,Z515⟩,⟨Z1603,(R (R Z5329 u90 90) u102 102),Z1603,Z1603⟩,⟨(R u56 Z2677 56),(R Z6543 u28 28),(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3616,Z7539,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z742 71),(R Z4926 u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R (R Z5444 u91 91) u100 100) u106 106),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u57 Z2941 57),Z6867,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3835,(R Z7734 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z44 1) 10),(R (R Z4171 u20 20) u84 84),(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨Z1108,(R (R (R (R Z5090 u20 20) u84 84) u91 91) u100 100),Z1108,Z1108⟩,⟨(R Z2318 u46 46),Z5646,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3245,Z7182,Z3245,Z3245⟩⟩,⟨⟨(R u71 Z324 71),Z4447,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5182 u20 20) u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2548 121),(R Z5790 u107 107),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3471,(R Z7404 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R (R Z594 u74 74) u80 80),(R (R (R Z4756 u20 20) u84 84) u100 100),(R (R Z594 u74 74) u80 80),(R (R Z594 u74 74) u80 80)⟩,⟨(R Z1658 u80 80),(R (R Z5355 u90 90) u100 100),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u117 Z2761 117),Z6702,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3663,(R (R Z7593 u28 28) u44 44),Z3663,Z3663⟩⟩,⟨⟨(R u1 Z823 1),(R Z4960 u91 91),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1894 u53 53),(R (R Z5472 u91 91) u106 106),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u121 Z2962 121),(R Z6922 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z3877,(R (R Z7765 u28 28) u44 44),Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z141,(R Z4220 u107 107),Z141,Z141⟩,⟨(R u7 Z1139 7),(R (R Z5113 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u126 Z2384 126),(R (R Z5672 u100 100) u107 107),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u126 Z3306 126),Z7241,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4519 u102 102) u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1490,(R Z5220 u91 91),Z1490,Z1490⟩,⟨Z2611,Z6007,Z2611,Z2611⟩,⟨Z3524,(R (R (R Z7449 u28 28) u44 44) u80 80),Z3524,Z3524⟩⟩,⟨⟨Z635,(R Z4807 u91 91),Z635,Z635⟩,⟨Z1712,(R (R Z5382 u90 90) u107 107),Z1712,Z1712⟩,⟨(R u126 Z2816 126),(R Z6780 u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3715,Z7622,Z3715,Z3715⟩⟩,⟨⟨Z882,(R (R Z4993 u100 100) u107 107),Z882,Z882⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5512 u107 107),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u57 Z3031 57),(R Z6945 u80 80),(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨Z3995,(R Z7804 u44 44),Z3995,Z3995⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4075 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,Z5046,Z1023,Z1023⟩,⟨(R u56 (R u40 Z2047 40) 56),(R Z5553 u107 107),(R u56 (R u40 Z2047 40) 56),(R u56 (R u40 Z2047 40) 56)⟩,⟨Z3115,(R Z6992 u28 28),Z3115,Z3115⟩⟩,⟨⟨Z267,(R Z4294 u90 90),Z267,Z267⟩,⟨(R u56 Z1202 56),(R (R (R Z5137 u20 20) u84 84) u100 100),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R Z2448 u107 107),(R (R Z5716 u102 102) u106 106),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3372,(R Z7300 u80 80),Z3372,Z3372⟩⟩,⟨⟨(R u10 Z446 10),(R Z4587 u106 106),(R u10 Z446 10),(R u10 Z446 10)⟩,⟨Z1574,Z5286,Z1574,Z1574⟩,⟨Z2660,(R Z6410 u28 28),Z2660,Z2660⟩,⟨Z3579,Z7510,Z3579,Z3579⟩⟩,⟨⟨(R (R Z704 u74 74) u80 80),(R (R (R Z4909 u20 20) u84 84) u100 100),(R (R Z704 u74 74) u80 80),(R (R Z704 u74 74) u80 80)⟩,⟨Z1768,(R Z5426 u91 91),Z1768,Z1768⟩,⟨(R u56 (R u40 Z2884 40) 56),(R Z6841 u28 28),(R u56 (R u40 Z2884 40) 56),(R u56 (R u40 Z2884 40) 56)⟩,⟨Z3780,Z7699,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4132 u20 20) u84 84) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,(R (R (R (R Z5076 u20 20) u84 84) u90 90) u100 100),Z1082,Z1082⟩,⟨Z2204,(R Z5607 u102 102),Z2204,Z2204⟩,⟨(R u126 Z3204 126),Z7019,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4383 u106 106),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R Z2506 u80 80) u104 104),(R (R Z5759 u106 106) u107 107),(R (R Z2506 u80 80) u104 104),(R (R Z2506 u80 80) u104 104)⟩,⟨Z3424,Z7347,Z3424,Z3424⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),Z4730,(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1614,(R Z5335 u90 90),Z1614,Z1614⟩,⟨Z2694,(R (R Z6555 u28 28) u44 44),Z2694,Z2694⟩,⟨Z3627,Z7546,Z3627,Z3627⟩⟩,⟨⟨(R u71 Z749 71),Z4935,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1822,(R (R (R Z5454 u91 91) u102 102) u106 106),Z1822,Z1822⟩,⟨(R u57 Z2945 57),Z6901,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3859,(R Z7740 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4184 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1119,(R (R (R Z5095 u20 20) u84 84) u91 91),Z1119,Z1119⟩,⟨Z2323,(R (R Z5655 u100 100) u102 102),Z2323,Z2323⟩,⟨Z3256,(R Z7195 u80 80),Z3256,Z3256⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4472 u100 100) u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1461,(R (R Z5196 u90 90) u100 100),Z1461,Z1461⟩,⟨Z2567,(R Z5806 u107 107),Z2567,Z2567⟩,⟨Z3489,(R Z7417 u80 80),Z3489,Z3489⟩⟩,⟨⟨Z602,(R (R Z4760 u20 20) u84 84),Z602,Z602⟩,⟨(R u1 Z1669 1),(R (R Z5361 u90 90) u100 100),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R (R u117 Z2769 117) u125 125),Z6724,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,⟨Z3677,Z7598,Z3677,Z3677⟩⟩,⟨⟨(R u65 Z840 65),Z4966,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1919 u102 102),(R (R Z5479 u91 91) u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6926,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z3881,(R Z7772 u44 44),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4231,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1146 7),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2402,(R (R Z5679 u100 100) u107 107),Z2402,Z2402⟩,⟨Z3319,(R Z7249 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z361 71),(R Z4527 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1498 u125 125),Z5245,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2620,(R Z6195 u28 28),Z2620,Z2620⟩,⟨Z3531,(R (R Z7457 u44 44) u80 80),Z3531,Z3531⟩⟩,⟨⟨Z649,(R (R Z4838 u100 100) u102 102),Z649,Z649⟩,⟨Z1718,(R Z5391 u90 90),Z1718,Z1718⟩,⟨(R u56 Z2833 56),(R Z6787 u80 80),(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3722,(R Z7633 u28 28),Z3722,Z3722⟩⟩,⟨⟨Z897,(R Z4997 u100 100),Z897,Z897⟩,⟨(R u7 Z1996 7),(R (R Z5521 u100 100) u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3045 121),Z6957,(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R Z4007 u102 102),Z7817,(R Z4007 u102 102),(R Z4007 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4083 u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1047 u53 53),(R (R Z5060 u20 20) u84 84),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u57 Z2089 57),Z5565,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3119,(R Z6999 u28 28),Z3119,Z3119⟩⟩,⟨⟨Z271,(R (R Z4322 u91 91) u100 100),Z271,Z271⟩,⟨(R Z1229 u84 84),(R (R (R Z5142 u20 20) u84 84) u102 102),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2452 u107 107),(R Z5725 u102 102),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3378,Z7309,Z3378,Z3378⟩⟩,⟨⟨(R u10 Z456 10),(R Z4599 u107 107),(R u10 Z456 10),(R u10 Z456 10)⟩,⟨Z1583,(R (R Z5314 u90 90) u91 91),Z1583,Z1583⟩,⟨Z2664,(R Z6435 u44 44),Z2664,Z2664⟩,⟨Z3594,(R Z7518 u44 44),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4914 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1777,(R (R Z5432 u91 91) u102 102),Z1777,Z1777⟩,⟨(R u56 Z2891 56),Z6848,(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3820,Z7712,Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4142 u20 20) u84 84) u100 100),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1092,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1092,Z1092⟩,⟨(R Z2212 u44 44),(R Z5615 u106 106),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3209 126),Z7024,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4419,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,(R (R Z5170 u20 20) u84 84),Z1358,Z1358⟩,⟨(R u57 Z2521 57),(R Z5767 u106 106),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3441,Z7364,Z3441,Z3441⟩⟩,⟨⟨(R u10 Z548 10),(R Z4736 u91 91),(R u10 Z548 10),(R u10 Z548 10)⟩,⟨Z1634,(R Z5344 u90 90),Z1634,Z1634⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z6577,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,⟨Z3641,(R Z7568 u28 28),Z3641,Z3641⟩⟩,⟨⟨Z779,(R Z4946 u90 90),Z779,Z779⟩,⟨(R u40 Z1830 40),(R (R Z5458 u91 91) u102 102),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u121 Z2949 121),Z6911,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3863,(R Z7745 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4195 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1125,(R (R (R Z5101 u20 20) u84 84) u91 91),Z1125,Z1125⟩,⟨Z2334,(R (R Z5661 u100 100) u102 102),Z2334,Z2334⟩,⟨(R Z3260 u125 125),Z7208,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4483 u100 100),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1471 u30 30),(R Z5202 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2582,Z5821,Z2582,Z2582⟩,⟨Z3500,(R Z7438 u80 80),Z3500,Z3500⟩⟩,⟨⟨Z620,(R Z4772 u100 100),Z620,Z620⟩,⟨(R u65 Z1692 65),(R (R Z5367 u90 90) u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6757,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3691,Z7606,Z3691,Z3691⟩⟩,⟨⟨(R u65 Z849 65),Z4978,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u40 Z1936 40),(R Z5493 u91 91),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6934 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨Z3886,Z7780,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R (R Z191 u84 84) u100 100),(R Z4259 u90 90),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R u71 Z1161 71),(R (R Z5121 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2412,(R Z5686 u100 100),Z2412,Z2412⟩,⟨Z3326,Z7265,Z3326,Z3326⟩⟩,⟨⟨Z387,(R Z4548 u102 102),Z387,Z387⟩,⟨(R u126 Z1536 126),(R (R Z5258 u102 102) u106 106),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2632,Z6247,Z2632,Z2632⟩,⟨Z3546,(R (R Z7475 u44 44) u80 80),Z3546,Z3546⟩⟩,⟨⟨(R u10 Z653 10),(R Z4843 u100 100),(R u10 Z653 10),(R u10 Z653 10)⟩,⟨Z1726,(R Z5403 u90 90),Z1726,Z1726⟩,⟨(R Z2851 u53 53),(R Z6808 u28 28),(R Z2851 u53 53),(R Z2851 u53 53)⟩,⟨Z3739,(R Z7650 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R Z913 u84 84),(R Z5006 u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5526 u100 100),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3071,(R Z6972 u28 28),Z3071,Z3071⟩,⟨(R Z4014 u107 107),(R Z7837 u44 44),(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4042,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z940 u20 20),(R Z5019 u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u56 (R u40 Z2033 40) 56),(R Z5534 u102 102),(R u56 (R u40 Z2033 40) 56),(R u56 (R u40 Z2033 40) 56)⟩,⟨Z3102,Z6980,Z3102,Z3102⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4272 u90 90) u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5128 u20 20) u84 84) u100 100) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2425,(R Z5693 u100 100),Z2425,Z2425⟩,⟨Z3339,Z7280,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z405 1),(R Z4560 u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1554,(R Z5266 u102 102),Z1554,Z1554⟩,⟨Z2645,(R Z6322 u80 80),Z2645,Z2645⟩,⟨Z3566,(R (R Z7484 u44 44) u80 80),Z3566,Z3566⟩⟩,⟨⟨Z686,(R Z4863 u106 106),Z686,Z686⟩,⟨(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R Z5419 u91 91) u100 100),(R (R (R Z1760 u100 100) u102 102) u106 106),(R (R (R Z1760 u100 100) u102 102) u106 106)⟩,⟨(R u117 Z2866 117),Z6823,(R u117 Z2866 117),(R u117 Z2866 117)⟩,⟨Z3756,(R Z7669 u44 44),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4100,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1062 117),(R (R Z5066 u20 20) u84 84),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u121 Z2126 121),(R (R Z5587 u100 100) u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7009,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z294,(R Z4347 u91 91),Z294,Z294⟩,⟨Z1235,(R (R (R Z5150 u20 20) u84 84) u106 106),Z1235,Z1235⟩,⟨Z2481,(R Z5736 u102 102),Z2481,Z2481⟩,⟨Z3386,Z7332,Z3386,Z3386⟩⟩,⟨⟨Z493,Z4647,Z493,Z493⟩,⟨(R Z1600 u91 91),(R (R Z5325 u90 90) u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u56 Z2671 56),Z6509,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3613,(R (R Z7527 u28 28) u44 44),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z722 7),(R Z4921 u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5438 u91 91),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R u57 Z2938 57),Z6863,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3829,Z7722,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4159 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1103,Z1103⟩,⟨Z2295,Z5636,Z2295,Z2295⟩,⟨(R Z3233 u64 64),(R Z7173 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z4439,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1365 u28 28),(R (R Z5177 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u121 Z2542 121),(R Z5778 u106 106),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3452,Z7386,Z3452,Z3452⟩⟩,⟨⟨Z582,Z4746,Z582,Z582⟩,⟨(R Z1655 u80 80),(R (R (R Z5352 u90 90) u100 100) u102 102),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u117 Z2755 117),Z6666,(R u117 Z2755 117),(R u117 Z2755 117)⟩,⟨Z3651,(R Z7589 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z811,(R (R Z4957 u91 91) u107 107),Z811,Z811⟩,⟨Z1871,(R (R Z5467 u91 91) u106 106),Z1871,Z1871⟩,⟨(R u121 Z2956 121),Z6919,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3874,(R Z7758 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4215 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5108 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2345 u125 125),(R (R Z5666 u100 100) u106 106),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3294 126),Z7221,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4511 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1484,(R (R Z5213 u91 91) u107 107),Z1484,Z1484⟩,⟨Z2607,Z6001,Z2607,Z2607⟩,⟨Z3519,(R (R Z7445 u28 28) u80 80),Z3519,Z3519⟩⟩,⟨⟨Z629,(R Z4798 u90 90),Z629,Z629⟩,⟨(R u65 Z1701 65),(R (R Z5377 u90 90) u106 106),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u62 Z2792 62),Z6771,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3710,(R Z7619 u44 44),Z3710,Z3710⟩⟩,⟨⟨Z859,Z4990,Z859,Z859⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5509 u100 100),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z3022 57),(R Z6939 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R (R Z3978 u20 20) u84 84),Z7796,(R (R Z3978 u20 20) u84 84),(R (R Z3978 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4060 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z967 u84 84) u91 91),Z5037,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u40 Z2041 40),(R Z5546 u106 106),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3106,(R Z6988 u44 44),Z3106,Z3106⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4283 u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1182,(R (R (R Z5132 u20 20) u84 84) u100 100),Z1182,Z1182⟩,⟨Z2437,(R (R Z5711 u102 102) u106 106),Z2437,Z2437⟩,⟨Z3353,(R (R Z7297 u28 28) u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z430 65),(R Z4570 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1560,(R Z5275 u106 106),Z1560,Z1560⟩,⟨Z2651,Z6379,Z2651,Z2651⟩,⟨Z3572,Z7495,Z3572,Z3572⟩⟩,⟨⟨(R (R Z701 u74 74) u80 80),(R (R (R Z4905 u20 20) u84 84) u90 90),(R (R Z701 u74 74) u80 80),(R (R Z701 u74 74) u80 80)⟩,⟨(R (R (R Z1764 u100 100) u102 102) u106 106),(R Z5423 u91 91),(R (R (R Z1764 u100 100) u102 102) u106 106),(R (R (R Z1764 u100 100) u102 102) u106 106)⟩,⟨(R u56 Z2879 56),Z6833,(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨Z3775,(R Z7683 u44 44),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1077,(R (R (R (R Z5073 u20 20) u84 84) u90 90) u91 91),Z1077,Z1077⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5601 u102 102),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3201 126),Z7014,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4374 u100 100),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u57 Z1248 57),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2503 u80 80),(R Z5742 u102 102),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3413,Z7337,Z3413,Z3413⟩⟩,⟨⟨(R Z540 u91 91),Z4671,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R Z1604 u91 91),(R (R Z5331 u90 90) u107 107),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u56 Z2678 56),(R Z6545 u28 28),(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3617,Z7540,Z3617,Z3617⟩⟩,⟨⟨(R u71 Z745 71),(R Z4927 u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1817 u107 107),(R (R (R Z5445 u91 91) u100 100) u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u57 Z2942 57),Z6871,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3837,(R Z7735 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4172 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R (R (R (R Z5091 u20 20) u84 84) u91 91) u102 102),Z1114,Z1114⟩,⟨(R Z2319 u46 46),Z5652,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3246,(R (R Z7192 u28 28) u80 80),Z3246,Z3246⟩⟩,⟨⟨(R u71 Z325 71),Z4462,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R Z5185 u20 20) u84 84),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z5796 u107 107),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3472,(R Z7405 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R (R Z595 u74 74) u80 80),(R (R (R Z4757 u20 20) u84 84) u102 102),(R (R Z595 u74 74) u80 80),(R (R Z595 u74 74) u80 80)⟩,⟨Z1659,(R (R Z5356 u90 90) u100 100),Z1659,Z1659⟩,⟨(R u117 Z2764 117),Z6715,(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3665,(R Z7594 u28 28),Z3665,Z3665⟩⟩,⟨⟨(R u1 Z825 1),(R Z4961 u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u117 Z1909 117),(R (R Z5473 u91 91) u107 107),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2963 121),Z6923,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z3878,(R Z7766 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4223,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1141 7),(R (R Z5114 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u126 Z2390 126),(R (R Z5673 u100 100) u107 107),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R Z3315 u120 120),Z7242,(R Z3315 u120 120),(R Z3315 u120 120)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4520 u102 102) u107 107),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R Z1495 u125 125),Z5227,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2612,Z6077,Z2612,Z2612⟩,⟨Z3527,(R (R Z7451 u28 28) u80 80),Z3527,Z3527⟩⟩,⟨⟨Z644,(R Z4808 u91 91),Z644,Z644⟩,⟨Z1713,(R (R Z5384 u90 90) u107 107),Z1713,Z1713⟩,⟨Z2825,(R (R Z6783 u28 28) u80 80),Z2825,Z2825⟩,⟨Z3716,(R Z7628 u44 44),Z3716,Z3716⟩⟩,⟨⟨Z884,(R Z4994 u100 100),Z884,Z884⟩,⟨(R u7 Z1990 7),Z5515,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),(R Z6949 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨Z3999,Z7806,Z3999,Z3999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4076 u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1025,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1025,Z1025⟩,⟨(R u40 Z2052 40),(R Z5557 u107 107),(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨Z3116,(R Z6993 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z268,(R Z4311 u90 90),Z268,Z268⟩,⟨(R Z1203 u20 20),(R (R (R (R Z5138 u20 20) u84 84) u102 102) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2449 u107 107),(R (R Z5717 u102 102) u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3373,(R Z7301 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u10 Z450 10),(R Z4591 u107 107),(R u10 Z450 10),(R u10 Z450 10)⟩,⟨Z1577,Z5296,Z1577,Z1577⟩,⟨Z2661,(R Z6411 u28 28),Z2661,Z2661⟩,⟨Z3589,(R Z7512 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z705,(R (R (R Z4910 u20 20) u84 84) u102 102),Z705,Z705⟩,⟨Z1770,(R Z5429 u91 91),Z1770,Z1770⟩,⟨(R u56 Z2885 56),(R Z6842 u28 28),(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3782,Z7703,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4135 u20 20) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1083,(R (R (R (R Z5077 u20 20) u84 84) u90 90) u102 102),Z1083,Z1083⟩,⟨Z2207,(R (R Z5608 u106 106) u107 107),Z2207,Z2207⟩,⟨(R u126 Z3205 126),Z7020,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z307 7),(R Z4387 u107 107),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u10 Z1296 10),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u10 Z1296 10),(R u10 Z1296 10)⟩,⟨Z2507,(R (R Z5760 u106 106) u107 107),Z2507,Z2507⟩,⟨Z3425,Z7350,Z3425,Z3425⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4732,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5338 u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z6559 u28 28),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,⟨Z3632,(R Z7548 u44 44),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4940 u90 90) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u40 Z1824 40),(R (R (R Z5455 u91 91) u102 102) u107 107),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u57 Z2946 57),Z6905,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3860,(R Z7741 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4187 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1121,(R (R (R Z5096 u20 20) u84 84) u91 91),Z1121,Z1121⟩,⟨Z2325,(R (R Z5656 u100 100) u102 102),Z2325,Z2325⟩,⟨Z3257,(R Z7196 u80 80),Z3257,Z3257⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4475 u100 100) u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1464,(R (R Z5197 u90 90) u102 102),Z1464,Z1464⟩,⟨Z2570,(R Z5810 u107 107),Z2570,Z2570⟩,⟨Z3491,(R Z7427 u80 80),Z3491,Z3491⟩⟩,⟨⟨Z609,(R (R Z4762 u20 20) u84 84),Z609,Z609⟩,⟨(R u1 Z1672 1),(R (R (R Z5363 u90 90) u102 102) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u117 Z2770 117) u125 125),Z6725,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,⟨Z3679,Z7599,Z3679,Z3679⟩⟩,⟨⟨(R u65 Z843 65),(R Z4967 u100 100),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u40 Z1925 40),(R (R Z5480 u91 91) u107 107),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6928 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z3882,Z7774,Z3882,Z3882⟩⟩⟩,⟨⟨⟨Z178,Z4248,Z178,Z178⟩,⟨(R u7 Z1148 7),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2403,(R Z5680 u100 100),Z2403,Z2403⟩,⟨Z3321,(R Z7251 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u71 Z363 71),(R Z4529 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1499 u125 125),(R (R Z5247 u100 100) u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2623,Z6209,Z2623,Z2623⟩,⟨Z3533,(R Z7461 u80 80),Z3533,Z3533⟩⟩,⟨⟨Z650,(R (R Z4839 u100 100) u106 106),Z650,Z650⟩,⟨Z1720,(R Z5392 u90 90),Z1720,Z1720⟩,⟨(R u56 Z2834 56),(R (R Z6789 u44 44) u80 80),(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3733,Z7637,Z3733,Z3733⟩⟩,⟨⟨Z909,(R (R Z5002 u102 102) u106 106),Z909,Z909⟩,⟨(R u7 Z1997 7),(R (R Z5522 u100 100) u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),(R Z6961 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,⟨(R Z4010 u106 106),(R Z7828 u44 44),(R Z4010 u106 106),(R Z4010 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4084 u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1049 u53 53),(R (R (R Z5062 u20 20) u84 84) u102 102),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u57 Z2091 57),Z5572,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3120,Z7001,Z3120,Z3120⟩⟩,⟨⟨Z284,(R (R Z4331 u91 91) u106 106),Z284,Z284⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5146 u20 20) u84 84) u102 102),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2453 u107 107),(R Z5726 u102 102),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3380,Z7314,Z3380,Z3380⟩⟩,⟨⟨(R u10 Z459 10),(R Z4619 u107 107),(R u10 Z459 10),(R u10 Z459 10)⟩,⟨Z1588,(R (R (R Z5316 u90 90) u91 91) u102 102),Z1588,Z1588⟩,⟨Z2665,Z6469,Z2665,Z2665⟩,⟨Z3595,Z7520,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z4915 u20 20) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1779,(R (R Z5433 u91 91) u106 106),Z1779,Z1779⟩,⟨(R u56 (R u40 Z2894 40) 56),Z6850,(R u56 (R u40 Z2894 40) 56),(R u56 (R u40 Z2894 40) 56)⟩,⟨Z3823,(R Z7714 u44 44),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R (R (R Z4146 u20 20) u84 84) u102 102),(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R Z1098 u30 30),(R (R (R Z5081 u20 20) u84 84) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2287,(R Z5616 u106 106),Z2287,Z2287⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7025,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4423 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1360,(R (R Z5171 u20 20) u84 84),Z1360,Z1360⟩,⟨(R u57 Z2522 57),(R Z5768 u106 106),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3443,Z7375,Z3443,Z3443⟩⟩,⟨⟨Z551,(R Z4740 u102 102),Z551,Z551⟩,⟨Z1637,(R Z5346 u90 90),Z1637,Z1637⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z6579,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,⟨Z3642,Z7572,Z3642,Z3642⟩⟩,⟨⟨Z780,(R Z4947 u90 90),Z780,Z780⟩,⟨(R u40 Z1831 40),(R (R Z5462 u91 91) u102 102),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u121 Z2951 121),(R Z6913 u44 44),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3864,(R (R Z7750 u28 28) u44 44),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4199,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1126,(R (R Z5102 u20 20) u84 84),Z1126,Z1126⟩,⟨Z2336,(R (R Z5662 u100 100) u102 102),Z2336,Z2336⟩,⟨(R Z3261 u125 125),Z7209,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4487 u100 100),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1472 u30 30),(R Z5206 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2585,Z5827,Z2585,Z2585⟩,⟨Z3501,(R (R Z7440 u44 44) u80 80),Z3501,Z3501⟩⟩,⟨⟨Z621,(R Z4773 u102 102),Z621,Z621⟩,⟨(R u65 Z1694 65),(R (R Z5371 u90 90) u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 (R u56 Z2786 56) 62),Z6758,(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3692,(R Z7608 u44 44),Z3692,Z3692⟩⟩,⟨⟨(R u65 Z851 65),(R Z4979 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u40 Z1937 40),(R Z5494 u91 91),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z3018,(R Z6935 u80 80),Z3018,Z3018⟩,⟨(R Z3931 u102 102),Z7781,(R Z3931 u102 102),(R Z3931 u102 102)⟩⟩⟩,⟨⟨⟨(R (R Z192 u84 84) u100 100),(R Z4263 u90 90),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R u71 Z1163 71),(R (R Z5122 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2413,(R Z5687 u100 100),Z2413,Z2413⟩,⟨Z3328,(R Z7268 u44 44),Z3328,Z3328⟩⟩,⟨⟨(R u10 (R u1 Z389 1) 10),(R Z4551 u102 102),(R u10 (R u1 Z389 1) 10),(R u10 (R u1 Z389 1) 10)⟩,⟨(R u126 Z1541 126),(R (R Z5259 u102 102) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2634,(R Z6255 u28 28),Z2634,Z2634⟩,⟨Z3547,(R Z7476 u80 80),Z3547,Z3547⟩⟩,⟨⟨Z654,(R (R Z4849 u102 102) u106 106),Z654,Z654⟩,⟨Z1729,(R Z5406 u90 90),Z1729,Z1729⟩,⟨(R u117 Z2862 117),Z6810,(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3741,Z7654,Z3741,Z3741⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5007 u102 102),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R Z5527 u100 100),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6973,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,⟨Z4019,(R Z7838 u44 44),Z4019,Z4019⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4051 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z943,(R Z5023 u107 107),Z943,Z943⟩,⟨(R u40 Z2035 40),(R Z5536 u102 102),(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨Z3103,Z6981,Z3103,Z3103⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4275 u90 90) u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5129 u20 20) u84 84) u100 100) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2430,(R Z5696 u100 100),Z2430,Z2430⟩,⟨Z3341,Z7282,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z424 65),(R Z4563 u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1555,(R (R Z5268 u106 106) u107 107),Z1555,Z1555⟩,⟨Z2646,(R Z6325 u80 80),Z2646,Z2646⟩,⟨Z3568,(R (R Z7485 u44 44) u80 80),Z3568,Z3568⟩⟩,⟨⟨Z687,Z4884,Z687,Z687⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5420 u91 91) u102 102),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2868,(R Z6825 u44 44),Z2868,Z2868⟩,⟨Z3760,(R Z7674 u44 44),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4116,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1067 117),(R (R Z5067 u20 20) u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u121 Z2128 121),(R Z5591 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7010,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4348 u91 91),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u57 Z1239 57),(R (R (R Z5151 u20 20) u84 84) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2486,(R Z5737 u102 102),Z2486,Z2486⟩,⟨Z3388,Z7334,Z3388,Z3388⟩⟩,⟨⟨Z503,Z4651,Z503,Z503⟩,⟨(R Z1601 u91 91),(R (R Z5326 u90 90) u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u56 Z2672 56),Z6511,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3614,(R Z7529 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u7 Z723 7),(R Z4922 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1814 u100 100),(R Z5441 u91 91),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u57 Z2939 57),(R Z6865 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3830,(R Z7727 u44 44),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4162 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,(R (R (R Z5088 u20 20) u84 84) u91 91),Z1105,Z1105⟩,⟨Z2310,Z5638,Z2310,Z2310⟩,⟨(R Z3234 u64 64),Z7176,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z4443,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1439,(R (R Z5178 u20 20) u84 84),Z1439,Z1439⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5788 u106 106),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3469,(R Z7393 u44 44),Z3469,Z3469⟩⟩,⟨⟨Z592,(R (R Z4751 u20 20) u84 84),Z592,Z592⟩,⟨(R Z1656 u80 80),(R (R (R Z5353 u90 90) u100 100) u106 106),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u117 Z2757 117),(R Z6691 u44 44),(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3654,(R Z7590 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R u1 Z814 1),(R Z4958 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1873,(R (R Z5468 u91 91) u106 106),Z1873,Z1873⟩,⟨(R u121 Z2957 121),Z6920,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z3875,(R (R Z7763 u28 28) u44 44),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4216 u106 106),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5109 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2346 u125 125),(R (R Z5667 u100 100) u106 106),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 Z3302 126),(R Z7223 u44 44),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4515 u102 102) u106 106),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨Z1485,(R Z5214 u91 91),Z1485,Z1485⟩,⟨Z2608,Z6003,Z2608,Z2608⟩,⟨Z3521,(R (R Z7446 u28 28) u80 80),Z3521,Z3521⟩⟩,⟨⟨Z631,(R (R Z4804 u91 91) u107 107),Z631,Z631⟩,⟨(R u65 Z1703 65),(R (R Z5380 u90 90) u106 106),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z6772,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,⟨Z3712,Z7620,Z3712,Z3712⟩⟩,⟨⟨Z864,(R (R Z4991 u100 100) u102 102),Z864,Z864⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5510 u102 102),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u57 Z3029 57),(R Z6940 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨Z3983,(R Z7799 u44 44),Z3983,Z3983⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4063 u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z968 u84 84) u91 91),Z5040,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u56 (R u40 Z2042 40) 56),(R Z5549 u106 106),(R u56 (R u40 Z2042 40) 56),(R u56 (R u40 Z2042 40) 56)⟩,⟨Z3107,Z6989,Z3107,Z3107⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4289 u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u56 Z1191 56),(R (R (R Z5133 u20 20) u84 84) u100 100),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨Z2441,(R (R Z5712 u102 102) u106 106),Z2441,Z2441⟩,⟨Z3355,(R Z7298 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z431 65),(R Z4581 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1564,(R Z5283 u107 107),Z1564,Z1564⟩,⟨Z2656,(R Z6387 u44 44),Z2656,Z2656⟩,⟨Z3574,(R Z7502 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R Z702 u80 80),(R (R (R Z4906 u20 20) u84 84) u91 91),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1765,(R Z5424 u91 91),Z1765,Z1765⟩,⟨(R u56 (R u40 Z2881 40) 56),(R Z6839 u28 28),(R u56 (R u40 Z2881 40) 56),(R u56 (R u40 Z2881 40) 56)⟩,⟨Z3776,(R Z7691 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1079,(R (R (R Z5074 u20 20) u84 84) u90 90),Z1079,Z1079⟩,⟨Z2200,(R Z5602 u102 102),Z2200,Z2200⟩,⟨(R u126 Z3202 126),Z7016,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4375 u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5158 u20 20) u84 84) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z5752 u102 102),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3415,Z7340,Z3415,Z3415⟩⟩,⟨⟨(R Z541 u107 107),Z4688,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1605 u91 91),(R Z5332 u90 90),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2680,(R Z6547 u28 28),Z2680,Z2680⟩,⟨Z3619,(R Z7542 u44 44),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z746 71),(R Z4928 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u40 Z1819 40),(R (R Z5448 u91 91) u100 100),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u57 Z2943 57),Z6873,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3854,(R (R Z7737 u28 28) u44 44),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4182 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1115,(R (R (R (R Z5092 u20 20) u84 84) u91 91) u106 106),Z1115,Z1115⟩,⟨(R Z2320 u46 46),(R (R (R Z5653 u100 100) u102 102) u106 106),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3254,(R Z7193 u80 80),Z3254,Z3254⟩⟩,⟨⟨(R u71 Z326 71),Z4467,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5192 u20 20) u84 84),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z5800 u107 107),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3475,(R (R Z7413 u28 28) u80 80),Z3475,Z3475⟩⟩,⟨⟨(R (R Z598 u74 74) u80 80),(R (R (R Z4758 u20 20) u84 84) u106 106),(R (R Z598 u74 74) u80 80),(R (R Z598 u74 74) u80 80)⟩,⟨(R u1 Z1663 1),(R (R Z5357 u90 90) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R u117 Z2766 117) u125 125),(R Z6716 u80 80),(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,⟨Z3672,(R Z7595 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u1 Z827 1),(R Z4964 u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u117 Z1911 117),(R (R Z5474 u91 91) u107 107),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6924,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,⟨Z3879,(R Z7768 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z163,Z4227,Z163,Z163⟩,⟨(R u7 Z1143 7),(R (R (R Z5115 u20 20) u84 84) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2396 u102 102) u106 106),(R (R Z5674 u100 100) u107 107),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨Z3317,(R Z7244 u44 44),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z342 7),(R Z4523 u102 102),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1496 u125 125),Z5239,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2613,Z6079,Z2613,Z2613⟩,⟨Z3528,(R Z7454 u80 80),Z3528,Z3528⟩⟩,⟨⟨Z646,(R Z4812 u91 91),Z646,Z646⟩,⟨Z1714,(R (R Z5385 u90 90) u107 107),Z1714,Z1714⟩,⟨(R u56 Z2830 56),(R Z6785 u80 80),(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3718,Z7630,Z3718,Z3718⟩⟩,⟨⟨(R Z885 u20 20),(R Z4995 u100 100),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1992 7),Z5516,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),Z6953,(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R Z4002 u100 100),(R Z7813 u44 44),(R Z4002 u100 100),(R Z4002 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4079 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1044,(R (R (R Z5058 u20 20) u84 84) u91 91),Z1044,Z1044⟩,⟨Z2083,(R Z5558 u107 107),Z2083,Z2083⟩,⟨Z3117,(R Z6995 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z269,(R Z4315 u91 91),Z269,Z269⟩,⟨Z1210,(R (R (R Z5140 u20 20) u84 84) u102 102),Z1210,Z1210⟩,⟨(R Z2450 u107 107),(R (R Z5719 u102 102) u107 107),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3375,(R (R Z7303 u44 44) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u10 Z452 10),(R Z4592 u107 107),(R u10 Z452 10),(R u10 Z452 10)⟩,⟨Z1581,Z5312,Z1581,Z1581⟩,⟨Z2662,Z6425,Z2662,Z2662⟩,⟨Z3591,Z7513,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1771,(R Z5430 u91 91),Z1771,Z1771⟩,⟨(R u56 (R u40 Z2888 40) 56),(R (R Z6844 u28 28) u44 44),(R u56 (R u40 Z2888 40) 56),(R u56 (R u40 Z2888 40) 56)⟩,⟨Z3783,Z7705,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4136 u20 20) u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1086,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z1086,Z1086⟩,⟨Z2208,(R Z5609 u106 106),Z2208,Z2208⟩,⟨(R u126 Z3207 126),Z7021,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4391,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5165 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u57 Z2509 57),(R Z5762 u106 106),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3427,(R Z7353 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z546,(R (R Z4733 u20 20) u84 84),Z546,Z546⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5339 u90 90),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z6562 u28 28),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3633,Z7550,Z3633,Z3633⟩⟩,⟨⟨Z770,(R (R Z4941 u90 90) u102 102),Z770,Z770⟩,⟨(R u40 Z1825 40),(R (R Z5456 u91 91) u102 102),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u57 Z2947 57),Z6908,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3861,(R Z7742 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4191 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1123,(R (R (R Z5097 u20 20) u84 84) u91 91),Z1123,Z1123⟩,⟨Z2330,(R (R Z5657 u100 100) u102 102),Z2330,Z2330⟩,⟨(R Z3258 u125 125),(R (R Z7198 u44 44) u80 80),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4476 u100 100) u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1469 u30 30),(R (R Z5198 u90 90) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2576,(R Z5816 u107 107),Z2576,Z2576⟩,⟨Z3495,(R Z7428 u80 80),Z3495,Z3495⟩⟩,⟨⟨Z611,(R (R Z4767 u20 20) u84 84),Z611,Z611⟩,⟨Z1680,(R (R (R Z5364 u90 90) u102 102) u107 107),Z1680,Z1680⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6754 u28 28),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3689,Z7603,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z845 65),(R Z4968 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u40 Z1928 40),(R Z5482 u91 91),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6929,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z3883,Z7776,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4251,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1149 7),(R (R Z5119 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2404,(R Z5681 u100 100),Z2404,Z2404⟩,⟨Z3323,(R (R Z7253 u28 28) u44 44),Z3323,Z3323⟩⟩,⟨⟨(R u71 Z366 71),(R Z4531 u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u126 Z1530 126),(R Z5252 u100 100),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2629,(R Z6219 u44 44),Z2629,Z2629⟩,⟨Z3534,(R Z7468 u80 80),Z3534,Z3534⟩⟩,⟨⟨Z651,(R (R Z4840 u100 100) u107 107),Z651,Z651⟩,⟨Z1723,(R Z5396 u90 90),Z1723,Z1723⟩,⟨Z2842,(R Z6791 u80 80),Z2842,Z2842⟩,⟨Z3735,Z7641,Z3735,Z3735⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5003 u102 102) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),(R (R Z5523 u100 100) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3055 121),Z6965,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R Z4011 u106 106),Z7830,(R Z4011 u106 106),(R Z4011 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4088 u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1053 117),(R (R (R Z5063 u20 20) u84 84) u106 106),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2095 57),Z5576,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3121,Z7002,Z3121,Z3121⟩⟩,⟨⟨Z285,(R (R Z4335 u91 91) u107 107),Z285,Z285⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5147 u20 20) u84 84) u102 102),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2454,(R Z5730 u102 102),Z2454,Z2454⟩,⟨Z3382,Z7320,Z3382,Z3382⟩⟩,⟨⟨(R u10 Z460 10),Z4623,(R u10 Z460 10),(R u10 Z460 10)⟩,⟨Z1589,(R (R (R Z5317 u90 90) u91 91) u106 106),Z1589,Z1589⟩,⟨Z2666,Z6471,Z2666,Z2666⟩,⟨Z3596,(R Z7522 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4916 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1782,(R (R Z5434 u91 91) u107 107),Z1782,Z1782⟩,⟨(R u56 (R u40 Z2897 40) 56),Z6856,(R u56 (R u40 Z2897 40) 56),(R u56 (R u40 Z2897 40) 56)⟩,⟨Z3824,Z7716,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4147 u20 20) u84 84) u102 102),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1100 u30 30),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u107 107),(R Z5617 u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107),(R (R (R Z2289 u100 100) u106 106) u107 107)⟩,⟨Z3211,Z7026,Z3211,Z3211⟩⟩,⟨⟨(R u7 Z317 7),(R Z4427 u102 102),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1361,(R (R Z5172 u20 20) u84 84),Z1361,Z1361⟩,⟨(R u121 Z2535 121),(R Z5772 u106 106),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3445,Z7377,Z3445,Z3445⟩⟩,⟨⟨(R u10 Z557 10),(R Z4741 u106 106),(R u10 Z557 10),(R u10 Z557 10)⟩,⟨Z1643,(R Z5347 u90 90),Z1643,Z1643⟩,⟨(R u117 Z2746 117),(R Z6587 u44 44),(R u117 Z2746 117),(R u117 Z2746 117)⟩,⟨Z3644,(R Z7578 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z782,(R Z4952 u91 91),Z782,Z782⟩,⟨Z1834,(R (R Z5463 u91 91) u102 102),Z1834,Z1834⟩,⟨(R u121 Z2952 121),Z6914,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z3866,(R Z7752 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4203,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1127,(R (R (R Z5103 u20 20) u84 84) u100 100),Z1127,Z1127⟩,⟨Z2339,(R (R (R Z5663 u100 100) u106 106) u107 107),Z2339,Z2339⟩,⟨(R Z3263 u125 125),(R Z7211 u44 44),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z334,(R Z4491 u100 100),Z334,Z334⟩,⟨Z1473,(R Z5208 u91 91),Z1473,Z1473⟩,⟨Z2586,Z5842,Z2586,Z2586⟩,⟨Z3503,(R Z7442 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z623,(R Z4774 u106 106),Z623,Z623⟩,⟨(R u65 Z1695 65),(R (R Z5372 u90 90) u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z6760 u44 44),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3696,Z7612,Z3696,Z3696⟩⟩,⟨⟨(R u65 Z853 65),Z4985,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u40 Z1940 40),(R Z5498 u91 91),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u57 Z3019 57),(R (R Z6936 u28 28) u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z3967,(R Z7783 u44 44),Z3967,Z3967⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4267 u90 90) u100 100),Z194,Z194⟩,⟨(R u71 Z1165 71),(R (R Z5125 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2415,(R Z5688 u100 100),Z2415,Z2415⟩,⟨Z3333,Z7270,Z3333,Z3333⟩⟩,⟨⟨(R u10 (R u1 Z392 1) 10),(R (R Z4555 u106 106) u107 107),(R u10 (R u1 Z392 1) 10),(R u10 (R u1 Z392 1) 10)⟩,⟨(R u126 Z1542 126),(R Z5260 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2635,Z6269,Z2635,Z2635⟩,⟨Z3548,(R Z7477 u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u10 Z657 10),(R Z4852 u102 102),(R u10 Z657 10),(R u10 Z657 10)⟩,⟨Z1734,(R Z5407 u90 90),Z1734,Z1734⟩,⟨(R u117 Z2863 117),Z6811,(R u117 Z2863 117),(R u117 Z2863 117)⟩,⟨Z3750,Z7657,Z3750,Z3750⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5010 u102 102),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),(R Z5530 u100 100),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6975,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨Z4020,(R Z7849 u44 44),Z4020,Z4020⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4052 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z964 u84 84) u91 91),Z5030,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u56 (R u40 Z2036 40) 56),(R Z5541 u102 102),(R u56 (R u40 Z2036 40) 56),(R u56 (R u40 Z2036 40) 56)⟩,⟨Z3104,(R Z6982 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4276 u90 90) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1174 71),(R (R (R Z5130 u20 20) u84 84) u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2431,(R Z5700 u100 100),Z2431,Z2431⟩,⟨Z3351,(R Z7294 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z427 65),(R Z4564 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1557,(R Z5269 u106 106),Z1557,Z1557⟩,⟨Z2647,(R Z6327 u80 80),Z2647,Z2647⟩,⟨Z3569,(R Z7488 u80 80),Z3569,Z3569⟩⟩,⟨⟨(R (R Z699 u74 74) u80 80),Z4893,(R (R Z699 u74 74) u80 80),(R (R Z699 u74 74) u80 80)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R Z5421 u91 91) u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2869,Z6831,Z2869,Z2869⟩,⟨Z3762,Z7675,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4121 u20 20) u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1070,(R (R Z5071 u20 20) u84 84),Z1070,Z1070⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5592 u100 100),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u62 Z3181 62),(R Z7012 u44 44),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4367 u91 91),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u57 Z1242 57),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2501 u104 104),(R Z5738 u102 102),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3390,Z7335,Z3390,Z3390⟩⟩,⟨⟨Z514,Z4667,Z514,Z514⟩,⟨(R Z1602 u91 91),(R Z5327 u90 90),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2674,(R Z6519 u44 44),Z2674,Z2674⟩,⟨Z3615,Z7533,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z725 7),(R Z4925 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R (R Z5443 u91 91) u100 100) u102 102),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R u57 Z2940 57),Z6866,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3833,(R Z7728 u44 44),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z43 1) 10),(R (R Z4168 u20 20) u84 84),(R u10 (R u1 Z43 1) 10),(R u10 (R u1 Z43 1) 10)⟩,⟨Z1107,(R (R (R Z5089 u20 20) u84 84) u91 91),Z1107,Z1107⟩,⟨(R Z2316 u46 46),Z5642,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3235 u64 64),Z7179,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z322 71),Z4445,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R Z5181 u20 20) u84 84),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨(R u121 Z2547 121),(R Z5789 u107 107),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3470,Z7396,Z3470,Z3470⟩⟩,⟨⟨(R (R Z593 u74 74) u80 80),(R (R (R Z4752 u20 20) u84 84) u90 90),(R (R Z593 u74 74) u80 80),(R (R Z593 u74 74) u80 80)⟩,⟨(R Z1657 u80 80),(R (R (R Z5354 u90 90) u100 100) u107 107),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u117 Z2758 117),(R Z6695 u44 44),(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3661,(R Z7591 u28 28),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z817 1),(R Z4959 u91 91),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1893,(R (R Z5471 u91 91) u106 106),Z1893,Z1893⟩,⟨(R u121 Z2961 121),Z6921,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z3876,(R (R Z7764 u28 28) u44 44),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4219 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z5110 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u126 Z2377 126),(R (R Z5670 u100 100) u106 106),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u126 Z3303 126),Z7232,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4516 u102 102) u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1487,(R Z5216 u91 91),Z1487,Z1487⟩,⟨Z2610,Z6005,Z2610,Z2610⟩,⟨Z3522,(R (R Z7447 u28 28) u80 80),Z3522,Z3522⟩⟩,⟨⟨Z632,(R Z4806 u91 91),Z632,Z632⟩,⟨(R u65 Z1704 65),(R (R Z5381 u90 90) u106 106),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z6773,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,⟨Z3713,Z7621,Z3713,Z3713⟩⟩,⟨⟨Z873,(R (R Z4992 u100 100) u106 106),Z873,Z873⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5511 u106 106),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z3030 57),(R (R Z6942 u44 44) u80 80),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R Z3988 u90 90),Z7801,(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4067,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z969 u91 91),Z5042,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u56 (R u40 Z2044 40) 56),(R Z5550 u106 106),(R u56 (R u40 Z2044 40) 56),(R u56 (R u40 Z2044 40) 56)⟩,⟨Z3114,Z6990,Z3114,Z3114⟩⟩,⟨⟨Z247,(R Z4291 u90 90),Z247,Z247⟩,⟨(R u56 Z1197 56),(R (R (R Z5136 u20 20) u84 84) u100 100),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2443,(R (R Z5715 u102 102) u106 106),Z2443,Z2443⟩,⟨Z3357,(R Z7299 u80 80),Z3357,Z3357⟩⟩,⟨⟨(R Z436 u74 74),(R Z4584 u106 106),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1566,Z5285,Z1566,Z1566⟩,⟨Z2658,(R Z6409 u28 28),Z2658,Z2658⟩,⟨Z3575,Z7506,Z3575,Z3575⟩⟩,⟨⟨(R Z703 u74 74),(R (R Z4908 u20 20) u84 84),(R Z703 u74 74),(R Z703 u74 74)⟩,⟨Z1766,(R Z5425 u91 91),Z1766,Z1766⟩,⟨(R u56 Z2882 56),(R Z6840 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3778,(R (R Z7693 u28 28) u44 44),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4131 u20 20) u84 84) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1080,(R (R (R Z5075 u20 20) u84 84) u90 90),Z1080,Z1080⟩,⟨Z2202,(R Z5606 u102 102),Z2202,Z2202⟩,⟨(R u126 Z3203 126),(R Z7018 u44 44),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4379 u102 102),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 Z1280 121),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2505 u80 80) u104 104),(R (R Z5754 u106 106) u107 107),(R (R Z2505 u80 80) u104 104),(R (R Z2505 u80 80) u104 104)⟩,⟨Z3422,Z7342,Z3422,Z3422⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),Z4691,(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1606,(R Z5334 u90 90),Z1606,Z1606⟩,⟨(R u56 Z2683 56),(R (R Z6553 u28 28) u44 44),(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3620,Z7544,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z748 71),Z4931,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1821,(R (R Z5453 u91 91) u100 100),Z1821,Z1821⟩,⟨(R u57 Z2944 57),(R Z6879 u44 44),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3858,(R Z7738 u28 28),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4183 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1118,(R (R (R (R Z5093 u20 20) u84 84) u91 91) u107 107),Z1118,Z1118⟩,⟨Z2321,(R (R (R Z5654 u100 100) u102 102) u107 107),Z2321,Z2321⟩,⟨Z3255,(R Z7194 u80 80),Z3255,Z3255⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4471 u100 100) u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1447,(R Z5195 u90 90),Z1447,Z1447⟩,⟨Z2560,(R Z5801 u107 107),Z2560,Z2560⟩,⟨Z3488,(R Z7416 u80 80),Z3488,Z3488⟩⟩,⟨⟨Z599,(R (R (R Z4759 u20 20) u84 84) u107 107),Z599,Z599⟩,⟨(R u1 Z1666 1),(R (R Z5358 u90 90) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6723,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,⟨Z3675,(R Z7596 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u1 Z828 1),(R Z4965 u91 91),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u117 Z1914 117),(R (R Z5475 u91 91) u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6925,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z3880,Z7770,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4228,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1145 7),(R (R (R Z5116 u20 20) u84 84) u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2401,(R (R Z5678 u100 100) u107 107),Z2401,Z2401⟩,⟨Z3318,(R Z7248 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z4524 u102 102),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R Z1497 u125 125),Z5241,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2619,Z6089,Z2619,Z2619⟩,⟨Z3530,(R Z7455 u80 80),Z3530,Z3530⟩⟩,⟨⟨Z647,Z4832,Z647,Z647⟩,⟨Z1717,(R (R Z5388 u90 90) u107 107),Z1717,Z1717⟩,⟨(R u56 Z2832 56),(R Z6786 u80 80),(R u56 Z2832 56),(R u56 Z2832 56)⟩,⟨Z3719,Z7631,Z3719,Z3719⟩⟩,⟨⟨(R Z887 u20 20),(R Z4996 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u7 Z1995 7),Z5519,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),(R Z6955 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R Z4006 u102 102),Z7815,(R Z4006 u102 102),(R Z4006 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4080 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1046 u53 53),(R (R Z5059 u20 20) u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u57 Z2086 57),Z5560,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3118,(R (R Z6997 u28 28) u44 44),Z3118,Z3118⟩⟩,⟨⟨Z270,(R Z4319 u91 91),Z270,Z270⟩,⟨Z1222,(R (R (R Z5141 u20 20) u84 84) u102 102),Z1222,Z1222⟩,⟨Z2451,(R (R Z5723 u102 102) u107 107),Z2451,Z2451⟩,⟨Z3376,Z7308,Z3376,Z3376⟩⟩,⟨⟨(R u10 Z453 10),(R Z4595 u107 107),(R u10 Z453 10),(R u10 Z453 10)⟩,⟨Z1582,(R (R Z5313 u90 90) u91 91),Z1582,Z1582⟩,⟨Z2663,Z6427,Z2663,Z2663⟩,⟨Z3593,Z7516,Z3593,Z3593⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z4912 u20 20) u84 84) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1773,(R (R Z5431 u91 91) u100 100),Z1773,Z1773⟩,⟨(R u56 (R u40 Z2890 40) 56),(R Z6846 u28 28),(R u56 (R u40 Z2890 40) 56),(R u56 (R u40 Z2890 40) 56)⟩,⟨Z3787,Z7710,Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4139 u20 20) u84 84),Z35,Z35⟩,⟨Z1088,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1088,Z1088⟩,⟨(R Z2210 u44 44),(R Z5611 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3208 126),(R Z7023 u44 44),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z309 7),Z4399,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1355,(R (R Z5166 u20 20) u84 84),Z1355,Z1355⟩,⟨(R u57 Z2515 57),(R Z5766 u106 106),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3428,(R Z7356 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u10 Z547 10),Z4734,(R u10 Z547 10),(R u10 Z547 10)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5343 u90 90) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z6563 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,⟨Z3635,(R Z7553 u44 44),Z3635,Z3635⟩⟩,⟨⟨Z774,(R (R Z4943 u90 90) u107 107),Z774,Z774⟩,⟨Z1828,(R (R Z5457 u91 91) u102 102),Z1828,Z1828⟩,⟨(R u57 Z2948 57),Z6909,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3862,(R (R Z7744 u28 28) u44 44),Z3862,Z3862⟩⟩⟩,⟨⟨⟨Z88,(R Z4192 u90 90),Z88,Z88⟩,⟨Z1124,(R (R (R Z5100 u20 20) u84 84) u91 91),Z1124,Z1124⟩,⟨Z2332,(R (R Z5658 u100 100) u102 102),Z2332,Z2332⟩,⟨(R Z3259 u125 125),(R Z7200 u80 80),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4480 u100 100) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1470 u30 30),(R Z5200 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2581,Z5817,Z2581,Z2581⟩,⟨Z3498,(R Z7437 u80 80),Z3498,Z3498⟩⟩,⟨⟨Z615,(R Z4768 u90 90),Z615,Z615⟩,⟨(R u65 Z1689 65),(R (R Z5365 u90 90) u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2772,Z6756,Z2772,Z2772⟩,⟨Z3690,Z7604,Z3690,Z3690⟩⟩,⟨⟨(R u65 Z847 65),Z4977,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1931,(R Z5492 u91 91),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6931,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z3885,(R Z7778 u44 44),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4255 u90 90) u91 91),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1158 71),(R (R Z5120 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2407,(R Z5682 u100 100),Z2407,Z2407⟩,⟨Z3325,Z7259,Z3325,Z3325⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z4532 u102 102),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R u126 Z1535 126),(R Z5253 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2630,Z6245,Z2630,Z2630⟩,⟨Z3545,(R Z7472 u80 80),Z3545,Z3545⟩⟩,⟨⟨Z652,(R Z4842 u100 100),Z652,Z652⟩,⟨Z1724,(R Z5397 u90 90),Z1724,Z1724⟩,⟨Z2843,Z6800,Z2843,Z2843⟩,⟨Z3737,(R Z7646 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5004 u102 102),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),(R Z5524 u100 100),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3069 u91 91) u107 107),Z6968,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩,⟨(R Z4012 u106 106),Z7831,(R Z4012 u106 106),(R Z4012 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4095,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1056 117),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2099 57),Z5580,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3123,Z7003,Z3123,Z3123⟩⟩,⟨⟨Z287,(R (R Z4336 u91 91) u107 107),Z287,Z287⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u40 Z2463 40),(R Z5731 u102 102),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3384,(R Z7322 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u10 Z461 10),Z4627,(R u10 Z461 10),(R u10 Z461 10)⟩,⟨Z1594,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1594,Z1594⟩,⟨(R u56 Z2667 56),(R Z6493 u28 28),(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3608,(R Z7523 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4919 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,(R Z5435 u91 91),Z1787,Z1787⟩,⟨(R (R u56 Z2900 56) u64 64),(R Z6859 u44 44),(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3827,(R Z7719 u44 44),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4151 u20 20) u84 84) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1101 u30 30),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R (R Z2290 u100 100) u106 106) u107 107),(R Z5624 u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107),(R (R (R Z2290 u100 100) u106 106) u107 107)⟩,⟨Z3231,(R Z7032 u44 44),Z3231,Z3231⟩⟩,⟨⟨(R u71 Z318 71),(R Z4431 u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1363 u28 28),(R (R Z5173 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z5774 u106 106),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3446,(R Z7379 u44 44),Z3446,Z3446⟩⟩,⟨⟨Z580,(R Z4742 u107 107),Z580,Z580⟩,⟨Z1650,(R Z5350 u90 90),Z1650,Z1650⟩,⟨(R u117 Z2748 117),Z6622,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3645,Z7582,Z3645,Z3645⟩⟩,⟨⟨Z783,(R Z4953 u91 91),Z783,Z783⟩,⟨(R u40 Z1837 40),(R (R (R Z5464 u91 91) u106 106) u107 107),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u121 Z2953 121),Z6916,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3868,(R Z7753 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4211 u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1128,(R (R (R Z5104 u20 20) u84 84) u102 102),Z1128,Z1128⟩,⟨(R Z2342 u125 125),(R (R Z5664 u100 100) u106 106),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3291 126),(R Z7217 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4506 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1475,(R (R Z5211 u91 91) u102 102),Z1475,Z1475⟩,⟨Z2589,Z5852,Z2589,Z2589⟩,⟨Z3505,(R Z7443 u80 80),Z3505,Z3505⟩⟩,⟨⟨Z625,(R Z4793 u90 90),Z625,Z625⟩,⟨(R u65 Z1698 65),(R (R (R Z5373 u90 90) u106 106) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2789 62),Z6762,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3707,(R Z7614 u44 44),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z854 65),Z4986,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1949 u46 46),(R Z5502 u91 91),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 Z3020 57),(R Z6937 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z3975,(R Z7791 u44 44),Z3975,Z3975⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4268 u90 90) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5126 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2418,(R Z5691 u100 100),Z2418,Z2418⟩,⟨Z3335,(R Z7274 u44 44),Z3335,Z3335⟩⟩,⟨⟨(R u10 (R u1 Z396 1) 10),(R (R Z4556 u106 106) u107 107),(R u10 (R u1 Z396 1) 10),(R u10 (R u1 Z396 1) 10)⟩,⟨(R u126 Z1546 126),(R Z5261 u102 102),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2642,Z6271,Z2642,Z2642⟩,⟨Z3563,(R Z7478 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u10 Z663 10),(R Z4854 u102 102),(R u10 Z663 10),(R u10 Z663 10)⟩,⟨Z1735,(R Z5417 u90 90),Z1735,Z1735⟩,⟨(R u117 Z2864 117),Z6812,(R u117 Z2864 117),(R u117 Z2864 117)⟩,⟨Z3753,(R Z7663 u44 44),Z3753,Z3753⟩⟩,⟨⟨Z917,(R Z5015 u106 106),Z917,Z917⟩,⟨(R u71 Z2023 71),(R Z5531 u100 100),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6976,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨Z4023,(R Z7851 u44 44),Z4023,Z4023⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29255 ok29255)
