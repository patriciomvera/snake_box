import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s32840 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 102263641554968) (lf 882806692101259286) (lf 90117)) (node (lf 1335331) (lf 837755299711893532) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 1116994970223198266) (lf 42336231399437) (lf 42336231399437)) (node (lf 958549) (lf 1103509463195516966) (lf 958549) (lf 958549))) (node (node (lf 79174032212100) (lf 105557411659787) (lf 972885283463266352) (lf 79174032212100)) (node (lf 1062946280693858444) (lf 868404) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 136354476007624) (lf 126450951569492) (lf 136354476007624) (lf 136354476007624)) (node (lf 9445881521099734106334) (lf 1103509465611436106) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1187977) (lf 139646433181707) (lf 1187977) (lf 1187977)) (node (lf 137451571470514) (lf 126459138850916) (lf 137451571470514) (lf 137451571470514)) (node (lf 107598678076773038304034852) (lf 1130511267736879112) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3162411) (lf 1044936277747367944) (lf 3162411) (lf 3162411))) (node (node (lf 18143888236557) (lf 112156226453528) (lf 18143888236557) (lf 18143888236557)) (node (lf 918844288368394372) (lf 1116998268757737524) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 893029) (lf 1130494776001740822) (lf 893029) (lf 893029)) (node (lf 3440987) (lf 6493929535256949604372) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1138823) (lf 837755296490422283) (lf 909811792090578970) (lf 1138823)) (node (lf 55528894341157) (lf 918820093004709916) (lf 55528894341157) (lf 55528894341157)) (node (lf 7449731147) (lf 1116998268757950528) (lf 7449731147) (lf 7449731147)) (node (lf 2039929) (lf 101166881923120) (lf 2039929) (lf 2039929))) (node (node (lf 80999653353768227677749252) (lf 102260353220619) (lf 1071978769453793374) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 12885606464) (lf 16040468655) (lf 16040468655)) (node (lf 69825498701911) (lf 1026943867054456922) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293443) (lf 828739306377019400) (lf 3293443) (lf 3293443))) (node (node (lf 14161207443) (lf 900805692213133336) (lf 14161207443) (lf 14161207443)) (node (lf 11732696719070832476190) (lf 94565113954348) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 128108608643239) (lf 1130488178260787212) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506485) (lf 6124985642184786214924) (lf 3506485) (lf 3506485))) (node (node (lf 6936696433977169445004) (lf 139646433181720) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8486430125394151096454) (lf 7114227764) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 69826438324327) (lf 1130493676758532122) (lf 69826438324327) (lf 69826438324327)) (node (lf 3506533) (lf 8191075026037589147668) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1409392645) (lf 12482723847) (lf 8191237162221244547104) (lf 1409392645)) (node (lf 11745419427) (lf 1035913683048022044) (lf 11745419427) (lf 11745419427)) (node (lf 15101173961) (lf 1008916274136957000) (lf 15101173961) (lf 15101173961)) (node (lf 1040507) (lf 138002266783818) (lf 1040507) (lf 1040507))) (node (node (lf 385055) (lf 1144019866924613643) (lf 385055) (lf 385055)) (node (lf 3557187619) (lf 139651399532616) (lf 3557187619) (lf 3557187619)) (node (lf 193520556818464) (lf 1144039658134257764) (lf 193520556818464) (lf 193520556818464)) (node (lf 3211535) (lf 6493929528659879837704) (lf 3211535) (lf 3211535))) (node (node (lf 1237015) (lf 13690830872) (lf 1237015) (lf 1237015)) (node (lf 1153027619828400288) (lf 900814489514475564) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1908841) (lf 1130534357749841932) (lf 1908841) (lf 1908841)) (node (lf 3547567) (lf 7231799293808627335180) (lf 3547567) (lf 3547567))) (node (node (lf 6375858207) (lf 10469720092) (lf 6375858207) (lf 6375858207)) (node (lf 15638012103) (lf 1144040757645852724) (lf 15638012103) (lf 15638012103)) (node (lf 202317522370608) (lf 134702523744288) (lf 202317522370608) (lf 202317522370608)) (node (lf 3375481) (lf 118757188419604) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1105927) (lf 1106026) (lf 972885282792177702) (lf 1105927)) (node (lf 24741897609229) (lf 123156845821996) (lf 24741897609229) (lf 24741897609229)) (node (lf 1531287650685304900) (lf 1026932872340865100) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2007277) (lf 1103490773510832196) (lf 2007277) (lf 2007277))) (node (node (lf 1695903) (lf 9060434006) (lf 1695903) (lf 1695903)) (node (lf 101167016493206) (lf 15033172054) (lf 101167016493206) (lf 101167016493206)) (node (lf 17248821409) (lf 1130484879457419272) (lf 17248821409) (lf 17248821409)) (node (lf 3326235) (lf 8560009900915381501960) (lf 3326235) (lf 3326235))) (node (node (lf 50031738724379) (lf 123151745187864) (lf 50031738724379) (lf 50031738724379)) (node (lf 14161633475) (lf 1026915279752085548) (lf 14161633475) (lf 14161633475)) (node (lf 136355080077512) (lf 138001058529300) (lf 136355080077512) (lf 136355080077512)) (node (lf 3342667) (lf 909804095509184524) (lf 3342667) (lf 3342667))) (node (node (lf 87045020344130017658339344) (lf 9150359765465805717532) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1663051) (lf 1116994970223018042) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 1103489671851704356) (lf 2023669) (lf 2023669)) (node (lf 3359103) (lf 828750302432985110) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 155659) (lf 9060384792) (lf 891795194289569814) (lf 155659)) (node (lf 3422871587) (lf 864776896133988380) (lf 3422871587) (lf 3422871587)) (node (lf 14832738507) (lf 918839882737614912) (lf 14832738507) (lf 14832738507)) (node (lf 8523817079) (lf 16845832234) (lf 8523817079) (lf 8523817079))) (node (node (lf 109960827576454) (lf 5637570571) (lf 909834889216999492) (lf 109960827576454)) (node (lf 1433647) (lf 109963645616186) (lf 1433647) (lf 1433647)) (node (lf 50033349713947) (lf 123151745499222) (lf 50033349713947) (lf 50033349713947)) (node (lf 1148555360443678942) (lf 134705745428584) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1204243) (lf 1144037459715145824) (lf 1204243) (lf 1204243)) (node (lf 12953559227) (lf 15435907174) (lf 12953559227) (lf 12953559227)) (node (lf 9003074085041039229124) (lf 134704671031304) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309867) (lf 972885280778911752) (lf 3309867) (lf 3309867))) (node (node (lf 1279039888305635340) (lf 126450682986520) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1630279) (lf 1026930672914726964) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 138001058545686) (lf 7315693613) (lf 7315693613)) (node (lf 3277151) (lf 972859992816402452) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1204363) (lf 85767678558219) (lf 828752502127362080) (lf 1204363)) (node (lf 94569074278532) (lf 1026906483659014172) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695947) (lf 9371972915721065496640) (lf 1695947) (lf 1695947)) (node (lf 206716307144808) (lf 1130512369932877872) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 112710479126669) (lf 102261695397895) (lf 127557845188670) (lf 112710479126669)) (node (lf 4362477613) (lf 126456722931776) (lf 4362477613) (lf 4362477613)) (node (lf 105785658228184424395685918) (lf 1144039658134208602) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3383707) (lf 5903624711100845686792) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 85767946993688) (lf 1220629) (lf 1220629)) (node (lf 175926223028256) (lf 837764094328520748) (lf 175926223028256) (lf 175926223028256)) (node (lf 131407143526599) (lf 137998104870924) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440955) (lf 666609714825691148) (lf 3440955) (lf 3440955))) (node (node (lf 8117414155484147122316) (lf 1035953265466703896) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1646665) (lf 125351037157428) (lf 1646665) (lf 1646665)) (node (lf 139654017630414) (lf 138001058578458) (lf 139654017630414) (lf 139654017630414)) (node (lf 3441003) (lf 118757188255764) (lf 3441003) (lf 3441003)))) (node (node (node (lf 4630683653) (lf 13422878792) (lf 1044953871544025120) (lf 4630683653)) (node (lf 58827026571307) (lf 8486529180390187106332) (lf 58827026571307) (lf 58827026571307)) (node (lf 1008919579920498832) (lf 8412724213885960978504) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2089211) (lf 138003608961118) (lf 2089211) (lf 2089211))) (node (node (lf 1187979) (lf 1117004865827602439) (lf 1187979) (lf 1187979)) (node (lf 1466515) (lf 13691076684) (lf 1466515) (lf 1466515)) (node (lf 123710025212121) (lf 137997837049864) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326223) (lf 7453160220494521352200) (lf 3326223) (lf 3326223))) (node (node (lf 10256777031044749778950) (lf 15033171992) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 5033730115) (lf 8412634126500250615852) (lf 5033730115) (lf 5033730115)) (node (lf 7047274569) (lf 1130488178797658132) (lf 7047274569) (lf 7047274569)) (node (lf 3162439) (lf 8559964867118130970636) (lf 3162439) (lf 3162439))) (node (node (lf 10671579287) (lf 136349911810076) (lf 10671579287) (lf 10671579287)) (node (lf 128106595147913) (lf 864793389076840506) (lf 128106595147913) (lf 128106595147913)) (node (lf 958547) (lf 1130514567882424352) (lf 958547) (lf 958547)) (node (lf 3473785) (lf 7453376399873705295892) (lf 3473785) (lf 3473785)))) (node (node (node (lf 581639) (lf 16643981323) (lf 1044953871946678310) (lf 581639)) (node (lf 11068532859376786292772) (lf 136350985551916) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232641470535) (lf 123151745466452) (lf 52232641470535) (lf 52232641470535)) (node (lf 1941693) (lf 1130534361507938372) (lf 1941693) (lf 1941693))) (node (node (lf 1140957193) (lf 7114244107) (lf 1140957193) (lf 1140957193)) (node (lf 135251876954262) (lf 16643981398) (lf 135251876954262) (lf 135251876954262)) (node (lf 7181475939) (lf 1103469878763061256) (lf 7181475939) (lf 7181475939)) (node (lf 3490077) (lf 972868788104249352) (lf 3490077) (lf 3490077))) (node (node (lf 85232590957989897477251082) (lf 136347495333912) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 46734143692867) (lf 1008900881645305900) (lf 46734143692867) (lf 46734143692867)) (node (lf 61030076604459) (lf 1130514567077117972) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375445) (lf 1071933684510441484) (lf 3375445) (lf 3375445))) (node (node (lf 106113677910173) (lf 85767544537116) (lf 106113677910173) (lf 106113677910173)) (node (lf 58829979639883) (lf 1144016568389910586) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056439) (lf 1130525563267301412) (lf 2056439) (lf 2056439)) (node (lf 3473791) (lf 972865490508840982) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 548883) (lf 125353386082328) (lf 8560172038198548529174) (lf 548883)) (node (lf 11208532131) (lf 9371810766343270563868) (lf 11208532131) (lf 11208532131)) (node (lf 14832738501) (lf 9150503900445091135552) (lf 14832738501) (lf 14832738501)) (node (lf 8523800663) (lf 138002265882666) (lf 8523800663) (lf 8523800663))) (node (node (lf 614411) (lf 125351036878859) (lf 909835988728627270) (lf 614411)) (node (lf 7449485359) (lf 123157785346106) (lf 7449485359) (lf 7449485359)) (node (lf 12765696388194831515674) (lf 136347495645270) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249018081) (lf 1130531064717836382) (lf 17249018081) (lf 17249018081))) (node (node (lf 3422773267) (lf 1144040757645852683) (lf 3422773267) (lf 3422773267)) (node (lf 12953559197) (lf 17046683754) (lf 12953559197) (lf 12953559197)) (node (lf 9003074085041038983332) (lf 1103509461182251016) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3178801) (lf 8560181037701221892104) (lf 3178801) (lf 3178801))) (node (node (lf 88521223397517) (lf 6040502296) (lf 88521223397517) (lf 88521223397517)) (node (lf 56630687899719) (lf 1026932871938015284) (lf 56630687899719) (lf 56630687899719)) (node (lf 15906480301) (lf 1130512368188047382) (lf 15906480301) (lf 15906480301)) (node (lf 3408225) (lf 7305604288900155785236) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1597587) (lf 1116978478823964700) (lf 7231916398394055458848) (lf 1597587)) (node (lf 1026915284114751620) (lf 1144000075715477532) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893198023) (lf 8412634141893413404744) (lf 13893198023) (lf 13893198023)) (node (lf 141303956185273) (lf 138003206242352) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 6346382602072256233604) (lf 1116994971498381370) (lf 999917877820375110) (lf 6346382602072256233604)) (node (lf 864788446912544912) (lf 112163608428616) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 139653010940110) (lf 139646433312858) (lf 139653010940110) (lf 139653010940110)) (node (lf 3260681) (lf 7305577260705321746440) (lf 3260681) (lf 3260681))) (node (node (lf 46732801155093) (lf 85769020735512) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115557105825) (lf 9150422824656682041388) (lf 106115557105825) (lf 106115557105825)) (node (lf 135805726941351) (lf 1130511268005314572) (lf 135805726941351) (lf 135805726941351)) (node (lf 3277119) (lf 972858892767887372) (lf 3277119) (lf 3277119))) (node (node (lf 2214846487) (lf 139646433312792) (lf 2214846487) (lf 2214846487)) (node (lf 57729259970569) (lf 125351037190196) (lf 57729259970569) (lf 57729259970569)) (node (lf 1144045712428351662) (lf 1130514567479771162) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3285391) (lf 101165002375188) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074084997) (lf 1138772) (lf 1044925280483098660) (lf 11074084997)) (node (lf 90067113590792198824411146) (lf 9372062967922403770396) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123158994157712) (lf 112157300260940) (lf 123158994157712) (lf 123158994157712)) (node (lf 2105595) (lf 138001863180350) (lf 2105595) (lf 2105595))) (node (node (lf 1695889) (lf 5772050443) (lf 1695889) (lf 1695889)) (node (lf 1387172460461703188) (lf 737364) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123710025179297) (lf 16845283370) (lf 123710025179297) (lf 123710025179297)) (node (lf 3277079) (lf 828747002958528520) (lf 3277079) (lf 3277079))) (node (node (lf 18143619768341) (lf 16643981336) (lf 18143619768341) (lf 18143619768341)) (node (lf 97322144410151951708749891) (lf 94564040474668) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 136904835916005) (lf 1103472078591655956) (lf 136904835916005) (lf 136904835916005)) (node (lf 3293511) (lf 828750301761896460) (lf 3293511) (lf 3293511))) (node (node (lf 1318945) (lf 7379472334386467536924) (lf 1318945) (lf 1318945)) (node (lf 128107668906181) (lf 900822186095870010) (lf 128107668906181) (lf 128107668906181)) (node (lf 974899) (lf 1130525562998865952) (lf 974899) (lf 974899)) (node (lf 3219847) (lf 1044953870738718740) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1630343) (lf 837764092583575559) (lf 118760409694250) (lf 1630343)) (node (lf 103915728511141) (lf 13422362676) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232641372183) (lf 125351037190228) (lf 52232641372183) (lf 52232641372183)) (node (lf 69826975227999) (lf 999907976779907142) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 3288473609) (lf 123151745499147) (lf 3288473609) (lf 3288473609)) (node (lf 34638576115755) (lf 15435874394) (lf 34638576115755) (lf 34638576115755)) (node (lf 15369789603) (lf 1130494775062216712) (lf 15369789603) (lf 15369789603)) (node (lf 3244321) (lf 972874285662470152) (lf 3244321) (lf 3244321))) (node (node (lf 102814874558611) (lf 105558753935384) (lf 102814874558611) (lf 102814874558611)) (node (lf 55531042086981) (lf 102260353220660) (lf 55531042086981) (lf 55531042086981)) (node (lf 109412288176133265261412394) (lf 1103509461987557396) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3490133) (lf 8560081960708442816524) (lf 3490133) (lf 3490133))) (node (node (lf 123705863938193) (lf 1035913683047710748) (lf 123705863938193) (lf 123705863938193)) (node (lf 99740291233317385855918090) (lf 102261695660090) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056419) (lf 1130500274633703462) (lf 2056419) (lf 2056419)) (node (lf 85763786211335) (lf 7231862349700968775702) (lf 85763786211335) (lf 85763786211335))))) (node (node (node (node (lf 1138821) (lf 139647037456408) (lf 8560289131788860375062) (lf 1138821)) (node (lf 15235080355) (lf 918820091662532636) (lf 15235080355) (lf 15235080355)) (node (lf 8707854107422429315212) (lf 105559156768832) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2040055) (lf 138004279394346) (lf 2040055) (lf 2040055))) (node (node (lf 1155085) (lf 139647037456436) (lf 122060287705182) (lf 1155085)) (node (lf 4228243495) (lf 139650460008506) (lf 4228243495) (lf 4228243495)) (node (lf 14832738461) (lf 125351439925334) (lf 14832738461) (lf 14832738461)) (node (lf 3195139) (lf 1130534363923857512) (lf 3195139) (lf 3195139))) (node (node (lf 12013707411) (lf 10469212184) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956079) (lf 94563637559340) (lf 69823350956079) (lf 69823350956079)) (node (lf 57731273252903) (lf 1103463281961631756) (lf 57731273252903) (lf 57731273252903)) (node (lf 3375413) (lf 5534689831825006821388) (lf 3375413) (lf 3375413))) (node (node (lf 121506572230797) (lf 123151745499160) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821735768226848774) (lf 5772050484) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7449960527) (lf 1103509462121775126) (lf 7449960527) (lf 7449960527)) (node (lf 3539297) (lf 828750302298767380) (lf 3539297) (lf 3539297)))) (node (node (node (lf 872488965) (lf 11543863340) (lf 1044936279357980704) (lf 872488965)) (node (lf 10847144907794593103878) (lf 85769021210652) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714439) (lf 1117002666804412488) (lf 16040714439) (lf 16040714439)) (node (lf 9445854497302812229816) (lf 1130531061630828592) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 7527046286980775231620) (lf 105562176667712) (lf 1071978771601277022) (lf 7527046286980775231620)) (node (lf 105564995960976) (lf 123158724870216) (lf 105564995960976) (lf 105564995960976)) (node (lf 1144037465621381278) (lf 1035951066711900256) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3244301) (lf 5682272789415183171592) (lf 3244301) (lf 3244301))) (node (node (lf 10470203538) (lf 426008) (lf 10470203538) (lf 10470203538)) (node (lf 869298094524989600) (lf 864785693569187884) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 8781695141208057757862) (lf 999876090942701580) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440961) (lf 5903633720499123699724) (lf 3440961) (lf 3440961))) (node (node (lf 4228112411) (lf 105563585773596) (lf 4228112411) (lf 4228112411)) (node (lf 119310502125765) (lf 1026943867054456884) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449944113) (lf 1130493677161185312) (lf 7449944113) (lf 7449944113)) (node (lf 3457393) (lf 118759605043220) (lf 3457393) (lf 3457393)))) (node (node (node (lf 13221601413) (lf 15033171979) (lf 8560081973902582349860) (lf 13221601413)) (node (lf 1417261) (lf 109962706092076) (lf 1417261) (lf 1417261)) (node (lf 6107619411) (lf 112157300277324) (lf 6107619411) (lf 6107619411)) (node (lf 2105589) (lf 138003608223806) (lf 2105589) (lf 2105589))) (node (node (lf 1302663) (lf 136348502523988) (lf 1302663) (lf 1302663)) (node (lf 12416606359) (lf 868436) (lf 12416606359) (lf 12416606359)) (node (lf 123709890961569) (lf 138003608412254) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195163) (lf 7231844327605877866504) (lf 3195163) (lf 3195163))) (node (node (lf 1261025489527685140) (lf 94564040146968) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 15235326147) (lf 94564040491052) (lf 15235326147) (lf 15235326147)) (node (lf 1117020816129425608) (lf 1103478675661520916) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3162443) (lf 8560027917512914272268) (lf 3162443) (lf 3162443))) (node (node (lf 53328528777233) (lf 774704903854850076) (lf 53328528777233) (lf 53328528777233)) (node (lf 14564270217) (lf 918836585679126586) (lf 14564270217) (lf 14564270217)) (node (lf 811091) (lf 137999715483684) (lf 811091) (lf 811091)) (node (lf 3441021) (lf 7231817313704694988822) (lf 3441021) (lf 3441021)))) (node (node (node (lf 9739988966106397196292) (lf 94567328989228) (lf 891813893100847152) (lf 9739988966106397196292)) (node (lf 103915460010125) (lf 737332) (lf 103915460010125) (lf 103915460010125)) (node (lf 136904298930377) (lf 1117015860944044116) (lf 136904298930377) (lf 136904298930377)) (node (lf 14093884496544902529118) (lf 134704671572042) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11879456909) (lf 9329000538) (lf 11879456909) (lf 11879456909)) (node (lf 11585104751532957909034) (lf 125359358771296) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 57731139018789) (lf 101164197568520) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211559) (lf 891813890416492552) (lf 3211559) (lf 3211559))) (node (node (lf 837755303000948874) (lf 918844280247222296) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 125907840344261) (lf 1116994970222805044) (lf 125907840344261) (lf 125907840344261)) (node (lf 893035) (lf 1103469879702585366) (lf 893035) (lf 893035)) (node (lf 3424599) (lf 1044953870201847820) (lf 3424599) (lf 3424599))) (node (node (lf 1008894837821505680) (lf 7084387479601361141788) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 113263389532298) (lf 1026922976736215098) (lf 113263389532298) (lf 113263389532298)) (node (lf 1728691) (lf 1130514568285077542) (lf 1728691) (lf 1728691)) (node (lf 196619) (lf 972868789043773462) (lf 196619) (lf 196619)))))) (node (node (node (node (node (lf 155653) (lf 102258473893899) (lf 891813891356016662) (lf 155653)) (node (lf 2617548835) (lf 9150422815860589019164) (lf 2617548835) (lf 2617548835)) (node (lf 1495254455082893380) (lf 1144016568390074426) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 958517) (lf 1130531060959739942) (lf 958517) (lf 958517))) (node (node (lf 900799099506311300) (lf 109955995041803) (lf 972886382974910512) (lf 900799099506311300)) (node (lf 1062952877965025420) (lf 16643981364) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 136354476007624) (lf 1144040757645852756) (lf 136354476007624) (lf 136354476007624)) (node (lf 1153061709118619886) (lf 1130534361910591562) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 11879587985) (lf 139647305891930) (lf 11879587985) (lf 11879587985)) (node (lf 137451571470490) (lf 15301689444) (lf 137451571470490) (lf 137451571470490)) (node (lf 128108474425541) (lf 1103490769484300296) (lf 128108474425541) (lf 128108474425541)) (node (lf 3195179) (lf 1071957875511640072) (lf 3195179) (lf 3195179))) (node (node (lf 15944730714125) (lf 6040485912) (lf 15944730714125) (lf 15944730714125)) (node (lf 1026930679425286276) (lf 918844280247222324) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893005) (lf 137998775959574) (lf 893005) (lf 893005)) (node (lf 3473755) (lf 828744804740546580) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1204359) (lf 864776894657298443) (lf 882806692369694746) (lf 1204359)) (node (lf 10773132750418740527108) (lf 9150503880653881835548) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 6375989319) (lf 1144019866924826688) (lf 6375989319) (lf 6375989319)) (node (lf 1693419988264583272) (lf 138001058758704) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 81000833945388945089052676) (lf 102263641817146) (lf 1071984267011932264) (lf 81000833945388945089052676)) (node (lf 16040452263) (lf 12885639232) (lf 16040452263) (lf 16040452263)) (node (lf 69825364451415) (lf 123152416637018) (lf 69825364451415) (lf 69825364451415)) (node (lf 3318163) (lf 972854494452875272) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 918820090991050776) (lf 12013756563) (lf 12013756563)) (node (lf 1581121) (lf 1116987273641361452) (lf 1581121) (lf 1581121)) (node (lf 131407277777095) (lf 1130491476795719692) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522869) (lf 666609713483513868) (lf 3522869) (lf 3522869))) (node (node (lf 8117288054694580748428) (lf 1026943867054456856) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1035937878814244998) (lf 136347495596084) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 69826438324303) (lf 1130494776270176282) (lf 69826438324303) (lf 69826438324303)) (node (lf 3359079) (lf 972867689397911572) (lf 3359079) (lf 3359079)))) (node (node (node (lf 2483134469) (lf 12482723851) (lf 8560172043696106668064) (lf 2483134469)) (node (lf 15503515811) (lf 85769021243420) (lf 15503515811) (lf 15503515811)) (node (lf 13758963857) (lf 109958277054536) (lf 13758963857) (lf 13758963857)) (node (lf 1007723) (lf 16443441336) (lf 1007723) (lf 1007723))) (node (node (lf 647199) (lf 112159246434380) (lf 647199) (lf 647199)) (node (lf 3557187603) (lf 13690896460) (lf 3557187603) (lf 3557187603)) (node (lf 193520556818464) (lf 1117019159479009382) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244303) (lf 828744803935240200) (lf 3244303) (lf 3244303))) (node (node (lf 47830836387863) (lf 688152) (lf 47830836387863) (lf 47830836387863)) (node (lf 9445602263833815416992) (lf 8412616112101741101100) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7047274597) (lf 1103464382010146836) (lf 7047274597) (lf 7047274597)) (node (lf 3359043) (lf 7453160222693544607756) (lf 3359043) (lf 3359043))) (node (node (lf 10805829787) (lf 123155772080156) (lf 10805829787) (lf 10805829787)) (node (lf 13490512009) (lf 136347495776308) (lf 13490512009) (lf 13490512009)) (node (lf 202317388120112) (lf 137999447212064) (lf 202317388120112) (lf 202317388120112)) (node (lf 3408249) (lf 1044916484390240276) (lf 3408249) (lf 3408249)))) (node (node (node (lf 73735) (lf 868363) (lf 8191237165519779430438) (lf 73735)) (node (lf 26941055082509) (lf 125355869110316) (lf 26941055082509) (lf 26941055082509)) (node (lf 1531287650685304852) (lf 9150611993433217990732) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2007261) (lf 134704671522884) (lf 2007261) (lf 2007261))) (node (node (lf 1695919) (lf 6040502283) (lf 1695919) (lf 1695919)) (node (lf 135252279705766) (lf 15301640278) (lf 135252279705766) (lf 135252279705766)) (node (lf 9445746397716005191840) (lf 1103464381204840456) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375389) (lf 828752500516749320) (lf 3375389) (lf 3375389))) (node (node (lf 50031738740763) (lf 125351036878872) (lf 50031738740763) (lf 50031738740763)) (node (lf 15235375299) (lf 1035922479141044268) (lf 15235375299) (lf 15235375299)) (node (lf 61030211084363) (lf 137998641905684) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375437) (lf 118756651384844) (lf 3375437) (lf 3375437))) (node (node (lf 87046200935750735069642768) (lf 9371720694350722990108) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 50033081294923) (lf 1144016568389894202) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056437) (lf 1130512369127571492) (lf 2056437) (lf 2056437)) (node (lf 3383707) (lf 720658407912374294) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 286731) (lf 5637341195) (lf 118757322637334) (lf 286731)) (node (lf 6644097059) (lf 864776896402423836) (lf 6644097059) (lf 6644097059)) (node (lf 15906480331) (lf 8412634137495366893632) (lf 15906480331) (lf 15906480331)) (node (lf 8121147495) (lf 16844832810) (lf 8121147495) (lf 8121147495))) (node (node (lf 106507) (lf 9060401204) (lf 118760410644548) (lf 106507)) (node (lf 3288719403) (lf 112162668904506) (lf 3288719403) (lf 3288719403)) (node (lf 12765696389844703002698) (lf 125351037190230) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 17249067257) (lf 134706148081774) (lf 17249067257) (lf 17249067257))) (node (node (lf 1543675923) (lf 1144037459110920203) (lf 1543675923) (lf 1543675923)) (node (lf 12685107373) (lf 136354877866086) (lf 12685107373) (lf 12685107373)) (node (lf 9003074085041039229092) (lf 138003205914632) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440941) (lf 8191237149027105013768) (lf 3440941) (lf 3440941))) (node (node (lf 1279038238836817932) (lf 7114227736) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 47833655337027) (lf 1117002666804314164) (lf 47833655337027) (lf 47833655337027)) (node (lf 7315497005) (lf 137998776123414) (lf 7315497005) (lf 7315497005)) (node (lf 3318163) (lf 8191029990041315360788) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335435) (lf 85767946993675) (lf 972867690203217952) (lf 1335435)) (node (lf 125355869642914) (lf 1035913683047972892) (lf 125355869642914) (lf 125355869642914)) (node (lf 1695943) (lf 1035933474525855808) (lf 1695943) (lf 1695943)) (node (lf 136905775456473) (lf 1130514568956166192) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 95118293049477) (lf 102261695397899) (lf 972886384317087812) (lf 95118293049477)) (node (lf 11215908654132681342992) (lf 12885770304) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 105785658223678075989245982) (lf 126450951569498) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3178761) (lf 6124985639985762959368) (lf 3178761) (lf 3178761))) (node (node (lf 29139004465171) (lf 1008892084880637976) (lf 29139004465171) (lf 29139004465171)) (node (lf 175926222913568) (lf 837764094462738476) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407143526567) (lf 1130500272888872972) (lf 131407143526567) (lf 131407143526567)) (node (lf 3473723) (lf 7231790286609372577804) (lf 3473723) (lf 3473723))) (node (node (lf 8117414157133615890572) (lf 125351439925272) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 57729259987013) (lf 126450683002932) (lf 57729259987013) (lf 57729259987013)) (node (lf 139654017630382) (lf 137999044558874) (lf 139654017630382) (lf 139654017630382)) (node (lf 3457387) (lf 828759098391920660) (lf 3457387) (lf 3457387)))) (node (node (node (lf 4630814725) (lf 13690830859) (lf 8781695102167609573408) (lf 4630814725)) (node (lf 58827831877675) (lf 1026906484061798428) (lf 58827831877675) (lf 58827831877675)) (node (lf 113263389507728) (lf 9150611991234194735176) (lf 113263389507728) (lf 113263389507728)) (node (lf 2056379) (lf 134705745166440) (lf 2056379) (lf 2056379))) (node (node (lf 1187975) (lf 1117004867103031372) (lf 1187975) (lf 1187975)) (node (lf 12550824099) (lf 136353133035596) (lf 12550824099) (lf 12550824099)) (node (lf 15101321437) (lf 137998105485324) (lf 15101321437) (lf 15101321437)) (node (lf 3162391) (lf 972859992011096072) (lf 3162391) (lf 3162391))) (node (node (lf 10256777031044682629126) (lf 15301640216) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5033746499) (lf 918828889097732140) (lf 5033746499) (lf 5033746499)) (node (lf 8121032805) (lf 1103469879568367636) (lf 8121032805) (lf 8121032805)) (node (lf 3211591) (lf 693631311247785996) (lf 3211591) (lf 3211591))) (node (node (lf 14966579355) (lf 139648446742556) (lf 14966579355) (lf 14966579355)) (node (lf 14564270277) (lf 864793390150582330) (lf 14564270277) (lf 14564270277)) (node (lf 1007735) (lf 118757994176544) (lf 1007735) (lf 1007735)) (node (lf 3506553) (lf 972886381095862292) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1122439) (lf 17046757502) (lf 101166881308714) (lf 1122439)) (node (lf 11068532859376786292748) (lf 139649520484396) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 52232641470487) (lf 125351037157460) (lf 52232641470487) (lf 52232641470487)) (node (lf 1810621) (lf 1130514570432561222) (lf 1810621) (lf 1810621))) (node (node (lf 2214731789) (lf 136348502523990) (lf 2214731789) (lf 2214731789)) (node (lf 16711688377) (lf 17046683734) (lf 16711688377) (lf 16711688377)) (node (lf 7181492323) (lf 1130491476527284232) (lf 7181492323) (lf 7181492323)) (node (lf 3522845) (lf 118756382949384) (lf 3522845) (lf 3522845))) (node (node (lf 85232590957989897410068490) (lf 139646432870424) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 46734412161093) (lf 1026915280154820652) (lf 46734412161093) (lf 46734412161093)) (node (lf 58830516477995) (lf 134704671129620) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391829) (lf 828759097855049740) (lf 3391829) (lf 3391829))) (node (node (lf 123705863954589) (lf 85767947190300) (lf 123705863954589) (lf 123705863954589)) (node (lf 58829979607107) (lf 1008908577555562554) (lf 58829979607107) (lf 58829979607107)) (node (lf 2023651) (lf 1103509463061299236) (lf 2023651) (lf 2023651)) (node (lf 3506559) (lf 8191075027137100775446) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 548899) (lf 126452897726488) (lf 972886381230080022) (lf 548899)) (node (lf 12013838499) (lf 900805693153017884) (lf 12013838499) (lf 12013838499)) (node (lf 15906480325) (lf 105558888316992) (lf 15906480325) (lf 15906480325)) (node (lf 7986798679) (lf 16846094378) (lf 7986798679) (lf 7986798679))) (node (node (lf 1155211) (lf 126452897726516) (lf 118760544862278) (lf 1155211)) (node (lf 3154468903) (lf 125356808634426) (lf 3154468903) (lf 3154468903)) (node (lf 104576584825607806998102042) (lf 139646433181782) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 17249018049) (lf 1071978764957499486) (lf 17249018049) (lf 17249018049))) (node (node (lf 5570256915) (lf 136348770959466) (lf 5570256915) (lf 5570256915)) (node (lf 12684992669) (lf 139654620758136) (lf 12684992669) (lf 12684992669)) (node (lf 1892455) (lf 1130531058946473992) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 999917873659625480) (lf 3211569) (lf 3211569))) (node (node (lf 86322065875085) (lf 123151745466392) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687883331) (lf 1035940071326974004) (lf 56630687883331) (lf 56630687883331)) (node (lf 1957999) (lf 1130514567211335702) (lf 1957999) (lf 1957999)) (node (lf 3440993) (lf 972862191839690772) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1597603) (lf 1144000075715018763) (lf 972874287273082912) (lf 1597603)) (node (lf 125355869642884) (lf 85767947468828) (lf 125355869642884) (lf 125355869642884)) (node (lf 14966972619) (lf 9150503904843137646664) (lf 14966972619) (lf 14966972619)) (node (lf 136904835801273) (lf 999895882152001584) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 7526974222789667537028) (lf 1144016568994218042) (lf 1044953874094161990) (lf 7526974222789667537028)) (node (lf 105564995961004) (lf 13422461000) (lf 105564995961004) (lf 105564995961004)) (node (lf 123160269275294) (lf 8486529217773582450784) (lf 123160269275294) (lf 123160269275294)) (node (lf 3293449) (lf 972858892499451912) (lf 3293449) (lf 3293449))) (node (node (lf 46732801187861) (lf 1116978477548142616) (lf 46732801187861) (lf 46732801187861)) (node (lf 106115288670369) (lf 9371783753541599313964) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143297191) (lf 1130512367516958732) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309887) (lf 8191020978444014092300) (lf 3309887) (lf 3309887))) (node (node (lf 4228128799) (lf 94568469331996) (lf 4228128799) (lf 4228128799)) (node (lf 1477237857281687620) (lf 126450683035700) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1144045712428351662) (lf 1130525562596212762) (lf 1144045712428351662) (lf 1144045712428351662)) (node (lf 3375473) (lf 882806691967041556) (lf 3375473) (lf 3375473)))) (node (node (node (lf 13221568645) (lf 1106006) (lf 828759099465662500) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 11543150636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 1117004865827668044) (lf 1728595) (lf 1728595)) (node (lf 2056429) (lf 138001997414462) (lf 2056429) (lf 2056429))) (node (node (lf 1302667) (lf 6040485899) (lf 1302667) (lf 1302667)) (node (lf 11363716796102272647188) (lf 15033172052) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 17248821471) (lf 138000521404464) (lf 17248821471) (lf 17248821471)) (node (lf 3293463) (lf 7453178234893030866952) (lf 3293463) (lf 3293463))) (node (node (lf 13745439023113) (lf 17046683672) (lf 13745439023113) (lf 13745439023113)) (node (lf 13356277955) (lf 94565114216492) (lf 13356277955) (lf 13356277955)) (node (lf 128108608659657) (lf 1103473178103300116) (lf 128108608659657) (lf 128108608659657)) (node (lf 3342663) (lf 972865489837752332) (lf 3342663) (lf 3342663))) (node (node (lf 53328528793629) (lf 7527046286976412385308) (lf 53328528793629) (lf 53328528793629)) (node (lf 119310502109321) (lf 918836584202731578) (lf 119310502109321) (lf 119310502109321)) (node (lf 1007715) (lf 1103509462792863776) (lf 1007715) (lf 1007715)) (node (lf 3375485) (lf 1071975468502990868) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1122313) (lf 864785690750451723) (lf 118760543928362) (lf 1122313)) (node (lf 97318390243469) (lf 13690830900) (lf 97318390243469) (lf 97318390243469)) (node (lf 65427317907479) (lf 7114276948) (lf 65427317907479) (lf 65427317907479)) (node (lf 69826975227967) (lf 1130525565549002822) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 3288604689) (lf 125351037190155) (lf 3288604689) (lf 3288604689)) (node (lf 34638576115739) (lf 868442) (lf 34638576115739) (lf 34638576115739)) (node (lf 15504007363) (lf 137997836435464) (lf 15504007363) (lf 15504007363)) (node (lf 3277089) (lf 8560081958509419560968) (lf 3277089) (lf 3277089))) (node (node (lf 6862900449933387776138) (lf 105558888153112) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 97926681079912863791333380) (lf 102260621656116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 109412288167125515646877738) (lf 1130531059751780372) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3539285) (lf 882806691430170636) (lf 3539285) (lf 3539285))) (node (node (lf 123708011454621) (lf 85769020932124) (lf 123708011454621) (lf 123708011454621)) (node (lf 99740291233317385788735498) (lf 1116994970223067194) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056371) (lf 137999849865254) (lf 2056371) (lf 2056371)) (node (lf 85770966892568) (lf 972867689532129302) (lf 85770966892568) (lf 85770966892568))))) (node (node (node (node (lf 1204357) (lf 10469212171) (lf 828750302701420570) (lf 1204357)) (node (lf 1017911383462019235) (lf 918820091930968092) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1695823) (lf 1008911876090445888) (lf 1695823) (lf 1695823)) (node (lf 17114783975) (lf 138004682096682) (lf 17114783975) (lf 17114783975))) (node (node (lf 42333143965709) (lf 139646432870411) (lf 127557845844072) (lf 42333143965709)) (node (lf 7449468967) (lf 109964048269376) (lf 7449468967) (lf 7449468967)) (node (lf 1826911) (lf 1117018059967332438) (lf 1826911) (lf 1826911)) (node (lf 3227907) (lf 5460866824533992112136) (lf 3227907) (lf 3227907))) (node (node (lf 14161191059) (lf 774704900767711256) (lf 14161191059) (lf 14161191059)) (node (lf 11732417495893935505438) (lf 94563771777068) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 56631493189671) (lf 666609718919331852) (lf 56631493189671) (lf 56631493189671)) (node (lf 3391797) (lf 5682263784414951669772) (lf 3391797) (lf 3391797))) (node (node (lf 88521223348365) (lf 125351037190168) (lf 88521223348365) (lf 88521223348365)) (node (lf 98531217821735768159698950) (lf 6040485940) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8523735143) (lf 1130531059885998102) (lf 8523735143) (lf 8523735143)) (node (lf 3391845) (lf 7231844334202947633172) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1409359877) (lf 1105972) (lf 1071957877122252832) (lf 1409359877)) (node (lf 1324114368157466630) (lf 1116978477548617756) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 16040845519) (lf 1026930672914841672) (lf 16040845519) (lf 16040845519)) (node (lf 9187586568371679461560) (lf 1130534360165761072) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 253969) (lf 105558888153099) (lf 253969) (lf 253969)) (node (lf 105564995944592) (lf 125357748158536) (lf 105564995944592) (lf 105564995944592)) (node (lf 139652943691934) (lf 9371981940512506298464) (lf 139652943691934) (lf 139652943691934)) (node (lf 3260685) (lf 5903633718300100444168) (lf 3260685) (lf 3260685))) (node (node (lf 10000416900) (lf 12482723864) (lf 10000416900) (lf 10000416900)) (node (lf 1153027620096901296) (lf 9150449846254446313516) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 9076843046387410583718) (lf 1130525561656688652) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473729) (lf 6124994649384040972300) (lf 3473729) (lf 3473729))) (node (node (lf 6375596059) (lf 109961632350236) (lf 6375596059) (lf 6375596059)) (node (lf 128106595147973) (lf 1035953265466703924) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315726385) (lf 1130494776672829472) (lf 7315726385) (lf 7315726385)) (node (lf 3482023) (lf 999900282278887444) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 15301927012) (lf 972885282657959972) (lf 11074183301)) (node (lf 26941055131685) (lf 11543412780) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107586627) (lf 1008918473160212556) (lf 6107586627) (lf 6107586627)) (node (lf 2105581) (lf 134705744511038) (lf 2105581) (lf 2105581))) (node (node (lf 1433735) (lf 136347495596043) (lf 1433735) (lf 1433735)) (node (lf 12416508055) (lf 16643981396) (lf 12416508055) (lf 12416508055)) (node (lf 15101304993) (lf 138004682154094) (lf 15101304993) (lf 15101304993)) (node (lf 3244315) (lf 7305631303900850290696) (lf 3244315) (lf 3244315))) (node (node (lf 1269787) (lf 94565113888792) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 94565114232876) (lf 13624729795) (lf 13624729795)) (node (lf 136355080093924) (lf 792714906532446228) (lf 136355080093924) (lf 136355080093924)) (node (lf 3195211) (lf 101164465340428) (lf 3195211) (lf 3195211))) (node (node (lf 53330676293661) (lf 8412490002516081475612) (lf 53330676293661) (lf 53330676293661)) (node (lf 15638012041) (lf 102260353433658) (lf 15638012041) (lf 15638012041)) (node (lf 811059) (lf 1130500274499485732) (lf 811059) (lf 811059)) (node (lf 3473789) (lf 6051252714582900473878) (lf 3473789) (lf 3473789)))) (node (node (node (lf 79791760533807327459983364) (lf 1116987273641295879) (lf 118759605272624) (lf 79791760533807327459983364)) (node (lf 130303739076749) (lf 15033172020) (lf 130303739076749) (lf 130303739076749)) (node (lf 15034163400) (lf 1035953265466703956) (lf 15034163400) (lf 15034163400)) (node (lf 14093884496544902529086) (lf 138003206455370) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1187981) (lf 136347495645195) (lf 1187981) (lf 1187981)) (node (lf 11585104751532957909018) (lf 126458870415456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 59930162274341) (lf 138001058430984) (lf 59930162274341) (lf 59930162274341)) (node (lf 3227943) (lf 909828288926007304) (lf 3227943) (lf 3227943))) (node (node (lf 837756402512576650) (lf 109957203165208) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 125907571875973) (lf 105558753935412) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315742821) (lf 1130491477466808342) (lf 7315742821) (lf 7315742821)) (node (lf 3490135) (lf 5903633724897170210836) (lf 3490135) (lf 3490135))) (node (node (lf 1008911880453079196) (lf 7527109337371195686940) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 112163810721930) (lf 9150611983537613340730) (lf 112163810721930) (lf 112163810721930)) (node (lf 9224480056518695862450) (lf 134704671277094) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1138712) (lf 8191102048734865047574) (lf 1138712) (lf 1138712)))))) (node (node (node (node (node (lf 286725) (lf 105557411430411) (lf 118759605059606) (lf 286725)) (node (lf 2885984291) (lf 7379562406379015110684) (lf 2885984291) (lf 2885984291)) (node (lf 1495254455082893324) (lf 9372062984415078187066) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 2040053) (lf 1130534359494672422) (lf 2040053) (lf 2040053))) (node (node (lf 900799099506311300) (lf 112155286732811) (lf 8560181059691454447664) (lf 900799099506311300)) (node (lf 1062952877763625100) (lf 17046683700) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 52232909905995) (lf 136347495776340) (lf 52232909905995) (lf 52232909905995)) (node (lf 1153061709118619870) (lf 134705074339934) (lf 1153061709118619870) (lf 1153061709118619870))) (node (node (lf 1319057) (lf 123152416636939) (lf 1319057) (lf 1319057)) (node (lf 1126003273486450842) (lf 136354743648356) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 128108474425509) (lf 1130512367248523272) (lf 128108474425509) (lf 128108474425509)) (node (lf 3244331) (lf 118756383113224) (lf 3244331) (lf 3244331))) (node (node (lf 18143888187405) (lf 123151745450008) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026932878448541828) (lf 109956934729780) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 892973) (lf 1130500273559961622) (lf 892973) (lf 892973)) (node (lf 3490139) (lf 7231799298206673846292) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335431) (lf 85770967351324) (lf 891813891624452122) (lf 1335431)) (node (lf 125905692565667) (lf 85767679016988) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731143) (lf 8486511185782886891584) (lf 7449731143) (lf 7449731143)) (node (lf 1693419988264583272) (lf 138000520953904) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 81000834017446539126980612) (lf 102260621656075) (lf 999906875724562494) (lf 81000834017446539126980612)) (node (lf 130853696299174) (lf 123158187999296) (lf 130853696299174) (lf 130853696299174)) (node (lf 69825364451407) (lf 1035953265466703962) (lf 69825364451407) (lf 69825364451407)) (node (lf 3482023) (lf 8559919828922833928200) (lf 3482023) (lf 3482023))) (node (node (lf 14161240211) (lf 85767544340504) (lf 14161240211) (lf 14161240211)) (node (lf 35738356162593) (lf 1144008871808237612) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407277777063) (lf 1130493675819008012) (lf 131407277777063) (lf 131407277777063)) (node (lf 3359035) (lf 6493920523659648335884) (lf 3359035) (lf 3359035))) (node (node (lf 8117414157133615939732) (lf 1035951066443415576) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1035941177416278150) (lf 139646433132596) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 140203773452495) (lf 137999044395034) (lf 140203773452495) (lf 140203773452495)) (node (lf 3359083) (lf 7305658332095684329492) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630618117) (lf 12483387450) (lf 972886381901168672) (lf 4630618117)) (node (lf 15503581351) (lf 1144000075715526684) (lf 15503581351) (lf 15503581351)) (node (lf 15101173905) (lf 1117002666804461640) (lf 15101173905) (lf 15101173905)) (node (lf 1007707) (lf 14497022075) (lf 1007707) (lf 1007707))) (node (node (lf 647215) (lf 112156226453515) (lf 647215) (lf 647215)) (node (lf 1532083) (lf 13690945612) (lf 1532083) (lf 1532083)) (node (lf 193520556818464) (lf 9372063008604333998182) (lf 193520556818464) (lf 193520556818464)) (node (lf 3260687) (lf 7231799291609604079624) (lf 3260687) (lf 3260687))) (node (node (lf 10256524826167014998022) (lf 704536) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1597507) (lf 900814490588217388) (lf 1597507) (lf 1597507)) (node (lf 66527500755045) (lf 1130485979774369812) (lf 66527500755045) (lf 66527500755045)) (node (lf 3178821) (lf 972859992279531532) (lf 3178821) (lf 3178821))) (node (node (lf 10805829783) (lf 125354795368476) (lf 10805829783) (lf 10805829783)) (node (lf 128107668906183) (lf 139646433312820) (lf 128107668906183) (lf 128107668906183)) (node (lf 974965) (lf 1130511269347491872) (lf 974965) (lf 974965)) (node (lf 3424633) (lf 972885281584218132) (lf 3424633) (lf 3424633)))) (node (node (node (lf 188423) (lf 1138794) (lf 972886382303821862) (lf 188423)) (node (lf 59926672416781) (lf 126455380754476) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308434414017740820) (lf 1035940071595622476) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007229) (lf 1130525565414785092) (lf 2007229) (lf 2007229))) (node (node (lf 7600842271574581133446) (lf 123151745466379) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135252279705750) (lf 15435874390) (lf 135252279705750) (lf 135252279705750)) (node (lf 1859683) (lf 1130485978969063432) (lf 1859683) (lf 1859683)) (node (lf 3391773) (lf 972867688592605192) (lf 3391773) (lf 3391773))) (node (node (lf 85231410240267290920763402) (lf 126450682724376) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8338874188302428700867) (lf 94565114265644) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930564976683) (lf 1103489670777962516) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457357) (lf 999876089398771724) (lf 3457357) (lf 3457357))) (node (node (lf 87046201075363972919820304) (lf 864776894657495068) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 50032947060803) (lf 102260621885498) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007267) (lf 1130514568150859812) (lf 2007267) (lf 2007267)) (node (lf 3408255) (lf 7231844335302459260950) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 548875) (lf 9060401176) (lf 972885281718435862) (lf 548875)) (node (lf 3422904355) (lf 8486367050803601473564) (lf 3422904355) (lf 3422904355)) (node (lf 13758980237) (lf 8486421113790339317824) (lf 13758980237) (lf 13758980237)) (node (lf 8121147479) (lf 138001863180330) (lf 8121147479) (lf 8121147479))) (node (node (lf 221195) (lf 5771788299) (lf 999906881764573252) (lf 221195)) (node (lf 3288719399) (lf 12482936890) (lf 3288719399) (lf 3288719399)) (node (lf 12765696389844703002650) (lf 126450683035734) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 17249067233) (lf 138004682965102) (lf 17249067233) (lf 17249067233))) (node (node (lf 1812111379) (lf 125351439925259) (lf 1812111379) (lf 1812111379)) (node (lf 12685107357) (lf 139653412798566) (lf 12685107357) (lf 12685107357)) (node (lf 9003056068993060733092) (lf 999873891919446024) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457325) (lf 8560172030501967134728) (lf 3457325) (lf 3457325))) (node (node (lf 1279039888305586188) (lf 136347495596056) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 47834058006599) (lf 112155958018100) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906676941) (lf 1103489670912180246) (lf 15906676941) (lf 15906676941)) (node (lf 3342687) (lf 8559964871516177481748) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1597579) (lf 85769020735499) (lf 7231871362397781671968) (lf 1597579)) (node (lf 1026915284114751620) (lf 85769021194268) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1827023) (lf 1144019866924957760) (lf 1827023) (lf 1827023)) (node (lf 136905775456441) (lf 134704671359024) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 112711552835717) (lf 102263910383674) (lf 1044953873959944260) (lf 112711552835717)) (node (lf 106114751783085) (lf 136352327729216) (lf 106114751783085) (lf 106114751783085)) (node (lf 140202833862863) (lf 1144040757645852762) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211529) (lf 828743704423596040) (lf 3211529) (lf 3211529))) (node (node (lf 29139004497941) (lf 1026906483658555416) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115557171377) (lf 837764094731173932) (lf 106115557171377) (lf 106115557171377)) (node (lf 127008828350631) (lf 134702523580428) (lf 127008828350631) (lf 127008828350631)) (node (lf 3522875) (lf 7305577262904345001996) (lf 3522875) (lf 3522875))) (node (node (lf 1302559) (lf 1144039658134208536) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 136347495612468) (lf 40136939708425) (lf 40136939708425)) (node (lf 131407076245678) (lf 1130511268944838682) (lf 131407076245678) (lf 131407076245678)) (node (lf 3506539) (lf 7305703368091958116372) (lf 3506539) (lf 3506539)))) (node (node (node (lf 9463472261) (lf 1106004) (lf 101166075953188) (lf 9463472261)) (node (lf 58827831894059) (lf 1035913683316555804) (lf 58827831894059) (lf 58827831894059)) (node (lf 123159128408208) (lf 1026932871938080844) (lf 123159128408208) (lf 123159128408208)) (node (lf 1007725) (lf 130854232694894) (lf 1007725) (lf 1007725))) (node (node (lf 1302673) (lf 1144026463994478603) (lf 1302673) (lf 1302673)) (node (lf 12550824083) (lf 139651667968076) (lf 12550824083) (lf 12550824083)) (node (lf 123710025212065) (lf 137999716098084) (lf 123710025212065) (lf 123710025212065)) (node (lf 3211543) (lf 8191029983444245594120) (lf 3211543) (lf 3211543))) (node (node (lf 10671546515) (lf 15435874328) (lf 10671546515) (lf 10671546515)) (node (lf 5570650179) (lf 9150503889449974857772) (lf 5570650179) (lf 5570650179)) (node (lf 7047258185) (lf 720657312494387220) (lf 7047258185) (lf 7047258185)) (node (lf 3227975) (lf 828747003226963980) (lf 3227975) (lf 3227975))) (node (node (lf 14966579351) (lf 774704901304713244) (lf 14966579351) (lf 14966579351)) (node (lf 15638012101) (lf 9150449853951027707962) (lf 15638012101) (lf 15638012101)) (node (lf 974947) (lf 134704671227936) (lf 974947) (lf 974947)) (node (lf 3539321) (lf 8191246162823429537812) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1237127) (lf 17046683659) (lf 118759067353130) (lf 1237127)) (node (lf 11068532857727317475340) (lf 12482723892) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 47834326425623) (lf 126450683002964) (lf 47834326425623) (lf 47834326425623)) (node (lf 9445858999802391134396) (lf 134704671539270) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 3288473613) (lf 139647037456470) (lf 3288473613) (lf 3288473613)) (node (lf 16644571321) (lf 15033172058) (lf 16644571321) (lf 16644571321)) (node (lf 15504023779) (lf 1103472077786349576) (lf 15504023779) (lf 15504023779)) (node (lf 3178785) (lf 1044909887320309768) (lf 3178785) (lf 3178785))) (node (node (lf 87421711769747) (lf 102261695397912) (lf 87421711769747) (lf 87421711769747)) (node (lf 55530505183301) (lf 1116987273641803820) (lf 55530505183301) (lf 55530505183301)) (node (lf 109412288176133265261609034) (lf 118757188919316) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424597) (lf 7231916387398939181068) (lf 3424597) (lf 3424597))) (node (node (lf 123708011454623) (lf 1008892084880834588) (lf 123708011454623) (lf 123708011454623)) (node (lf 99739700883462732043010058) (lf 1026922976333479994) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023635) (lf 1130534359360454692) (lf 2023635) (lf 2023635)) (node (lf 3539327) (lf 8560009908611962896406) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136348502523928) (lf 999917874599149590) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 900805693421453340) (lf 15235063971) (lf 15235063971)) (node (lf 13758931085) (lf 105559156752448) (lf 13758931085) (lf 13758931085)) (node (lf 17114800375) (lf 138003608223786) (lf 17114800375) (lf 17114800375))) (node (node (lf 1269899) (lf 136348502523956) (lf 999907981276201030) (lf 1269899)) (node (lf 4228243499) (lf 12483117114) (lf 4228243499) (lf 4228243499)) (node (lf 15101305037) (lf 1026943867054456918) (lf 15101305037) (lf 15101305037)) (node (lf 17248821441) (lf 1130534363252768862) (lf 17248821441) (lf 17248821441))) (node (node (lf 10134659219) (lf 139647305891946) (lf 10134659219) (lf 10134659219)) (node (lf 35738356244527) (lf 900814488306352172) (lf 35738356244527) (lf 35738356244527)) (node (lf 61029942616135) (lf 1130534357481406472) (lf 61029942616135) (lf 61029942616135)) (node (lf 3260721) (lf 1044953869933412360) (lf 3260721) (lf 3260721))) (node (node (lf 103914386186389) (lf 125351037157400) (lf 103914386186389) (lf 103914386186389)) (node (lf 98530627489893313900199942) (lf 112157300195380) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449960551) (lf 134704671146006) (lf 7449960551) (lf 7449960551)) (node (lf 3490145) (lf 8191048004439824875540) (lf 3490145) (lf 3490145)))) (node (node (node (lf 7158066364012550996100) (lf 11543830572) (lf 882806692772347936) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1026906483659030556) (lf 1368103) (lf 1368103)) (node (lf 16040714443) (lf 109957203263560) (lf 16040714443) (lf 16040714443)) (node (lf 9445854497302812360920) (lf 1130525564072607792) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 7527046280383705464964) (lf 1144016569262653498) (lf 8781695123058330501190) (lf 7527046280383705464964)) (node (lf 97318457409680) (lf 13422477384) (lf 97318457409680) (lf 97318457409680)) (node (lf 139653010940062) (lf 1026943867457142880) (lf 139653010940062) (lf 139653010940062)) (node (lf 3178765) (lf 8191020976244990836744) (lf 3178765) (lf 3178765))) (node (node (lf 85771907383428) (lf 1144000075715018776) (lf 85771907383428) (lf 85771907383428)) (node (lf 141300197695665) (lf 7527136367765052981292) (lf 141300197695665) (lf 141300197695665)) (node (lf 9076870068535266394310) (lf 1130514566540247052) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3350935) (lf 8559955859918876213260) (lf 3350935) (lf 3350935))) (node (node (lf 6375612447) (lf 10469408796) (lf 6375612447) (lf 6375612447)) (node (lf 1477237857281687560) (lf 7114276916) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7449976937) (lf 1130534358689366042) (lf 7449976937) (lf 7449976937)) (node (lf 3408241) (lf 891813891221798932) (lf 3408241) (lf 3408241)))) (node (node (node (lf 10000375941) (lf 1138774) (lf 7231916400593078714404) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 102266124582956) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5839167571) (lf 1144026463994544204) (lf 5839167571) (lf 5839167571)) (node (lf 2056413) (lf 138002265882686) (lf 2056413) (lf 2056413))) (node (node (lf 1433739) (lf 126452897726548) (lf 1433739) (lf 1433739)) (node (lf 1387172460461588500) (lf 15301640276) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101321377) (lf 16443179131) (lf 15101321377) (lf 15101321377)) (node (lf 3326231) (lf 6125039683181291503624) (lf 3326231) (lf 3326231))) (node (node (lf 18143619768329) (lf 94561490010136) (lf 18143619768329) (lf 18143619768329)) (node (lf 13624713411) (lf 1116987273641623596) (lf 13624713411) (lf 13624713411)) (node (lf 136904835915977) (lf 1130494775867523092) (lf 136904835915977) (lf 136904835915977)) (node (lf 3408201) (lf 828752500785184780) (lf 3408201) (lf 3408201))) (node (node (lf 35736342732825) (lf 774704903452196892) (lf 35736342732825) (lf 35736342732825)) (node (lf 128106595131529) (lf 918836584336949306) (lf 128106595131529) (lf 128106595131529)) (node (lf 1007699) (lf 1130534359092019232) (lf 1007699) (lf 1007699)) (node (lf 3391869) (lf 5903651740395191353366) (lf 3391869) (lf 3391869)))) (node (node (node (lf 40133852209157) (lf 94567060389932) (lf 127557845188650) (lf 40133852209157)) (node (lf 130304007577765) (lf 688180) (lf 130304007577765) (lf 130304007577765)) (node (lf 12618104422856248672326) (lf 136347495645268) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 69826975096895) (lf 1103509465343000646) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 9731940489) (lf 7114276871) (lf 9731940489) (lf 9731940489)) (node (lf 34638576050203) (lf 16643981402) (lf 34638576050203) (lf 34638576050203)) (node (lf 1035953273856082082) (lf 1130500272620437512) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195173) (lf 101164197068808) (lf 3195173) (lf 3195173))) (node (node (lf 711654513434574986) (lf 105559156588568) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125907571876035) (lf 1035930175722176564) (lf 125907571876035) (lf 125907571876035)) (node (lf 109412288176132714901618730) (lf 1130534358286712852) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3359063) (lf 891813890684928012) (lf 3359063) (lf 3359063))) (node (node (lf 123708011454609) (lf 1116978477548339228) (lf 123708011454609) (lf 123708011454609)) (node (lf 927853687049044106) (lf 1144016568389943354) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859795) (lf 1130511269750145062) (lf 1859795) (lf 1859795)) (node (lf 85763786211339) (lf 8191093041535610290198) (lf 85763786211339) (lf 85763786211339))))) (node (node (node (node (lf 1335429) (lf 85770967089180) (lf 720660606935629850) (lf 1335429)) (node (lf 1351717) (lf 8412634117704157593628) (lf 1351717) (lf 1351717)) (node (lf 5302214727) (lf 1026926274868363328) (lf 5302214727) (lf 5302214727)) (node (lf 2089207) (lf 101166881873968) (lf 2089207) (lf 2089207))) (node (node (lf 42333143932933) (lf 864793387331960843) (lf 130856380727406) (lf 42333143932933)) (node (lf 7449600047) (lf 112163071557696) (lf 7449600047) (lf 7449600047)) (node (lf 53332690034775) (lf 1144039658134208598) (lf 53332690034775) (lf 53332690034775)) (node (lf 3252619) (lf 5534653800828964536328) (lf 3252619) (lf 3252619))) (node (node (lf 10403111059) (lf 85765396856856) (lf 10403111059) (lf 10403111059)) (node (lf 96114251527134608856825886) (lf 94564040212524) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 61029808136231) (lf 1130484879725854732) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424565) (lf 5903624713299868942348) (lf 3424565) (lf 3424565))) (node (node (lf 103914654638229) (lf 7114276888) (lf 103914654638229) (lf 103914654638229)) (node (lf 127007486189767) (lf 125351037141044) (lf 127007486189767) (lf 127007486189767)) (node (lf 8523735119) (lf 1130534358420930582) (lf 8523735119) (lf 8523735119)) (node (lf 3424613) (lf 7305631310497920057364) (lf 3424613) (lf 3424613)))) (node (node (node (lf 2483101701) (lf 425995) (lf 118757993725984) (lf 2483101701)) (node (lf 1324114368627269638) (lf 1008892084881145884) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 13893214409) (lf 109958277021768) (lf 13893214409) (lf 13893214409)) (node (lf 9445854496202495295672) (lf 16845832254) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 385041) (lf 105559156588555) (lf 385041) (lf 385041)) (node (lf 1466419) (lf 13422641224) (lf 1466419) (lf 1466419)) (node (lf 1843297) (lf 9371981942711529554020) (lf 1843297) (lf 1843297)) (node (lf 3293453) (lf 6051207670890045292552) (lf 3293453) (lf 3293453))) (node (node (lf 85771907383428) (lf 12885426200) (lf 85771907383428) (lf 85771907383428)) (node (lf 1153027620096901280) (lf 9371810775139363586092) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 9076870068535266164902) (lf 1103509461450686476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3506497) (lf 675616912738271244) (lf 3506497) (lf 3506497))) (node (node (lf 4228112407) (lf 112160655638556) (lf 4228112407) (lf 4228112407)) (node (lf 110514274869385) (lf 1117018059967332404) (lf 110514274869385) (lf 110514274869385)) (node (lf 202317522370664) (lf 137999447048224) (lf 202317522370664) (lf 202317522370664)) (node (lf 3359091) (lf 1071957876316946452) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221666949) (lf 15436144742) (lf 972886382169604132) (lf 13221666949)) (node (lf 26941055131661) (lf 11543429164) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107586579) (lf 1026932871938129996) (lf 6107586579) (lf 6107586579)) (node (lf 2105565) (lf 138004279394366) (lf 2105565) (lf 2105565))) (node (node (lf 1695879) (lf 139647037456468) (lf 1695879) (lf 1695879)) (node (lf 16577405095) (lf 17046683732) (lf 16577405095) (lf 16577405095)) (node (lf 17248821465) (lf 1130480481410842632) (lf 17248821465) (lf 17248821465)) (node (lf 3277083) (lf 972865489569316872) (lf 3277083) (lf 3277083))) (node (node (lf 32437539397651) (lf 1116987273641295896) (lf 32437539397651) (lf 32437539397651)) (node (lf 14161600707) (lf 1116987273641639980) (lf 14161600707) (lf 14161600707)) (node (lf 128108541542600) (lf 134702523645972) (lf 128108541542600) (lf 128108541542600)) (node (lf 3244363) (lf 76969975037964) (lf 3244363) (lf 3244363))) (node (node (lf 53328528744465) (lf 8486276978811053899804) (lf 53328528744465) (lf 53328528744465)) (node (lf 128107668906121) (lf 102260621869114) (lf 128107668906121) (lf 128107668906121)) (node (lf 679987) (lf 134702523777060) (lf 679987) (lf 679987)) (node (lf 3506557) (lf 6125039690877872898070) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9740205138888510980100) (lf 1116987274916986924) (lf 1044936280431722544) (lf 9740205138888510980100)) (node (lf 846773498580074636) (lf 15301640244) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16644833497) (lf 125351439925332) (lf 16644833497) (lf 16644833497)) (node (lf 14093884496544902398014) (lf 999910175803162698) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10805715081) (lf 136348770959450) (lf 10805715081) (lf 10805715081)) (node (lf 11585104751532957843482) (lf 15033253984) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 107598678076773038304280644) (lf 137997836599304) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3260711) (lf 118759604944904) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 1026930672914726936) (lf 1286173) (lf 1286173)) (node (lf 125907840311429) (lf 105559156588596) (lf 125907840311429) (lf 125907840311429)) (node (lf 7315742797) (lf 1103472078725873686) (lf 7315742797) (lf 7315742797)) (node (lf 3359067) (lf 6051207677487115059220) (lf 3359067) (lf 3359067))) (node (node (lf 1008911880453079184) (lf 837755298369716252) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 113263322349706) (lf 1035930175990972474) (lf 113263322349706) (lf 113263322349706)) (node (lf 991349) (lf 138003206160422) (lf 991349) (lf 991349)) (node (lf 94560952975371) (lf 7231916392896497319958) (lf 94560952975371) (lf 94560952975371)))))) (node (node (node (node (node (lf 548869) (lf 109960223064088) (lf 1044936278686892054) (lf 548869)) (node (lf 2886000675) (lf 864776895999770652) (lf 2886000675) (lf 2886000675)) (node (lf 13758980293) (lf 900825484630753344) (lf 13758980293) (lf 13758980293)) (node (lf 2007269) (lf 138000520839210) (lf 2007269) (lf 2007269))) (node (node (lf 109960357789828) (lf 9060384820) (lf 1044953872617766960) (lf 109960357789828)) (node (lf 8707709976289488437388) (lf 105565599039546) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232909840411) (lf 139646433312852) (lf 52232909840411) (lf 52232909840411)) (node (lf 1153061709118554334) (lf 138003609223262) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 1450129) (lf 1117015860944044043) (lf 1450129) (lf 1450129)) (node (lf 137451504287898) (lf 139653278580836) (lf 137451504287898) (lf 137451504287898)) (node (lf 128108474179749) (lf 1130514566271811592) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260715) (lf 1044909887320473608) (lf 3260715) (lf 3260715))) (node (node (lf 1279039888305635348) (lf 125351037141016) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1026932878649892996) (lf 109957203165236) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7315693645) (lf 134702523662358) (lf 7315693645) (lf 7315693645)) (node (lf 3539291) (lf 7305586274501646270484) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597575) (lf 85767544340491) (lf 1044953871141371930) (lf 1597575)) (node (lf 125905692565637) (lf 85767947452444) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449862223) (lf 8486529200181396406336) (lf 7449862223) (lf 7449862223)) (node (lf 206716307161204) (lf 1103489672657010736) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 95118293082253) (lf 102263910252602) (lf 118760543928382) (lf 95118293082253)) (node (lf 1450033) (lf 125357211287616) (lf 1450033) (lf 1450033)) (node (lf 105785658228184424664121374) (lf 125351439925338) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3514795) (lf 5534689829625983565832) (lf 3514795) (lf 3514795))) (node (node (lf 7748434236364146507923) (lf 85767678558232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 175926223028272) (lf 7084387488397454164012) (lf 175926223028272) (lf 175926223028272)) (node (lf 128108608413863) (lf 1130494775330652172) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391803) (lf 828743704692031500) (lf 3391803) (lf 3391803))) (node (node (lf 8117414157133615939724) (lf 1144037459110920216) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1035941177349128326) (lf 6040502324) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203773452463) (lf 1130500273828397082) (lf 140203773452463) (lf 140203773452463)) (node (lf 3391851) (lf 972868788909555732) (lf 3391851) (lf 3391851)))) (node (node (node (lf 2483200005) (lf 12886007872) (lf 999917875270238240) (lf 2483200005)) (node (lf 1035923583015338118) (lf 8486511165991677591580) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 123159128408264) (lf 1144024264971337800) (lf 123159128408264) (lf 123159128408264)) (node (lf 1007675) (lf 16846094520) (lf 1007675) (lf 1007675))) (node (node (lf 81605370723245044590002182) (lf 112157300195339) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466531) (lf 125358016593996) (lf 1466531) (lf 1466531)) (node (lf 23623114784) (lf 1144050653250650218) (lf 23623114784) (lf 23623114784)) (node (lf 3293455) (lf 7305586267904576503816) (lf 3293455) (lf 3293455))) (node (node (lf 84023517438318590189256710) (lf 737304) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4765294659) (lf 918828888023990316) (lf 4765294659) (lf 4765294659)) (node (lf 8121032807) (lf 1103466581033435156) (lf 8121032807) (lf 8121032807)) (node (lf 3195205) (lf 8191029985643268849676) (lf 3195205) (lf 3195205))) (node (node (lf 14966595743) (lf 10469851164) (lf 14966595743) (lf 14966595743)) (node (lf 119310502125705) (lf 864793388808405050) (lf 119310502125705) (lf 119310502125705)) (node (lf 958563) (lf 1130512368859136032) (lf 958563) (lf 958563)) (node (lf 3449251) (lf 8191237155624174780436) (lf 3449251) (lf 3449251)))) (node (node (node (lf 319495) (lf 16644104312) (lf 999917875672891430) (lf 319495)) (node (lf 59926403915789) (lf 11543593004) (lf 59926403915789) (lf 59926403915789)) (node (lf 1531287650685190164) (lf 1117004865827848268) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1941725) (lf 1103509465208782916) (lf 1941725) (lf 1941725))) (node (node (lf 1187857) (lf 125353386082390) (lf 1187857) (lf 1187857)) (node (lf 135252279607446) (lf 868438) (lf 135252279607446) (lf 135252279607446)) (node (lf 6913040483) (lf 1130488177992351752) (lf 6913040483) (lf 6913040483)) (node (lf 3440925) (lf 8560027915313891016712) (lf 3440925) (lf 3440925))) (node (node (lf 85232590831888008332066826) (lf 7113965592) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1613893) (lf 1116987273641672748) (lf 1613893) (lf 1613893)) (node (lf 61030076801099) (lf 1130512368053829652) (lf 61030076801099) (lf 61030076801099)) (node (lf 3490125) (lf 1044912086343565324) (lf 3490125) (lf 3490125))) (node (node (lf 87046201075363972919787536) (lf 900805692213329948) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 58829979623499) (lf 1116994970223034426) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007219) (lf 134704671260708) (lf 2007219) (lf 2007219)) (node (lf 3441023) (lf 7305631311597431685142) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 286739) (lf 6039994379) (lf 8191237156723686408214) (lf 286739)) (node (lf 6644129827) (lf 864776897476165660) (lf 6644129827) (lf 6644129827)) (node (lf 112713566560397) (lf 918839884214009920) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800679) (lf 138001997414442) (lf 8523800679) (lf 8523800679))) (node (node (lf 352267) (lf 6040223755) (lf 1071964475802632260) (lf 352267)) (node (lf 4228259887) (lf 12482986042) (lf 4228259887) (lf 4228259887)) (node (lf 12765696389844702937114) (lf 7114276950) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249067201) (lf 1103509466953613406) (lf 17249067201) (lf 17249067201))) (node (node (lf 1812127763) (lf 1144039658134208523) (lf 1812127763) (lf 1812127763)) (node (lf 12953559213) (lf 16643981418) (lf 12953559213) (lf 12953559213)) (node (lf 9003074083391570215076) (lf 1130525561388253192) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522861) (lf 972886380290555912) (lf 3522861) (lf 3522861))) (node (node (lf 88521223397525) (lf 139646433132568) (lf 88521223397525) (lf 88521223397525)) (node (lf 56630151028807) (lf 112156226453556) (lf 56630151028807) (lf 56630151028807)) (node (lf 15906676909) (lf 1130511268676403222) (lf 15906676909) (lf 15906676909)) (node (lf 3375457) (lf 828747003763834900) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1335443) (lf 1116978477548142603) (lf 972868789714862112) (lf 1335443)) (node (lf 125355399856260) (lf 1116978477548601372) (lf 125355399856260) (lf 125355399856260)) (node (lf 1958095) (lf 918844280918343752) (lf 1958095) (lf 1958095)) (node (lf 136905775325369) (lf 118759067967536) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 112711552966797) (lf 1116994970222804999) (lf 972888583474593862) (lf 112711552966797)) (node (lf 106114751766673) (lf 139650862661696) (lf 106114751766673) (lf 106114751766673)) (node (lf 140202833862815) (lf 136347495776346) (lf 140202833862815) (lf 140202833862815)) (node (lf 3227913) (lf 7231790284410349322248) (lf 3227913) (lf 3227913))) (node (node (lf 46731190542357) (lf 1035913683047514136) (lf 46731190542357) (lf 46731190542357)) (node (lf 106115557171361) (lf 837764095804915756) (lf 106115557171361) (lf 106115557171361)) (node (lf 135805726941383) (lf 137998105034764) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244351) (lf 7453151215494289850380) (lf 3244351) (lf 3244351))) (node (node (lf 2214846491) (lf 126450951569432) (lf 2214846491) (lf 2214846491)) (node (lf 57729259986953) (lf 139646433148980) (lf 57729259986953) (lf 57729259986953)) (node (lf 139654017433774) (lf 1130512368456482842) (lf 139654017433774) (lf 139654017433774)) (node (lf 3539307) (lf 972874286467776532) (lf 3539307) (lf 3539307)))) (node (node (node (lf 10000343173) (lf 688139) (lf 118758261997604) (lf 10000343173)) (node (lf 58827831861283) (lf 1144000075715657756) (lf 58827831861283) (lf 58827831861283)) (node (lf 123159128375440) (lf 1035940071327039564) (lf 123159128375440) (lf 123159128375440)) (node (lf 208915397509228) (lf 138004682702958) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 1433745) (lf 9060401236) (lf 1433745) (lf 1433745)) (node (lf 1387172460461703204) (lf 704596) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101321433) (lf 137999850315814) (lf 15101321433) (lf 15101321433)) (node (lf 3227927) (lf 8559964864919107715080) (lf 3227927) (lf 3227927))) (node (node (lf 86871553228934) (lf 868376) (lf 86871553228934) (lf 86871553228934)) (node (lf 6644392003) (lf 94563772039212) (lf 6644392003) (lf 6644392003)) (node (lf 8121032777) (lf 1130491477332590612) (lf 8121032777) (lf 8121032777)) (node (lf 3260743) (lf 972862191302819852) (lf 3260743) (lf 3260743))) (node (node (lf 999887088878043286) (lf 6862963500321660567580) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 13490495625) (lf 9371810782835944980538) (lf 13490495625) (lf 13490495625)) (node (lf 974931) (lf 999887086058979360) (lf 974931) (lf 974931)) (node (lf 3187075) (lf 999917874464931860) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1368199) (lf 94561490010123) (lf 1044931877552914474) (lf 1368199)) (node (lf 11068532859376786243596) (lf 12885426228) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 65427317907527) (lf 136347495612500) (lf 65427317907527) (lf 65427317907527)) (node (lf 2089087) (lf 138003206422598) (lf 2089087) (lf 2089087))) (node (node (lf 2214731785) (lf 139646433148939) (lf 2214731785) (lf 2214731785)) (node (lf 1531963) (lf 15301640282) (lf 1531963) (lf 1531963)) (node (lf 15369789635) (lf 1130493675550572552) (lf 15369789635) (lf 15369789635)) (node (lf 3211553) (lf 828759097586614280) (lf 3211553) (lf 3211553))) (node (node (lf 102815008792731) (lf 1144016568389681176) (lf 102815008792731) (lf 102815008792731)) (node (lf 55531042054213) (lf 1144008871808679980) (lf 55531042054213) (lf 55531042054213)) (node (lf 109412288176133265261609002) (lf 1130525562193559572) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3473749) (lf 972874285930905612) (lf 3473749) (lf 3473749))) (node (node (lf 106113677893777) (lf 1026906483658752028) (lf 106113677893777) (lf 106113677893777)) (node (lf 99740291179273090748661770) (lf 1035930175722438714) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023603) (lf 137999849701414) (lf 2023603) (lf 2023603)) (node (lf 9059893259) (lf 828752501456273430) (lf 9059893259) (lf 9059893259))))) (node (node (node (node (lf 1106053) (lf 136347495104523) (lf 1044953870872936470) (lf 1106053)) (node (lf 12013854883) (lf 8412616103305648078876) (lf 12013854883) (lf 12013854883)) (node (lf 15906480269) (lf 105560230494272) (lf 15906480269) (lf 15906480269)) (node (lf 16712130791) (lf 134705744511018) (lf 16712130791) (lf 16712130791))) (node (node (lf 1663115) (lf 136347495333899) (lf 1071965575314260038) (lf 1663115)) (node (lf 7449468971) (lf 136351925076026) (lf 7449468971) (lf 7449468971)) (node (lf 15101304989) (lf 123152416637014) (lf 15101304989) (lf 15101304989)) (node (lf 3187075) (lf 1103512766159634536) (lf 3187075) (lf 3187075))) (node (node (lf 10403094675) (lf 1144050653854679160) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956091) (lf 918828887084269612) (lf 69823350956091) (lf 69823350956091)) (node (lf 61029942616103) (lf 666609718516678668) (lf 61029942616103) (lf 61029942616103)) (node (lf 3309873) (lf 8560289124092278980616) (lf 3309873) (lf 3309873))) (node (node (lf 103914386186381) (lf 139646433148952) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217785703672605851654) (lf 1117004865827602484) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523735147) (lf 1130525562327777302) (lf 8523735147) (lf 8523735147)) (node (lf 3514795) (lf 6493974571253223391252) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1089541) (lf 11543085067) (lf 891813892027105312) (lf 1089541)) (node (lf 1324083581831888902) (lf 1035913683047989276) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 14966972615) (lf 1026930672914825288) (lf 14966972615) (lf 14966972615)) (node (lf 9445854497302812360888) (lf 1103509463866605616) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 7527046286980976582794) (lf 105558753935371) (lf 1044957173837004894) (lf 7527046286980976582794)) (node (lf 864788446912544912) (lf 13422510152) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1144037465621381278) (lf 9371972933313251541088) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3195149) (lf 8559955857719852957704) (lf 3195149) (lf 3195149))) (node (node (lf 85771907383428) (lf 11543085080) (lf 85771907383428) (lf 85771907383428)) (node (lf 141300197630113) (lf 864785692495446060) (lf 141300197630113) (lf 141300197630113)) (node (lf 9076870068535266394278) (lf 134704671064076) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408193) (lf 8781316788803793485836) (lf 3408193) (lf 3408193))) (node (node (lf 2080595991) (lf 102265050841116) (lf 2080595991) (lf 2080595991)) (node (lf 13490512069) (lf 136347495645236) (lf 13490512069) (lf 13490512069)) (node (lf 7449976881) (lf 1103472079396962336) (lf 7449976881) (lf 7449976881)) (node (lf 3441009) (lf 909828289731313684) (lf 3441009) (lf 3441009)))) (node (node (node (lf 11074117765) (lf 15033491552) (lf 972874287541518372) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 105564659515436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107603027) (lf 112156226535500) (lf 6107603027) (lf 6107603027)) (node (lf 2056381) (lf 16846094398) (lf 2056381) (lf 2056381))) (node (node (lf 1695883) (lf 7114227723) (lf 1695883) (lf 1695883)) (node (lf 12416606375) (lf 15435874388) (lf 12416606375) (lf 12416606375)) (node (lf 15101305049) (lf 16845283390) (lf 15101305049) (lf 15101305049)) (node (lf 3408153) (lf 828750301493461000) (lf 3408153) (lf 3408153))) (node (node (lf 18143619751945) (lf 94563637493784) (lf 18143619751945) (lf 18143619751945)) (node (lf 14161584323) (lf 1144008871808499756) (lf 14161584323) (lf 14161584323)) (node (lf 136904835899593) (lf 137998641741844) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457353) (lf 972867688861040652) (lf 3457353) (lf 3457353))) (node (node (lf 53328528777241) (lf 774704903586414620) (lf 53328528777241) (lf 53328528777241)) (node (lf 15638143177) (lf 918836584605384762) (lf 15638143177) (lf 15638143177)) (node (lf 1007667) (lf 1130494776941264932) (lf 1007667) (lf 1007667)) (node (lf 3416479) (lf 693636810148102166) (lf 3416479) (lf 3416479)))) (node (node (node (lf 40133852274697) (lf 1008900883859898412) (lf 882806693846089776) (lf 40133852274697)) (node (lf 130304007577741) (lf 704564) (lf 130304007577741) (lf 130304007577741)) (node (lf 12618104422856248672278) (lf 123152416637012) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69826438225983) (lf 1130534361642156102) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805715085) (lf 7114276875) (lf 10805715085) (lf 10805715085)) (node (lf 32439015923739) (lf 17046683738) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876069) (lf 134702523547656) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 882806691161735176) (lf 3162407) (lf 3162407))) (node (node (lf 837756402579759242) (lf 1035933474257109016) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 125907840311491) (lf 102261695397940) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941613) (lf 1130488178931875862) (lf 1941613) (lf 1941613)) (node (lf 3408215) (lf 972886380558991372) (lf 3408215) (lf 3408215))) (node (node (lf 864779649745649808) (lf 1144000075715215388) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 927853687049044106) (lf 1008908578226700346) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1859763) (lf 1130512369261789222) (lf 1859763) (lf 1859763)) (node (lf 1105944) (lf 7231871356900223533078) (lf 1105944) (lf 1105944))))) (node (node (node (node (lf 1597573) (lf 85765396856843) (lf 972865490777276442) (lf 1597573)) (node (lf 29140078338053) (lf 8486421093999130017820) (lf 29140078338053) (lf 29140078338053)) (node (lf 6375989323) (lf 105560230543424) (lf 6375989323) (lf 6375989323)) (node (lf 2023655) (lf 134702523875376) (lf 2023655) (lf 2023655))) (node (node (lf 42334217805837) (lf 102260219002891) (lf 1044957171689521246) (lf 42334217805837)) (node (lf 11879702695) (lf 12885590080) (lf 11879702695) (lf 11879702695)) (node (lf 69825498701915) (lf 1144040757645852758) (lf 69825498701915) (lf 69825498701915)) (node (lf 3260675) (lf 630578717441228808) (lf 3260675) (lf 3260675))) (node (node (lf 12013723795) (lf 864776894657298456) (lf 12013723795) (lf 12013723795)) (node (lf 11732696719620923834398) (lf 1035922479140732972) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 108203214782563847118798918) (lf 1130485979237498892) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473717) (lf 6051198665889813790732) (lf 3473717) (lf 3473717))) (node (node (lf 103914386137229) (lf 136347495645208) (lf 103914386137229) (lf 103914386137229)) (node (lf 927851487757353094) (lf 126450682986548) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8523735087) (lf 1130491477735243802) (lf 8523735087) (lf 8523735087)) (node (lf 3457381) (lf 972865490374623252) (lf 3457381) (lf 3457381)))) (node (node (node (lf 4630585349) (lf 1138740) (lf 1044923081460006944) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 1026906483659063324) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15101190349) (lf 1117002666804428872) (lf 15101190349) (lf 15101190349)) (node (lf 2056315) (lf 134703329247300) (lf 2056315) (lf 2056315))) (node (node (lf 647185) (lf 105560230330379) (lf 647185) (lf 647185)) (node (lf 3959857203) (lf 136352864600136) (lf 3959857203) (lf 3959857203)) (node (lf 23623114846) (lf 1117018059967381604) (lf 23623114846) (lf 23623114846)) (node (lf 3162383) (lf 6124994647185017716744) (lf 3162383) (lf 3162383))) (node (node (lf 10470203524) (lf 13422362648) (lf 10470203524) (lf 10470203524)) (node (lf 1153027620096835744) (lf 900814489246040108) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 9076870067985174806694) (lf 1044912087619141644) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522881) (lf 6493929530858903093260) (lf 3522881) (lf 3522881))) (node (node (lf 6375596055) (lf 10469670940) (lf 6375596055) (lf 6375596055)) (node (lf 14564270279) (lf 1144039658134208564) (lf 14564270279) (lf 14564270279)) (node (lf 1657385143260479536) (lf 1130500274231050272) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3252619) (lf 891794094777942036) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 15435874315) (lf 1044953871812460580) (lf 13221798021)) (node (lf 59926672416811) (lf 11543461932) (lf 59926672416811) (lf 59926672416811)) (node (lf 14161559698) (lf 112157300310092) (lf 14161559698) (lf 14161559698)) (node (lf 2105533) (lf 138004682096702) (lf 2105533) (lf 2105533))) (node (node (lf 1433759) (lf 139646433132555) (lf 1433759) (lf 1433759)) (node (lf 16577257623) (lf 737366) (lf 16577257623) (lf 16577257623)) (node (lf 15101272225) (lf 1103463281693196296) (lf 15101272225) (lf 15101272225)) (node (lf 3293467) (lf 8191075019440519381000) (lf 3293467) (lf 3293467))) (node (node (lf 50029725442067) (lf 6040223768) (lf 50029725442067) (lf 50029725442067)) (node (lf 15235342531) (lf 1008900880974168108) (lf 15235342531) (lf 15235342531)) (node (lf 136355080093896) (lf 101165002874900) (lf 136355080093896) (lf 136355080093896)) (node (lf 3260747) (lf 891789696731267084) (lf 3260747) (lf 3260747))) (node (node (lf 53330676293657) (lf 774704904928591900) (lf 53330676293657) (lf 53330676293657)) (node (lf 8560262138234951729288) (lf 102261695610938) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 111830139851395718072385586) (lf 137999715647524) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3539325) (lf 6493974572352735019030) (lf 3539325) (lf 3539325)))) (node (node (node (lf 9740205143287027277830) (lf 102258474123275) (lf 1071957878195994672) (lf 9740205143287027277830)) (node (lf 1062952877965025444) (lf 15435874356) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 16644776136) (lf 1117018059967332436) (lf 16644776136) (lf 16644776136)) (node (lf 14093884496544365527102) (lf 1130525565817438282) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11879456905) (lf 139647037456474) (lf 11879456905) (lf 11879456905)) (node (lf 11585104749883086422042) (lf 136354475212896) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 107598678076773038304280612) (lf 1103489669972656136) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309863) (lf 999900281473581064) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236565) (lf 112155823800344) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026932878649893058) (lf 1026926274868150324) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7315742765) (lf 1130493676490096662) (lf 7315742765) (lf 7315742765)) (node (lf 3391835) (lf 6124994653782087483412) (lf 3391835) (lf 3391835))) (node (node (lf 1008911880453062800) (lf 837755298638151708) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1679437) (lf 9371981919621785370682) (lf 1679437) (lf 1679437)) (node (lf 958565) (lf 1130525563401519142) (lf 958565) (lf 958565)) (node (lf 9060122648) (lf 972874286601994262) (lf 9060122648) (lf 9060122648)))))))
set_option maxRecDepth 524288 in
private def p32840 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34826a4c18503023522932cd4f1b3e060c691513f8c0644fa925c06b0c92020406885aea27f0afc89f47018f9e1c02692d24b1a4a34a2931c42907f94986035810124bf0f0c044525d9c2244847075191840e464292dd0e11cfd49661fc923507fe00e40515257840e147411f525580ce461c11e851d1c1d494e3df86faa4a3360c6ab8cf3249f054c0a2524d81e203b466e524b84c609746ec52498de2491e3df86aea48b341c8908d04a45b019c916524380ca0512920c5691bf148fe6fc91211bed48f603280c7239e052a91dc64908e212ec6ff513f859e44fc17d52398fc61c9291bc10509be07f291ac09722420fe42068d32a46703cc0788ceaa463180c167915d0c4948be25d8e149a4b096c692522d807601e2915cdf90a3a39aa914c7d10d6d489e8c98d26a44b368c6d8851d224236ba868c5df0c9e43443de52238d5219f2910c5951961487e07d921d80ae02c290dc08f00ce081c8fd82530df248663e88702a39b473437d521783e60d0a90ac06723f5484e21b91f6a42306bc0c080c70146483e35f87cf0d694836049804d0161482e325864917fe165c5fe520980da020c903c6570caa013402781a8a32710a48c946a38842109473546978dee1bfc34b86a30d561d448e4469d8d3a481636180c6a407031c35f86c30d2e1a74355874d2393472403e5201818e0e5c36191ff8f7e1d328fec6ff0f161d428fdc2070471464e0499192a3f30d2c238839aa3ef192425d51f5832236fa8f9c421084a47c671591211c5147be2b4834b090e0fca119c095046547b68908e72a3d71b3c0a251e98c92109c8708e14a3cf36bc8908db0a3cb043c8ea51e380f2000c0a251e180a243ca8efc0a105561adc389c7d10e2547760278080a3b7025c8ecc42901c9475e8e780c6a3ab472c06351d38f7e1b3a557c6491556165c55751d18b2e254a8e7c6cf239b1efc36151cb8d8a44440a247178d461c5a8e4c007072d471e2b48af2a38b15a46c951c3811a023c6d251c180ae08a2365c7cf0d9546fe032803d01de05548dec07922ff031c8bf86aaa37711c40a546dd8f621b728dcc205011e10542068e691d06012c1a48014a36f0c8c0f05191851a019c8c880c6a32f465c37b51b5836e05120c8c191234946ce3e786f6a3631f4436c51af886612ea3a4c7cf0e9146b63e886c0a3571b743d8875ea3531bb40f151a781e6469a8c8d1910d8d469e0f080c722fe1bb28d2c64b234702540bb517da2fa06040498d40a343015c8cfc0f50101467636887b10df9466e0a2807923331b2c8cbc7cf0d5546561ff83eca32710341fc5191846e463e35186fea31b0134040518b8fca1e9e3eb87a6a3071bfc06386a30d8d08ce3259182845708ac00e823287a70f4c0435189812a460a8c3c207046d461625d8e94a30704740bd51818556031c388917f8f9e1afa8bec17d02fe06046ba8d4122f7015405851798846107c8bbce7722423a0a043c06b010d1ee62df86a58d4a1ee28bac6530be2178c02880530a1d45ce8638622a2e301c41a983a2a2df007c0198228a2db014c1e7516b8cf61aa63f086a90fa71f4c327516981fa02028b3c64b22cb02540bd513fa27e1c9210cc217043217ea898c311093244c28b1c4630ee2189c353c6a70f9545860eb84c0a2bf05840c351418c1245028aec7c322b71f5c38d51598c02115423151578c260e4423a515581c612e28a1c64f0986450c3ea51538c32181434982eb0c7145463ca86a70e7a0ca28a7c215006945368a0914b8fc21aa43c784bea293077c26047938982180422a87930eda118a8a3c1df065145163b591438fae1e428a0c6410cf944fe3f18718a21b0b4438ec64f221a1c7289ec5fd0c4d1db63e3876c8efb1df43f186e2a277192430a8682a2731da489bc7e30ef91dd63f18774a26b1b9c899c7c70e3913d6017803109e944c60f780a9034d435e2f885e521ad44be188866ca25b12fc228c7c50f8e1e4a223c44701a21142895c68b0c6d44a6300845508c1449e00d803107014496035912381fe02021fac35b07e9448604b843106b60ff288fc135005e08ba182c64b060944760e684b2a23719243479119861e19b288bc0d101c207e288ac071073d444e3a791118f621b42280c5810bfe1404887c64f0f3a44363e387d8842b084c10a85faa21701c4218839ea21318cc241510780d60414882c3d90105440e07e81c503ed440608d845ea1ff10b487ec1c7096543ee30b863aa1f3127c26150f781fa07140fc50f581fa07fe035808083f707fc06681faa1e701ac1ed80848c7b181431e50f18c0a185431c50ef89aa43b6216844ea1d719243258c02a1d301ac07f8084a1cf040c270c33305710fd604b843107e9136e27084db0cd9134e26984cb0cd94396216844f019a12da871cd07090e343a86ec09706aa437225ac42b00e20edc1a983a0896312d407084b0a1c3071c26a90df885a12da1e7c06b02020f3c04150dd880e10a41fa50db8c9e0c9c3ea87d70e6d436624c83130cd9435e18890d5893219b2869c64507ce15f4245864f0efa43463f187d2a19f19142be83e70ae11e6e3eb879aa19b193c38687bb0fb5432e24a866ca19319141f38490a18f1f04862c7e30fc1430e2fe860d0c4d43060928174a17f17f431385d1059d42f62c282a90b8542ee322849d08b2122a311c5fd0c45) (ReplayFast.packedGroup 6 0x92494b81551b864a6c6a782950072045c06381790d7e05f43e786b50142096413092f71b7109268db8235035a018c124800324e2051414a91d6849346dc97a8235035a038406f80d901a6018c325824902f200bc018810907fa051436887b10d8a1d3c0638295052e091c72a8e5f0a2614cc8fc8e52a36f03a48db4249838601cc12492dd04924be40be92f5046a056c31381c3035a018c06386bf0d861b1496b87cf0f7e1ec495986ed0d9e1cc412e824b029236fc71281e309420c8297cc29505163892124c17d25ea06b407080df00c6192412491b725ae031c14a82970b5e397a96bc235038606b403186490d7e1b0c36287cf0f7e1ec437686cf028a0524085929b25ae078c25089a0a537348c0c98d4ea36f056c31381c301c2037c32480ef1a46464c94d8dc8849305f40ad8627038606b4031809901d24acc12c824904c2031c35f87cf0dda46dc97bc211253e08a2959c0e925ea08d40d680e101b2018c05092b30d721adc1d487bf0fa21b3c3608149018e11c414a82971ca6397c29983a4a5eb08d40e181cb035a033406f80d300c6192c72c8dd11c2a03bc0aa808f052a4bd406386bf0d861f3c3df86b50dda1b3c965814506460c940848003021638d40bc8d6f056205f40c98259014234ea97ac1cb01c2037c32492f31cfe448473984250b5e3a52979c0e101be192420e84211ce63a54978c5330b654bbe2b48e7ea5db00e401d8d2703263552975c063007e0ec403d52e9884e16bc8bc52e7853a386a94dc56925354b962388be89b370eb41cb42358466072c6cb92cd1b1608d46c08d83052a070c6bd80ef035a018c04780c70d8a1ec439886c30f7e1d3435f87cf0d56366c6ce8677063e0c949718d84a393144c1234d9b81c2037c03186490b6614cc96f85131b22366c1d791c8a5c706b406680df0cee0c7c970c32305714b7e07080df0c9214942d94235846617cc2f4823505d14b7607792331b7d466e03191e30f161bfc11b800f000a466a8f1c0630d661b4c8f152db884e45e28e6d1cd04794b666e491211b8d4b5e37986d1035a034c031864b02aa05140a48109093a05e40be81e2a5ab19dc18f52d38f621cc2965c1ad01a6018c3258155028a078408492caa5a3037c15c52cf8646096415852cd883e108c6c991211b214b2e0be8178a36f06b406680df0cae194c1428db9236e0ac28d6c015018e46b434c46c78d8e0944384c78b0e114b1e9638db4a59301b40e6814ea58f0bd470d52c587fa38aa95ec1b9011a4af2961c33f05d91d4e39a8752a583045409d52bf854216ba95ec31b02ca1ccc3c586dea41f483c06352bb8d82031a95cc33305d94ade70382f51c49259e4b3832aa52f054c94b5249a4920782932c05b24c94ad617a8164a567018c07480a100f6491c35c52b1821e0512957c2f504a14ab622c849d09194aae24e8cb6a553040c11985f30bd22e8417452a78b5e38ea94ac0df25294a960478250a3bb477406347258bfa1c92951d1672543045c0d5529f812a195c32a864b0036016c02b817902f6070c0d5529d862e0c9a94dc5af1ba91c9e3eb8726a533018c07781b103c205148e986f0a52f055c6bd5295819a0ae2949c06b009e45a2948c06b009e448a941c0f925054a3e08182b8a51b01c42158353073d4a2e02d813a8d7b1c243c586bca43b03e413982b097430a7c15c49f3812603e4139921c92cf1f1439c49319262259c5d0812f13e524c6498812d026228b2498c98b026624c2944c3ad1b594a1e25e84b0a50b1c2400a878b0d414a0e13982b48c4b1894940c64f0f861f5c3ea526f803601340d58178a3bb1ec43625163819a03648ee4bf78b5e3672432c5fd08ae458a353c6a70ee11dfe500813317bd1c96304862482ef0254325817b02ee195c32a802f0036045c114827303551c6e3f2867d8fae1dfa313c64b0cfa2a543138aab0c922c4418b81d106522fdc39b46278e4a050433e81d10c962bcc3248b1110ca17cc2f482e505d60ccc5878a810bfa182438d81c302ee07cc57e849f0982114431347c58f8e1f1238dc64b152a0afc3248b110c1217f432b863f0ca6369c31387c30fae1c6c39382cf05fe087412d827f14cd43ae36380c68e4b1c945404d899b5608cc6c547258c962a5415f86030e4a43ac16847259b121924588864b152a0afc31f87190fc61c9417d831715561c8c3a087cd0c060bac58786090c4d19f63258a950c922c4432b86510cfa0c5c555833d05d62c3c54085fd0c120afc87582d10e461d043e68626a1d7253c0988ad89b1336241198da89d231dec3cb87ea8cfb192c54a8af30c922c4431f8ae70c22128c33e87e50fae1c9c937476b8fae1daa5fbc7d70e4e2fda600c603057e0b425fbc64b152a18fc9374b6f87fa39522a2c64b21d62fc46008bf717f22ff424f85451d212ce6324864b165e2dbc18b8b38a4ff17cc2f482e8a4fb095c38287bf0df649ee8fd92798a2616a293bc611094219f293ac2bf059d49ce72a84211cbd08ce0e48232832702543258192a4e302543258039007634bc6b18193822e064c0bc526f85f60afc5405141885e16ba3f0c7e30fc24502936cda50ad236c2925c0512495438e8718ce6a4d7192421d85aea4d310bc072523f8846107c91f520d81ea4832933c6490b5d49961088228a2f70334069917a9a9349946a48d1d02fe)) (q (ReplayFast.packedGroup 6 0x45e603192028b3310848f24473818e1b143d887310635097e98e8599046a470c0d680e101a6018c12f84731b6a375496381c5038e367474a810f22f2031c36086c30fa21efc36c874d02d6121c741912107fa39dc1a2835508e20e541d68e6888e7018c11a8599263a097c8e181ad01c2034c8f584730ad2479406386c30f7e1d3496c932b1b3e4c146d881c522420ff46bb8daf068a0d54238928907294b668f280e101a6018c33b85a11b36071c6e4912107fa371c1a28355072e0eb46e24d9b81c2034c0318e7f22420ff4739834506aa366a8f2d2d9084e4792995c2f5046a470c0d68063263f031c8f4c6c50f621cc419051bb84b62cca239d1c3035a18fc6de8da519a247a40e281c7018e360c70a86c10d861b1408787d10f7e1ec436c86cf0f1211ac8dd925c88d719dc08784870ace158c0b584ab05e611cc23590d0a3d7470c0d686490c4e47ac6de91e9038a071c6c18e15021e48f433b84711962121c92e51eb85ea38f28f2c425038e47b2727d1211cfd38f63258a9484bf470c0d6863f0c924c246e18dab19ae397c7058e59038a4c046c580c7021e1b043e886d90e061d6c5b78569090e0fcc1a68cb1002605ac1a7867104a60bdc12f90d096df06b49808e552242394c557c47124792a1e7058235238603840698063007a081400a8253068a15a45b7459997ee038406f80d30cae1924328865303a216bc19f931d150e16641928e5f1c1638f42dc8e5d155e00cc10883fd04fe39542b48a66955f2fdc11a8dab238606b406f80d900c6091c29382db1ca6362c212815523c91666070864901be16bc328865703a20cfc543931d155e16645fb8235258e36d40d680631c9e0b6c18d8d9d0e5e30b60aa810f0f7e47aa2ccc235238606b4031859923012abe11a8bf7238606b40318dab1cbe166498f80c68b3319242cc859d18592a1e070864901be16bc1548a87155e397a543c2a90c962a1c15480e10c92037c2d78235155e4b1a94cc15525314c7e361931f0f7e362c367932982aa4ac2351c6a31cee107474153279cb207346c553258d7e031a991d1931ca94c8619282f5164d4c7e16d8e3ca63b4be41478e0a97ef038406f86490b5e2fda989d1c31b4a081c8c151e7883e108c8f35301883e108c72a92fda242394a5fbcbf7199f333c14d829d1be5333e70282991cbd2fde97e8bf7038a4c4c6678e051baa397c74a8e1b046a36d404681ad00c645e406386c10fa21c0c36c80e1019a034c17a820704a209648be816502d2000c2438e8307f20ffc9089259a3263502667d2fd262608d46678dff1cb236cc70a82f524b2108421291eda3da39fa92cce15040e08d46d9808d035a03840698063018e1b0436187d10f7e1c0c3a682570ad239fc89083fd1ce60d141aa851d1b37366c7324dbb864a308a667c42725fa08d40d680e101a6018c66786272386369493680c70ad244841fe86c3244a36bc1a283550f7e36b43a68d9a999f109c97e81ad00c6023406386c30f7e1d346dd92590d8a1ec43c48ccf1c1619dc98084871c214c060d680e1019a129c25e8e0f2602384a667c42725fa06b4031808d018e1b0c3df874d1b76496436287b10f121b043e8875b0be217a431f86490c960e2429f931d199e37cc6fc8677090e0d2c1f98bf5095632b4275856305e611bc23490d0a63b1474974c6491c16384433b84871959496607080d300c60f841fe834506aa38346f7931b24b936ee21392fd035a018c04680c70d8a1ec439886c30f7e1bec3a686c10fa21d6c38186bf0f9e1ad45fb81c501c2034c974912107f20ff41ff834506aa464c6dd931f263a34cc0c09258a63f02346fa8d27007e0604051531d80c6495a6ddc0631b76371c6e2931b8a3a366a974c08d084e06b431f86490c964c646f992e919ae395424393158ad22fc41298cb107e20fcc17b867126294c6633b931785ea0c82966c64b259a370a987c56917e14bf65fb81c5262608d432580ef01d2367c6e18dd11baa348c8c98dbd259b372417a8569090e2fc25fbd2fd17ee360a8c1d18304712fde97e80e101be19245fb92fd1b020a4c9898d97259a08d46bb8649261e364c2438569196219dc6c553158b160d341a790d0a61f4c3c11a8d77011a06b407080d300c644841fe8d910062007c1a283550a3a363c01f83ad072e1d2c3a687d10f7e1a643618015018e043407780e91a8a35ec68f819b026d4c4e2f985e926230734174530f840e360a96cc421084a4b62986c0df0b5d4c2e2b48e0aa613071c6e1530784b20942982cdb3038e367a981c4df26030efc2274bc789462f1a97fc05b02694a6e031929aa5fb050493f52fb85ea0c6a97bc0e101be499a97ac10f011a4b2c0b252e9840e382a96bc141046a073c32492d6a5bb105405952d78962133c72b52cb8c921b643e886ef25674a1c0f1529b807a01e294bc15501de0a348cd52718b6638ea11ac5f30bd208cc17480e101be192497a91b725d208d28dbc08f011602446a7cd290493464c7084235846a070c0d680630492382c6de80ef02aa46dc06386c31a9e1efc00191eaa36f038406f8649053a16bc70d4d4f846a070c6de815501de382c97a81ad019a037c06980630c961afc36187cf0f7e1ad437686cf028a4b2c0848323064a05e4703817d05624b5c12c80a0849308d40e18233035a034c031864b236e) (ReplayFast.packedGroup 6 0x4ad20afc96f039a351497b815f07c716646ea415f82ba3764062815f02c205f412f82352386038406680d900c605fc0c083e3084248d46c98d691a6a39ac0aa89f322f6379412c803d040a094438287bf0d361abc00a807b068a0ea41cf43e3830203140af81610c9645dc8be8d4107d20f8c12c827317b209546f691b90e0a1efc34d4dd9a4ba108470d4d4592de07348df8d451aff363c9934d4592de07348df816102fa057412f8235238606b406680d300c6031c36086c30fa21efc36c87030eb61b3c96f8d33224235146ea93091b920fac2b483ef04aa0ffc04f8259016e348a6a2c16102fa073412f8235238606b4031817f03024ca46a28d1f13e635fa699c17d1b8e05fc0c08d671a6627cc8bd8dd91bc54b7e11a91c3035a018c06386c30f7e1b3c9728dbca37f05f40ae825f046a2fdc8e181ad01c2037c9018dc71b22383c7298181052a34cc4f991bf1bc547be0c0923492df2fdc0ae8d31039e08d48e181ad00c6334c17a8295018e25bc36087d10db21c0c97b8165001e094412b825923de39cc74a912125dd47be11a91c3035a018c06386c50f621cc40ae825f019a037c24391770cee4cbc18e4d3181c2037c93392db1ce64bcc727496f82fa05740e78cd3052a0bd411a91c3035a018c06386c10d8a1f443d887030e624bdc4b78e731d2a3744890817f030239fc6b78d3b0ad245ec12c825492df334c14a82f5090e45dc33b831d12de371c89092cc92df192432581d512dd334e7298e5922422dbe2438e54839f49742438e1482bb08d48e181ad00c64bdc96f815d1b6a36949788297018d057669892f70c96334c0ae81cf17e2382c72f8b6f150f15a472a41cf99a605748f78d31035a2a1c0e79309254e362a0e7ccd3039d2a1e669815f150d334e8f78d3125ee07446698e0b1cbe2dbc6c584711caa15a42438c8e82bb057469892df25ee08d48e181ad00c64c1c06393279c160a5c72f53079a6206b432486bf0f9e1bb40e7849b26124ace99381552565073e8f78235039d47be69892df25ee08d48e181ad00c605049938e0b1cbe0a5c06386c10fa21d6c5b791ef1ca92dbe11a8bf723864b7c0d680631a624bdc72f8e0b052e031c07080df01b2034c1fe91c906aa39420aecd3125ee08d48e1816102ba2a1c0e881c519a6362c7058e5f08e20a5c647856916dd2a1e0be8d3125be4bdc12f8235238606b40318e0b1cbe370c14b817f0302031c6b18d2f0d8227cc8bd87d11bbe096434c8703150d4bc696f92f717ee08d407080df01b2034c99583fd23920d546d652e187fe0fe296ec153028d35fe6c18d1f1afe45ec6ecc205260d366e0318155028d34c611a91c325be06b403192f71b1e031c36287b10f121b0c3df86cf0d821f443ad86d90c7e19243258d3126564b8470d8cd11c220d2c6cd8dbd25e237649738e150cee121c1f98bf502ce12ac2b3856305e6044c23790d09bb31afc3e786ab04be018c0be817f13e6355c6ec8055007a4b747069333875a01f2970d2f71a624cac17a823523864b7c0d680631b1e031c36287b10e62097c06680df1b1e4b8418d5331819a037c15a52cf80c6031c36287b10e621b0c3df874d0d821f4438183ad068e0e5c289824704020944967831aa65f0c8c158532d9b2e35bc69d810f030605925f4c6490c962fd45f4848708e2364a995c2352633189c9368db4a60b34d46a0848725eb15a41f952dd819a034c96e52e7846a36940d6806325cd4bc66de82351b4a06b403186570caa34a40d38181148a3854973c1cd25cb4ca46c14a458c9219dc2438a449b3706b40e281c71b0638542388677090e12aa6c7c29525cd34c696f92f7046a2fdc8e181ad01c2037c06c80d300c60f841fc83fd080e464c1ff8d311c36383414e91c9018d34c600f803100664b7c97b823517ee470c0d680df01b2018c14a80c71b3647247348dad1a6219dc17a80391b1e48440e28dc49b1f192432592e51b1d472636187bf0e9a0d140198063075a47241cb4d9b846a2fdc8e192df035a018c14a80c70d861efc3a680df01b24bc40e391c91b354bc611a91c325be06b40318295018e1afc3e786b50cae19540d392f11b8a348c01f80a3026e3522978c29525be08d48e1806325e207346d98e6525ea34ea978c29525be08d48e1806325e2363c68f8d7725eb00fc90852f1846a470c96f81ad00c60a5406386c30f7e1b3c35f87cf0d5605549588dad007e0eb403d52dfa5ee0e2411a81ad084a108c3518db51c363a548c98e5f038e07346a082f51baa36740c092a782aa4bd271cc3fd1c21334e9848e5884bf097c712825f01c2037c3248cd323e64a9a669cbf704be381c14a82351b4e0bd466991c3035a038406f80630c7e192432580c70d821f4436c87030eb638e471491211c560fac9018e3b0ad2300c5f8825704aa0fbc3398489258b083c10692718b164342901c64925e10fae14a82f50022004c0b583eb04ad38e611a91c304be381c14a81ad00c6031c36187bf0e9a038406992031c720ebc9388397068a0d2c962527181c2037c32485130a2a49c2901c6c50f621cc436187bf0d9e08d412f8da717ee381c17a81ad00c64b7c71d92031b7e4c1471a81cd26523612982ce0725b30a5498c52898cee0c82901c6490c9607140e38d851c6a47ae238867717d1097e07080df0c9216bc12f51e5875e))) (q (q (ReplayFast.packedGroup 6 0x334c72a8e2507f2101c1fe80f1068a49e434e431d96de0a8c150828901c6035424381bb004202345fb912107f2464c20383fd068a2fa464980630c9216a4289869d1bee0c74714469d80c6108c34e8c2c992703c40748d2a985b018c3a686fb072e0eb48fd8df497d3121c0dd808d00c6092492e8e0d01d200e42118be897ef0a8c150828901c6018c7088e2b1bf203c418e4beb81e2108c28c91e4863b081c32485a90a2608e48c186fb094a1efc382872f04a20aa418e4be9875a057e0af80c697cb49e48c149f39c56384432b86510ca6192c08280fb1b920cfc69a828304bf0974990402193e605840b1808d00c6008412f828905420d3c70593011c4a03a401c825d241e02825b7c42f24cd2a1e01380e484bf11ac5b78021890e0bd412f8021004e037471c49f39cb20bd470a446b886a499a12fc2f504be073a1cfc5132305097e17a848702c2058c046815d00c6108c12f8105085e3844124809707f203a401c80e507fe028c144920e84bf108c243808d00c619242178e111b7a092404b83f901de00e41ff9211046b0a242d7415f8d86491c03e415d8c92037c070823502ba03a40af8d21232616bc995415f82ba03a407080df0c96097c0e3815f246a27cc933839f08d6396473f8e9505ea4c3a235c39f13e6057407480e102be48d4324864b08d62fc45fa8be50cee2a1a5f2c64913e6192c2358bf501be0384933825f17ca128474684df17d511ae1cf82f51cae097c070815f073e0bd42358e52873f037c0708bf702be499c4f9825f038e03643248e0b1c1e385470d86771c260efc623839f074a0d4c2938e0d076238624f9c15d01d203840af923513e639ec0af825f01c20574074923513e611ac73549f382be097c0e384871ce63a1c070846b819a4c0a1f2c4df089d057e12f81c7038a057407486490c964bdc0af834d13e60bd45f88be517ea2fa42b4867707ca11ac6cb4be99d2a11c46ce49f39cb2362c72f8d2f08e2464c5438c8e869b19247058d831c2a386c23886771925057e97b825f038e07140ae80e901e209241a6834f05ea11ac1f2848702be38d2235d25908d619c68c98d3a88d7192432591ea87cb3a0c73f867717d1057e0ae80e904be071c124834f05ea07141a6810f25ee02f411a91c301be0d2c2438e951a7615a40af8de913e607a490e434f9cb234bc2439322869b35148c98d1e84933854694848704910bde2388be484bf057407780e91a46464c6e48dbd25ee37542b4864b1b86097c17a834917e237141f2841517b1097e0ae80ef01d2348c8c98dc917ee36f497b8dd50ad203c46df80bd046a470c6e192cd05ea37440e68d7b021e057c6dc821104e647020afc063007a0814942825682bb2fdc11a80e101be05740af8daf2242480c995415f82ba08d45fb91c3035a038406f806302be097c0e281c71bc634c406386c10d8a1f443d886d90e061d6c3c486af24061abc890863f0c9211ac2cc92b3021e05ac17a82f719ae396472a856925ea0fc46588013069a0d3c338927104a516666ce85991cbd11ae31f864919a2382c92e8d831c2a386c33b846b19611abe6c88e0f1ca6166608782f502d5097e0af815d046a2fdc8e181ad01c2037c03186490c9646fc0e68de325ee097c2cc91210d5e30b436c87d10d82031c8dc927305ea2fd45f892a70b463752616c16702d2043c17a8d8a8d5f037c0708bf702ba378c11a91c3035a018c6ec86af018d097e97b91bf039a057c0ae8235238606b407080630c92192c944825f1a6644848dc9273021e0bd45fa8bf102d6168c36d8c2d1ba934ce6e391ef0d45097e94492f701be03845fb815d237e378c0e6815f04be08d48e181ad019a018c06386c10fa21b64381875b22f634cc89092b3021e05ac17a92d6a567362c6c983eb25e934ce72982f51a654a2697b80df01c22fdc0ae91bf1bc607346ec92dea37f2fdc8df80df01c205746f151bfa5ee2fdc12f815d1a62057c11a91c3035a018c06386c50f621e2436087d10eb61c0c36c91c3035a038406691bf02d2059c00891c505ea394c72f912125ea39528e2c6c50f621e2436087d10eb6382c707925d1c2a386c1f6867707fe129c25e8e13077e11228dfc1ad019a034c0be86c922f646fc7298dc3224205fc0c08e551ac634bc2b4805507e20ffc05951bf8c92192c17a8d3317ea2fc4890917d8cee4bba8bdcdd51cbe45f417a825902d6003c12846c98c92382c6de8e151c3619dc25381d713410f8e36480c682bf057411a8bf7238606b407080df00c6057c0e38cd31bc6073c69880c70d821b143e887b10db21c0c3ad873125ee0f8c890896f05ea33649448e7e99b30bd431f86490c9615a4243848907d6300c12a825707de336433992c49a8b365c2438d9292df3a54243917687c7073c17a8e77251239ca0afc15d17ee06b407080df12de07340af8de31a8a45ec2cc9121240649cc17a91b9254e0f8a8dccd9d0842364a2ccc1cd02ba08d48e181ad1b8e36442cc8155259545ee70792031bb1378e6f18295052e394c9018e5e9bc7382c70792031b1d35160af896f039a057411a8bf7238606b407080df00c6031c36087d10db21c0c2cc912124061abc6a28165001e043c12b91c51b3935164b7815f0d5e1afc3e786ed093606b432482f52566370a357c6c30f7e1b3c9738dbc8b3336447078e53021e) (ReplayFast.packedGroup 6 0x17a4324853f237e395c36087d10e061b640dc8021011a18fc324864b1d2a336c70d82f5040e2fc45fa816b04a22fbc33a8113022215fc28d90d0988f10bc6678c4708564642623c1b9011a018c06386c50f621e2401085f10bd219241c4853f239a37fc7028677095632b41c885151bfa311c1eb8e02a39b0084324864b239a14745f78cad05ea473e33b8e14a39b06e40468063018e1b043e886d9004218fc324864b1d2a336c70d8429063a0bd45f891c997ea05ac2b2856b0cea044c08890d0a3831d2c3e8875a87f3025c1fc51bf8be217a43248e731cee14fc33b9221195946e603180c70d7e1f3c355807d000a460a255c6770955464601086491ce639dc8bdc67715ed001e031800700f93a3672f8e658a7e395e28e8cad0b2e32aa724c1b900420234008834b02d6390617a8e109c7b031c8e781469c73031c35f86c30f9e1efc355874d00f6001c1ca4e298c9238a211ac649046938a68708dc29beb06bc6e14df18c9243826f4c09707f9378e324864b2416166c6014dd99b924a646c94dc780de0a7c0724dc58c9243846de4db985ea15a471e420d8db21c0c3ad820c999b0a8c9014ccb864a2f2a502c649257d0e7e3248a0484ab018c1cf420f81a2038c15a420d85ea0a540dc808d0c7e1924325848907d615a41f78257115a095460183ff0b16003c102820f041a0964339816502fa027c8688ccb199a015c05c4d8b8876281615185ae88d7025c21983fd06aa19240ae84b707f20f840ad86570caa194492e8e0d084a0eb470d919308d643842208d29034e0a846de833f0302381c1928a04804300846a2c15d1a67192468fc42d0975336620e8e108e8b0a3c14c8df08e0b19240ae80bc839f192405ec43b0975008601081cf017a1c1472c86718ce202340dc87448ce303a433847459d2a0a5c8908e73084a025c03180c70d7e1f3c35a87451c6a464c2148bff1a751d168908e951ce6109414b8063018e1b0c3df86fb1a8a3a5414b8e7300c6495c6ff4705839e385205ec021039e3a540468e7f0e8a03bc0788dd11c6a396470a856905ea02f414f90e71c9102f6324864b1806385405e8e951bfe081c12b87050f7e1bec2cd80bd00c647ea543cdff1d2a17c42f4864b1ce614fc459c51d17f91d160e78e7f1cb200840e78e950842023403181b9053a031c36087d10db21c0c3ad8cd91c290d3e2b390d0839f008445981cf150e1d1469981cf004222cc54387451cbe0a5c04b92db0376023403180c70d7e1f3c35a8d8b1c4a347c1a74bff84ba2ffa6c5c8b3150e35160ae829f04911d160dd808d05ea1d1414f8d8b0e8a0a7c6a247458e8a03a46dc92588e8b1d146a2cd451b7319dc324864b1531351696d829500c6031c35f87cf0d6a38ec04b92591a3f09742148bffa5c234c2543c1cf116600845438bff1a3e34ce074834e9a3f008445981cf150e2ffc04b80e307fa0d541a2828925b606ec0468063018e1b0c3df874d0042397c0318cd31be64c6c7284bff812e038c1fe8355068a0a242f491210be214fc96d81bb011a018c324864b05ea347c06380e9246a496433b8bff0a3a489a68fc2890bd217c429f81bb0c92192c68f86c50f621cc436187bf0e9a4b6c0318e771cd20c841d684a307292a1e459815d150e09246c54a87839e008454388b322424b6c0dd808d1a66351496d808d0376397c14b8063018e1b0c3df86fb24ae37ca6a2cdf7232238a2699c7451165092604b8248950f00842f488b3224217c429f81cf03760234324864b05ea2a1c68fc6771a652a1e54380e924b12a1e7028207052a448404b92db00c6031c35f86c10f9e1f44355870304a21d1471d8d7b04ba0d546a0840f07f51d1604b815d049310a40838a8707f9073e70588b3012e008496d81bb011a018c32b86531a8a038c14483f907fa0ffc019801f068a0d5468f829f039e3834703803f075a03c412480c701321afc14187cf0d6a1d1405283731a4a13dc1164d8ba326324a6bdc0631cee39a401f93329a3f008470d8d7b1a3d3516459809700424b6c0dd808d00c635ec6a2806f039e363c06390dd085238348e483fc9af703a41244d458042347c70d4d33980616545ff4d318072029268fc67700424b6c04681bb199e018c06386bf0f9e1ad42f488b3224217c429f80970c92192c0e78def0a3a2ffc0b08249085200e497080a29167121c72a84871c2222cc14480211d064b6c0dd808d00c60bd433b8d1f053e38ac078931e9a3f00842438e830cee384417a88b3051206ec6fc820700c60c8439787bf0df608da4f9c67705ea06ec8f448b5a39a031a459c021090e3a0c0ae8d1f1caa3844324864b05ea19dc45a88b301ca041c4f94d1f8042121c7418e11052e4b6c0dd808d00c6034468f80c701de03c46e48e2b05720ccc7204d1f8042121c7088e55063b1b143d88731063930b674185f10bd219243258c2c863b0c747414c2d8a7e48ac5ff4bf780c6461a18ec1bb25b10086046806300420c745fb8097224210d41fe8e731c2a0d54732803f075a464c69d80e908d60a2415082a31c6a37fc12e820704a201f4923870497ef0c74010808d00c6192473f842f16de0a2415082a31c6a37fc72c8e1501e2081c0dc8bf707d249f25fbc42f17d3018c3248be48d3b03c420e91e4863b023432481bb090e2dbc06a80e305120a84151831d1c16)) (q (ReplayFast.packedGroup 6 0x108462391ec869b195c32486511cbe3a54870833f1baa0c94551431da3e638ea11ac1691c1608d492e841f0e0a385211ac42319b211ac70a41698b46001c010808d02ba018c18e931d018e1b043e886d90e061d6c4818235069a05a472f8e5322423954701856925ea0fc4008801307fe059c129817d04b2097469780fb016d05a62b3931d063a023432582f517e2229c0b58169001e04340be825104b2097412d9235069e336c2b48e73242639aa1a6c23512060c7404680630b46001c98e80c70d821f443ad86bf0f9e1ad4010834d1cbe395c72a8097232610a45ff8d2e869b08d4481831d011a018c2d18007263a031c36087d10eb61c0c36c802102ba192432582f5114e05ac0b48011001e04340be825104b2097412d834d069e336c732434f9aea35046f6805b17d10d36325802105ea229c3248bf5011a034421684290ce24c1433b80b11aea016c6f642359206168c11a80211c3638241a685671c1e0d3c2dc8e18869f01bc1e0852707490d361a78235120600840ae864905b612ec1a6434f99a2382c4818e1b063a023403185a3000e4c7406386c50f621e2436087d10eb6008431f86490c9610b421486711c2212ac33b834b07da11bc2348bf5196215f4179834e920708d4351c2a316dd08d618e85a3004202340318235199e031c36086c30fa21efc36c87030eb61bec35189031a4e394c6f98e5f224239548fd92f50a260d2425a8e509a4f00842b38ccf063a023432582f517e205ac007825104ba48d45fb92411c09240e70586a3046a168c003802102ba195c3248651054a386c707856700e23514739867712060394082833f1b7636f2351c31d011a018c11a8ccf018e1b0c3df86fb0d821f4438186d90d7e1f3c35585a307121a8c69382f51be6495c72f4d278bd217c429f8021011a19243258bf117ea229c0b5816917de003c086817d0b4209446ba8d7b04b2097402e8d4117d303ec05846a39bde08d418e808d00c6333c06386c30f7e1bec1c492551c3508d618e8007011a1924217823525f21a8c6c28df28d47023403180c70d821f4438186d9085e168c010864b05ea229c0b58169001e05f4128825904ba096c5f48d26846b382c18e8235085e168c147925d1bde1a8c1d4808d00c6031c36087d10eb610bc01086490b5e16a406782550896004c8ca4235846a001c97c85a300420234031864b018e1b043e886d90e0639246f982f5114e05ac0b4800f02fa094412c825d04b6349e693921f1bad392636187bf0df610bc0318df58c9249ea11ac021011a018c324842f046a382c0dc80c70d461b041d483ad0fa2383436c875b21ba39242d78e11019e0fb46f8c3ff0895168e0038e250372168c7034d85840e23e612a85a8914719dc28e8cac8b470234031800725f2031c36087d10db200840ae864b256e228c0b58109021e168a351c08d0c9237bc93c91b88b47053c6c2411185ea2a3a003c02102ba1924003806f053e044420d86a324ce37c472f810701ca240c2d188f89be34b6c010815d1ce6311e9098c468d47106c14f838904922814351411182220c760dc8df51be2347a088c111000e0a7c037802102ba159c9338e6f1d1a0c747344e6f9cbe041c124917701c90c76325831c9cd3192470d8e0b0cee041c48180e48acf10b421781130ace39a466d8e729cd310ac7294cdb8c92192c17a867717e9159e217842b1ced044e2158e0e8223001c14f8021011a0574031811124ce35fc06386c10fa21d6c0898e6f011a018c003829f0222499c6bf80c700de00840ae864b0ace0c7617a88a719ad04460468063022210bc6bf80c7063a10b472c431d8d821f443ad842f085a19c2088c007053e0084046815d00c610bc6bf80c70d821f443ad81110227382c72f82491cae3952088c08d00c6031c36087d10e061b640688007053e01bc010863f0c92192c2b382f517e22fd4967816b0cee19d4734800f0226044466d90dd04a20c742bf856b21a1159e36287b10f12001c14f802102ba18fc324864b1c36334433b84ab04922fd4658846f08d2384417985638ace158c86851779c063952746c02102ba192425d8e738c9639cc70a8e9522420bd49878e7e9cdf1b043e8875b02ba1924732c4bb0ce300840468e951c2a19c473f8e5786964bd2727c05d026d347e0dc81bb1cb1335e08380e48a370a4c8c340078042001c28d841b140a49cc6fe92fc8a37001c0ae86490a36347c72c451b800e335c6f98021011a018c31f86490c9606ec28d8a05199e397c06386c10fa21c0c3ad8dfd1ca6448472a8e0b040e4c52701d30b11f137f672f8df30be217a432483891cc9146e0038df3004217c42f48649085610bc7468e52800f00840ae8649000e106c25d851a988f106c324815d096e133c737451b8a364b6c74a84250842393c8df451b88362812003cd45004219243258c47140a001c6ff8e050cee2fd417a8dee800f06e40468063188e281466780c70d8a1ec43c486c10fa21d6c35f87cf0d560084324864b0a360e248908dfd000e0bd45f8917d17e9001e1c48e1524ba06e40108677094e12f408380070752113a003c4bd0042023400383ed07fe1132522c181148937f60dc808d00c6031c36087d10eb61c0c36c80210c96386c8bb810705ea081c1f583ed114e05a412883ff013e05f412c80b71a81146e66780210be2) (ReplayFast.packedGroup 6 0x12ae38186d9090e001c31f86490c9633c467e8cc9040e0bd48e4825682271924088811321c2001c67980ff1b4a01b470a925f069d0f1e32486c50f621e24917800719e6384470d84211b4a382c33b8487069e129c25e90f71c260f1c904446f9c2a10ac1a7ce1b0be217a4707853f09564ba2089ce110222386c2108def00ce001c67980ff1b4a01b412491c31b7a044c1a780c701d6463469443f1809a03fc0368084869f192425d86c50f621e2436087d10db2386c210800719e603fc6f78e0b1c2a121c3648167069e00448e241139c3617c42f48113085a10ac2558e150a7e4ba21a2c0e50052053a18ec04d233d09261248295052637ca124c46f1c1508fe15082b882bb10ec5024007800e057432582491b5602540bd803107e2001c1248d891b56192c04a815d02f6045c6b18153021208fc368862701220c746f98e0b07fa15a472f83450ce206fc72c839f88760e7a338c0630d9e031a1a2c41b083a3334729431d800e09246c4831d037e06c47148e58863b08fc1248e25000e36246d5864b012a05740bd81171ac6054c368922d0d561f3c35f828d0122018c32480c70836107c18e4249847e001c0ae8649049219c403783fd0dee1ad48908097000e0574325834511f236ba1a2c09702ba192c37f834511f305ec0189262868b001c0ae80630c92369c6bb91c31b6a03c421280c70d861efc3a684291bd20d141aa8dad075a0e5423884bb1b651bfe0ae84291bd200c40a746f7886a0e7a338c249000e057432486710d6b46bc0104671847e1d141249121012e0f84003815d0c9619c48f88daf1bee03c4119817b022e1bfa338c23f049217cc2f48aaf0e8a19c41f0800700c636d46d38da3244a109407884291bd20d546d683ad23721a5c00582388ce34484003815d00c6192421a8de900620d548b38dad1b4e36bc6d18da5007e0eb4078807d0d561f3c37b927a8493001c3138249120608cc35a82491206192c04a815d02f6045c084823f0da208cc6c780630c9219c46c98d691c22054c04786cf018e106c96d88a7897639fa367c063239519c612489030c9602540ae817b022e042411f86d10466363c0318649012219c4063841b083e10848c24671800e189c338806300e61b0c3df86cf114e15a492848a78d7e1f3c35580631aea00ec0a980788ce319c46ce45a39c56381c2b48e3a849310bc1cf842f114e10bc0ae86490976092212aca5714aa0c5c5354249847e10bc2d1809504660574368864b02f6045c3a28063049237bc9768d811aaa37fc0478153247e46f2124c23f085e09242d1809504660574368864b02f6008c08b80310e8a23e437f83a704aa2dba37fcd911222359a12ac207011e018c289825523f6107c37f8d971ade1e2c0a991e291f3355c4888d828b471d14003815d0c9236c46d184bb000e369410380911b4e03c432480211b66479c47c4485890a4342124c42f073e10bc2d18233114e08fc368864b012a05740bd81170e8a09246fc8b6f9b2635a4488c1532335229e003815d0c9212ec01046d182ba03bc07891f51925092620e80910e8a192c04a815d02f6045c084823300c6031c35f86c30f9e1efc35586cf0df609245fb8d811aaa48ec96e42498c9602540ae817b022e08cc6ab8d83049237ba2d1c42f000e36c41cf823f000e369c0ae86490976001c6d18da5040e1074048828f01e2018c324802117c90ff697c931d1c0d09260a9922c847f001c313815d0c96044411f8dab1cbe02540bd8031049215a41f8d2631ca90926705823f82220574124823f053e0fc45f4423f8492001c0ae864b122208fc04b912107fa36bc018817a847f24440888ccf0492057432489030976192c04a815d02f6045c0848233000e189c03180210b46229c92e8df91b2635a41038153028a1b443d886fd0b2a08fa453c64b012a05740bd8117021208cc003862700c6024421085691aae360c0a981450da21ec436280c701de03a46de81911a51168e00380210c9602540ae817b022e042411980631c363a54453808f25b61b443d886c50b46031a488c24902ba192425d85e9022217c41c4853f199e0924003815d00c619240108b6f07c2025c1fe8031068a0d548b38dad1b6a36cc91283ad084a19dc1cb89110e9a1efc36180c701d2464c69045a381de03a42d143f18cae195432583f08493038c0888be90466192c06b815d02f604248d2817d0be617a4172824901a2038c003862721ce0ae41918bff188e15a46ec4c479b3a4a646ea4bff9b064a646de4be9800e189c0ae8db5049249b25b7c1110be617a44818aaf84660ba2481c0072631229e0318d9d249e35d2382c23324fd1ad60de8d9d1b2619c62b48d828b4737540c88d408957386c28e8dee88df0a646f743f1812a46940bd8023022e0fc4072446b82122aba1f8c0f9020606aa1a6c7490d5504462178a04804306f40e08d97046636ca003c3f10042001c074834d022234bc72f9193238e3952234cdf31cbe17c42f4853f1ca6147465541118c96008408883f19c16001c0778dc5069a386c010864922f638521a7c5f10bd219241c4851d0a7e473c656434d885e281400380f10c96008470381111c4905a61928bc8800f05a420d815d0c92001c980831d89763962003c00705ea192c0108a8e846b0974596400782d2001c010815d046a4b6c18e834d084a)))) (q (q (q (ReplayFast.packedGroup 6 0xa9418e8d20846b02f411a825f263108d608980bd1b56368c3a28da71b3e03cc0d98db323ce4c640338649085e16a42899312817b044c05e8e55046a074471483c6839f071c0e743c79cb2121c0038cfd02c638946ef86570ca6382c13f825b14bd08d605e81131caa02346e181af046a49cc7128dc301e637cc033828d018e1b043e887031cbe382c146800719fa01ac103856904a6096c12e8ddf234234ba1a7c5b91cb908d66f9823504bf10ec324930d23ed08d66e181af011a396420f842f1c4a03cc033828d018e1b0c3df86fb1c160a340338df4817b192412f90e104be02f408982351d0639fc33b80071a0e058c1a74389800e158a1a7cde51c56195c32486530c96384413f82f523750a9613180ed230108d6089825f017a001c36886ff069e0a946788def1bfe08d42558cda869f097c2f985e907110a9608980bd04be1b4437f85f30bd20ba412f8421069e03dc04980bd02260a94325806d01ca11bc36482f50ad212ac5f8434f80ce044c12f86d1017a1d140dc808d000e49fc11a8d2919e60d3c07680fd08560f1c06346ff800e195c329864b1a2a386c9638e9502c6121c13f8ded04b62cb2368c6ff1c0d097e05e81130cae17cc2f48651067e1b4412f8e2b1b920c9445193111cfd097e36885f30bd24c4412f48718c962f245e584870ad23a52368c113017a1b4443848a3800e341c0358e830cae1954324864b0cee308c5e781611422481c0d380f5220a39ea438ce2b1b920c9474186510cae0cfc324864b1c220bd45e58597179d020e25e80f5009a01ac0f2817d0166110404146f78cee308a124c181141627e45088249141d1b46699825e8ce7001c3258d1519e633ac2b482f5199502f632480bd094b038498644698786021205ec1130e8a06e4046800708d2341c6fc8e1100ce081c17a80bd0ce609467088e2b0cae1924329864b050634d412e80ed165a094459987030fa21b0406384a524b502f670882f51c56195c3248651067e372419280bd0d8f192c5e48649179e2f1c73f44698226192436890e10dee1bfc11a862708d112ae243804d220e19248708e8688d3192487081130e8a06e4046800719e2343c03384ab0fa21be48c3423585ea044c3a281b9011a195c329864b050608d4234825d01da2cb44388b2f090e0fa46ff80c7040e1b1a11ac0070c96438c11a8cdc8dff0bd432490e1000e195c329864b19ea38d4243816304fe376c59682611a5601348838e308def001c67981050dee07e426f8e128def481c87a46d1885e192425d825e8d9f06e40468e071a5236f40c080ed064a07945078a0b0de60fa48ee46758d8a031a12fc6510cae044c19f81690c4e195c32a86530c960a0c0d3867505ea1b3c36884871ba2097c69d46d18c962f24596832504ba348a367c64b1b7e34ac71a8181090e27fa33ace071a5236f470a8181064a121c5054169800e192c6798cf519d6438c17a81688ce7013487a4627809a01ac8cf44698cae194c141864b1a5634ec2438b2d1a4a058e02890f48227044c0b192f726310e260e282e882c70e24705838908d2397c0898e5502c617cc2f4856905d203340e281cd05e50e261c48163000e498468343898be617a4174846902c60e2408980cd038a07342b383c3241219cc02686268ce7033406c80848c4f192c31382f50ce639cc66d89ff0dee3752339c64b090e25bc6e88d3b0ad2060450046279c3634a46de8a451c29159e0038d150ac7438c6878cdb19e511a697b811282c7044c0708a0502c6395472f930b0bd237cc0708a051cbe394c28e800719fa17c429f86570caa192c2348bfd090e058472c8a4d038e458c0d241638bd2044c2f9816305d203845028e83039a39fc33b8e411859058e2f485f305d2044c0708a0501b207340b186cf069f0d3c70a4489820e10ac0724485820e0fc621680e482c717a42f8853f000e19246788d151a0a438c4518d0e82bb483c05241138be217a4325811302ba4c640dc8d1f1caa37cc7058e5f242615a429f8e5308d214740b18bfc82bb0fc46d5815d00410fc60ae8d1e85e7001c67e838900e2334c1e18085009e01349038d4914850bc6026808484930bcc24486730ac5044e2f985e902260ba2106c67505e21212089c11302224c6436486270226044498c85670da2484c1c486c901fe09241068e551b86334c72f8569078648241f88a43030234ba106d21307124c648e186ff041a37e46e491ed00ce4b6c4f983c3018e0fc40758d34841b0bd4909864b084215a44548bf1090e08346e887d10d82031c0758d3b07860fc237fc2f524260e2407f864b1baa25bc1e1920907e227fc37bc1811a811ad635a91028da317a42f8853f0d9203fc036864b0da239546f98e531cbe37f428e856917fa0584526920701011b4632482f50da23a0c6168677114d1b46036864909761b3e17a86490c961b3c2b48c030cee2a1a367c5e90be214fc07f8e771d2a121c36786d08db315a46f1456782260444364806d085a10ac06885f10bd214fc36785671caa39fc74182f50cee30b22b3c5671cb23a5417a8569150d159e2f485f10a7e121c2b386d108d215a472f46d18c960bd466d8bef1c0a146474c46cf87b615748ba80848d93001c2f885e90c9633c467e8d071a2a0bd42b48bf121c6484c29f88b31a091ad690391688c4f01b40a7801b22d1) (ReplayFast.packedGroup 6 0x339a1e7c00719f90f1e0038d12874f1a34336439f8b1a19b21c4d24900f10d3e20a844a86831eec386433981e248b20d1c41709b506860d1866b03410c862c8827e863b0a3c079832505550bde389870285e306e403392b084bf135487f425589be07ea0cdc19b00aa04fa106c1c709a207e20e7c4d103f5064603883a6831f0414225417ba3c6044e3c58732818f0a640dc82f5230e0c8437d87bf0e5d020e1a0865f067102060de919a808f1cd43b04021808e008404a80070c9602040e1817b0046006c8b48d0719fa02440e191a5031e05f40c88233000e192467a8ce5249a3374670828f00ca06f4020808301421adc3e886c1018e107c8708d0e8107001c12e8cf2810300840038083010233f2041c021000e020c0408d068107011c1fe86510cae0cfc01080830103073c0404083812208cc0038cf5246633946758065037a0c940418ce10216054408981cb1a1e107c8ea4113800e08cc6728065012219248d2817d03c21bcc3d886c5018e106c20f84bb1a1d020e0038cf319ea332432b863f0c92194c3258193022e3374141916704ba2ce459b81cb167a2c9c2b2856b041a343a040c11300d6195c32a8081233e033404141cf822e458c8b34145821605440a24047804208cc2f985e9008e0b9419992a8808f073c0108047000e33f4089806f2245094614280f90571011e0e7806f0042011c07f81130101011e0e7829f00de00840038d0719e6044468a810702ee343c33b82b90ad2108414a8007046633940328ceb0366024432480471362031c0a880eb19c2064c66e4177812a072c24240478d8a1ec439886c10fa21a6414a8007046633940328ceb0366024404a864b06460c7c33b8d0f0396484c0bd81771a0a042408b8cef069633841028047002908d60038cfa839f1c140104113809e025432b86550c9649ba041c1ab2349008601080831b624c6411a8daf00d2107408981cf1b4e36ac6d4800719ce03f46d28295238601bc0b180811b4200dc026805304b60b6c6908dad1aee03b420081bd02b9073e6d58d9f1b4e0c943288657067e0a8c0038ce72496369c6d286570ca6368413f825b14ad044e04181112631020e0e780210106044c712800719fa03f47058e5500de195c32a865302c602046ef827f009e0134903805304b6358c69782551ca1044e0038cfd01fa01bc32b86530225073e041802100de17cc2f482f7039e094435a82e484a303f42f185e90ca20224040920703f60bb423c83db0c69073e04182f701fa0bc417a8021039e0ff40dc91c300de195c32886530c960c8c19d8163010209fc027804d240e094416d92fb0e661e2c36f825f1c5635a469a8d250306273a12fc64921c20bd40dc932d090e336c2cc425185ee0084037808301fa19440e7865706760204026804f003a02241d4816306460bc417a83fd0372470c1518235048e097c28982db24d64bec39787330e621efc3c587b10e9a1b7c383932d063a37941028250863b06e41f5841f090e0e5c35742f785e20bd40418021000e0c7417b8cfa863b001c3248d1521c20e2217bc007046a3414151864b05b649ac67290e305ee343a178c0830042073c037800719e603f47088e070cae19543298163010209fc027804d240e014c6ab8d291a4a383412ac419030610044e941cf8106008403786570ca6040c12a8113839e044c152c103053e0ad212ac103053e05a415c4249838a03920e7c06f00a245a20b4c007066633ea041c02100de001c32b8653039e020c67e8e551c4a382c3518e5f0ad204040b48085009e0144026920704fe34946a489de82d3397c712800719fa0f6c1a740838ca2195c0e7833f0042192432580831c563724708832505ea2f3c5e586c7073e165c74140838ca2195c0e7833f004201bc0b482a50202020c17a825508d200840e786510cae0cfc0b482a501060bd412a8249012605a417a8255020201bc32b85e30be217a43248653079e02141ed83d90a6a1424178831d04fe02d422084b0863b084411742f18bd219442f1863505ea195443884e30a8a168c2b483251ba9092632b865305060bd4080806f0bc617c42f483cf010a0f6c29a850904921b6432b86530506192c71d8dd51a4a4c82124c2110459020e08086510cae0cfc1fe806f1c0e386c6de832501060f0c1788dbd19a2195c32a863f0c92192c0d382491a51020e7038dbd064a0c7470a80f3084206e48e186491c1e01a406386bf0f9e1bb41e38093010612c21e3ce071b7a01a4192831d1c2a195c32a8649034e4a1c367431d8c92121c37b42f3819a034425d42a58d46008212ac6550ca6192c027804d240e014c6a4841913fe28041f389fa82d3001c67a8169073e19ca0e7c021000e09540e78cfc84ab00840038255039e341a12ac2550042073c0038d15000e36e4679425584aa008414f926a84bf192c42042558042470c03780071a3e095467e8e551c16370c72c80ff083e121c0888e5f1afe15a447a82f31ca6395c3ad87d10d82031c075918d1a5d09560108111039e159a11ac4391999073e32b80bd01fe0a7c0378653056a044e8c68284817b01448924021817a08d401081cf2631008611a80bd1b6202440898dab1b461d140108da7000e339c32b86490ca6192c0b18da11b4a09fc12d8254804336ac0108da700ce36cc8f3800719ce01ac19181631b42)) (q (ReplayFast.packedGroup 6 0x1f4c39885709adf1bec3a285729ad317d4285850900be0d5c1c047298e5244cc6004d419a82118a6b3c5970ae1358e0f9833c9aaf1cc43b14d558f2212fa6a4c4f10069351624f848e9a831d343e5913c9a7702340488d0508ae1e0469ac76d08c534ce304913c9a63077c2634d2f8b061012695c4f109de00d20f8c30b0cd907ae0f881eb01c909ae154826a9a5304cc0c54d278e8a1bea691c64f0b9644f217fc7d3057e48e417f4d218e861e0a68fc2bf05fd3456048808b0809341e048808f1a0d344e940913c9a1f023404581db0311342e0e8833c9a0f13a42b94d0588ae12423a8c0670ea247fc8c78d01a40a002c11c4cfd812210843ac4cfb812603dc0724cf5803608a2679c49922620c440728093034d2abe1a983b9222907860f08aaf014133c602c80b299df016c1174ceb86960ebc673c397069b0d3403e43f1838e04141f84ce580ca11c43cb911302953386147832506353376303822e99b700fc07883b100f911ce147832508e510060768401008a057266cc4970355334e01f83ad072e33461a6807a999f420c1d69080999b12540ba801b0165332e21785ac9993072408e8172995b164420c4cab81a2033c2d74c9381422abc0f14c47837a490a616c2b51847038c2254bff80aa04ea5fec3d901110b9e1eb82e697ef041c15a452f807a01f2294c5290a5e17ea1afd2d103ed0d761af835d0bf52fae8cb823897d30d641c04331866e0cc43364a0f885a0f642274237840608dc94d423b941e08ea5f2c10705712f3e1dd83a0979713540fe4bc7865a19b25b7c6cb23512cf615082b096730a8415a424980da0922599c4df22112cb617a81b902c92c9e0f180a3155f48a43774a8786b20e0a522c03903020e22508c4370749283e8fe8398940b10dc88a49f9820243ca4f9c033045d274e215911492df467411c41a381ee068a13dc27b04f219b2488c4710295240e012822891f301f48cb851a846f1aac8d9823691eb01440ff48b588560642140c43901c909f6140866904f922ce2c086fe915300bc11848a786f2163486b850891471b2c3e748718d72474c921484181f6105405a47e38e12094a3efc64f0e7e0ca21acc35906ae17ea3eec07923321b623edc68b21e11f6635486788faf1c0c3b084be8f7b03b402182630f791f5608a814e8fa30f141d247cf82aa1b62173c6330abd068e22781a308950b8617085ef05cd1f1e11e87bfa3fa0e5a3dec08b23bd0576045815c8f77019c8c147b180ce22d23d5c64124451e9607592108d3b024434e47a3851a2faa34bc0690d2d031e03380c68f3f023c957479d8122395a3cbc41f23f11e5602d911e828b06c40a2448980e212223c6c1b11b351e2e0d892968f13022c69847858526486a3bdc647227d1de600390e28ee3016c114407d80c601f203cc06300f101ee031807a80ff018c03f45758c8615d22b8c6430ae115ce32185728adf190c2b7456d8c8615b2249c6450925123e322848e891719142454165811a059211bc067046d029604580a484a7023c1294167811a059a0b5c08d02d50e5e03483968143022c05043ef81220fba1cac06907290e6e034839a873301a41cc423b80ce08ea11cc067047108f6033823c829701940a5414780ca051a0a4c06502910fb604883ec8147022c05142d38c060b4a168c60305a10b5630182d488cf180423344658c021192231c60108c50b3e30182ce84af023c12b43f381220fca33cc6410cf10be632382f889231914248448d8c8a123217fc64705fd0bf632382fc85f7191c17d46298bfa18a2230c60108c119ee320867a8cff190433f44fd8bfe13f227fc5ff09fd1d9e3e387788ecb1f1c3ce46ff8fae1bfa372c7d70dc91a6e3df869a8eb31f3c99247418f9e1d6239fc7410e7d1cb63a0872c8e471d04391470f8e821c3a375c7410dd51d863cb87948eb71e5c3c247578f2e1dea3a6c7970ee11d1e3cb87668dd31e5c37447458f761eaa3a1c7bb0ec91cd63dd87568e671eec3cf45df8fc6177a1a8c7e306a11cc63f187a48e271f8c3d1470d8e6a1e32383c7b10f111bce3d886f28d331f4434c47058fa21d1a37ac7d10de9193e3ef864e8e071f7432746ff8faa193a37dc7db0c9d1a863ec864e8bbf1ef42ef43518e860d4200ac6a100291a7e34f80148d371a6c00a46998d3200521c4c0ef00c60e2237bc2f503720a5418d451b80ce146a36cc10f00ca46d2368c60324e91b3e32292ac8d93190493b46c78c0a44aa362c60521f51b0e08290ee8173024c05c40b5812602d2285c6070a150fde04b83f687f7025c1fd424780de091a344c6490d111a1e32486868d07192434146818c921a02342c6490d0918d63028634874301c41d0408980d60222059c093016502c604980b0816f024c05b414f80da053a284c6070a11144630385108a1b181c286450f8c0e143a042c06b010918de30286368c77181431d46398c0a18e2183c64b060d0c0e32583028603192c18046c1812a43020bac09502e905ce04a817282f302540bc43a380e20e8a1d2c07107491afe1f080208d6f001c92246b586b6442a357c05121d11a8e08091e08ce7001c68a463f800e343a2d1c0071a1516660038d068ad7001c6824567800e34022b2c00719e9158e0038cf28a8b001c67844ab800e33aa237c00719c911a60038ce087fb001c66e43eb800e) (ReplayFast.packedGroup 6 0xa648cd51c98a0e33ba29ec3a9226114e629e85eb0a71471e01380170c0e0e0c6b251c5a002055481a41958046005c0ca813ca2c7141c8b14871807221c40514fe780e201b47f381531f3946fe3048678a36b0d2c1f651a981b2008c0ba90d522c946963e1915b059d39ee73d862899cf004c0028ce68d8f1854363519f88aa455a860c06d00d6467a823c58f22353b7e30c82eb218136862c7866c99a70d1c66944c58fee46d406c80cb03fa411c8d28da100d6131476f8edc898b01bc036885710763b7c2628fe90f22054c8ad82d1057a0ba2815cff31dca055481551a581ba03648d25047a3520bac6d0806d202a46bc06c80cb03fa411c8ddc1550fed46d617591a8a35f01ac78951a99b42426406e80d923521a2c25c51a981ba036431c91a58c2a12e28cfcfe1233e3ab4036806b23430544761519f80da3f840358ed69fc33f840aa81571f053f867cc81531fc1466601180170275465e17581fca2f7054c0aa8fa09dbf215c0ef88469b4346448bd80d901ba12e43fb806b019601b401180171b423b3417581fd1fd6055c09d8f8a9b4345ec06c80dd09721fdc6d082eb1dbd4656467813111153b7e06c80dd0972032c0358023002e07f476f815102763ad26d0c0d90196008c00b815302aa0bac0fe813b1f411e3e6d0878ea32301bc03682e0a31b166c33c518b864e461e39f87eca30b005c012858d0b2208c26d3c3131b4d204e8ba83829023204c8ba8810a2f745ec3fb885310ae2134175884703be13143c8876b225620ea8c1c0db01960ae2404c81d10114606098912b22fb3924600517b8c2a1b1c1eb847aa2ef01c4036806b20063be40aa9036900f204c4038391101945d6038806f22d313b429d5163802e0094117513f897e1dd43c7513181ba032c227512b8262456266ec66519b933860d98ce0a2470a343dd46978d2e08e288fc2c522330c2c18251138392053a885c29b047144261cb80c50471441e02680f487a7014c1e9510588720e8236fc5271bed1aee07080d103f90a2e30e868282cb0a440769204801f0bd412e86bb02ca000c007828a8d771b7c36e87090d761e7c00280a0a1ab0c3486a46bd890e05aa145c28b0d79052e0db810f02950d8e1b185fa945301741c240f581ea02124c3c313034e336408b916492c71bec3a2856c925b1d143c14887861236a2412c825110e24b40988a28910f04b40998986904b258c4f7812f173920263f9880902661ffa40ec887103a04c44124887825e04b4443434580da0d12881c06f048e00ac072477d8efa062287fc64b061219b287dc695223122d645a83dea1ef013c04350f589d213f2879c5cf0ba2394a877c61d1c7536ae2bc849f1b5617642e7856d231619e26d5c49f0af236ac87750f186de35fa74ac4ed1d2943be24f848aa1d31654275856ca1c70c4c2c880af050543861ba837b006902e602c80b8a1af423c78183ad212d39963018e648f6f1d943db50d18c2e4306349863697d72fac03e50818ed21dd423b4f5b825e456274ac5530a113a361318f5a948b06bc5224e87a18a19ea741c0930052006404a813b035139fe7cc8f8f03023c9a73dc7c31cef456c6004e7385a21c8c3e6913c9cdf024c141827d0b1e3892735c7330e3d39761888093012a3972734d1330da1399638e86d09cbf1f0c8ad86d09cbb125c0f981a69cb304c41688e491ca9395e1f3848a9cab115c2314e5388c639461688e498e461dca720c0930052006404a813b034138f600c802b045138ee34786849c6b1bec35285bc9c630c3c04980190056446c66eccdd05091ee63dc86fa9c571bec39984fc9c531d142b74ceb883a33aa712c019005608ba70dcd270add386637d86a50b81385632386fe90f315e42c2887885f3191c17c4e13857e4432353c6a708c5384606a80c90569383e35286fa9a6b34d43504e0d9b021182705c66b068538262fe86230f861e6c37f85d309fd381e0c18f529c0b4bac701d199248537fe14f8df69bfb2b54561836d156537e62e685d908e9099e301915b0dfe099c16a42f98afe092c3e9923905f137de10882469beb360c18980b29be712e4066844c87e747041f94def820e11325e7c353179d379608183330561378e048841f0eb1377e14c81c12409376e307867a9bb3040c0e380e49baf10e41d24dd58856112a6cfc5811b3d1f863f087c09ba30aa486d4dc98b7e371635287c899a333441ca471b8e36123235ec25d01421af49524dc38ec21c0a6dfc10b021e3c6a6dec12322c936ee0328e3c9b73017c283822e9b6b017c01a4db3840a098495244f389e60bde30f85fa85570a2c15582f7254936c6287858d0b1e02e26d7c0e301a2091c00e8084870f10c41c34dad8362475c0a44dab8eb61fac3c187450b2e15b42e68678857703e405a42b38576033c1594739a2661ce26d4c2c50601369e24c80af03553696541854b14f9368e3b48da1a18a19e26cfc4e709fd365e22a8d969b3b1b242608d9b8ec21faa6cbc6c908c61db43f3413f8d2619b209cc13f003604e26c9c5970cf5364630c86349b1f16043e94d8981f611321c3c35b07410dfe1bf801f070d361637d86a50b85360e07d80b49b031d343814d078af6341a6bfc76b0f3613f42ec84608927128c2494d7b88aa1dac2304d678af2359a17ec31705f935de2c186a09a2b160c68a4d758afe))) (q (q (ReplayFast.packedGroup 6 0x3be40ae88150c5e15242a6881082bb01c4035854f1e2104f603580710a7a04d476d8f0f0a820094035807100da3b1c0a88ef90c6608b41da413580d601c426f8f0e804b0ea406e80cb089e04d409e802500d6137c8cc8ea8804b0adc25e813502ba04f410583a900e201ac0da8025046a33dc7568ef91dee108c1a384d709521ae47508417033e46ea35cc06b00c2022c07583e305323bd2254c06b00e23be40368ec308e2108c06e80db0ea61c341cd84a90a26147433785b11e05009609a807100d600948cc8eb0882f137433680dd0196105c2254025841604f40ae813509ae1dc401283a900da01ac8cc8eaf1d4e0eac2388eb70d7220023b8c20b10ea04f40ae8135004a1dc4445c4dd0cd921d624d80dd01b201b40358027004611bc6f4916708e21de4470477180d6008c00b813b19bd1ae60358023002e181431986911d6e3c341e388cf026e0dbc1b5849711ce0e7c4614279875201b4035846f19c63b141d58ecf09ae13743198f7a804b01b40358279004a3a9c76791bb0c66473213cc06b07564664757402588e201ac012887504f2222c75b8ea50ee23f3435c8ef2911719ac33286570cd2005c0128633045243ec1764279802e009413c822890eb11c433483a91eee19a40358eb71dce14447e688751116088447342b7826a01bc03591991d5504d6038806f026a0adc8cc8fa49ef7200433642b7826a04f4105853d09be3dec0da919900e201b47c38155056e03bc8cd4f7b80e246647ce4f778c66475a400c0dd01963e2a052c26301491ffe26f91308e6b13b4284422d8e6a20543e48628826b14f409a83ad02ba04f403684df23323e140aa8f9a826b082c1d4813d02ba0eb41d791eb026a0676238880c826b001c06e80cb00da008c00b90011b1a3e148088633102a113c31484bd092a137c26e87c31fca456c07781b5026a1ffc0be8c0103c62004378830d248e19b494d91851fe105761d48027002e0e040118017027605720cac06d00d606d40df8eba82bb04f40ca820b033a14f48f8849500d611a41ff842307521afc06d806d1f2a105426f84dd1e323dec33681b502ba0cb47c0415d80da01ac75380e900720ebc7c6806f1efe018400b8025051a0e3c0ae822d1ef92f1e8c18335866a2f1a116c2590a0e08b2692c63310e30ea423f42b780de01c47d282991f7d067609e820b075214f48cc84d700e201ac2b586bf1f2a137433684df004e005c7ce819d0701068e1868174833b01ac0388eb100da3e1c0aa80ef037e12f406c83ff080e10547e48f2d0122107c01c819d1f22068c8d1817d164d068e03580711d6203bc06d80cb00c20bbc184830b056e3efc2398fac833b055407781a2832b0ea435f813d04160374065807100da009c00b819d1f2a0e041ff841510e23ed48018f75037e065422748b98e460b520cac06b00e23be4074806d200608d426f84dd22ee40dc336819503464092438d199075204f410580dd019601b47c18471089e137c860880c8acb121c7c7419d8752009c00b8411070104f60ce83a9004e008c00b8565092a125c1c0813d10e115960ce83a901ba032c22484110aca21c6038806b1d663f2c1d68fc48acb06741d480dd01964774224440183b6131a0d1c10f10e106768e3820b09360ea406e80cb00da018401288b9000e349429e81a3075a0ebc8f484010aca3e247ff900d202e06740788f952392136c7f9844b1fd200f41ff8415036a0e3c7a24565841647c40d1440189360374065806f00da3e9c7fc906120d206742388400834701c4037906500e201b480991c700e2068c84144018aca112a0d1c20b037e22e429e800709360ea406e807100c20a348f981551f9639b4822819d09b63e5485581a31f423ddc857841f0802097483951f3851a22e4078820b037e466a8aec62322ba0b426ddc0f1051a1d646dd86ab000601e2692c071041601b484991f1200922e6105807100d63c3c03691f11d95159603580250d7e3e548e48415050e21d445c866d1a4a159245cc5410c621a5434688eb117223b485e8dc50e49067632f819d09c50cbe34a866d065e138a8e3c06b23323acc8cc85990752036c06591f3075a471c7e2913117ca3e5487d82b4a3e701c47e551f188e2214a859d0ab076242ca856c3ad075e42b28f7c07100d63c3a8f6c2070f753f3601180171f9947ae1d491e6a3d31afc73151e1852648523b8c2710ee146ee0118017027946a6038806d202506760118017033a04d28bdc027002e12541c04eed861605ca35cceed04ba21d21c7c28d0406098c0ae80a5071e1ae49298238865b0cb45f24fcd862604f27e3c6150c691afe01380170c0e0e0a2ccc0dd00d6009c6f486bf0b3137e66fc851e9f430374065840b0895082e8cc820a9f2b009c00b83830b1a0e027c5c44b0b1a158275ac5d105a1082e038820b1f9a14f42678fca8417478442b83a904160eb475a806d099e13547c491bb1f3d3ad68e3806b08d201b47e78f8b1f8e137c26e8fa122f6479c2098eb523523e528f3c0dd0196112a75ac10f036203bc1ff84151e6621c60c08870841701ac75a83a9041613142408eb2841701ac2678eb28413082c10485dea3cb188c2ef87c0a3c312f429e51df89da142a8eec023002e126409e51d78ac2157c276850ea39f036c06585610b1e0ad23d2c08d0f49473618882eca397) (ReplayFast.packedGroup 6 0x244047826d0b1a231c3218d270ae2359c87485930d7e2332136c26d0c06196c2bb890d0c86349c048808f0ae2359c8748593121e1afe42f86978c361a0a136c26d106e1644425426d8aee023c045822104da16ae38591330e1e180c16785d70c9d16a616282e28a7b190c6ba44dd805e006c11744d79c7200040068cd087db160427e43b582aa472a1c6c5c31b8a18a21a7c0f1056d0ce607d80b6865f096c18e42b799ce1a5a158c68d0d0909e62bc85830b023182116c58516a5088e4618e07203d082e309860d0c2233120cac54d032907de30f84ed0a69078e5c48c370266285a0cecabb032b153c582413d86e20dbc55840f5809a0f6c07a41358c1245cc33c410d8a464412075c1b702aa2dbc3e740c19366271411089b4817716a407185aa81030a7c123406180b202c2020c1f921f607da013c58709f9009628e910a800f0ea4898806d004e001c0408025026a0104030901509aa3fa40ab87f680c30ea40368041075a40348bd834f1e8a04a424d80611fd2138c0c281570cbe33643f940618752010403683ad201a3e548bd8d9500d611bc24d832f075e405c4088fff069e3d1406c80cb09b6458c7f9826303ee0c4c41a404180da01ac76540278a7a001c09a8081004a0ea401383ad0082018401d84d7099e137426f84bd00da01ac23780dd019619b41588f951fca403c7a080ef02ae06d46f8813c80c301b435f8d8c80830ebc1d684cf09be01bc0368041018202ec0308157036a40648078ffb22c608dc7fa406180da3fac0e08fe280830ebc1d6803b099e137c03683a900de01840208fe51fba3fb47f5834f0de2108c79c8fdf011603a414692bb0eb248a437a86ab00f2458c7ed820304c62024096822280830ebc1d684cf075201bc036806101de055c02091e701d6403c7fb90111e82108c37882b71ffa3f641468339011a45fa075c06d00de01841a784071e923cec7a38f430de2108c04883b51e7d01060ab80ef007612f409e83ff23d5009e26784df00da01ac003846f026a020401283a919c63aec7668195004e222c075878d00823a72075c42300da01ac0658017069e37d415b8ec507fe103475c83471d9204340bf848707da46ac0b3404180da01ac003846f19c6020409a80271116137c2678ecd032a108c75d84d7097a00941d4804101d606140ce8ecf03c60964189881d1925078e035800700da01bc75f80810a32108c671846f026a036c065822d1d7a34041058ec0833b01ac036806f1d7e01843788ec1051a4aec914880901423af412c822c804f0ea43348f9504f1001e3b883a90ffe0094409815301021dc41d48893004a204c0a987ef01020ebc1d680270ee2042c09a83a901b601bc03084bd09ba133c26b887101de0674831838d000e078a0cec0251026054c0ce808090e301bc0309041205a410c0df842308e21bc46dd90309027009c3b88025026a0204409815110e20ea403586330ffe39841d58ed890271dc404083a91026224e71384809027009c3b88135010201ac40988150c66203426784711e160eac78b48138ee20ea4403c62108fd009e3b881351a4a009a317c45708c1009e1d48771026a02040128813100e054c01380170706224c8ba862f08fd224e037806b1cc2224c28c87ff1da9224e46a81311125398603587ff1dc1389e0ce84c4902700940a888078ee204d404083a9004e005c713862f1026201a713c3a908fe1dc26e1c679218e44f2680c2032245311e6e184c6964f133c2594903889e222e26b888a8f1b022c047806b1d3e023404880cb00d6005c15b8df5081a3b4a0f0c0eb03c11bc62cc80dd01b6032c3198be5239e113c2b082b509ae181c87d41e38362042c3c691d30de2078c0f3818506462f947b64007897a06c4077800701b6032c00b834f0f1a474c88886f10d62078c0f3929b02fa0c8c05882b91c4e09ec82a478d833e311c852438d836203bc0858339051a1aac92386cb23661e341c8838d1a01239e22f85fa8ee31dc401281530fed233e35591b30479230e0c2817f1e9d21d63b084c68ee302043b88875071a203243ac77100d6009443a8edd01021fbc0d8806b00de3ba408583a900c2051436688c323aa03ac751834f1e120d1c024815d1dd5230e037806b1dd20a6478248758ee202041d480dd0196113c03584d5033a3c4a3b8c06b010200941d480d90196054476e877103fa1354789847123291dc63b89130826b009403587f7026a21d40a98efc90eb04d40369004826b1fdc0128129026a43021a7c0dd01960d3a408cf950d7e037406d80cb17ca112c22782b5082243ea34cc4070895067e0df8471028d02064088080826b0ea43ff408180e2424c0cf80710d3220448418811004a04d48d48153010120461d487ff033d202613180a090030aa4195477183e62022040c0f100e201bc036901320ca429c14680808d7309c411646998666460a254c3b11cc1067e0128135033e04a47f387f6882f160432743b586720a348bf42b781b2032c0118017032e3bb4058419f80e201b40cf81b1036640220cfc3a901ba032c2278135004a055c077803b033e1bc492380788563135c20b422d802e240a105c3350561067e25e8135004a055c07781e3004a05f4404415d811e081c34c413d830a2c9a09ac53d00d601c40368ec7004a04d476d8151027a47bc03580711e22)) (q (ReplayFast.packedGroup 6 0x12328e4c4a11d6d471e1548b50a37f459c02c81a8a3770dac70651aba1c214228d4c2a90b7d4696017803308bd466e1bd850c9ca304c472851958e261eca8c6c5411b0932ee2ca8cba94c329841548aa4a317034425c518586d644a28c1c6430dfd3e5624d8f94a2ff04c472a517b89da14328bbc49b0d0945d624d8680a2e7077c1954b218936122a0f0c1b503c12c5e24d8e3a8b172c5c2c58b20a2cf06940d480f70169458e2cb85bca277173c70642f78c0e13b417b4cb18c8632c2691cd230e460b3c2eb85d11a2544e685986fe845b15e411650bf8ee61d3439187cb217d44c6322864318e544b604a8304a247053c1704f0b8d9e1274785511387f210cc21a8e72a21b13ac2ca856e976b19143218bb499bb153c5384b958bfa33722c5c58b1729442e04a8302a20b10ec87e42cb861a0b2c01a817106090b2e16582cd006943a6301910ca1ab19143218cae9a471f346914f439e861062863c0fb089d430625086110b2e19e2859c5790b0a2d925b6c57916d918ee2a8863a969715e45a550af8942452c8df50ad83de0cfa855d18b0cf51c966e487249be304a46f850a78a7614dc21c91149dc3163477050a58c0e16347ed506982b61242832c2c520c70c3418050618b2e15b42e6867a996319043228cb0a0ab08847fccff91c113f663228fd8a0831bfc818c737065540b6806818c96db16145b6501f8942458280cc26305a9404e0eb9142a01f0d541fd4b4b8b0616145a54f9b8ece1e02739c68b1f352dae2c2858116d537d66fa85cb0bae39ca806c6030dce1bac899864f0bae0b4279fc49f1e7d40261108a60a00708845344df58bfa37d27fec5fd1a253fee1108a5e8c4b17f43124ce58bfa33926facf7b0d4217446fa4ff98ba23b1a5a7c459169d3fde1108ad49feb44b43924ff3858a0c1a7cec2a71f393fc622c8c6e9fdb088452b4feb86e23aaa7f3c6010dfd3f9688790f49fbf04c42314fcd8e463f327eec36f08c13f6e32590d4857b0af41804fd988ae38326bfc3711afd32562518c949f9b17441674fc982623b527e3c12f12d53f162f085e50a693efe79684711e653ef625086789d9b11547664d498a22142c1be8d489cd739ac16a4fb18ec2128425f4fad8bee0c127d2c47b0c6938363008e0c9f431804381874d22553946728912a9f3b0744195496183b607544b04f9b8c2a1a027cac6810b2615b21b1c6090c823dea1b0c36106c522e645c864e969315ec5a44b178afe15f458b4f8d86120c0a630cc610b12161c5a54c6196d6162c6304b498afe15f45a44f8b82663b527c3c05701653e160ed87de9dab43cc76a4f8181f602ca7bfc7210e461d3432785d508c93df630e86849a4b34942324f7b8c06344a3c9c4a10f2513ce32582c509e53dde25091429edb137413f4f4f8c8613a42bd8f49a21e13fa4b1c64309d215ec4b141f18c9607c27a3c641188d3d0e2148de89e8300c46f44f3f8942322a79dc30f027d3ce62fe85ff17790e3e076838e9e2f1a2c6ba4f11a3ae1442785c67d1aa93b062c08ec09df300c400f813a8887110c0724ef58c0a1a44336496792ce44f2432c13110c93bce094815b03513bb632184eb0c164792709c6470c06384a774c4651adf1d343d047718ee2171c2e48573125a12423b8c7d31ade44dc3b84ee78b260a2a770c3791d293b6e1728ed9839204740ba4ed5a27a3b4e3e1915b0ed6349a767c5dd08c53b3672484629d9304142274ec7a34a18a2762c54b0b7d3b0e3e286289d83152c66e4ebf8f8618a275ac6ff0d421f0c8998eb50c453af66cf84628e6b154439a4ebb9b0211923d3c7a71d731ed42de4eb78c1e4632615c59b18553ac62cd8c809d5f04cc09889349d57115c682913908c1247e0998131123d350622a8d409d4f007c1174ea58bc219b274fc1c3067d04fe302813e9907037c0fe445188a218a23f0c595190516863f0913c8a3f0e4428f457589d616842ba4d9d89420c5c0ed8d9c9d3b04cc8ac4e6186de44a26a0c1331a8138e61bc850e9a8318346a04e2786fa089c2874e079f623ef433b8fba9beb44cc1684df38bfa18045d14ddb8b36376a6f8c21d05a936b60328dac925704c4099892a9bbf146409a4d6f8c8635ba3bdc3170ef5375632086ff0f861c926e2c5cb0dfd36ee0998dab88ce367e72482d49a0317fc680491d83be24726c6c3c10a7e156a6bac6150d093406321857b1a01349e2318d258bba0b4217fc64705fd34062748d6e99cf1904672c6091a2532fe2c08cbe99bb4a043144cd18c1a344a5bbc6470c862dda5e2c6410c862f125e3c599178d261e24b8986801f0a3c00740eb81de03aa666c66119b9059604581649927019c6ef4b6f885a37ca4e2c1bf19c9243e14a931691ab17dc18340a5808602920aec06702b9230e85690b28d7b165c6d541bb83761af2449c1071ba921c624b8ccc89271164249479f852a1e7a3cec41d0f391e5e03487969097047488948358af243a240ec5431b3d051603281448f1303a43c448138c9605e401891a310230384404cde900411ffe347828a8fe71a2c7e346c183961b023f7c68b22751e3628e82b68ee31764248470f811a023c68f46f5886e2aba378c6410c8a240235fc09111d242ec47b426d84da20f2202c6030c8e1bea136c8630aee09b432186030122022c37d8743080909b6301865b0aee) (q (ReplayFast.packedGroup 6 0x3d223dbc36d0b7a1edc013421f843e1b42392c597067e0a9c39247a78f4e15b244ac40d1b11215e34884790c69214e8a1849b1e2d20e62ff8e28869f0a341a748198af2160c56448158386025408291d88d3f0d24025869e82bf018c0af480d812609f441c4755883a0d2c1ca45a1837e2442262d2970e6d11b63b5875484133b34600410b81e201f200bc01701b20374259401782161fdc00b810b028f3c5c23e4017a1de0364065806d00d6008c00b81fd02763b2a085c10b028e188423e414790a6215c0a3889511321284262414791b2215c26284a110d5042e06e80d90972215c8cc810b00da01ac7dc92992131042e8cc80dd01b212e442b807100de01b440c8641101a17f43048d330f8243140a384a10d9246bc8589067202a3f3c14c846d11fe042c0de8153248608244b74147901a20648cc80dd01b212e4470800700e201bc036806b2162419c80a8f131f9e24242d088ff084a0e6408581bd02a61d3c8888146901b20648cc80dd01b212e4036806b102a23ac4068ecb01b2032c8cb481590ae01b425084c5235e40547e78153102920668cc889911da0364065806d00d6206476581fd05d6237448b52978e4e0bea861c1610d9d0bee15f82fa91bb430c3e1876b225623726efc45508e923fe28e8dde91b3215c94b80dd01b212e446c8023002e205409d847d02623f3a470c85711fe128424f88e0a5332064250880ca52f245c25088eaa21f443c01345df8c8e0afc2ef46a78d4e188a927c07100de01b48eac61f20da17dc17450f58a6649aa487c1b9121d401634790049bb702bc6ed50318af6493a713c5911c4d03b62bd90f4814b03b405248938782224a112c58f04492fd63208bf49e73180c79c48118c9620421c7c069071d406614e92e28f7f01948ea4473836611ca358c51d0f7e0092002c6fd0d6201e400282388c9b01448a74267a032193413282672061406637f86a10e6e44cc80c832aa5130abc15680e4826f01748938136a50f449c93152858c36169c341527f8266300293ec10524d149ee8af9135180149662a39258a1570cec6ecc2a11bb14016184833c8e731ce493b4c678af2160c6334fb99f723bf40a9900480a7014c0434f0f862e42aa784c093012e1062461c8c31e123c3c78a50b7a16e42c41d78f12a4f317b42f78126a2170c34885400f81da003a8fec5110a1613bc1c045318a6217ea66cc31103e633628d0c49b09c541b630f853a844b13c4112850a9907033c641506b8386459282bc1ab034e327e08b928a87f303841fc80208417082c64f504f89421f5a134c24b04d13f867f08ed723423ab2826c2bf23f906860e581a09edf29d4538836b14e52fd6322864717e93d8e32f81aa9d1b41ac746904c9eaf3d5c8368f6f04c2415a7abcf5704b6098c7b14f579eae097482751fd862e0bea7f4c66d2546069a7c4c05f0a11084e2fb821323f933d60178cf48b3316640d381ab012a204408b805d00420d5401a4dd58bfa375276ec3fb09de0d542874ecb9d963e7c75981551f113b2e76e8ecb02ae3fa276ec15102a63b725bccb791645094e2b48252902300cc017881122c937ce3018df2a4ef0c5c1944f0f87563c3a93ac61f24de17ea939c03b00f549c615f82f8978704842fd4b7996f2092c5e1526f858e49ba420c05910813bb62fe8eeca4df0b2401a526d800e2122935c2a3048d370e83a90a905ea409a484c6091b8523fe48488ff093a23b217fc60305fd499e0ab8eeea437486c4cc84a3132526864d0849d132d135e03484d6a4c7017409d52618c32497292fc4971de9046608c811b0bf51e4e0988792a4bb0b241714ddb893232b24c3c3171bb507ae0f580e5014e261a92dc31714d949662c18624a4af0bb48914c9f8c16327a92ac2a10d05494617682e0971715345c5524f89d215b2926ccb1245d492e321922ea493187c29b52458c1a1892920c6410c86321a91fc45708aa3062619c371186548ee1108a5a8a3f165428f52358f363ae28e5d1cb0fa511de30884770cf1461e8c3867aa467185c34884791fe3155431a471b8c22128c22c871b0cf130ce1b78c32969f115c5a7499f98ea32447d0899e9e9f115c7f8456f8a8616542b74e91888a10fc072492d925a4322668c5fd19a111de74884768b4318242d0456f8b1217fc37f87d31e9e1ed439885bf04b615ba344c49b0b261a22917c5ff1d8148b68e587189f3742b40724e8788b23e6c24644039a42100a3d9ce870f651d963b2881c9977165c65d522b844229aa913c15b034922a602d88a8a44b173c2464ecf82621a84874876d1d9d488e09888b8a4431bfc90fc7371001487630885970f1f1e3c260521b893e12844c8456f89d215ba5b5c57916d53f963218fe4a42b19143218ca6a427077c43a521181fa06aa714c6fb09d238a239cc73905a135d634587ef087635d27cdcf9b08ed110e21984b286c310d41b08de8887b10f4221428180e20a02907c4651ade43d2904c3e70805318607e808896932d2463052038bfe3d3a5ffc1a517fe069a6d5c1311b5547f6284805f0451420622a9080a3f7155c23d51f98aae1fca8fbc6a50e7547d62c991f3893639ca8f8c5930fdd47be1548a9ea3d705442604ce78bfa339a8f4c2a91545479e21983f8a3cb10a41fc51dd8b2e1c928e7c2a90f71473670790bc9c330aa470c51cba26e) (ReplayFast.packedGroup 6 0x44c07887dc80f33c7479481c31e36085c791830705ea24ea004ce9b02aa002479b831f07a1002674d815519a6002401e84d71e3d00260aa80ef035a14cc03c80091c0514ce0058063035a03bc97991bc87a7037c12385251e6a43d47968513035a033479883d31d360ebc2998f3308464b0478c847125be0e62299c1cd038e3c6418f8f1c87a73cd40ff83d300a245ec921894a87a314cc79a400b9e62002c3e78f1c8017055478c8f2725ae0384270800b1e6a055478c8f270c6636e479680ef035a018c794829d03923c6c046920523fe1f4423f83a907a24b1c1cb4db9878a11fa3e8c5130a3a1f4479647cf8f9e002e793800b1e6113866698f308017334c0058f2109c24b12669c42508423cb4797823d877e1ad2005c517053606b411e8f19038a3c74077800b07520ebc1d88f2d251a3caa11ec29b035a055478e81c3038e3c6c7998f29011a08f43d886fd01e24b4c3eed0191e4913860aa8f1d1e4e1384798439988e20e62270c4e10f9f3cd407080cd0dbf0f5c1f244e1819a037c2dc84e11e4914ce07080df0a4a16b226bc31f1e6a3a6c07780df04221b7c6fb8f2d0a26149479b842519a636e4795431f863e3cdc74d80ef035a135c78f803d0fba01e478d86ab03961b2c79992b708e23cb47988533077e375a26bc31f1e6e3a6c0778f2925ea3cb41d784d700fe3ccc35581cb0d961f3c78d431fa5da3a6c0778e051e36072c7948f3301de06b48f18113203105ee077832502f60c7a97ac0df0a6637da26bc0ef035a0ebc238842309ae0a547914e05a5e63a6c7028f2d084a19c2702c10f25e63a6c33884211e5e0d6c0d680e11d36381479583b7222919c6087808d035a19c2979c29d1e514bc641f8f2925df0a3c14e8f251e6e041c2178dc68493040c12452ed8b723c92974ca0d1e614b9e1d483b107420d4c79552e581c6037c33786771e664b7425c414b847246740a54bc3823e2f0a971cf2f12123cb2970c3bf1e614b7e3a7911102914b762678f3082e705f40b952db811e0a54902429385263c8a96ccf2725af0b6c7904db586b236d2968c06f1a3a346494d80791e3e00dc108803f006a0d6479552cfa58a3c9a966c84b1e354b2e1ed8088a58f0d1c79552c585b63c62960c2db1e4d47b604791eca56706cc7944beb8b723cd2005c51725660006000800b17d510de038883f07e2169c21b52bf8d6a3cba21bc1c7086e135425c4f4d8e520bea38ac31d064a06cc38a4e7f8c864afa4e6cf4d1cfd255e56e8317151925564fb898e9237246c4aa89d5026227324aac12d025e2c6248dc957123604cc4aa52bf8c8a191c5f851c5a38a3bda95bc155029110e621c90f50a6600cc0c847bf811e1efa95ac47d1c8542c602c860706aa42c2959c29b23713f1e30282ed1ab93abe49c894302662462515c439032127c66ff8284872b18141768cf6802300441ca492f925e28ac09889f093ef3abc7e389f6954b4acc4e1c9c303be075c4dc49c3954a07544e152b3929224f40ed89189fdb29bc7f68aa6a5630c4409c52af81fe0222956c01d00660e0a954c05d25814a9e1db8508922b19043218914915b191c32188aca54b027c099818ca54704cc874529983aa1c0c374818688c7115c09784628447092c04b8093012a027c7b08f4b07ce058445641818446060294bc12d1be9436617682e49ba300b4014845e8f7f0a543df4d81a2b218046c049638bfe258a42ac59121b117be2f785f70a6921462c28dd08e730afc39c483f812a3fcc422883f0ff621548c08850a4873c7c27c8f2aa44b02547f9521b812a3e326a4c58d1a9147662c685089f370c4c7cd43a78c920e9a059c28501f202ca8d7c6430af23ff23dbc54d0f6d461e18b918724ed04ae161812b05a1466630391989d8b160476250099b8e14da4f9c05f13e60e0a57cd00915f14666139822aa32f176c1674ff794b6181c7fb515f8c0e18142b04f9ba5123e6a82ac58920a944d60f984e2a163103c1c250ab882a33c2833ca2f026227d24d0d21b1342269a802c61f05d135d66ba8f170fde0c2434790ab200941862c98682a037191435050158b1e142a6ecc43b1bb1147e2a4851e9fcb0b0416847bd864a0a3c3de4cef842233ba7e7c0571b05395e22c8e569e9b3f947e78f4c9fff16342884fe5830a3d323e3c51905321f1a3c6c4250f191fa6199823e8d5302ec2d6843b0d09171e32185790fd21d142b690610b8e1aa23f4c7e90df6171433d4fd788560e9233cc49f218a44dc91286789ea3152c7f2408593a6007c04241819e623e4c0c08f9e9e9b3d440bf8f4c9f9f060c80d4b0196022c142a18b0a9e932c148018a829603152c2a38b008e2b079437987149e273bc40aa8ffe9d9b091c16e82189c530c440d342318a0e08c2704c6210ac136260d98fd687d7204c1f54bfd876e4a325a1c34b083a0e5a03dc03900f52b262c285811685291e06680e108950aae047808d1e950816102825b055528360808bfc94130144117822912e7163c284496f948e24bc0ef8a0c924f04041ed844f220e111c2148418922f13b42a8850a9223013c09d40fd81fa07f2484c43106b606423ddc751072e003600680130f7523fe47f81df03b6249a47fc97303ae2822476c427097d23ae89a915e8463017c11848e1848608a246ec6190c6d23662a588998b0217fc70485cd0b96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94c14f8f231e52073c792425380fe0d6a093c11f1e5a009478c80230052001420d842508463cdc79982a324fa121407281011d3605cc179407f804a056c93c807f063e3c9414f92e917ca0b241728e9b066603bc78e407f9e5201fc79a8525023e3cb479b8425004a3c640db808d00ca0cb4084802300520014875923d022611c4799812704a6121479242539e5201fc79a85251e6e047c796842504773c8c0e7c11f1e5a009478c808d036e0424196923d1e6211c4799806521d6044c95d91b1165a0bd437b817d08e60c8c0e78f1c824f3c8c972890e80ff3ca40ad811f1e5a009478c8023005200142a0812705460e2411d841b01ca041403f81011e3a1aac4518e9a8477009408f815b0a82049c15183891e3206dc0468f2d00ca0cb4084800521d619d408991110b423ccc21d823b0cde12ea11dc90f1e45049e93c85ef0a6a17d4093411f8856047a0b3c2531e69000600087b0823f00c49709114823b46748f04067800a1222012c031004a3cdc08f83c502ce009479b82a31e4208ec0b380251e6e0a8c7908067023a3c6c1508f25063e0ed4071808d065a00c492984e12409047e0b380251e6e0a8c7908f2305423c9418f8f2901c6047478d8121023e347468c85130a52146c796402582ce0f4c792829f1e463c841f286f9004a144c8f04191866648dc798402587ca1be40b383d31e4a0a7c7908f23040e06440128f2c8323059c071803103210f9608e8f1b02ce0f4c7928f291e460bd414f8f21040e038c19680312432095c2b484d687a74b6401883d3084a3cb410b8bea87a70c7c00d83d31d3616e44fc8f3487a70ed408e8f1b011a0cb40b380e300620f4c796851d0f610f4e0c891150a260ea48dc43b5823a3c6c0dc8f2882cf3ca408e8f1b0212059c1da86dd07ca10ec21a83d31e650f960b38389023a3c6c9608f210242047c68e8d1907ca144c2948f2d1e46146e0dc832d006247b4270c41d09af37a479743e582ce047478d83b525a616cc791866f121d0f4e79781bb05ea3c8a1e2ca2b1e590ed60b3811d1e3606e4046832d25823c8403383890cea106c37e85ad0a260f121c4c02300520014073926882cf047478d81b90212008c01480051e6e0e2407380e5085610b42148f2d1e663cbc33b848702ce1d7c3ce8f2282cf10b479984291e5e121c05f86dd0e0e059c253817d097a076488b8f1c87133cdc1c4811d1e36023419681b925823c8403383b521d6463c01883d30a3a145c79682171e690f4e9608f21078b478479143b5884a108497143898a263cdc08e8f1b03724b047908067065a3c8c10382f50712095c2b48f2f23da00c40118029000a106c21283f71e5a10f44e94389811a0cb490c84e1257501fe08281011e3a3a6c0aa83af00fd0d6e0178246865b3c8c14a8f2885e314ac298429383823ca2129c3c51e61085e1e089d282970a6c238851d029505ee15080e5057210ec87741738cde3c740d880c91e4a00140aa8f2925de05ea001c155036204240018dbf02e60e220f3cf29037a3c640dc92cc835b00140a7410d854249a203cc29704a5004e14f82b9056a0c3c4f8858f0ab60bac793400b854216b2004c42300123cb2002c217000a3ca2004c427083e3cdc0868f2e800b004c79a80091e4206b407080cd01be0a6403c8f19039207340e28f1b1e663c7404680ef00160014792829305e21bb40f342f180123c8403381ad1bc61d64797842708463cdc79683c1021b0d6c086429386462f92002c00b00f23c640e28f1d01de004c79a81ad01c20334192800503cf079c25e844f047b0f5c7984005801601e478c81c51e3a03bc0e48f1b011a073479980091e420a6403381ad0dda1bcc3ac80050846144c1e98f2c801701e478c81c51e3a03bc0e48f1b011a073479980091e420a640098f3500ce06b468e8d171a3634640058f311e6e3c9c3198db91e5a108c3ac8711047a3c9418e85851c6908f61eb8a4701c2033422780df065a2ce42c8888a80f3004c79a80e1019a01e4798815507ae05261f28f1c80f300247908299035a038406680df1a3a346411e82f100f2052478d8f1d039603bc3c58f33046e3c942388f271e3e2fdc1968f311e5a09d41df8902847b1b4c8c780091e4208ee28d8f228027002479084d7047a03bc78e81c51e32071c7998f2900263cb407080cd26063cc2009c519075e11c43e38013047508f626b80091e4206b411e8f2d0a320ebc14987ba847b002479084d7035a08f4797809125c20ed40058f371e520a643d885131bad0ed611e8f2f076a3ccc26b80e11e6214cc9758aaf1e5514ce04880091e42491c6498f2889af02fc1da8f3308463cb420f8f2f047b08f479843b580123c840d681cd038e3c6479483b51e390f4e20f89091e5d0f461df8fd6863f03c410bd2e91d3501e60e281c31e321b6478d4009a5824ba410b8f371e323a6c005800900f1085e78c80df042e0f4c87a8f2d25d23a6c0aa8f1d1e4e070c0e38f1b1b7e3ccc794831f0b41085e066801d03fe085c78c800980123cc210bc2111e46085c0668f1d03863c6c1838f291e4e0bd43f48f231e3e3c9413e825b14a90c7e36686d524321d4c18f820104223c7c791879f04b2096c6f28f24863f091c87a85130a4a3cb479a8423075e0e6203ccf1d1e52071c79981c31e3601e41e98f370db2109c14e86d30ce2) (ReplayFast.packedGroup 6 0x48c790810d1e46081c1e080091e6e004c159825923c21be490c8079257d048e14f8527220504360008f3500ce10ac1e080091e6e3c8c093889307fe004c086840b08263cbc79584210ad20d241f781230eb9019e00980011e6a3cb403380091e6e052c11e844b024e05dc1ff842525d23a6c791810d0816104c7978f2b0ad20eb41f791c1072d05de1a583471e5e05dc79541678b2243ea0a5c14b00023cd40338f2d25d23a6c0b38f2f02ee3cac1d68f2d00023cd403381671e5e05dc79583470012064479b4177879a1a620b3cf2d0002002479b842500ce004c9748e9b0696059c0778f1d02ee0e5c3a5921905660964791820700f1064621286b1040e3c8a0bbc3a9089e137c7984167812200040048f3705363cb421292e91d36018c159825903ce3c8c8758569040e1f8a0a5cba11e41048e92991e0821b347468c810c80cf019c796410d866a3c9a033c0010026106c07180dd01ae0014004848508523cdc15a8f331e5e09640338f211e4615a43c24067869604341cd874f25a60a4c97981228027004c790851300023cd4033823f1e6e1474796814b070e224c25a842b0566049c656406780263c8428980011e6a019c59c82b51e6e038c28e8f2d179e052c2ae83871126049c2c68418829700040b34067855a000400980671e41047e2ca8b1080cf144c79a800500123cdc28e8f2d085612241e0802d0741004e289800100263cd2000d2e91d3620fc000851300ce3c840a58dff03223c7c01e842b1e5a14541d78f3700fa10d421d86ab1e5e3ccc3a48755021b3c9c23892c480cf000441f80050a2e146479b8f2d05420a02000c00110ba00042a0924e800305dc79b854125d23a6c0e780671e4214e414d8f23023e023c8f08f2924a6043408e8f191e6206f46698000821b4ba474d83b11e563cc437a8cd319263cca033c83f000a371c20d80671e5a10a421692f11e5e3ccc9748e9b01220ebc149810d22f1019e14f883f00cd073e41f800504023c840a5829f1bfe3c7c0c88239039d086610c824684734ba474d83af007a106c675807d1e5e1aac21987491e660e64967420182ee3cdc9748e9b05360804791811f23c246cc35582391e5a10940d64239a5d23a6c97392e91d3601f401f8f2b1e620d4c1dc83a084030a6c41f92e91d360014071841b032206b40e7c4891e5906b61d782b683234ba408f4177907e001404041738792149c6d783a48297001405fc1071b8d025679380bf1e4a0a7c14a808f001a4acc077806f000a0b6c78c814b1b5a1efc6df809502ee12247df414b820e001420d883f1b8d02fe1538003801a4acc792831f004600147948325029602fc79382db05ba0b5c78c92d10006380a0a5cf291e46025478d8ff305ea211205fc00d25660c7c01182ef058a33843978113248e478c96882df1e3100360aa92ce801300340808e9b02963c9479a842f1e4e06440b98f21051a3c7418f8023000a06b428985231e5a3cc41eb86330ac2002415b83ad1e56141c78f8203047246cc355929b02aa02fa004c02300123ccc01492c91e3106b679a8f2705ce3cc20b9c0cf0a4a16c416d81731e3100362178f35000a06b40a58f25051a3cd479381911e3a0c7c2178023000a3cc41eb8633089e157c26785130a463ccc7968009036a003423880be835b3c841518525220506467988105085e1b7a0a5cf35085e347468c8107054208f422581271e4e041c5f283350b220ad2093c44b092a113a091cbe51e520c8c96a411f821a3a6a08ec023035904360778f1d063e3c9400281911e4d03161a584210e920e5c28e8f210a2601a43808091004600147918569018a3c9414f82470402095c17782f522ca3c6a062c023000a0c7c3ac81bd017f053c78c400988463cb41e080088103041c08640299e3a3a6c0aa808100523c940388f2d083a3cbc05f80c500de3c8479380db0196106c68e8d19046e3c7c15a86b904ea2f1c26984090899020641f800501020a84242402980de00a2040cf1d1d363c9403f841b000a03943c58f2102e64b7420d8005097101fe15180298f163c82011c031023e3cb4011841b09c1009621990fc8047008c7998005085a049a011c0291e4200bc011831f1e4a0a7c0408513048d008e794811d023e3cb408480251e3206fc23880231e36048c196923d00fe3cdc172861d0cee23ba08ec11f1e5a04240128f190b42474c0148f21037e019408e92db1e4504760118f1b024a347468c831f1e4a0a7c7668513010100a608f8f2d00523cdc28e811f1e5a009478c81091e4604742d0402980523c940128f19037e047c7968471065a04241508389247a01fe018807e81cf14740064029863e009478c81bf023e3cb4238832d0062003428e8f37005201fe0488f2f086a37a2014c0251e320cb40df811f08d63cb2006c751001a0e6a011cf29004601fc792402381ce3cdc0118029000a0a8466b80e7085e3cda03fc14b063e01fc790823b004a3c640118029000a106c0728101020a3a6c3c58f1c82970c7c08f8f2d0062038c7948f2309c2073a073c0e701c6047c796807f1e42009478c80051e46081c0a58f33024f2c9c79840e7823e3cb4212807f1e4214740128f19036e023419687b10103047c79680251e3204240118029000a039c072842d08523ccc4e28f2e80ff00bc03f8127063e02047924127824e)) (q (ReplayFast.packedGroup 6 0x27dc4aa8a31025a2e923d9ce770e6d1ec611291aa8f470f04953418382c248b4600400f8306003a0e7c1cf130604cc4af479f82024b2a3cec1d123411e5e60081d511d51e3e8be8e548f1b1e34833812f025a2e8a3c6c98d126604cc4b447858c8e2e523bfd0071fde13e4800477b8a962e2a3b8c54b1ff11d7e09681e70bba43a23aec6010c062dea3acc6010c0629d23aac1d50e711d4e2bc8c50859317dc16491aa8ea32ee44f781db16fd1d3e06289c68e971dfc540472f8b0215e44d54713843a1dea0bfc17f24ed0b4e72482d28e2316148d447078b0e35fa1ccc42307311c063088fbc8dfb0c4485642698afe09a237cc1c7179516663258598801f06e400746f7883a46d216ec5e505b912ee34a84ba82cf12540b341c5820e2cf2074c1c5246d01ee074807a8deb10a444a420b8c42082a1c3c68d070d0aae04582aa8de707248c446ed8c9217a42f880bb0a76448401046df81f642aa36ccd8d0ac11936035864c8dab19143b846d3861e0a1235cc6031a451ac62c28e188d4f18047bf45998cae16622b7c6430add1a760788cea8417182410540f781ee33c234cc5fd0c062eda338c05b229d019603281bd21d50b762f585f70be20b72228c45122c117d630592588bdb12848a645b38b223f6a2d0c59b1c6915a62aa90d08a73160c2de453389da45a46c5853482930bac0a44531892a0e9a294c61d06060b1476d451b82c2472a28ccdc90c45145e094922689c3075493b41e78c02079a26bc12f0d4d134e1b38e948977125c89a44b98b2207c2244c5850d4112163038da088e7154476f446b8af24772224c13308cd10de09981868867165c2cd8cc2884333142ca8cc6883710bc227440f8bfe180461b440d8b02165c91a80ec88171ecc2de44039cd620721f7c3e7125a15b21f2c6011a690cee19d8e3a87a7180c37d864f0e661c8c1e943e38b1208843cd915b07a7465c27f43c58c06488a1dace5f1a650e963018ece874319047d0439b82aa3a8a1c4c12d0262281a1c3c61b095a1694340435d86f23ffa1a7c6130eea1c4c6fc433b8d1e0cf419d8dd90d0504f609e834f158d097602e8ef90705026604c825d1d190d6e1ae9114869f37f409e836b157504f609e8dfc869b24bc1a6812f026625921a6c989025a2e7a19ac69521fd0cb630d8684840b03cc19282f504090c7e1d6831e80ab069c02a81a4863f0d343aa40c38496030a179c6a10ba613f2173c371241d0b7e02a8f8085bb0d741d142b7893e1e3a0b3c5e10bd2059a14dc051010d0a4e2c3857b18bd0a262bd88388503180c86d425795e613a4577402786e2009a129c4ed0aa6466a11ec313034908ee2c191ba8347068c18042398b962e52103c60d0c163232100c60d15bd079e0978d34839f073c513812d1735073e097813113d500360068f711eb2096c7b341ad8396110a0c8c1cb22c905de1628dbc829717b42fc82e482931a541888d62824f1864091c84b05c904762c8844a821b15f41f384031cad0016037800481cf041c87640c5826645f423340c38af2443204ac58f0a1d01fe1b383e11bb501e622a837108c1019e2fb85eb05c5011e09c8fe08053103c8074025830a1ef2011c311067d0036006906f04c24162006c26304ba4142004c65d1ec5000e2068d83003e0fea000c0031e42047478c800125d23a6c08281071e3a1e2c792400380024ba474d8105020e000c78e4005842236d2000c00500463cb4000800d1e420a349748e9b063e018c01280091e46023c0f3920523da491c2898cdb096a3caa012c02900f200947978091008e008c79680290a263f5a023c00500020034790828d063e1ec2014cf3700463cb400083c117d5009601191211e590016798811d1e32106c0118f2d00e200049748e9b000a334c79b80251e66107c79783bf23b601fc0a4402599a63cdc08e8f1900463cb497483bf005210dc6eb40238046001402380c30049011e0068f21008e4ba474d8001051a019c18f82b7075201e6011800525663c740a78f19037e1b0c799406780460014012c14f0049011e28e851900123cda012c001001a3c8414692e91d360c7c78c80250a26011c79b8009035a108c799825f0051011e9748e9b000200347908f19051a0c7c3c6842501ce0ea42388f311e66133c876402580020034790828d063e009479b851d084a217c3d840259e3200040068f21051a4ba474d8009085e14641d7885f069e1a743d18f2f1e6600a426a8f2323c246cc3558cdb1e623cac1e58407089100360068001008e0ea4791808f1e520a8c79b8289063e4ba474d85b91e6a0f041e68f2d1e56109401f807d02be1aac0e081b3018a3ccc78e8f2f09aa0092023c00d05463cdc0008beb25d23a6c7918f29012a3c747938b331e61004e26f8482801b01bc00291db1e5e004c0068f2c802701bc002842b002500360378005001a3ccc2168013907e0392006c00125d23a6c00983a9075e00247988f3705260a441a5841d01220c7c9748e9b00c648148ff800d0f2e4b3a006c291063e02449748e9b00c60f8c0238cfd0d56144c6fb8f1f2536019c0068f1c80cf137c2ca844707fe0fba009c41d012201bc000831f25d23a6c00980091e6e0a44149917902be144c01e8df71e3d004e00092e91d36001441f80e5085e3cdc28a829105261a72000cf25000a000479a80670856) (ReplayFast.packedGroup 6 0x37bc19f4c8d885610bc0fb4c3d953213b430f854123be14243d1837b11c245a254cc541088e16348ef84ed23b2017c11484651956106a062ca8515ba272c0628a9885a70b4c23044f189e2091c03342d388ae11545d385dd08ae11541698a32877b0ef40b99168978b2f1461e49a592de07540ed89a498bf26ec7c58ab2989718742578684989304cc1f248158c8e205210cc14b0431240e4818ca0988f3fec53c4c3f819a462a4cbc6210901263e6bd87e492d7440476589a0926b339c4cb898f12d6350449a4123858a048c18348d59096235261eccd1175d30c62a58c30987743bc21d87fe987311640c14845908a14c261bc2c505d2212c1834c338b06406a618cae30c1a2b54310894b1b4a30be4328aee98470c0c42582e88b4f169c2d280e48b6b12842fe8d550b6a1bfa60ac64122d52fde3208643198120563218bf88a6f187c29b906d073a16ba2dac5b5215d1eae24c88148f3b1f7c3ce87aa97d70c4c5f2c0af0932069a5e7c69503e6008a433c49910cd2f2e8058f0502aa40f25e3ced905d12f0e2ff8e2a8efb1df424846a98d521a0a5d0c0cf18452e2e32f8682912b1a3c44a4b898d062e16150833e8d0f12bc2d686868a3f147c0d44b838d0a44143414b7f82521dba430c2c50606212c86c477b8c2a0ac23b7cda71f3a27da338c3130edd0946128827e83c70b340f1886124360bac5bf42cd8ef62aca0f3c45503cd05d60ba82cd060103e607c80b6800f001c3384895800e2252422c00710891ec600387b08593001c1644b7f800e35d219dc00706752cfe00391da9673001c6da4081800e02020bdc00702f52cce0038f9a965b001c93a4af9800e34aa564c00725112ae60038dd89537001c7484a17800e49ba0f5c00703d510f6003843c9427001c6a4497d800e4382245c00719f5103e0038cf287e3001c1f840e5800e039201ac0070069078e5598a9b15f2122c3bd868b081e078c2c089bb1572076c41d8437a286126c7be41e395f2122c430840f1076312450b8b8903c6076c4be86e70d4210dc56489e782b6447a4bec76d22b230ea4bccd9f2255122e57c877b0d161814430840f12fa122c24a84b910761604381874d0dd225e449f883b03aa04bc0c69159170a099c59f4979907624845098fa113cd122e4be840f10761604381874d12f20dc4596848b156d2cb68948c3c92fb1a2c3028861171225f42bb8583159207c424a8c3092fb20ec4be8fa118752c9e0ea832a95f341944304979907630bc5c18fa112f12aee0ed8aaf8b06311a3bdc40f155e2aec2c08abf0c1a20ec7bd877b0c492aee41d8ec1187d2abe6258b891f9225f2430cab310c22a2252ac5830fad28ae2c8911a902b001c0578da71bb620540d44327864e0a9c87149f99c1a173c7fe486b8b223cea433c313015e376c0d483e120d121865388ab5230224fa3b7c591015e0a12245c3e706e2115c317876f0ed21d1489b903123ea122a383c7071d7d2176305862490b71ed4388484d987230cc62548498b720c9a03cc0271ade01e2423c80123ee1c4241dc64315791fde8a884c68597001c165451fa0d606aa232c24324910fb65e1814e800f0fb400382eb2321102e275851e87db219c41d87f71f9221321c6c6950622485a06ec5830719036e0aa815119bd0366322862480e3182c8d7406f88f2454a036cd6f07d901ae2a389f8802f11542324007800e212400b8a2b00d611e4433406b80da001c035885d1456219c2aa884880db01c4036806f23aa01ac42e40cb8c0e163c26d406b94aa216c4308aaf0fe601ac06d851301ba16c406c80cb0c3249b443588570b36150c0fe904a80d7036c06582b910c22abc3f9884700da01ac3fb886b1e26183c2cd85430b020c942054aaf9456219a430ca5510b6150443085810bfe16548c18eb894ab28ac0038a551092155c4334a559456219c936807100d60f7c1bc80cb01ba1134518c61910ad28ae8c8862105d927e630589f89413160c35c49f98af2165428c49f7862602bc2c8828693e30c4c2c7925e8d2f1a3434b49c58b0e139c887498988fe3ee24b4c5790b2a16f24b2c39121691a9e35382d10bae177475d4705824a459a108c4f10422142a0d2caf914f5067632f81a4832b06542a5819c832b065455f444984b63d521ccc383070216348ef42d3889204cc169417382e60a6a0dfc1bf08e24b7c1cc41a382ee068c8b245c78b2e171a366c30b06010dce366870506e5257e1f38fea823f166c08f495580d21094900490f88b23052296c5791ba914ae346928482e701440ff80cf1bee45b410881730a4a14ac5044173921e05cc296490f80a207fc0678df70422243c117452d80a207fc0678df722da08442968a089267288c6688a18925f29a41548aac925b2f940718432836f4bfc727850e836319043238c04835f06bc0db81b1037a40720d7c92d035e06e47f1492d9b123f52493c603026622e20d1c1a3060d243e2a981f692130334070844e9207325465b48eba5920ba2451d22b150922563418dd90d0910ce083844e884310cc2104893811e022c7af446d999e3bc21d9d12908da0eca422c65f250a3a4241cc313139120762c187d2898b056c26247e982621e3a3f1c5fd1d691f768b689268fa3154c8ef47cf8f22077c8bb84c0898b131419447c7848a0ba23dfc09304f91ef62bc8a808f77))) (q (q (ReplayFast.packedGroup 6 0xbce3e187c50f360bca148c5830a72131c25f85c311da0a440da91a68c5f395431781290f612f160498284968b18842af48eba47e23aa59cc5790dfd2cae2c691d71ffd2a662c08b02949f15e45274a8987ae158248fc089220e43dc9084389923e0e244b84a4f8c862e524b0c4551dd924764b0891c8e2b17fc38a45df8c06177a509c14b14251be608286f88b3319542cc49f98d1a312a0a5c4ef029501360269206809f195c3298284809b006c40986570caa192c026804f0a3d099e301826693db190c70d412785d6049a179c5ff05e51e9e03191bc85cf161c17347158af63d421c7c5790f4d010e021838e87df15f41f7431f807e0c7a144c64305110266153809881e703cc38a47b78b0e1eda34fc0910d3d26f63238e648817184c205491d923a27b24d8d129165502b62c6850a80bb007c056805d1e85262673f8b9492db219c5ca44d78baa190c9208a4f09ae26c24b5cbf5172924d63e486a520c21c42487c2a92539240e23e909a91d7243c6094867818a191c2e585d50c8628045ef84d712d9084e3238643042634fc500809f17b121460f9849719b2045c71448458a6e4502382c6670ca617ec08c87048f630d9c43342bb84e60aea28dc4590946146a3a9d1ef14b51bb679f89028343068425945a398fa3e2c5254547937a15f44e3450d8612186c7c68e3b039605d2108c211045113ce21c89f888cb15e42c28b448873175423042d3849638342ec8e1a8593214452942138c8e190c5974177909605dc17441a3862612120c0c60d0c162eaa0a5c37723b10496266833e824333d48b7822908be0852062c181024a0874062861d0c9230c43038621107e150427681210d1a0e1c2958c4b01ca052c232850906ce068c42281f705da048c0f582d283ef2b240fa830f067d068e67a916f08be2cb20a5c1251862089c2a084ed00be142433480c502421a34625861d00361a0c0d183030aee164c0fb4121986213b409280c50c3a19243038621107e150423e843902421194284814b05da084c11282c905ee0d8c59c42c9986220fc2a082c9088d084e11482131789052e2a0883f08ca18743478c3b21de052c1878c92829733d411482130295119630e865b0b1e1a1467a916f0452285c0a5c24311d50486276861d0c92181c41f85411dc247641fd837704862cb411480350242052c1768411145510e661884ed018a1874310883f0a82006c02f80510a12476432d86690d0a1a0c94285a5088e0f7c6f7844d07e20cfc21c80cd24ad0b4e73f82d3150215e427942d38d7242fc16984538b061d4a02dc05700b606aa0fbc21d0bfa1ae45408b771ffa17343068e1b16e2092c58d4125830230c430384ed107e07dc12980c50c9215048bd8375165a0d9c8ef858d0cd2199c2bb901508be440409291bf060639fc2298e7f08ca13ce4fc8a7488cb27e494b8ffd0c1a2892229ccd112890fee276916906a6429a0fbccdd0a8230c4276901523be19a46d481f70b1a45ec310847f250e3ea464681310a9e2aca1dec61d0d521a0c15182e8876b15e455e435b892e1a5489743578b1e43ea182c5790b0631920fbc54f14b22af41258a88818b03140c0c9350c8615e42a38cd115c90316062835b03ed03160fb8c31060a3a5402f8607107e0dd450b84ed0a820604310835705da0ef43d883671dc2087406283fb0041031659690fb08a6049424b8f8d018a34cc3e1876b08c229d41da8a8c877b3a5402f84ed0c0e08a410884650dda14321abc61f03ee30c41828e9500be20fc1ab897d0a820ef46188e9518620dd427983cb0b4513ce41f8a17186213b430f8607165a0d8e09082e486af20fc74a837500be285c30f854104220b8a182c1f7186206043108cdd191a0c1417683570aee199c334858d0b1e32540f98fcf20ad0d5e64681f7186213b430385410a12017c1ab8d6909e60e021abcc310c420c141768c8d0302181c24a833512d50c1666e8c3109da150418283630a110c1664681f7053630c427686070c420c141ab84f389e625ae66e854f0fd32acc55b87e915110c1641f805f142e187c2a08235165a046c182800502422622182c61f214d07de61884ed0302181c310883f0a82477c8bd85770ca60d9c18282ed1532094c1ba8b2d023625ac44381f68a6745ec1e585328237046c931496b89da40548bd884119b10c16618854122f60d9c8ef858d0cd2199c329857709da4054303883f12d6094c1ba8b2d142e30f44be9101024a46fc18281f686c715dc1b14c958a9e4a5c4dd4c8d8a9e24fa299d1df0cce196c8bd84e3076e14ca61ec61f178b090c1714a99986215048ef896b8aee33741b1c54f06c62b020c0c18112d513c62f585f705ca04540a780df09e125ae2a38b0d15f62b9432085b4926b151c58449218c862c423d1c247053e09fa29bc0cf01c61132286c61f094a0fb4802435b843a15dc35c8ce7178907de67380c4830330c427686210a823234286858f0a1245b40c08ee10f46113465581f6830315042769015044e163c2848225191a187c303883f1212111c227841508220ddc0828a17006a439424185a3165a04641f6835b024a25ac11e8ecb030242dc490450d8a8230c464684ed0c3e181c54c8ee1187a15dc32986670cd2113406780cd1956041408080fb0a6e07dc1df83b70a1a0fb493281ab1d9624d2649c44d020a) (ReplayFast.packedGroup 6 0x2e404a80cb05da019a065c2410f4502e6065836717ea031431487c30ed602e45ca4171818a032c5fa8262819700a424b800d018a1884325830d22160a4410d809505da13c40658170843700a4006910b018a0a94148830d043600bc165421b8b1e0b141bd897d15f2090410d42a5801a08f60628621042711fc1094171861a08f40d5817101562be2148cb4b19622e52131cb4b1729094e2c28583166908e630e8649058a0ef446a83ec8427157c176909a824b17f405a87c30c46172c89d40b58ed610e2014c0c5016a114c898802881ef191c3218bde816b02d4062820b01ee04943068d1d172a345c32386431401082e1858da8824b1e1409241ed8c521f0c3b5912909e6160c0f641f58af2160c62c41ed971a3e2c50c413788aa177a092c9fd1a2e2dc207bc4530f7a0c1468b860b0b0646bc51040b5801a03145a580290b96190c3118a810f921a9457388b11a822b62014c6250c1a182c5d58a3719f631b2006c00d005203dc27688710aa6094c3e8901520ca199c32983750c3e13b418886071d062cb450b811b0e0a02d48df40f781ee049415681370d1e084a09bc88701f1049601480f70b1e0c4413f40f9818a2fd440c8b9481ef00a4063c0c520ca18a43e18b4b0bfa371468d40b988a60c1489485f50af2316205bc68f008343bc61d8ccf096500a600680290fa215dc443896c80530104014868f0ffe30ec00585ad03f20cfc443830f19b900a60208323018a18a43e487cb0d4a1d8405b84530f7a00a47c58fc912561fc414840b7847204da020c00d016e163c3e88041055a1a5410980b70b1e00343e880c5110e32c45ca84530f7a0c147e48d170c1633ac49140b780820a9c0628b4b016e1ffc2c988871cfe13aa05bc00d016e010406280b910e2154c30f83b90a660a948b440b7808203e400680c51696221c2418553041e002c3ff896a8083181c05b80c70b1e3b741878695067e00840f684d903ea0102063c0b70d2a2d2c69a90ef09a20cfc184896c8173082c5a58136816f1a5400680c50c0e03dc87780b70b1e0c3c092911a816f02dc43885530172120a05bc1390ffe18743378695110e1aa447380cf054602dc7ab891b1f523f047c980c71f4d03de062826301ee2fd45ca848b88a61ef42a381330051098e00680c50272122c43885530172421c82f8fd11ef2098c48d448b84162d2c0628137972a375426b40f78d2a163c187828701ee0cfa014c45319fa1ef2006c621026e00342c78f11088e163c30381f306b616640148020801b30b40064137801a04dc276848b0b1e0c3c157809519e20a12245c00d1a6a2d2c3ff8593110e0a9c062886709d506de08c81b6826f188409b858f061e2d141424483827241d482f8f791fa2098448d42138c3a1aa209bcb4b001a221c07c80c50c42157c1098b94801b04dc188800d0b1e09fa006c00d169604dc31085fd1a561a3c8778c3b138a2f3c01186fd0936120c83281d103d2122c0728f57115a450c43b4d2b969604dc062906512d504de09b8d2a9a6b221c5a580c512d534ae4438cdc9a473b740104b458abe3c4402c91fc8673497496482e0801b111c5e78621001a04e42c780c50abe11fc7e883391eae246a006c00d168a1442006cbcf001a04de2c7830f04fd00360628621017204dc2af800d08fe246c7e8433b8c3a0cea165c37b06ea0b2a68cc5791a3134765bb86249a372d2c73f86249a33160c5ec4d17826633f68798ed30c4533ee09987e299d7160c31187c50bfa18946198cea949f293c54048718aa645ea19ac0ff050d03de2c78607066a0c3c07b81ed03ea02544388fac99e7126c8ab4ceb8c8e27fa21cc4390dfd09061208250978f2f1c88c4ce187ae12ea66ecb4b12d9335e4a78937129a030c49d4cd392ae2a7a4adc57912b52a662bc8a98967f483459f4ccf8c3a037c354496d818a25b2663c4cf056132fe31380bd05052a2e1bb8b2a8a972a34549854b15150aee02b82ba938b1a3c94244eb8bfa1ee2144c24b05110fbe275816107dd244e22b8455146523f61b889c485231fd41488922919745b420c48b1936642f44dc46878d1e037c070868690fb16148e7484d8af232fa3b2c7650d411c1e383884c9063187417292c90d09088e4898831116221f4465822311f9239e8d181cb0d090d661ac88e6998703145ca418783aa061a3fbc1df0fed009e1b88ee9004d321e783903f02ae3f0a59fc66b0cd210644848101167d02d605a851e98c73b5c6619034816b02d40669164982732146098be08fc31f842cb8eb086cb17e41b247e18fc2321a3ecc6410fb102ce059827e8e0f331c6318c7e8a97152c3834c6386d60dbc6314cc786da0dbc6294cc58d2218e22a7c54f1729330e1d6903692ef26944bb4ca9a55632a2660c561198110ce1078432998306541e3400fa10e409c83a90a91fa2003c7bc4cab80620e0a64ad0431e1a05548084a459e2a405c8248f79204e0554522439b9e8a0e6c7a944f189da13c2649d07920ee0eb4777495b8b0a256a0fcc0cf01be07e2646c42b086500e601d80390001319621684e2985b041c6164c4b820202221b2c5f706c930f65088dd71ce51cce399908a986315448684c1384962d523d8c10508991cce77e83ad2125170e88b8ec889fb180437d873306de13f42ec8e0c87670dac1d9417fa09a05fc60045398c46)) (q (ReplayFast.packedGroup 6 0x27b66ed8379089d1fc62ea85d71ca51c4e0ea82672059171e1f385c6898b180c3ef82810c9e074415387231b4e37c44fb4327843a1cfc5bf41a9835204a4600915b0e6e0c9a0d4c499015e0c4c6d381a903a213121dcc1d107710bee18b80af0e261cdc8ad872718023bcc17d4713a4ee4a740e882a717ca27dc0ad87128d4f180435343818c06190c4f685db21d1016e26e805b07021fc41174381870208aa553cc35170e04cc50a47018942452c3804a8b818a1082531c22b1e9237aa114c05b045128de9988e9e946b1884545800c94430c4430386490d1e0e7a31dc6170c7528763278fcd0c49235630b88d48f27077c3c9496f82621f3c42dd15b0ed60b442ee8fde87c70f8c42d48e18c0638521ccc61f09da052c8ec837d214e23841cc40ad815a0032465cb8b1b511f9e4658aa68ecf0e1c4fc852b01c905fe39f87230e5a05fa3b2c61905d919fe32087bb1abd0bc61518ecd05ae0bc21eac0690122107490241ab8356069c08b891080a70f5402940f992de03e40eb8c248b9f077c42944779df63bfc2438ed088eb16043b24393a4060dce10e86708477180c32385790b2e171c70a87d30fca48e433f84872099051622a823a8093115430784a10e02173c23b87e50fce1fac3b587670ec2456423a84c1009205141c983729433128422a870108ee1f943f5876b0ec247ac8ac4a138b1a38e24bcc21d137922e630389788d97180c45c419f817640ea008c6cb0e9211c42118011033d08568d282148ddb1bb465449fd94ba0aa455049a59dd641cc1d69070931f006c655498d8b36211a3d5c5ff0f550cd63138335011125f635d8ec892f3163486546f98df20ac24b6c619198925ae7ba8ea1075a3dca4b4cfb51d5a0eb47d941c39422375c34040fd9dc613e477b40098cbe197400481a9038603f22d8c42f0b6124ce30e833921dd248e32e8e0a92071eec2cd834c91fb180c93848d98ab62c041e348d58aa218da465c2a914c522ce3f186a0916324dc154893c844f49ac3f74225844a00d41138a12915b155c76f4877a1f2451472a48758c0a21d21b1c3630bf521d6324868b10a90d3e80f8d9b239102c62c9834e80af02c400d8057142520c630c86910c6d1d5e3e9887d0eea164c8ba919e8e07191424e8a548817152420545a38b0a180443e87030b261d5c2d1449f893e20c2433c4a110610b7616e91710a1120c625f8d9b1d6d1fc64088bfe873f12641cf47e38b0a15e453347ab8c02180c5ce440d84420f121c7c6410f3901fe206807f071d1e8e8ac9145203d1e7670685d917850cee187833a8f0b183c3088ae48ea319046858f768e4b0b8c6fb82e501be053a38aca810442299a10cc6190c0a0864170470592820dc44a1460b8c823dda29cc539126d00be01782c7106117de4c68c7903ae28ba27ac3ed09ea053a093c2c5024e3e322facc3b096643ba2f6c5ff11f9128e30884a30fb1177e2ff85810a95174e320904e8b9f263c38045a18c821682205c40b12d1152e309859b0a95168e739845519e5166635a928d083101b62e985d510763f742a6806c88174654205454b89421f6229cc221127114ce2cb8a808a2f164413a805889f71874663436d86de0db46044383803200b41c18f0889e73d048b244f186220c02275c033000d136677c92631e85135e252808089a317a47524483822a2ffa019c0331d4d10e610e88d88773300428b82fa870309ec82b437b845602521bac5ff0b021a82169c9df1a2e2d4a165c641016717fc459405980b200341658a1d01662e4202cc5830596025400682d3018a01641ba860d0c4a190c2d14059818a2ee43a8805886eb00341658a3517523e2c63542d386ea03142c1924505a50dd6165800d24290b4e06285831baa0b2c00685fd193a326432187d30c4a1cc42e682d285970b2c062862106ea0dec51086430af624ca1bdc37b052204cc561437b8af631446a08c5886eb2a04321857b19a22e32182c13305aa13ec69242cb818a161c165837115b2190c66140cb818a032a169c5cf0c3a17f4346820107ce3e5486942cb8bfa14e42e685cb1c550a9632086a085231f8c2e585d722b909e6098897884c70c4c3d542418ca61954465423f8c9212c422091e5004108e6320879c83ef180416941ed8c8a472a0e7c5790e49049606481f681f30c8c4d240f78c2217b206cc17d039d02560628095001a17f43ff859304f2221c71a86470a95032e53b860d01b229e2063c6451639025606280c7012a2b3456e8b1106e21c52063c095001a2c1a04ac00d012902e67e48c7c81673e2c62640a7a4fe313204ac6090c8209e431240598c5221d43e540298d4a458a006c02909da031c04a8367001a163c3e880c50196016418981ed08a602e202cc61f050a01641c080b304fe0d4c05382b9047e091429f40cb805213b406380950b1e1f4430f86070c960b141858be900b20a12063c0c50052032c3e886691b5221c41b380c681970314310800d05da2d2c23f8e451729031e5a580b9824a03da014c029018e0c4c2c7800d0c4203e430e80b9012a032c2fb82ed05c502e6310800d0172031415283cd047103de07b8b9481f303e410580c684730bb448140c7818e00a205cc029092e02e4324868d03462d2c4fc80c50c0e08e44c4421b8d1a332c3404171858a308a05cc029001a18840b8858f0626) (q (ReplayFast.packedGroup 6 0x3e420fbc1f71282051c220826f128a250c30081ff0aa225347eb83910b36081449b85850946251a102c1470882312c2b589f102723abc7e586331f6907fe0a384410b1a07fc10e82050b1a1cd41b38147088224e449283991b7627c448c4205928a09bc2c6866f129a0b741c885490b3625920ffc26f0cde2514288891722e20fac05d8205129907de0a386410d2225144a1814504de155c23c8d908297191471a414787f2051c8fd814a828f253c0a38211003e24dc247858d1292250c30083f90c86419449d86fb0e8a335c39a836703ee07fc3eb4211928618041fc89490676254c28d894f0c86084455288528677146c4a1860112920844552860b1289084676f83f8828f25244a2814712a625dc4a74147928625044a48601028e253c3218a54828f052c24d814683ff164c8f991d08297250c30083f9128a052c24781ff003e24dc108894d0676254c345861523f21fcc8328a2104de150449d893d0c8e1d5a19dc48f1292250c300854a842316342768ee10c2e154448b873507f6142c10841ff8296123c4a48943128a18041fc81ff0aa21fcc2e98952829725241fc8919029625040ff86170aa218d43f9869312a624f40fd8641067507fe4a4894507f22534433895323f2111a0a5c9191292250c4a283f90a9e2534205826f23f2155c1bc895306ba052c1f580bb094222d485c8051187e07fa205c40b129d153e2c689170e6a08741b38dbb1271146e2bc894e891f160c2c28941003e24da1fcc95107f22504006821d0b06254435c893887f30fe44a98951129234cc3e58fb112890fe649c895112863e2c48c801f14420bb423e82b3116241ea092c695024909c630e88ca8453178c40986530cae19543288811045209cc7f4929f045e09c41fc41f78c8607da05ac601016910f6784843c88c7191428d445d8c3a30da180c57d24110b5e16b830084d716141354125819a049222dc13308ae45dc0c143b58b0a153a137ca71127e1fa4832826e86b315441ac433b83b6372c55d426f937620ec55b893f1566118c300876d076a1a82014ca7100520874137402984c62ac455e857d157e031400681e3158234cc01487c884df2afc1318ab1107609bc2c182cd8bfa2872131c2cd157e29c4131801f18bd09be0628abe84c72afc52c85851076330a127cd1715a50936175833a813b1b1c131409b87ce15f40b0927b1e9a30040d9871f0e321c843a2913724721ba4864848f1a3e062c2ec845b08ba0934127809d013615b421391ac830b16ac2c48221055209bc301871d05aa061491045ab844216242d54a9b8c0e411a4bec4df12f92a2e72885d71f4127de22a8ebc93db34444c2ce75075a399a4aec95d164604c45aa49778b2e1c02430c61d06162182133c2670319259605d90b48a6714cc3804933976a1a82492c551008a0e62088c5510221229e2c085ff1147191437f4899926600bc935452b892a12e21acc61510ae1b1c302864909da1fbc2958399113245ec1fd912705ae0d6244cccf522de117c17890a6824313b48ef850b024114ae3f7852b0c2a215c36389f90c0a19242c7873507f60bc46e88a9b1ad1202634687e7858a1ee61de884b1fe51cbe09986a68a173e242854485858a2f1a138c271008a1212277c4ef0a1d1c564518b068a7314e44a5407f8b2e01fa385c4a124391b4e30190128d77420489546b78c02174a31bd10703550d5e30383568c5f115c31745678f7a02e62bc858101721cba2a2c0c50c510cd614d83348a3f15e43dc451d98ee190c63c80c50a3a15e463b451d8c4a183463444eb877645c226dc2a914dd1366275851d09b6226426c44eb9fda13ac154851d09b2297430691af0e2914763f384eb89b60acc176907d151241ea26dc0c509b324bc1158f4905660bb482944d78af216145b4443f88fa3a22218c68f24aa0ad21fec6690cb60cf21f5c59b0b2e2c221f1c0cf054240221f0c0c516090f3e71284ea873f26140ed8924866f17fc6c743319ae635c4336407f89d201fa193c54307c50bd6303839e84d309a4734870a852f1a4c2ab88a684c702ec851423b857e18a473d8ec7064e1f3211bcb3d0fdd08963199082840b15244b241fd82ae08da088c6170c6903e64df8a75025a250a064c0f912ed02fe18b823a80d33f047c98fa31f3e3ebc1028fa8808b17c42c780450a12101c01040458be2389c32b801f0b1e011414284151b61011632b86550be217a400f858f0a0e3c24022804f050632b4088912108521a8c339856b017e0fac2b185450a7e0f3c28e82f524150116022804fa3260082022c0df0a0e195c32a801f07fe163c1418cad02220f84351867307fa1adc2b383eb0ac601a42128045052e1e9425590e70469007e19880af09320c4c2c78607009e0324018801f09b6192c11240c9809e0c4c2c78607087e202426d404f809e1aec0648de9009e00c400f8377020a07f406f813b04c5089609d851e819304144f6404f8192089402785071bb610a419b81e91592438a19bc04f0626369c64f8be4809f126405789f7009e0cc66d3831317ca045c05784990b1e1362027c58f0c0e013c1984225819202bc2c782250da5032604b80c901ae39744f6422582960c4c11283371b4e045c5f243378932181c515858f03d2058c8718331066e0ccc56484d70bd217c41e38673004218dc21885351515) (ReplayFast.packedGroup 6 0x72c7a544438a46110c2cec08b0122023c7b04587917623bc18b88a08a47148c2c380af011a024404791132041161e2c3868b0a4702342918905121623c42cb871b11c9148e057859d0a460234048808b120223bc6978d210d9d148e048808b1a5e148c3b191370d7d167604888cd118e1af4462458783320c4c30291b704db09b4336454f8a9e46dc18985a28a9f0244045808f1a9e146c2d1830d109e153c440886f10fe191c300808b011e09ac2c290cc8a9f153c0988d3b0b0e22922a7c08b011e20143fe88030e1e1cac1a0826a8a37153c28d88688ac7204c8e1451b8a3622244058563104e04b42c3859c8ac7454c23c85628a3720f48a984790b3e146c2b187f48a37454c23c859f0262161c28d8563862207cc24b86370ac6168e136925e8ac7023c2b1459f83161b9c899876d0b3e04cc693459f92723d6c446418b811a022c694818b025e24e22bdcd29112d15ae68288da8a9f153c2b588170a9e15ac47d889711b615d60988d3a8ad715ec2ba88890ad61e1c396870f0b3b049c44f457584da0234048808f1a0a3aac69d878306ce1d142ce8939025e207c188859f110a126409f8a810c92341c44d88910aea1cd442f459f81220234755836b1fd6220c45688908b3b02440468d050f0e1cb43c0876d1a7645fc099870f100641943fa457b8af6238a2c3c7290e1d15ee407888f11a6460409388a48ad702340488d05217623422a7c90711e2239422c808d0122124453d87870e5a1c3c0938a908a470244045808f1a5e355c6b3451b824e208225fc5bd0d1212fa285c4f709b1032e062858920aa032a269ccb51356114452544c5a06a40e427c90288947199c1178bc4891f29ec49c891d03ae279220bcb950bae105a1b2c365142d118e87482bf152d10e61168fc912b5105e1678a4e88272134633801f16d907a60f48022881735746b0866c8183069429c81d701810fee2208c4a87e704e4313929303550cd648f866706690ece26e928a873f104c22343938b0a2a2a1a5c61d056107662918a051ce5074e15087ee82cb0e7c4b840a782621a9a03dc6d11521012625086410092295402483ff097a19bc5b7804907fe160c380859f0b3a166c25e86110942029c22383a900f6373c26187b10f2210ac214867d1ce239f4861834b07e62d0a03dc4bd088e0ea40eb81d903a601ec21584291ce239f41a5809112a901ee22383a9089a37bc08080fb1c66343469c806300f6491c0b240a78cde165c3ec8b6f108a3a4a024c049014e01241c98581194e058478543938f56118c35b8c72814f128430885790b2e1eac3ec404980920fe4250886712ee12fc3c8915b014e1634540927f0da2087448b8c80814f456c540927f190901260538d9d009102ce2aa8ede814f128432084bf0f22456c05980a7172101261fd817d00920e4c4bb8c0e87270e4c30b8551097a1a4c7d2404987f601241d988ad1b3a30321d9c3fb0816105c36487eb0ec20eca20bc317115a3022205c4a10c8235543b58fe7225215dc26943fb87f2128425f879122b62e5c93f8c5287f3128432085b51fe901261d4859b0bbe47243f5876100920ece80f897e87270e4c2508867097e1e448ad8b9324fe313a1c9c867143d0de665d8cb88677185c7f842dd88f21a442ab86350eca18f215ec00d043a2822140c64316710936175823484230a044de82a7043a09fa0d4c57919c903e607c812f026226d20c2c147129606144a0858712861c147ec8946830b24e40a3894b030a25440d481291bea15ec4a741a9842224f40c28951028e252c06286290f9a1cfc49c9055126e06a421c876e835306144a8814705ba252a0c2c211127a24e40a3894b0bfe18141268949092a1a440c289530c820af425c893b062e06a448c817f082d0af60c289530c8224e40a3894b0bfe24dc29c8589137a1a8449d913320ca3abc16a41859272051c4a58185067624620c2c24d1292251c24a86150d22181449c8185097224ec22d8942830b251c3228211127a24e40a38185129509361268211127a24e40a3894b12a6190415e891906f206160c2893686f3084415e891912a6190449e8147129617fc2c08f85062e082c49d42bd828e252c2c089530c82084449e8147129617fc35087d322660de449d830d057a447c4a3815b129e474433c42bd9272051c29c82bd059d0de63208939062e26f42628538849b24e40a3894b049a0cee8328875127624dc29c8378849b084425e8aa50a360934321894e849b051c4a585ff10a508463fd833b12a208444a98393049a24da1c9c393110e24ea1c9c939028e252c11083798b1226f2108c33b12a2084448c8147129617fc4a3894f0af6049c49d846312890cee0a3894b04220b764a7857b018a24e47578290842324e40a3894b129e15ec108853920ca26f449d4211828e252c4a783930a82031476f895083ff15042a6885704dd07de24b81a2828f25140a389510c1a46bc4a74147828e07dc4a981ff040b11e48fc41ff840a25340ff8941128a09bc1c885490766250a102c1ff1282051c4a38645128a48cc1378145128507fe0a381f712a607fc1ac894c83ff051c0fb8953128e1104137858d092a144c7eb8943128a15241c886070a62191430a86490d2224e40ff893d0b4624dc4f881f11d5e1e3c49d41ff928e0c4487f92b112323abc49d88e702c2))))) (q (q (q (ReplayFast.packedGroup 6 0x38846c244439c4633d40b9800519250d667899032860f163c0228d22844b16241e9406d8cde01b2017c06d005e2bba058c0810fdd00be57b8359128e2bc4017802907522bdc61e83070a922b7c1c880b105660bf411240b194f21a2c32481f704162704547812d18021c6478b87ef093602c2112c225210900be0178af6886b251c53c8ad115be46045474307886a2bdc01483a9060d10d657b847306730bac017406d95a200a41b785810a9a0ea4036879c860f185476f82eb21de1ffc2ae85250671081e5408c8f18e626748c08bf081bb2edc6488bf318ea46040c240b996a23e2c4ec406b98e23e2c51f402995ee01ac06e80b9041629e4014801f086a0c1a014ca79044e1a64014800d043a081c89e87c322b61b4454742078b1e172c30682070e4607d432744358b1e031431487c322b610d4103c5d1040e0b3c10e87d0886b46bc1fbca431f1631ca134c6230f86456c368826881732bdc03580b901b90c8606780d103d508ee2c18ffc817302e453c8321183a082c40a8bed18e23e2c51f823b18ba160c661423b818a08ea190c20b1cfe48ba138cac506e22b4205cca79041609c454780c50c8e02e45ca427184162a3c53c8271064208744de8583158a28841fb43218b1e1a3c18787d1031600342f58321055a1aa2138ca7904e2087404a8a21060f30d45538ed484e329e44de8579188509a64ff8f8b17b9048616284f081bb2bdc1138af480d72bdc53c822700d62d9c86a8585133d01ae57b812100d629e413482270052136406282fd0b0a10d4006821d01ba172c16640dd8b0a14642c9827080d704845a0830716c2031417e80dd1dc201aa06ec0dd168d0c1e57b8121044e142a134c22714f20c1c26c826915ea003417e84359dc210d2035cb6500d62d8a21acaf300d62bc2134c21d086a2d9c5f98c21055209a46574435a16608740628e7f05990c1e113802882432bdc53c8227024220ec6228b410b0a221c5e882bf060e28549518c34860f078c51089790019048657b8121060d0fde4e08f8b15a104864438af5151e43bc61d861d0d1e0fdc2fa90fd26620cfc3348ccf0c0e19242a9812087ef080489e87c322b61b4410e839388820032183caf515de16046238770844f29e41138393060d0fd6652923319410e4e0c2868b0c2a2b44098896f15da48cc42b820515e2150457784030b02311c1058a8f0c8e0afc2f692a3158a21d44e04307844e0cdc1138975060e0cdc60c430795a20c1c19bcedf05d615540174307a3022f241058393166d089e3458b870c2a0c1c61a897b12de31040f18359060e2e1c61a897b0d1618544b78c41156a46044048bd0805f1a2c30a8685005e089c19c430783c61a2c60384730ffe0bac44c42fda3d2297a155d17324261cf2136c13110b509862c281db24410266746809904c2414a0fccbff027106b6454928a833303143c641978ab6284c2af418b942600320c4c1df15a505be0b78f8c82eb05d48d14091815e3362047d2a30bba3122046c1f907e1000e4318003018a023476187a8811b190c00185fd0122023c2bc85730b9a344a045c2c51b524194183865f0d820cb2001c08b0316146c04580030dce1db444088b71d3a22ea045c08b011a20da045c0030116023c154826b06821cec19581d50ff1000e001881a811b023404881890dc644dc91c81ad0332065c34586150c0a000c2b1888f0e1e2294185852906063df422e86c105e21a0a0c4c003011a022c0c581891056223c69488d28317000c28d808d0116208c13688808313000c046808b055606240c581d510150aae40f88270aea1fd20d6cd0509221164468419780060234048808b032e240441988df1a0a1e1c37582aa832f0fd40cb83f715a623c40468091011634143c386eb1a5229ea0cbc6f1011a024404781970f5a1d6c19b82fd035a02440478d0111e50bf60cc86910de2065c3d687470f5e1cb400185630a3602340478435117a0bf468a88a5118a0c2c45c44358de2065c3d6875b066e1cc40468091092217242bc87d2832f024404781971ace0cde046809111ee124c47441978122023c89b81971ace0cdc48641978f0e1cb489b81990d22000c2b1851b011a023c21a88bf05fa22ac18588b9118e065c46b44358122023c6b343f78006024404783f70f061d146b3882c87ef000c415808d0122124c41443f580060fdc419882d00060fd441543f78a360234048808b07ee240446081db0efa116447743f78de2023404883f71a1e1b8c37591371a8a223c301864f0af223da1fbc51b011a02440458881117a35143c386eb04d90fd604886bc855734a444d426d9a5222da0d6c5790da9066647d88db000620bc046808b0af6023404886e3226e15aa0cbc6011039000e434851b0a9e000a08bc13115a5000e832811700060234047884310da0bf418b87270e6e21648a387f8822f045c439889d011a023c440858505fd000e0cc8117032e000c1554199832e06b478b4197811a024404790210b3a1a2c3248605032e066413641178a46167408b84350b3d045e22190650a463c5c15584f30116023c7ae83f521c64a5408b43f5811e022c15586f31e7a3d941fa889308e2161a08bd1650062045c9478da707ed13ce06f84f28b3f022c291808f1ed2110c7398f6520ca3d7433b85871216127448044438a460234045808f0886) (ReplayFast.packedGroup 6 0x31c5bb87bd0dfd031e2a287c30bfa031c32284390dfd031e2a287c30bfa39fc89c40b78c3a1a3400780b70d06164c2a287c90d4a1f0c06285fd02ce031c54f88a30e222d42063c167024a043c34680b71efa126c00285450f821dd43e180c50bfa19bc06381751a2e228c0148a33233e29020bac1670a8a1f0c062800f0d1a17f430e86ff126a19145be40c78bfa05d406386fe82cf0494087868d016e3df424d80050a8a1f043ba80c50b0a059c0ba8b15163e467c58d410f8882043a0bacd1713ba275c8cf89d082cf16142bc80b716a504962b385450f8617f409286ff0c8a01ac5d84125816e03142a2868d1dce003c3e187c90d4a17f433786ff05e61914014836f0b7e471c54f410f821e02dc2a287c50bfa162c499410f816e06dc02c40c18f7a1b4468c40b7801e026473f85450f8a031431080b7047603042208212818317f424586a0816f026405ace7f015b15143e285fd0ace1a82054c49508820e0a04cc00f0c422182020c33921de010476f85250ffd010617582e124c24b22011ce8d013211247b5400f8082008c007830f0d1e18743ff823b170a1aa2020c023001e010454d84cd21dd015e310800d032e4052020c0230d1e0014020400f804602a405a800f057a02b2007c0c1004602a451080b50c3a1a3c44388e7018a18842768c3b0ffe02dc354800b07260354067855f00ae11fc00740c1804602a45108138816b087444380230152288422140a9910e39fc5a58cc280f71a1421d868280c3137404a402380c20c44347861d187643bc3ff80231cba07cc5e7888713f22e1456480a906f5008e030831100f6008c015801909463a0a011c07b00c243bc01187ff03de30ec55c90e30899008e03d80610ffe43bc61d861d06221a3c7208023170a2ccc0e58beb012a137494582bb016901ee2a287cb0ec21f0c8ad90ef093601843ff8c3b0c3a0c44347837b20ca01ec0608023170a02a624c8311266210c420780a925420642060c1d109810186030810f016d01ee0d2807a80c3043c06280c100c2188434786872346187461d90ef0ffe1aa4005855b0882033c347805906f63e1c3ca830f001e08345c2410f8cde01841d480290c8a17f40878b6b25021512087c68f021e0cb425781c70c361a0c2c9849b018a19bc03083a900521914187833f0c520a9c3e187c90d4a3b1406285fd1672134a087c61b0d1e1a0c087830f02ce04942d341679cde389428b8bc4824b186c34786830b4a0cb409284b2821f2dac06080c5131103061848f8d02ea082c7c683090d1e28da030c7ff01820184217818e80c3018406086c3085e3b240b38e3a8183043c030830f0d1e2e1461d85ac811b159c90a86fe80c3382406290ef00c20a54046899704564124060905e852b018406985f480c3043c3ff8c3b0016043c347861d0386221c47389f921de031470481e30c920c8c1bd88071896135422288c3067e018433284f51489043e2a287c90d4a043c5b587ff0b2603142de410f821e0e1c4e2830f13f20494072802b0032128c73785171c61043e3478e09110e0b4c87783230936186c31088e7090203148549017204e370c83a810f1522061414a845125790b4e8778c3b22390b3e1678a010afe273a167c2bf059e15fc4e342cf85a6275c4ea896113b90af63108005032d098e5699181152104de309813680f701ec53d42258aae215a0ebc30d1de906861108224831712f43458ad3140e2dec3ae897102720e240fd81d71a9a10dc2bc8c16830343a42ee83e4816b1a145c181a0806b17441678180800b00d411d818b073202d4443862105da001201ac23b0c3e02d4325860709da0b142fd800d22de33d422f40058c42001401a423b841602d6166818b057a08ec00f80b50c8e15143e1915b0da2098c2c684ed043a143c1b3876b0f8a17f43508579045a44a45ad42638c420ed413140b584760af400f858d09da15143e1876b08a60874287836708ba2a342c280b488bb26c459444538a8a1f0c8ad82cd031608ec15e801f059e17442eb80c50c4a11941da91af165d0af616685450f86456c15e800d043a1b445ea860d235e2f6215ec2bd059908ee16685450f86456c0628453001a0874368845d059e175c2e8823a88bb2f4c68b89fa808b1254022835688a7114c54682cd0a8a1f0c229915b0bfa117470a8579180204b44c5445d88a6289430691af1459114e2c684ed088608742878367059a15143e1876b018a345c489846088870b342a287c322b61b4416782d50ba20df68d7874a8317154c276837d12e60d9c166818b0a8a1f0c8ad821d059e17742eb8ee10ed617f437f846108a50df616684ed03163b840dbc21d018a2d2c0db43638a8a1f0c06285fd0dfe375449042cd818a293a0dbc2cd0b96175c918409b8c0e06da001c00301350196001806485ef000c3d3415f8006057a121c0030ce90056001801482e7000c34d408b9fc2061201ac61f0b51001630f8887058a457c293845d056609bc01a800505ed00d62b0808b08ba150401a8879122a2e5201ac56108ba0034595837d0a4228d432582c50c3e457c121836300690016292852722be187c44382c50c96150467a8e3d24ca05cc002896921ae124c39984431161124e67c85b71729110e0ab897d18c50bde71e84428117192c162808b05ed1176443892f056629a42c285411c3a)) (q (ReplayFast.packedGroup 6 0x1e42548d0280f30eac1d78cfe8057005c8af40198c0e18140ca4017802e00640158093199a384200bc0170a820a9c33185e10cca1964302866100f2020409c80db06662254205878d0f7611ac49840db82060d7a040c079002e020430282ed01a30f5c72140818c0a0ccc06840798cc6199404080790197189c0d54079810203fc03c8ced030a36dc06d829080f3005c040860501ba181c0658f49030a04bc00b80810c0a0bb40908541029a2e8c5d68b9700f213a4540414d8c0a2b6c5748acb026211541738b0e8243181c3028c9b18fe2ef48c0812117f5032e07f860501ba0bb40c286070016025409780cb0e2a18243038a7d185e2b52065c60700161c5430480cb1fee21947fd40cb8196294a097c3d71b4e3734684814d02aa365206ec0dd030903fe33186652332415a06ec0ff01b9020600b80810272061407c879f19bd020604081850272198c33286590cc204bc6a5840b02aa055e16d8d42825f054c0ab812f1b8102060c2807302721814040847d1b9a055c6b540818272005c33186070bca178432c860507ae138c76581cd01021b620a6c6630cca212c24140ff99ee370433186650cb219840bf81570392102c08a81f881bb370433186650cb2198467b817f02ae1f5420540618c0a10fa00bc60500c24ae406e801681a307cc95a4061802e03740308017018a374c07f8e5b0cc6181c33286590cc20b6c0a787d51c02006c26e8331053244946f58d1101de07f2030c01700160a9c33186070cca1964330929501a203142a28e5b1ba61f24352806102720cc441287bb01fe073474786771d8901860628dd30cc619940308bff039203fe6cc81cb030901860628dd3252a181c03084dd02da05345f58deb1b32072c29c40dd818a392a068c0e101be17842f380dc802f17842f380d101be038494a801701bb0ccc12482e481b736dc331866502ae075c6a881c9029a07e200bc0d101fe4a543328659067a181c3028adb030a36940988b01252a198c2f3866501ba401406d83f30272078c0b7820f18021c843a68b0515d213e400b40db8c0e181456d81851b4a04c46a58d4301b628346b540dd8c0a181c56d81851b4a04c433185e10cca0b6c0e4814d02e22ffc54b8139041a351c0b080dc81ff18140c286630cca19643308dd3039636640e4814d17fe04e43c6833081a31814068860701fe3d240cb80e5057230ec0c7839d085e3f1207fc605030a034433186070cca196433080ff032e0ae40c883331c9637746d28adb09ba06920c8c0ff0322065e302829f055a0bb40cb41918c0a061406886630c0e199407281912506137447a928b20ae053c0d1878d036d064630386051bd62c041ce80811f8903fe0c880d18c0a181c06780cd01a203fc081821b055e07ac11d81851e9236dc676829183ae055c3ea8d508477198c3038661012a10f411d8539018a093e33186650cb219846888dd302ae055419892a91b3108ee0628dea8437040c07f80cd030a18141768dc1072a055c0bf87d51f8d084e29d8b00841f181454b420d8c0a27220c8c6070bca17843029331041e0ad40c883e31601063e580818e83df031474441eb8c0e3894564822a83c7181c0f18ce319d233b467780da83c7181c0eb8d791b6e054c6778d4a83af181c0ab81551a860ecc6be417f82fe361a0e5c6630cca1964330815502a234449488330836f337c0aa8d4a834b4a2c098840a834718146cc81991a85065e2f085e705c50646303860514c5063e30280bb08423a5a0bfccf702aa37020bac6051601059e7a48d50826f19dc38a412f85b635e2087c3170fbd031e09787a2816b125c05a40c18b12103205bd1f110f902d632581d6811b0aa47874071930e05fc3f6403586260bea005c0c50a8a1f0c8ad876b006a002c038808d150204cc1828290811b492c01a4071801a01c432189c680e348bc01ac071001600d402bc0c51f16293a005c00b018a2b6456b86430af2217201ac00d136a26fc00685450f86456c062800b0bfa00d402b80b7059e1bfa02bc00b058a1ee432f8da8806b00342a287c10f86002c105915b0bfa02dc76a86ff006a087402b84e5011a15e45268137147102362bc874a806b1b4401a837c80e3002c006808d149601c4524408d859a3e2c56a400b800a00342fe80c50a8a1f0c3e58761011a0b3400582811495002e007800b049e3e2c2008a9e811b02340f1800b0a8a1f2c3b087c90d4a1f0c06280b4816f191c2eb864316ee1d2c168408d8a8a1f0c2fe808d0a8a1f0c1d4866f114e00a205ac5810c3a43c425f8ad2815b16142bc8b2e801b003483280c6801b082c00640998a8a1f0c3b580ad0c8a17543219131176a3f7c4ce400d816a15143e1915b018a007c006821d0182105a005c0b7021e0c4c0928167013219842f38313092e27e4324868d03461874341807b077a002c7b6814e8133043c32480b70d1a0c4c0928167092e27e40d1861d09ea026407184ad0435026608780b7062604944fc809906421a34007862101ca0a2c151925082cf27e43469285070e02640f54125892e3a0a087c0b70d1a15143e1876b0cfa031c7be830d0606126c0ad810f0c3a1a34341859302b615143e486a50f8619f4062800f0b0a24d42df88eb091a47a2087c6490cde043c0148b5116b246147308b4705ea2d82087cb4f0919031e2a287c30bfa) (ReplayFast.packedGroup 6 0x17942f0860507ba0f242ad853f05b6390a00bc013002e00ec01e802b1d1500ee302847f0c0e181402f40198c0e181400c803b007e017e0ca8e88807f457c01dc01107b600640098e8b002e00ae71685b91d11006600c80110202133c50740198022283401580110202365474280190786021200cce8900263a2c7368fc5003100ae008810107b60224008401988e2145457240138022181c3328661002632fc1154013803200441ec80130022005c30386650c0a19846f38f490c4e0a1a00cc0190026004400b86630c0e199430286610536441c31b82870f1a04e40b3401998c20042009c01100560044630800b0b26004c24d8019018a04d401d87ba803300646258010803300f401d8018807b0f64008403b8022198c33280ca80270044009802b87b60f640f7402595a624ac53d4019827235aa009c0190026004200cc0110cc6196450684e28027040420d4011802200946f380130032398c27c86070c0a0f8200cc02521ba39e400c80251a12005c71680111bce00f41db8e6d00261a74289802a8033006400940258026181c3028195077e009401f82a3085e16bc01d85e10cb21a1201fc3bf0026150430385e50bc2181401f403b877e004c2a086070bca1784302803b007f14d4580403b877e009441f8011002e181c33286590c0a198415183f1067e09fc26c402b80c2004a012c0130a82181c2f285e10c0a084a009c02b002634441eb915e802700ac0128513002e17942f0803b00260ea41df83cb07ae14ec73a8fc51cce38dc151834701e214bc35586b30e921c5c1cb8b4308463a04747809707e2017c6e940138056457c72580170cca196430292c30c0a004a01dc02b0022181c3028a891bd500ae0088de7007600ac01283a90a26005c7448d091c5a39b41e6803d01e2398c03e83470d561d248d98397084a3a2c2928dfb0406442201dc6070c0a1584744402b9d12181c30283c10ac10096015803f1cb600ec744844109be3f5c6e98d11002237ac01e80248077004432c802b007e34446f5803d1cb6005c71b86650076137c19f8dd3064a01e4012ce75004a01ca03cca9f0c0e12d41df8e6704de0dac1b68c0a807700fc744402b8cb217840158685002200ec2238537075216c401f80788077004400b86070cca1814330803b050e03ec20a808104de113c2ac842b13d9020632c85e100561a1405d80110c0e18141d4855b00f3005c6888e371bd6396c7478e9701e200f414781c1084e057a01dc6590bc200ac34280110c0e181405d855b0cb2178434286071bd6396c74b81371d1d00ae00880170c0e17842f386650cb21814330842d0056034c06a87bf225a1aa425b80a9024a0164111402b885a126c0088017005600ec01f8e671a2238dc6f58e5b01e20a3c03c81050d86135422683a907fe01f435586ad248e1d243a09229014a34f437a8e811d120efc73a83d5063e2d0c37b81bd0372184c7434079802e00fc71b8d11002237ac0788e5b005600ec30386650cb218146e9833f00e601e43598717063a096426c407980fa0ea4508405f802e38dc02f8e5a80e7005c71b80f100e601f4359871700bf0cbc70b403f8c0e18142ad403b812633fc0258cec8057181c30284b500560f342ac402b8022005c6888e371bd6396c73a80f1007a009436183f109aa0ea429b807d07fe10543568d3d24520292012cd11007a005c71b828f0cc6181c33286590cc2374c0d9802b083a3a048588355080e34f45148025066100ae68880171c6e03c412782f68023017c00885410056181c2f285e10076028401f80790a7633bc0ab407980c2004201fc02b002200ec05080810a820f7c30385e50bc200fc03c8cde814320fc2a080170c0e17942f086590c0a2c040cc8fc50a7610bc12282ed0dfa07a4072407999de14ec030c60702e900fe0a0818502a6055401f86051a96137c23e403f8c0e17842f38cef05d100ee00880810056005c30383bf1a1238b473180f1007e336c3569229007635ac677928b035a04e46fd811504b205f46ca80a11a6e066c3c58dcc807700fc1d486070c0a2c0428980db1b2a054c0c24011810200441e083bf1d11004604083a90056198c33286590cc2034401d83df1cce39d401f834700c20cc40088d9905b6005c71b80f11c0223e470b4061802e38dc3038cef1c024a2c08581090d5a057470b4011802e38dc0788e7502a649cc35580111d1e133c030403b81020ea401580170c0e199432c860507ae389426e855b0a2600ec0a082ed251601e419f85e10bce1f1c1f840799cda35ac0a981bf1d0900ee30383b30c0a181c015855b0a2602041d4803b1aca350c01f80171ab20b6c03c8d5280771814303802b0ab6144c04083d70752365401d80db802e0b6c6fd80791c5903460408d1107ae3422040c26f22be0204303842b00664452015c02b1c7e017e02f80170c0e1994330822b00660e1420a8282805708743038605045633dc0158e4b01a2158203cc28d119e042a015ccd5002e387c12c86070c0a336c6d286ad0b7648a40628b0515b60dc44938acb0f1227240578d2c802f00ac03c80170c0e181495781951a2101e603c801722be2ff406d4079802e457c00b860500f211fc7444079802e09bc30283af08fe39b2039c07300f2261206dc01704de181423f8e6307623a22049c03f007a3782040c9ed00f3))) (q (q (ReplayFast.packedGroup 6 0x14c2040c0111455001e008800680fb004425c4079802216ca03bc011074d01d6008885480e70044543407180221932036c011023101ae008836080cb00440f840618022222a02ec01121f5013600890fe8093004413d402b802219b2014c5990856431a00bc011092e07cc34a830f0b22024442a80af17d60174408822f0509003600b800d00560524006802b002e00a401e83110d26012417a844680932bbc006802900563b7c2a0812704de01b42c08bf509fa2b4201ec24d009a021a017c313066900a6006802908f2454c015c02b154500a60c283a9005200ac01e8adf005e128460d403d95be0ea4014802b005e306c5be8a9f0c22286489586bb026246043b581431b2e1e4414e84c111da0c6c0ee811300c900be1d48029001a049c175856915a200bc50c826314f500be01791810b362eca017c59b17dd00ae53c802b030a00f4017864101822b4201ec03d15da00bc0c28ad10f262b7a01eca5f007a0124137802b005e005c57982570a9a165c03f87b71589012600b8313005e012418b8da9151d01260068691002e00ac220829308f248cc24b802f0c061e1411c403d89ee00aa017caf700da00ae01e8a5f009200ac006801713e2192c30c8225003e00bc57b864104de0184035807117ae05145ee40718b1e0c4c3208317042101ae2bc820680c300ac00b801f03ea005c015801f001a012430c822504de2b440c28ac506d6029a015cc8b009200f45b08ca70056018462e857d242a266c7d08c7080c3005c189800d0d22125c17d805917d9012601e801700c201ac57b864100e2007c0248c5b0b0626645698fa11911012657b8017003e01cc4c189810b060122039c017003e190430181df15a21e4c5578c5680e32bdc5af895916a21e4c5ac406b80c200f4191806b16be0bf4155895880d7003411383a9002e018e00f844680c300f4006801716c2018443a822718ba082c6458815028a2b52030cca115ee2fdc0308579194d018630187d3218a329c8608c8a80931adc4c8403d807a2bdc57781470b0a2b7c1d08ad0807b0034345861915de00bc576814712de2b42017c66f005700bc006c017001a2bd200bc017030900661b7826e802f005c0158019005215143e187cd0dca1cfc01e89eb03aa13845b980d9030e06340ad8048807b00ac7e48ad0802f005c00c8029005619040d48c1e80570064137802b002e0184031806b16fa1104129803c80d701ac2c0801900c60754030826f00562bd400b861910ae311c17e854106561cdc3cd915b09fe465c53c406b803200a403181d500c22bd4137802b097a28c42a0855707ea26345b0406380c22bd44ec8019005209bc01592331482005c50589eb0b360c9c51f85571461018600c826f00562bd49198029002e0b740308a3f141629042c085ff0c1e166c03189ff062e3052031caf500c2005c015801904de00a49198a4105ba28fc2a186910c82016450d85ed144d018600b802b003209bc9198479005201845be8bb303aa183c2cd918716e60c2c30c896d05ae1212030c0170056006413782dd0d2200a425e806107ea018c60e80710b062fb402c8c5c80c7005c015801904de018416e812d0c0600a4320803d03aa1ce402f8bec807b00640148641007901862c08011005604b43488ad10d4e384c138852b151d017e4f392988093005c5be820112ce339c132911f163900fe2bc81808033270409c8a79025a00645688d6d0ebe15e45794019802e00644e081d51545006656f8a79007e018c03a8077003200ac25e80171546270421a8ad105de44ac728826d21e611543b487730bb60b0416186d70e6e1ddc3758159030e050c0b586db0dc21b740b9870d07160da41a88ddf083e129c1218319065100fe00b813914f2006401f82551d5100fe1d48c4a80572bb40158017007e2df45058bc900922bdc0058c21031604cc1048c1880932bb401f801700562f245058049183100fe53c802b15da27040ed84c70f22456c547927f15a100ae0158af7007e290c4f586410af224a41d28a26807f00ac01f820b14bd00fe57b8641002e00fc53d8b7d04c218045cd403f8c821614301803d04c2023c569403d802e023c54f402b95da00ac01f805f007a076c0308699050232ba030c2c5002e3c5c24d84c30f321cfc19586cd05f900f64f586030079017e3c88401138100fe00b8aa28057005c2fe85450f8600ac01f8281183d00ae2fe854500561f0a01fc5450f961d843e185fd0502131c0ed8a42807b0a04521402b8502328a00bc03d002e00ac57a800f06c6161405c403d802e00ac57a8545001e2bdc32087c50d32122458e401780562bd40078af70c8215143e28699002e1a5401e8059007e017a02cc0110a5500fe0158af50a8a1f0c8ad800f15ee190434c8059043a0b5406c85470dfd00f600b802b15ea003c57b86410a8a1f1434c803d008a00fc02fcd77171d00fe0158af5002e011402c821d001e2bdc30480c504d100f601f803d176100fe0158af50a8a1f0c00782cb15ed005e00b802b15ea15143e1915b14f628f44438a9124fe147201ec02b00d62bd200bc02b15ea005c2a287c30d320a0401583f715e9005e0158af5001e005c57b403b84da1e42015c127086900660968131144d005e1fc8ba680271c648ad90c50e6e212433d40118c0e181400b8561002e006400980110c0e) (ReplayFast.packedGroup 6 0x12b45c480e4805702840948cd9009e1a540f98497062200ac175818500e604c4048402b87fa00aa0a5c3ad04dd051e1c8826e806b126401a41458af2458a0a1c581071d050609c867e827b17fc23a413b811a0c5c2e285d105f102162a6826e808716440424005800a010a09bc00508c504d6002895c825f00145854125800a2de2090c0052005047600285f6823700146094119800a06c208ac005125d044e002878c8223001441c410d800a1082085c0051e9d04260028b6c820f001443d4105800a31ba081c00517cd03fe0028bcc81f7001462940f9800a2d32079c005172d03c60028c1081c3001446440dd800a272206dc0051445036600289e081af00145c040d5800a2bfa069c005162503460028b548197001459d40c5800a3012060c005166102f60028be08173001445740b1800a280a057c005152d02ae0028a508153001456540a5800a2d7204cc00515d1025e0028b22812b00145344093800a27d2048c005150502060028aac80ef001451d4073800a2b6a035c005145d01960028c6680b71a8489980a480af04c47094053800a2c3a028c0050825002e2c6837709dd0016002800b19622c442bc8cc2800b0014062852d15b1001669987c50bfa001440c82a4800b34cc3e18641000a3e2c3de8fe6800b0264002801f1a661f0c2fe8050800b0014673858507f22972007c05b1369001600285450f8617f400780518502271a007c0570a8a1f0c2fe828115b100162a287c500a618842fe8065000a003c26c8051158e30cc00640518626125c2a287c90d4a0314029859100ee2c1c5818a9922c5003e029800500ca031400783110d2a07cc58381cf1605001603285450f8a17f4002800f002e32c44594005800a007c40c8050800b00145a58050800b01942208005047901962a287c30bfa0a0457e405da20e19ac142405b980226da029c00b249901460058362806f0dac13740218042194c188827f0ca600841888285002e02bc31381690c4e016c31f8649095600dc0c9823308d211bc0a889a0806f00348c987788043008405e86510622058c19f4021846a008401b865506220ccc1398229034d00de87191e4802f005c24b8357060e125c0f9808104e62f3a00bc0170c4e21444888cd8802f2f3c01b806f002e0ab402886490bd217c446c805300b633841df91410a69016e8f3802080a708fc25d4051806e125c0f9831100ba09dc0d3800d02b609d40378017012a010c56d8b0f12be2b2a01bc4970622247c01b805105d62f3c01b84970622247c13b8cc10121014624b838d046a09dc02e4037802e04f400b849703e60c44523885100a2454c0a78cd91df2274c48f826f06fe133c09d803704b205f419182eb206a25ac84691c503c1014600b8311092e07cc34a805b012a0dfc5238851123e06140ca85610e0e053c64a404983aa04b41334043993606145de884d151631fa016c591092a0172008d08d2112121c8114007815600b43f9800709d60d4c1dd81d8800f1f6c3f9802d13f218543248007029e023c16c801b0062140c03984410709001e78b849b0fde1f6c3f9802d00a627e41b3800722a6012400686150c9212f40c280b11d96046c0088177035e04e40be83cd108207141378f5701522974533810d008500b604b87f30c2a1a44220844500a2085c0e1802d0ecd0146028804922a6025c2228237088209bc23680070fe601942ae80930ecd01968a9804900a2025c2228237088209bc23680070fe6150400686450d221f8c3ac806500d638d204bc051000e1fcc2a09153009200343488097022208141378c3d05662d2c236806514a601ac301814a812f47c40248b490fe6150400686450f5638d2049c065101901ae0888a650b2a299a032c065134a096c82d406580ca0eb44d2825b20b90196772825b1dd501463cf87f2800f1fcc351804922a608ac159820504de141c8b7869102220e8c2368cf51c7a1854324877b095e097c0a780512202001a028cecb11610126324869100ca014404b804880a31fbc028806509f61fcc324869101621dec2658093022208142c781f70a0a141c21787db0c2a19242d680cf08961064035809b05b202e2049c06509ba00cc30a86490182440404940c180ca13ec3bd84af09ba053c0588051017102c626a877a814303e4757405180ca18543248051014208bc102829a81030c4c82b406580ca041c03281d30102454c15c408180ca0204333866b09922f1473980b101c205ea058c6670cd62f140e986151c764a5407240818102035c07080b0810311e40e9844b01020ae2032c06504f902ae30a8cc680cb019404bc61509960ac2032c4fb00c9011e023818480cb1efc3bd84af095a030406787670d221efc3bd84af00ca1854338864901a2444c05581f70fe615741e08649012e032a068c69100ca19240fb87bf0ef612bc25680c1019e1fcc3b383cd0ab9030607d80e480cb1dec25691530c2a1a4437c80fb01820ea408e80650272185434888e7030a03e403440cb86ca0ef2060c77b095e1a448a986150df21fcc313864904de155c19d844105be025c05ccecb0309010e5e5902b06b23d5c079902f00860e6a054cbcb06b23d5c0799044814b0dcc368403f8c8600fa008c01105e1016e008805a8143004410a4097802213d2049c011079d0246008835a811f00441f640858022)) (q (ReplayFast.packedGroup 6 0x16c14087e52182012a02dc003008a4194540856f00b602cc5ba405b80060a242cb806a8043000c349802100e90116001805b008a22b4001893900de29ec5d48b9d13de031c025c337177d0116001804500b611cc53e404580ca01cc03b804b008a29ec006807b175e127c572407b80f614cc5e0404b80ee019402d8ba917762efc4338a7b092a012a03dc49d0c26051c89f8dde80e7000c032805b22a62e74022847a80cb29d4001915300e6019203bc00322a601ce003847a80cb18045428a7f14ee294c2c2864108aa152c1f2802b14f5016e02d8065136a000c0378a7b127229dc063806b866e2a12034c2eb00050196001805b13d20bac0018b99127201bc53d8569173e01941a78ba480cb0cdc001405b810a016c00c8a748097000c09c886b1896012a02dc00322a611ec0158a8101da1e843a6846714e9015608b8a7a80970284234401180960042029cad3026200fc57e405187d6047c586404d953e06240b2404b88ee052c0b54037843a15e436540279dfa422c0a59092802b037c8aa40058c22368c8ac4003812200dc001802702b2001400a4003910e000a01bc02702c6044c709402d806e44a2013d06502c601cc02680ae802b04640b1813680070244002808102c6000c03980270122180402986430c9e1c8c016804b0b2e0052025d27f0189005630086430c9e1c8c09982d50df61d143758051062e0c6405c92a30e5e04ac7f283810bb6012c2b683490d3e005436e87091b66174469481bb0fb101463008c150ba24a8a016c053015602c405f800c804f014c013859701a5009e039860100a6082c14087b502c604542e04003804e000c069802d00a5013e18b86410c9e043c391872d077100b6027802d004e02a402883170b8e0032028c121015d013e016812102c62a7c07f80d7009b015c0c2402d8102024430180530b2e190435840279be601340b1802d004e0242016c053009a00b404080d3012a165c09d404da0ca02ba016c0050121009e323805a800b0134016804f004e003434680050c3a040c0288104809f0134089802d001a19143468005030a000c027805900ee2a8405281090e25013e0268113005a003400281850c3a013c081800d0d1a014622d8076809f02f454f879700d501360028185009e0412016c005030a00b4026804fa0ca014402b8102808704c43c7800c805b0414002c1850c06000c016800500862b4c0279065003e288405e80d1153e191c2c281df2441013e016804d808611f430e8113027204747cf81fb0d1e43bc0e3807a80870614098803f00a500160c28005008616045454043805a11f40c2861d15a616040218113027204740358d6d1f3e1b4c58b81fa808716040019065017a26f410e81610ce20342016c003088200b2013c003092a1a34026850d0b1a009a016c055001a042c00184950d1a061423f84e3093612bc222804f022604e47d48f9f005a01a40328043022207540c180fe80d31a3491280cb0fcd01960068645018216140c0811a805b044c09c8003092a1a3423f84e3088a12bc63281850c9200b4625828b110e3b2c8d192c9068a33d41508068809f000c3468055088a125427184af030a192403a809300ca0c4472e804e80cb000c346864900ea419400686450c0601948c081531b01019634680030c9201d4068800d0c8a1a340324093801a191434681850c0600ac098813500cb2a7c77386b080ab015430e86c3056101562208003815200340018df300aa1c0c08240558132191c6f980650d4244cc04886d1043a003402a86fb0e8a1d0c029830107ce0d9c1b8883501f6001202ac065015201cc0ab800c8007000c06a805300aa001479c8099015200341f38647103a258c89b859302d90156346809900ca19240fb805501e6036c70940558c921a340fb800d0132014c0328055025e37cc04884ed0b1e191c37d89790e86143c1b3830080ab00341f380990c8e01942ca88350e8a101437d80930b920fba001c00301aa0264032809700aa04d47094055812e003434680530132092c301864700ca101447082ff11fa193c1a087450e6e1c8c02a90cf0ae2038407883e9062a09ac400821f0f49025e006805301e60f9c04c82ef024a025c3468df300aa14f2001c00301a901562c9859502ba1a0a001c0530006014c0488099049600ac0068c010e3e1d14061812f0d2e164c86780a8800700ac006809900ca025c07c810702be30041f3871f0e32000c3a2913701b215b4188849703e61764248815b00a9032e346861b0b4e1a0a04cc16f015e221c832809100ca180c065808101320374086826101aa00341a58ff308b2126c0ad81ec819705c403280cb021a0364301864f0e7e059a0b8c887022905be10580ae82db1a3430e868102162c8203dc4b300f612c20b5d095204a121c84840298052111a072c0e51f6505a62a08e3482cf2c9c0c241638af2014a07dc871025d036e07d813301b50586110809082bf164c02985950d2e04ba0aec61b025d056605881330179055e01b8fd880ab015424b81f31b0638a2090c20b012904363218052804f009c2ad8b0102420c3c0168043021a02ec74c4121825e001401580910242100a013c005160204bc273802b015200340398457004d030606c80c1187202920a9c58501810536781908f0296425a072cead02963ed2027c6950c3a) (q (ReplayFast.packedGroup 6 0x4e403d81410b0200947cc80010302035a012c139004e01ec3dd8903033e009443380b2804f01ec1a680b0803b00541e580308037022404380cf019a007400d824722450016002803b00561e14013805303be1c2c54080530f261f843804053810a28642cb80a8804f032425080270fc2262c2bc87d8804f1adc2bc8867135d001653d800500a6269a002ca7b000a00e400a847b00d2038432d80bb004e027402d85110a1208740338dff20fe16ec4de81231521016e1e58014807700ec4c98a7b15a6015401f8c96807700ac0c2804103be1e14572859b056e0032002c005132a31ac5d48131007e3262002c0d100ea126c00289ad196e016c56a803b177d0016433800481a31bb4068400595a600144d140d1806200541eb807501a2425484f851501764282068c3d1002901d65728bbb196601d465e89a90f2631ea064c0bb0c021f8472640c58f2234c2058c0c91f310026313804d001100ee01d9148812301ec04840a3827201ec050809180ae3e6202fc0190b021a9a018c47b002900a653282a900d5009e2cd8378802b00c405880150122034c051805f00de196c32e865f018a41ec48484470fba00a486f80272132105401580d913e60a1a062c015014601bc06840159c8e039c84c80b1002a437c0e680c481cf02c40738ae50056128457d40e7816202ec07340d981be128406c40e7a13a02c408f40e595021d3c54a404d8cba197c1f9400180020132071c00104a1000e2e78002800f001c00140e191ba000a05bc0b7000502d605a80028193000406440df800227f206ec0011905036e000875281b3000453040d78002123a04ec09d0005035600084da81a718ec001400980020022068c0011259032e4188002818f235400140c58432000a061c00119a503064f88002817f000407440bd80023fb205cc001138502ce00088fe81631f6c00140af90ae000a055cef5000502a60008c2a814b1b1c00140a38d8a000a04fc4790005026e31a8002813318c400140978d16000a04ac6910005024e31680028123185c001408580022a7a041c0011539020600089b880f700040fd407780022aaa03ac001184d01ce2a8800280df1554001406d80020aca035c001155101a62ab800280cb18cc001405f8c72000a02ec00114ad016e0008c2880af00045524049800607fc023c6030c82383c0a28ad8808b005c4df404381ee000449c87f7154101060008aa0807b000453740398c32000a01bd26304ba000c315850300d900c64b6800280472a140188133004500c65758a85006e2c1c2c08030806f272c5428037159a007c5358585006100de542858300632a2c0c2402b950a061456e8131004700fc58840218af22b6200bc001000629d43018a9f0272008456981fb009a061409680171a9a3e647cf8abb0c6611ec56a8ac306ba00dc56c4021830a00040018007027229d43018a9f03aa04b40118add0042190439c8583151a403402f804914b500860108ac28047000c53a8007004611045614023800204b454f81d50c06160c709900d031a027c56e8a8d14b6190402f40218002000c0968a9f03aa001c3488add0eaa2a3402c82b30ea63e5c4be8fae802f00042c08a9f03b617fc6a6837504c244cc53a818514b6300402f8a8c8003000c17580210142000c0c2803d0042050409380010006049c00b88ad00ca16040c08e13151900462c2818080030004001915309be00842e14001800600848a980110056133c09c8a0d004603940008cc9008d00060018021027200ac8a98a0d1d5a1b7c01c80011f3203bc2678fbb036a12f41918f8f139a03ac0f28f830dde48a405183ff224e291c0a740239f761ad44e98fb7006205e42b2800c8023000c010844700221044020824d10d63b7c30c8415073e24248d184330006150401e8021002e180c02185070a06008c04d89cd13be278c2bc85a118622772021c54106ce00f4010898f255a393c11889cd0046276c4ea814313c501068b680118006111c01086930022040422780e300860d0c0208ede80870c3c59f404180061abc080844f0852111c07a8241086621ac2c8805c8023000c22380830866323418785910022093409f40119212111c0108409001a248c8d180e7002100f602080028043000c0208003024e0082002c0550b360012010c003008a074418880170c061a4c02d803d0c8206140358043155e2f4c01080ad0ea22f6a021c04503a207cc01e805b030a01ac32080170c062abc5618021045a015a01ec185002e00f45f18131007e300a01ec00300b601140e88311002e180c3498647008601bc456803d05ea2abc56640438006191c76f8541002e180c0348043002d01be00b82bf15aa3964006405b808a07cc548804503e6061402d800c80d7005c0988877001901a60d08aaf16ae008462a4057802e180c02b8f4715a5019600b8ad515264604571405b802e01543c78ad2808b000c34983110679005e001801722a60f5c76f401780060bac00180170272454c23d802b00b63ecc0228f6e80b7000c00b813922a611ec015804506fe30c453f917114ee012e0a38fb4802f000c8a9847b008a005c0348c2d071901160019153008a012c0a4847a8097000c53b8045127201bc53d80211502012c58c805b163e165450c83371649016e05980028097000c0378a7b14ee011414b87ab1502) (ReplayFast.packedGroup 6 0x2400280010006294c53a8541000e29f4005806f0035002e3378a7f0016082c00b400b8b36183c2c087591829001e33786410002003a001c001000a096403680030056190406a85850eb24632001c0d5007a1d6400e85411c5e02da000c0050002000c015800b001a001c0398011010a011452d8ad7214a183c2cd808d1519004600587e30059001e00280070006002c008818516d6004c0128ad4802748ec00c80a6802300ac320818500d22dac00883a5247500465b58014801b002c5a581850eb200945a5800300561904002854101b63612005c0030056001c10e800500460044005800d008a2b0c1898583088e2e84014858f01c500360c281310025002e001802b000a00740108073003e028409c800b00d6166c05d8fd2801706140088021003e011409c80a1000e0874005800500e6000400e802f0af2009c00683fb00b20e8c7598fcb02960392017c021003e00b40224021800a150454c802d00422b52016c185004b04c40124011800600140378069153201440084021800600ac022807f15b1005632083a515a900463ac8541000600ac3208e34801b15e457e4007800600ac00680050a82004406d8759000e2b62008c02b0c8200340c28011007a017409885850d950046002800d005606140088a5304f22972008c6010c8215042c291cc801b00343208008801b00142a0800d14ea000c0078a7d027a140453f806f0031003e0158759000a01cc53f859b0f7a05a2006c009001a0614002854115320f4c1e28ad4801b19bc002806900e600340078045003a0614050879f027236ac759814b1fae3f2a007c00500e601a406080bb00a219cc14d8dec801b00140348063000a00740508057027201ec7cf40078c82165c28f4005830a003c001800d0262001c0028a5b20ca02143018a8d12ae0afc17c8ad8800f00e400a80950136001c007800d026204a400880210089004601c80850c06028456184970626160c014804f00222a32010c4df1b4d0056007800d0262021402a81df000e180c00a80210c82021456a8581021e082c5464021802a003c0068131010a01540ef80070c82180c050801f155e2b0a00ac00f001a04c4042805503be001c3208603045a0052003c00d001e04c400340178056496c01e400d8012003400780a1007a0c5c8328a6c801b000c015800d008629ea006c00d0006005c0154005800a246a00bc6410eb20b2401e400d801229dc53a8a810c22364c00787e50ed6003401c80af005a29ca006c7e5014219f43b5862f0019003e0078a75000600ac320800f14ee11543de83e48023163c04a80390136192c1858060801f003c0088084801f003c00b8021005e003c00b802109ae00c42bc8c96806346041058a90805f2a2c570400f805e003c00b80090c82001452e89b30fc6079a017c00f002e009401f85770b0a2d6c05a91810159003e04a80170012003c24b8313005e164403c8035003e1344057805f007e2fe2017c00f002e00bc8c08a8b1a3215dc05a402f802e07d4012400f802e003c01f8ae6801f025400b80090c82184401c80af0026125403e800f0ebe1d542bc8a9480272064012400f827201f4625800f136e1ce418b81d10026321a00bc009002e00bc52d8a8d0f66243a017c02115a6002401c8031002e00845698009007202bc0018045159e2a340618497005e0c4c3088c010156004c1e3401780422b4c0048039002e00c405a8044806315dc2c7802980922b5200bc2c520c6001400b40218012009c301864103be00a401086fe80531e4426084a1159d009e13680c4804b1fc40c0400181320002011c093000100760328000802f005c4ea401b8032050a00ac08501b64102004c0030055001e56e8003800e000c57e85790011000e001857915b2005454040038eb2061400d8015010a2b64321800280371d640c28bb5000600f200ac185012e00e413681310f9e004601f80768013061453d8ae115162b4a002c139014200140c2825900da0aa46ad8045001200444da40098b0a07547f3921e800b0614000800500f604e40508085007a096405c80811f3e01940048041225627dc3b9821d017a1bac1ae92a50105002623d8f9e800b021401e80070102008c32085850ebd000600a8001014a0f5c00080070061000600080cb0a82005404f81850056001400d855d046a002405080c100da00940988ad7010a296c06d859b0039009653f803d14a6166c154801da4ce211a004c001002a027c0158005003608d4065855d0012007401b8ef9074602ec1f5814c803b01b400a809f1f560f44014804b01bd002611a8001002a02540fb8139099e02ec70340058c82061404a80c70012001456a8a7d15323e82002c0cb0a821604002804714e900162c08015013e0012004c015013e2b3c5718581000b00647ec800c8003028c0188001000a01bc00a8039077e17bc17280bf10960072002c005046a00048a084a5048a002200ec06f004a0382004c03905c2019c0474005941a0052000c039000a13dc0008027001200cc71284dd0e4a4a2c2fc85f300e2022a004c001004e00740188015000a0f5c070877f098a06140aa8151007600240268090807703f478040278072037400082e1048e0b1c1724001802a00c44258001004e00941eb80e0804b197432f84830049009e05f8014804b19740ce4001800a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32840 : (runProg 6 (evenMask 217) (s32840,get4 s32840 0) p32840).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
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
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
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
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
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
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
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
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [3, 46] [57] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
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
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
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
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h44 h46 h56 h64 h76 h84 h85 h90 h91 h95 h104 h106 h107 h109 h117 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s32840 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z3994 u76 76),(R Z7249 u28 28),(R u1 Z4 1)⟩,⟨Z811,(R Z4975 u117 117),Z811,Z811⟩,⟨Z1931,(R Z5582 u117 117),Z1931,Z1931⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6442,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4263 u90 90),(R Z7708 u44 44),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1125 u85 85),(R (R (R (R Z5084 u20 20) u84 84) u90 90) u117 117),(R Z1125 u85 85),(R Z1125 u85 85)⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R Z5779 u106 106) u117 117),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3258,Z6666,Z3258,Z3258⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4647 u109 109),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1495 u85 85) u95 95),(R (R Z5178 u20 20) u84 84),(R (R Z1495 u85 85) u95 95),(R (R Z1495 u85 85) u95 95)⟩,⟨Z2586,Z6000,Z2586,Z2586⟩,⟨Z3517,(R Z6846 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z654,(R (R Z4851 u76 76) u109 109),Z654,Z654⟩,⟨(R Z1760 u106 106),(R Z5350 u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u62 (R u56 Z2783 56) 62),Z6184,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,⟨Z3737,Z7042,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z4067,(R Z7337 u85 85),(R u65 Z24 65)⟩,⟨Z882,(R Z5008 u117 117),Z882,Z882⟩,⟨(R u7 Z1993 7),(R Z5630 u109 109),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3071,(R Z6495 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z268,(R Z4387 u107 107),(R Z7767 u28 28),Z268⟩,⟨(R u71 Z1165 71),(R (R (R Z5118 u20 20) u84 84) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2407,(R Z5817 u109 109),Z2407,Z2407⟩,⟨Z3325,(R Z6721 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z428 65),(R Z4739 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1579 u27 27),(R (R Z5204 u90 90) u117 117),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2643,Z6040,Z2643,Z2643⟩,⟨Z3569,Z6888,Z3569,Z3569⟩⟩,⟨⟨Z699,(R (R Z4882 u76 76) u109 109),Z699,Z699⟩,⟨Z1814,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1814,Z1814⟩,⟨Z2836,Z6240,Z2836,Z2836⟩,⟨Z3782,Z7079,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4133 u20 20) u84 84),Z7465,(R u1 Z40 1)⟩,⟨(R u91 Z954 91),(R Z5031 u109 109),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u104 Z2067 104),(R Z5680 u109 109),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z6548 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z314 7),Z4467,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 Z1244 57),(R (R Z5137 u20 20) u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5859 u117 117),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3384,Z6753,Z3384,Z3384⟩⟩,⟨⟨Z493,(R (R (R Z4757 u20 20) u76 76) u84 84),Z493,Z493⟩,⟨(R Z1657 u95 95),(R Z5250 u109 109),(R Z1657 u95 95),(R Z1657 u95 95)⟩,⟨Z2666,Z6100,Z2666,Z2666⟩,⟨Z3620,Z6909,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z4913 u20 20) u84 84) u109 109),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 Z1850 104),(R Z5411 u90 90),(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R (R u56 (R Z2902 u40 40) 56) u64 64),(R Z6310 u28 28),(R (R u56 (R Z2902 u40 40) 56) u64 64),(R (R u56 (R Z2902 u40 40) 56) u64 64)⟩,⟨Z3858,(R (R Z7141 u44 44) u95 95),Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4174 u20 20) u84 84) u117 117),(R Z7608 u44 44),Z88⟩,⟨Z1082,(R (R Z5066 u20 20) u84 84),Z1082,Z1082⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5739 u117 117),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3204 126),Z6602,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4590 u107 107) u109 109),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R u91 Z1388 91) u95 95),(R (R (R Z5158 u20 20) u84 84) u107 107),(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u104 Z2500 104),Z5960,(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3449,Z6791,Z3449,Z3449⟩⟩,⟨⟨Z609,(R (R Z4792 u76 76) u90 90),Z609,Z609⟩,⟨(R u65 Z1703 65),(R Z5286 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z6132 u28 28),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3670,(R Z6976 u85 85),Z3670,Z3670⟩⟩,⟨⟨Z779,Z4935,Z779,Z779⟩,⟨Z1871,(R Z5549 u106 106),Z1871,Z1871⟩,⟨(R u121 Z2949 121),Z6370,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3880,(R Z7192 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4010 u76 76) u106 106),(R Z7258 u95 95),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R Z4982 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 Z1952 104),(R Z5598 u106 106),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u57 Z3019 57),(R (R Z6456 u28 28) u85 85),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z4275 u90 90) u106 106),(R Z7742 u28 28),(R (R Z192 u76 76) u84 84)⟩,⟨Z1129,(R (R Z5103 u20 20) u84 84),Z1129,Z1129⟩,⟨Z2313,(R (R Z5789 u107 107) u109 109),Z2313,Z2313⟩,⟨(R Z3263 u95 95),(R Z6694 u44 44),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨Z387,Z4670,Z387,Z387⟩,⟨(R u126 Z1530 126),(R (R (R Z5183 u20 20) u84 84) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2607,(R Z6014 u44 44),Z2607,Z2607⟩,⟨Z3524,(R Z6859 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z4863 u76 76) u106 106),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1765,(R Z5357 u90 90),Z1765,Z1765⟩,⟨(R u62 Z2790 62),(R Z6196 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3754,(R Z7049 u44 44),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4087 u107 107),(R Z7401 u28 28),(R u65 Z28 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5015 u106 106),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5642,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6508,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z288,(R Z4405 u117 117),(R (R Z7792 u44 44) u95 95),Z288⟩,⟨(R u56 Z1197 56),(R (R Z5122 u20 20) u84 84),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2426,(R Z5827 u109 109),Z2426,Z2426⟩,⟨Z3341,Z6733,Z3341,Z3341⟩⟩,⟨⟨Z440,(R (R Z4743 u76 76) u109 109),Z440,Z440⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5225 u106 106),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2651,(R Z6056 u85 85),Z2651,Z2651⟩,⟨Z3593,(R Z6892 u95 95),Z3593,Z3593⟩⟩,⟨⟨Z703,(R Z4889 u76 76),Z703,Z703⟩,⟨Z1818,(R (R Z5384 u90 90) u107 107),Z1818,Z1818⟩,⟨(R (R Z2872 u117 117) u120 120),(R Z6256 u28 28),(R (R Z2872 u117 117) u120 120),(R (R Z2872 u117 117) u120 120)⟩,⟨Z3805,(R (R Z7114 u44 44) u85 85),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4142 u20 20) u84 84),(R Z7484 u44 44),(R u1 Z44 1)⟩,⟨Z1027,Z5042,Z1027,Z1027⟩,⟨(R u104 Z2078 104),Z5687,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z6560 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4545,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2481,Z5874,Z2481,Z2481⟩,⟨Z3390,Z6758,Z3390,Z3390⟩⟩,⟨⟨(R Z518 u27 27),(R (R (R Z4761 u20 20) u76 76) u84 84),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u1 Z1666 1),Z5262,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u56 Z2672 56),Z6108,(R u56 Z2672 56),(R u56 Z2672 56)⟩,⟨Z3642,Z6915,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4919 u20 20) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1854,(R Z5513 u109 109),Z1854,Z1854⟩,⟨(R u57 Z2936 57),Z6328,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z3862,Z7152,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4183 u20 20) u84 84),(R Z7628 u44 44),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1098 u30 30),(R (R Z5071 u20 20) u84 84),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2200,(R (R Z5754 u106 106) u107 107),Z2200,Z2200⟩,⟨(R u126 Z3208 126),Z6628,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4607 u107 107) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R u91 Z1393 91) u95 95),(R (R (R Z5163 u20 20) u84 84) u107 107),(R (R u91 Z1393 91) u95 95),(R (R u91 Z1393 91) u95 95)⟩,⟨(R u57 Z2512 57),Z5970,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3456,(R Z6814 u44 44),Z3456,Z3456⟩⟩,⟨⟨Z623,(R (R Z4797 u76 76) u90 90),Z623,Z623⟩,⟨Z1714,(R Z5294 u117 117),Z1714,Z1714⟩,⟨Z2735,Z6148,Z2735,Z2735⟩,⟨Z3707,(R Z6981 u85 85),Z3707,Z3707⟩⟩,⟨⟨Z787,(R (R Z4942 u90 90) u106 106),Z787,Z787⟩,⟨Z1885,(R Z5558 u107 107),Z1885,Z1885⟩,⟨(R u121 Z2954 121),Z6392,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨Z3884,(R Z7198 u44 44),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4026 u76 76),Z7270,(R u1 Z16 1)⟩,⟨(R u65 Z840 65),Z4990,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1961 104),Z5606,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z3030 57),(R Z6472 u85 85),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4291 u90 90),(R Z7748 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5108 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2320 u46 46),(R (R Z5794 u107 107) u109 109),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u126 Z3302 126),Z6704,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4707,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u126 Z1542 126),(R (R (R Z5189 u20 20) u84 84) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2612,Z6022,Z2612,Z2612⟩,⟨Z3545,Z6867,Z3545,Z3545⟩⟩,⟨⟨Z680,(R (R (R Z4868 u76 76) u107 107) u109 109),Z680,Z680⟩,⟨Z1773,(R Z5367 u90 90),Z1773,Z1773⟩,⟨(R u126 Z2818 126),Z6208,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3759,Z7061,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4116,Z7436,(R u65 Z32 65)⟩,⟨(R Z915 u90 90),(R Z5020 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u71 Z2016 71),Z5657,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3115,(R Z6520 u44 44),Z3115,Z3115⟩⟩,⟨⟨Z294,Z4416,(R Z7827 u44 44),Z294⟩,⟨(R Z1229 u84 84),(R (R Z5127 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2448 u107 107) u109 109),(R (R Z5834 u109 109) u117 117),(R (R Z2448 u107 107) u109 109),(R (R Z2448 u107 107) u109 109)⟩,⟨Z3355,Z6741,Z3355,Z3355⟩⟩,⟨⟨Z456,(R (R Z4747 u76 76) u117 117),Z456,Z456⟩,⟨Z1646,Z5233,Z1646,Z1646⟩,⟨Z2657,Z6072,Z2657,Z2657⟩,⟨Z3610,(R Z6897 u44 44),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z4900 u76 76) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1834,(R (R Z5391 u90 90) u109 109),Z1834,Z1834⟩,⟨(R Z2876 u120 120),Z6272,(R Z2876 u120 120),(R Z2876 u120 120)⟩,⟨Z3823,(R (R Z7128 u28 28) u95 95),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4152 u20 20) u84 84) u106 106),(R Z7510 u85 85),(R u65 Z64 65)⟩,⟨Z1044,Z5056,Z1044,Z1044⟩,⟨(R (R u104 Z2082 104) u120 120),(R (R Z5713 u106 106) u117 117),(R (R u104 Z2082 104) u120 120),(R (R u104 Z2082 104) u120 120)⟩,⟨(R u126 Z3195 126),(R Z6572 u95 95),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4555 u106 106) u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R (R (R Z5149 u20 20) u84 84) u106 106) u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2487,(R Z5906 u85 85),Z2487,Z2487⟩,⟨Z3427,(R Z6769 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z547,(R (R (R Z4766 u20 20) u76 76) u84 84),Z547,Z547⟩,⟨Z1680,(R (R Z5269 u106 106) u109 109),Z1680,Z1680⟩,⟨Z2694,Z6114,Z2694,Z2694⟩,⟨Z3649,(R Z6936 u28 28),Z3649,Z3649⟩⟩,⟨⟨Z758,Z4925,Z758,Z758⟩,⟨Z1858,(R Z5524 u109 109),Z1858,Z1858⟩,⟨(R u57 Z2941 57),Z6340,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3868,(R Z7168 u44 44),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4197,(R (R Z7663 u44 44) u85 85),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1113,(R (R (R Z5076 u20 20) u84 84) u90 90),Z1113,Z1113⟩,⟨Z2207,(R (R Z5762 u106 106) u109 109),Z2207,Z2207⟩,⟨Z3228,Z6641,Z3228,Z3228⟩⟩,⟨⟨(R u7 Z340 7),(R Z4623 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1458,(R (R (R Z5167 u20 20) u84 84) u109 109),Z1458,Z1458⟩,⟨(R u121 Z2542 121),Z5980,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3471,(R Z6835 u44 44),Z3471,Z3471⟩⟩,⟨⟨Z631,(R (R Z4828 u76 76) u106 106),Z631,Z631⟩,⟨Z1729,(R (R Z5331 u90 90) u107 107),Z1729,Z1729⟩,⟨Z2743,Z6162,Z2743,Z2743⟩,⟨Z3713,Z6990,Z3713,Z3713⟩⟩,⟨⟨Z799,(R Z4947 u90 90),Z799,Z799⟩,⟨Z1895,(R (R Z5562 u109 109) u117 117),Z1895,Z1895⟩,⟨(R u121 Z2958 121),Z6408,(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z3973 u76 76),Z7207,(R Z3973 u76 76),(R Z3973 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4046 u76 76),Z7290,(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R Z5003 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1975,(R (R Z5617 u107 107) u109 109),Z1975,Z1975⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z6488 u85 85),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨Z247,(R Z4310 u90 90),(R (R Z7763 u28 28) u44 44),Z247⟩,⟨(R u7 Z1146 7),(R (R Z5114 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u126 Z2394 126),(R (R Z5803 u107 107) u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3319,Z6712,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4733 u20 20) u76 76) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1562,(R (R Z5198 u90 90) u106 106),Z1562,Z1562⟩,⟨Z2623,Z6030,Z2623,Z2623⟩,⟨Z3563,Z6884,Z3563,Z3563⟩⟩,⟨⟨Z687,(R (R Z4876 u76 76) u109 109),Z687,Z687⟩,⟨Z1790,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1790,Z1790⟩,⟨(R u56 Z2828 56),Z6226,(R u56 Z2828 56),(R u56 Z2828 56)⟩,⟨Z3764,(R Z7072 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4124 u20 20) u84 84),(R Z7451 u28 28),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R (R Z5025 u107 107) u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u71 Z2022 71),(R Z5670 u106 106),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3120,Z6528,Z3120,Z3120⟩⟩,⟨⟨Z298,(R Z4434 u107 107),(R Z7850 u44 44),Z298⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5131 u20 20) u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R Z2452 u107 107),(R Z5843 u117 117),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3375,Z6748,Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨(R Z1653 u95 95),(R Z5243 u117 117),(R Z1653 u95 95),(R Z1653 u95 95)⟩,⟨Z2662,Z6089,Z2662,Z2662⟩,⟨Z3616,Z6902,Z3616,Z3616⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4908 u20 20) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1846,(R Z5397 u90 90),Z1846,Z1846⟩,⟨(R u56 Z2885 56),Z6296,(R u56 Z2885 56),(R u56 Z2885 56)⟩,⟨Z3829,(R (R Z7133 u28 28) u44 44),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4163 u20 20) u84 84),Z7520,(R u65 Z68 65)⟩,⟨Z1076,(R (R Z5061 u20 20) u84 84),Z1076,Z1076⟩,⟨(R u57 Z2095 57),(R (R Z5721 u107 107) u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3200 126),(R Z6592 u95 95),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4582 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1370 91),(R (R (R (R Z5153 u20 20) u84 84) u106 106) u117 117),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2493,Z5942,Z2493,Z2493⟩,⟨Z3443,Z6785,Z3443,Z3443⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4776 u76 76) u109 109),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u65 Z1695 65),(R (R Z5277 u107 107) u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2713 u120 120),Z6126,(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3661,Z6957,Z3661,Z3661⟩⟩,⟨⟨Z773,(R Z4929 u109 109),Z773,Z773⟩,⟨(R u104 Z1862 104),(R Z5538 u117 117),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u57 Z2945 57),(R Z6356 u85 85),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3876,Z7180,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4240 u117 117),(R Z7690 u28 28),(R Z162 u20 20)⟩,⟨Z1119,(R (R (R (R Z5080 u20 20) u84 84) u90 90) u109 109),Z1119,Z1119⟩,⟨Z2285,(R Z5772 u106 106),Z2285,Z2285⟩,⟨(R Z3232 u64 64),(R Z6658 u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4636 u109 109) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1469 u30 30),(R (R Z5172 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2576,(R Z5991 u28 28),Z2576,Z2576⟩,⟨Z3500,(R Z6841 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z650 u109 109),(R Z4838 u76 76),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1750,(R Z5338 u90 90),Z1750,Z1750⟩,⟨(R u62 (R u56 Z2774 56) 62),Z6174,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,⟨Z3719,(R Z7032 u44 44),Z3719,Z3719⟩⟩,⟨⟨(R Z806 u76 76),Z4966,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5573 u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u121 Z2963 121),Z6428,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R (R Z3979 u20 20) u76 76) u84 84),(R Z7223 u44 44),(R (R (R Z3979 u20 20) u76 76) u84 84),(R (R (R Z3979 u20 20) u76 76) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3995 u76 76),(R Z7250 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),Z4977,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5583 u117 117),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6444,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4267 u90 90),(R Z7714 u44 44),(R Z189 u76 76)⟩,⟨(R Z1126 u85 85),(R (R (R Z5086 u20 20) u84 84) u90 90),(R Z1126 u85 85),(R Z1126 u85 85)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5782 u106 106),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R Z3259 u95 95),Z6672,(R Z3259 u95 95),(R Z3259 u95 95)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4648 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1497 u85 85) u95 95),(R (R (R Z5179 u20 20) u84 84) u117 117),(R (R Z1497 u85 85) u95 95),(R (R Z1497 u85 85) u95 95)⟩,⟨Z2589,Z6002,Z2589,Z2589⟩,⟨Z3519,(R Z6847 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z657,(R (R (R Z4860 u76 76) u106 106) u109 109),Z657,Z657⟩,⟨(R Z1762 u106 106),(R Z5352 u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z6188 u85 85),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,⟨Z3738,(R Z7043 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4071,(R Z7354 u28 28),(R u65 Z25 65)⟩,⟨(R Z885 u20 20),Z5010,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u7 Z1995 7),(R Z5631 u109 109),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6496 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z269,(R Z4390 u109 109),(R Z7768 u28 28),Z269⟩,⟨(R u71 Z1174 71),(R (R (R Z5119 u20 20) u84 84) u109 109),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2413,(R (R Z5819 u109 109) u117 117),Z2413,Z2413⟩,⟨Z3326,(R Z6727 u44 44),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z430 65),(R Z4740 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1606,(R Z5206 u90 90),Z1606,Z1606⟩,⟨Z2645,Z6044,Z2645,Z2645⟩,⟨Z3570,(R Z6889 u85 85),Z3570,Z3570⟩⟩,⟨⟨Z700,(R Z4883 u76 76),Z700,Z700⟩,⟨(R Z1815 u107 107),(R (R Z5380 u90 90) u106 106),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2839,Z6244,Z2839,Z2839⟩,⟨Z3784,(R Z7091 u44 44),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4135 u20 20) u84 84),Z7466,(R u1 Z41 1)⟩,⟨(R u91 Z958 91),(R (R Z5032 u109 109) u117 117),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u104 Z2069 104),(R (R Z5683 u109 109) u117 117),(R u104 Z2069 104),(R u104 Z2069 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R (R Z6554 u28 28) u44 44),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4518 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 Z1245 57),(R (R (R Z5138 u20 20) u84 84) u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R Z5864 u117 117),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3385,(R Z6754 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z500,(R (R (R (R Z4758 u20 20) u76 76) u84 84) u106 106),Z500,Z500⟩,⟨Z1658,Z5252,Z1658,Z1658⟩,⟨(R u56 Z2667 56),Z6102,(R u56 Z2667 56),(R u56 Z2667 56)⟩,⟨Z3621,Z6911,Z3621,Z3621⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4914 u20 20) u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u104 Z1851 104),(R (R Z5413 u90 90) u117 117),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R (R u56 (R Z2904 u40 40) 56) u64 64),(R Z6316 u95 95),(R (R u56 (R Z2904 u40 40) 56) u64 64),(R (R u56 (R Z2904 u40 40) 56) u64 64)⟩,⟨Z3859,(R Z7143 u95 95),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4175 u20 20) u84 84) u117 117),Z7609,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1088,(R (R Z5067 u20 20) u84 84),Z1088,Z1088⟩,⟨(R (R Z2159 u44 44) u46 46),Z5741,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3205 126),(R Z6614 u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4591 u107 107) u109 109),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R u91 Z1389 91) u95 95),(R (R (R Z5159 u20 20) u84 84) u107 107),(R (R u91 Z1389 91) u95 95),(R (R u91 Z1389 91) u95 95)⟩,⟨Z2503,Z5962,Z2503,Z2503⟩,⟨Z3451,(R Z6796 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z615,(R (R Z4793 u76 76) u90 90),Z615,Z615⟩,⟨(R u65 Z1704 65),(R Z5287 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2722,(R Z6136 u95 95),Z2722,Z2722⟩,⟨Z3671,(R (R Z6978 u44 44) u85 85),Z3671,Z3671⟩⟩,⟨⟨Z780,Z4936,Z780,Z780⟩,⟨Z1873,(R Z5550 u106 106),Z1873,Z1873⟩,⟨(R u121 Z2950 121),Z6376,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z3881,(R Z7193 u95 95),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4011 u76 76) u106 106),(R (R Z7261 u44 44) u95 95),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),(R Z4983 u109 109),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z1953 104),Z5602,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z3020 57),(R (R Z6460 u85 85) u95 95),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4278 u90 90) u107 107),(R (R Z7744 u28 28) u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5104 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2316 u46 46),(R (R Z5790 u107 107) u109 109),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u126 Z3291 126),(R Z6698 u44 44),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4671,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1535 126),(R (R Z5185 u20 20) u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2608,(R Z6016 u44 44),Z2608,Z2608⟩,⟨Z3530,Z6860,Z3530,Z3530⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z4864 u76 76) u106 106) u117 117),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1767,(R Z5361 u90 90),Z1767,Z1767⟩,⟨(R u62 Z2792 62),(R Z6200 u95 95),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3756,Z7050,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4091 u109 109),(R Z7407 u44 44),(R u65 Z29 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5016 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5643 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3105,Z6512,Z3105,Z3105⟩⟩,⟨⟨Z290,(R Z4407 u117 117),(R Z7799 u44 44),Z290⟩,⟨(R Z1203 u20 20),(R (R (R Z5123 u20 20) u84 84) u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2427,(R (R Z5828 u109 109) u117 117),Z2427,Z2427⟩,⟨Z3351,Z6735,Z3351,Z3351⟩⟩,⟨⟨Z446,(R Z4744 u76 76),Z446,Z446⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5226 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2652,Z6060,Z2652,Z2652⟩,⟨Z3594,Z6893,Z3594,Z3594⟩⟩,⟨⟨Z704,(R (R Z4890 u76 76) u117 117),Z704,Z704⟩,⟨Z1821,(R (R Z5385 u90 90) u107 107),Z1821,Z1821⟩,⟨(R (R Z2873 u117 117) u120 120),(R Z6260 u95 95),(R (R Z2873 u117 117) u120 120),(R (R Z2873 u117 117) u120 120)⟩,⟨Z3806,(R Z7118 u28 28),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4147 u20 20) u84 84),Z7488,(R u1 Z45 1)⟩,⟨Z1032,(R Z5043 u117 117),Z1032,Z1032⟩,⟨(R (R u104 Z2079 104) u120 120),Z5696,(R (R u104 Z2079 104) u120 120),(R (R u104 Z2079 104) u120 120)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6562 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4548,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1279 121),(R (R Z5146 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u104 Z2482 104),Z5878,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3422,(R Z6760 u44 44),Z3422,Z3422⟩⟩,⟨⟨(R Z519 u27 27),(R (R (R Z4762 u20 20) u76 76) u84 84),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u1 Z1672 1),(R Z5264 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u56 Z2677 56),Z6110,(R u56 Z2677 56),(R u56 Z2677 56)⟩,⟨Z3644,(R Z6920 u85 85),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4920 u20 20) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u104 Z1855 104),(R Z5517 u117 117),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u57 Z2938 57),(R Z6333 u44 44),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3863,(R Z7154 u44 44),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4186 u20 20) u84 84),(R (R Z7633 u28 28) u85 85),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z5072 u20 20) u84 84),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2202,(R (R Z5755 u106 106) u107 107),Z2202,Z2202⟩,⟨(R u126 Z3209 126),Z6632,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4614 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 Z1427 91),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u57 Z2518 57),Z5972,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3458,(R (R Z6825 u44 44) u85 85),Z3458,Z3458⟩⟩,⟨⟨Z625,(R (R Z4798 u76 76) u90 90),Z625,Z625⟩,⟨Z1723,(R Z5299 u117 117),Z1723,Z1723⟩,⟨Z2738,(R Z6154 u44 44),Z2738,Z2738⟩,⟨Z3708,(R Z6982 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z788,(R (R Z4944 u90 90) u109 109),Z788,Z788⟩,⟨Z1888,(R Z5559 u109 109),Z1888,Z1888⟩,⟨(R u121 Z2955 121),Z6394,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z3885,Z7199,Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4030 u76 76),(R Z7274 u44 44),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R Z4993 u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1962 104),(R (R Z5608 u106 106) u107 107),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u57 Z3032 57),(R (R Z6480 u44 44) u85 85),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4294 u90 90),(R (R Z7750 u28 28) u44 44),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5109 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2321,(R (R Z5795 u107 107) u109 109),Z2321,Z2321⟩,⟨(R u126 Z3303 126),Z6705,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4716 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u126 Z1546 126),(R (R Z5192 u20 20) u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2613,Z6024,Z2613,Z2613⟩,⟨Z3546,(R Z6878 u44 44),Z3546,Z3546⟩⟩,⟨⟨Z683,(R (R Z4869 u76 76) u107 107),Z683,Z683⟩,⟨Z1779,(R Z5368 u90 90),Z1779,Z1779⟩,⟨Z2825,Z6212,Z2825,Z2825⟩,⟨Z3760,(R Z7064 u44 44),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4119,(R Z7440 u44 44),(R u65 Z33 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5021 u107 107) u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z5661,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3117,Z6521,Z3117,Z3117⟩⟩,⟨⟨Z295,Z4418,(R Z7828 u44 44),Z295⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5128 u20 20) u84 84) u106 106),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2449 u107 107) u109 109),Z5838,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3357,(R Z6744 u44 44),Z3357,Z3357⟩⟩,⟨⟨Z459,(R Z4749 u76 76),Z459,Z459⟩,⟨Z1649,Z5234,Z1649,Z1649⟩,⟨Z2658,Z6076,Z2658,Z2658⟩,⟨Z3611,Z6898,Z3611,Z3611⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z4904 u20 20) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1839 u40 40) u44 44),(R (R Z5392 u90 90) u109 109),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R Z2877 u117 117),Z6284,(R Z2877 u117 117),(R Z2877 u117 117)⟩,⟨Z3826,(R Z7129 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4154 u20 20) u84 84) u107 107),(R Z7512 u28 28),(R u65 Z65 65)⟩,⟨Z1046,(R (R (R Z5057 u20 20) u84 84) u90 90),Z1046,Z1046⟩,⟨Z2083,(R Z5715 u106 106),Z2083,Z2083⟩,⟨(R u126 Z3197 126),(R Z6576 u95 95),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4559 u106 106) u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1312 u28 28),(R (R (R Z5150 u20 20) u84 84) u106 106),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u104 Z2488 104),Z5910,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3428,Z6773,Z3428,Z3428⟩⟩,⟨⟨Z548,(R (R (R Z4767 u20 20) u76 76) u84 84),Z548,Z548⟩,⟨(R u65 Z1689 65),(R (R Z5273 u106 106) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2695,Z6118,Z2695,Z2695⟩,⟨Z3651,(R Z6942 u44 44),Z3651,Z3651⟩⟩,⟨⟨Z762,Z4926,Z762,Z762⟩,⟨Z1859,(R Z5532 u106 106),Z1859,Z1859⟩,⟨(R u57 Z2942 57),Z6342,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3873,(R Z7169 u44 44),Z3873,Z3873⟩⟩⟩,⟨⟨⟨Z141,Z4203,(R (R Z7669 u44 44) u85 85),Z141⟩,⟨Z1114,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1114,Z1114⟩,⟨Z2208,(R (R (R Z5764 u106 106) u109 109) u117 117),Z2208,Z2208⟩,⟨Z3229,Z6644,Z3229,Z3229⟩⟩,⟨⟨(R u7 Z342 7),(R Z4627 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1459,(R (R (R (R Z5168 u20 20) u84 84) u109 109) u117 117),Z1459,Z1459⟩,⟨(R u121 Z2547 121),(R Z5984 u85 85),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3472,Z6837,Z3472,Z3472⟩⟩,⟨⟨Z646,(R (R Z4829 u76 76) u107 107),Z646,Z646⟩,⟨Z1735,(R (R Z5332 u90 90) u109 109),Z1735,Z1735⟩,⟨Z2744,Z6164,Z2744,Z2744⟩,⟨Z3715,(R Z6993 u28 28),Z3715,Z3715⟩⟩,⟨⟨Z800,(R (R Z4948 u90 90) u117 117),Z800,Z800⟩,⟨Z1897,(R Z5564 u109 109),Z1897,Z1897⟩,⟨(R u121 Z2960 121),(R Z6416 u95 95),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z3974 u76 76),(R Z7211 u44 44),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4051 u20 20) u84 84),(R Z7297 u28 28),(R u65 Z21 65)⟩,⟨(R Z859 u85 85),(R Z5004 u109 109),(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1977,(R Z5625 u109 109),Z1977,Z1977⟩,⟨(R u121 Z3055 121),(R Z6492 u85 85),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z262,(R Z4311 u90 90),(R (R Z7764 u28 28) u44 44),Z262⟩,⟨(R u7 Z1148 7),(R (R Z5115 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2401,(R Z5805 u107 107),Z2401,Z2401⟩,⟨Z3321,Z6713,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z422 65),(R Z4734 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1574 u27 27),(R (R Z5199 u90 90) u107 107),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨Z2629,Z6031,Z2629,Z2629⟩,⟨Z3564,Z6885,Z3564,Z3564⟩⟩,⟨⟨Z689,(R (R Z4877 u76 76) u109 109),Z689,Z689⟩,⟨Z1791,(R (R (R Z5374 u90 90) u106 106) u109 109),Z1791,Z1791⟩,⟨(R u56 Z2830 56),Z6228,(R u56 Z2830 56),(R u56 Z2830 56)⟩,⟨Z3776,Z7074,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4126 u20 20) u84 84) u90 90),(R Z7452 u28 28),(R u1 Z37 1)⟩,⟨(R (R Z941 u20 20) u27 27),(R Z5027 u107 107),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u71 Z2023 71),(R Z5674 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3121,Z6532,Z3121,Z3121⟩⟩,⟨⟨(R u7 Z304 7),(R Z4435 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5132 u20 20) u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2453 u107 107) u109 109),Z5846,(R (R Z2453 u107 107) u109 109),(R (R Z2453 u107 107) u109 109)⟩,⟨Z3376,Z6749,Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z4754 u20 20) u76 76) u84 84),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R Z1654 u95 95),Z5245,(R Z1654 u95 95),(R Z1654 u95 95)⟩,⟨Z2663,Z6092,Z2663,Z2663⟩,⟨Z3617,Z6904,Z3617,Z3617⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4909 u20 20) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1847,(R Z5403 u90 90),Z1847,Z1847⟩,⟨(R u56 Z2891 56),Z6300,(R u56 Z2891 56),(R u56 Z2891 56)⟩,⟨Z3830,(R Z7134 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4166 u20 20) u84 84),(R Z7542 u44 44),(R u65 Z69 65)⟩,⟨Z1077,(R (R (R Z5063 u20 20) u84 84) u106 106),Z1077,Z1077⟩,⟨(R u57 Z2100 57),(R Z5725 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3201 126),(R Z6594 u95 95),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4583 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1375 91),(R (R (R Z5155 u20 20) u84 84) u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u104 Z2495 104),Z5950,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3445,Z6786,Z3445,Z3445⟩⟩,⟨⟨Z599,(R (R Z4780 u76 76) u117 117),Z599,Z599⟩,⟨(R u65 Z1698 65),(R (R Z5281 u107 107) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6127,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3663,(R (R Z6972 u28 28) u85 85),Z3663,Z3663⟩⟩,⟨⟨Z774,Z4931,Z774,Z774⟩,⟨(R u104 Z1863 104),(R (R Z5542 u106 106) u107 107),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u57 Z2946 57),Z6360,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3877,Z7188,Z3877,Z3877⟩⟩⟩,⟨⟨⟨Z163,Z4245,(R (R Z7693 u28 28) u44 44),Z163⟩,⟨Z1121,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1121,Z1121⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5774 u106 106),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R Z3233 u64 64),(R Z6660 u44 44),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4643 u109 109),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R Z1470 u30 30),(R (R Z5173 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2579,(R Z5992 u28 28),Z2579,Z2579⟩,⟨Z3501,(R Z6842 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4841 u76 76) u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1754,(R (R Z5342 u90 90) u106 106),Z1754,Z1754⟩,⟨(R u62 Z2777 62),Z6176,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3722,Z7038,Z3722,Z3722⟩⟩,⟨⟨(R Z807 u76 76),Z4968,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1922 u109 109) u117 117),Z5575,(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u121 Z2964 121),(R Z6434 u44 44),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨(R (R (R Z3980 u20 20) u76 76) u84 84),Z7224,(R (R (R Z3980 u20 20) u76 76) u84 84),(R (R (R Z3980 u20 20) u76 76) u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z3999 u76 76),(R (R Z7253 u28 28) u44 44),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z4979,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5586,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6448,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z190 u84 84),(R Z4271 u90 90),Z7716,(R Z190 u84 84)⟩,⟨(R Z1127 u85 85),(R (R (R Z5087 u20 20) u84 84) u90 90),(R Z1127 u85 85),(R Z1127 u85 85)⟩,⟨Z2306,(R (R Z5784 u106 106) u117 117),Z2306,Z2306⟩,⟨(R Z3260 u95 95),(R Z6690 u44 44),(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4659 u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1498 u85 85),(R (R Z5181 u20 20) u84 84),(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2590,Z6004,Z2590,Z2590⟩,⟨Z3521,(R (R Z6852 u44 44) u95 95),Z3521,Z3521⟩⟩,⟨⟨Z663,(R (R Z4861 u76 76) u106 106),Z663,Z663⟩,⟨(R Z1763 u106 106),(R (R Z5354 u90 90) u107 107),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u62 (R u56 Z2787 56) 62),Z6192,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,⟨Z3739,Z7045,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4082 u106 106),(R Z7355 u28 28),(R u65 Z26 65)⟩,⟨Z897,(R (R Z5012 u106 106) u107 107),Z897,Z897⟩,⟨(R u7 Z1996 7),Z5633,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6500 u95 95),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z270,(R Z4391 u109 109),(R Z7773 u95 95),Z270⟩,⟨(R (R Z1177 u85 85) u95 95),(R (R Z5120 u20 20) u84 84),(R (R Z1177 u85 85) u95 95),(R (R Z1177 u85 85) u95 95)⟩,⟨Z2415,(R Z5823 u109 109),Z2415,Z2415⟩,⟨Z3335,Z6729,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4741 u76 76) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1614,(R Z5207 u90 90),Z1614,Z1614⟩,⟨Z2646,Z6048,Z2646,Z2646⟩,⟨Z3589,Z6890,Z3589,Z3589⟩⟩,⟨⟨Z701,(R Z4884 u76 76),Z701,Z701⟩,⟨(R Z1816 u107 107),(R (R Z5381 u90 90) u106 106),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2868,(R Z6248 u85 85),Z2868,Z2868⟩,⟨Z3801,Z7100,Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4136 u20 20) u84 84),(R Z7470 u44 44),(R u1 Z42 1)⟩,⟨(R u91 Z961 91),(R Z5035 u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u104 Z2071 104),(R Z5685 u109 109),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z6555 u28 28) u44 44),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4523 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R (R Z5140 u20 20) u84 84) u109 109),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z5868,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,⟨Z3386,Z6756,Z3386,Z3386⟩⟩,⟨⟨(R Z514 u27 27),(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1659,(R Z5254 u117 117),Z1659,Z1659⟩,⟨Z2668,Z6104,Z2668,Z2668⟩,⟨Z3632,(R Z6913 u44 44),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4915 u20 20) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1852,(R (R Z5414 u90 90) u117 117),Z1852,Z1852⟩,⟨(R u57 Z2933 57),Z6320,(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z3860,(R Z7148 u44 44),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4176 u20 20) u84 84) u117 117),(R Z7614 u44 44),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1092,(R (R Z5068 u20 20) u84 84),Z1092,Z1092⟩,⟨(R Z2161 u46 46),(R Z5743 u117 117),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3206 126),Z6620,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4595 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R u91 Z1390 91) u95 95),(R (R (R Z5160 u20 20) u84 84) u107 107),(R (R u91 Z1390 91) u95 95),(R (R u91 Z1390 91) u95 95)⟩,⟨Z2507,Z5964,Z2507,Z2507⟩,⟨Z3452,(R Z6802 u44 44),Z3452,Z3452⟩⟩,⟨⟨Z620,(R (R Z4794 u76 76) u90 90),Z620,Z620⟩,⟨Z1706,(R (R Z5288 u109 109) u117 117),Z1706,Z1706⟩,⟨Z2729,Z6138,Z2729,Z2729⟩,⟨Z3675,(R Z6979 u85 85),Z3675,Z3675⟩⟩,⟨⟨Z782,(R Z4939 u90 90),Z782,Z782⟩,⟨Z1876,(R (R Z5551 u107 107) u109 109),Z1876,Z1876⟩,⟨(R u121 Z2951 121),Z6380,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3882,Z7194,Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4014 u76 76) u107 107),(R Z7268 u44 44),(R u1 Z14 1)⟩,⟨(R u1 Z828 1),Z4986,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 Z1954 104),Z5603,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3021 57),(R Z6464 u85 85),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4279 u90 90) u107 107),(R Z7745 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5105 u20 20) u84 84) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2318 u46 46),(R (R Z5791 u107 107) u109 109),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u126 Z3293 126),(R Z6700 u44 44),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4679 u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1536 126),(R (R Z5186 u20 20) u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2610,Z6017,Z2610,Z2610⟩,⟨Z3531,Z6861,Z3531,Z3531⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4866 u76 76) u106 106),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1770,(R (R Z5364 u90 90) u107 107),Z1770,Z1770⟩,⟨(R u126 Z2815 126),Z6202,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3757,Z7051,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4107 u117 117),Z7415,(R u65 Z30 65)⟩,⟨(R Z913 u84 84),(R (R Z5017 u106 106) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z5649 u117 117),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3106,(R Z6518 u44 44),Z3106,Z3106⟩⟩,⟨⟨Z292,(R Z4408 u117 117),(R Z7813 u44 44),Z292⟩,⟨Z1210,(R (R Z5125 u20 20) u84 84),Z1210,Z1210⟩,⟨Z2435,(R Z5831 u109 109),Z2435,Z2435⟩,⟨Z3352,(R Z6738 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z452,(R Z4745 u76 76),Z452,Z452⟩,⟨Z1643,(R Z5227 u109 109),Z1643,Z1643⟩,⟨Z2655,(R Z6062 u28 28),Z2655,Z2655⟩,⟨Z3596,Z6894,Z3596,Z3596⟩⟩,⟨⟨Z705,(R Z4893 u76 76),Z705,Z705⟩,⟨Z1822,(R (R Z5388 u90 90) u107 107),Z1822,Z1822⟩,⟨(R (R Z2874 u117 117) u120 120),Z6264,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨Z3808,Z7121,Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4150 u20 20) u84 84) u106 106),(R (R Z7502 u28 28) u85 85),(R u65 Z62 65)⟩,⟨Z1038,(R Z5047 u117 117),Z1038,Z1038⟩,⟨(R (R u104 Z2080 104) u120 120),(R Z5711 u106 106),(R (R u104 Z2080 104) u120 120),(R (R u104 Z2080 104) u120 120)⟩,⟨(R u62 Z3181 62),(R Z6565 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u71 Z320 71),Z4551,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1280 121),(R (R Z5147 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2484,Z5898,Z2484,Z2484⟩,⟨Z3424,Z6761,Z3424,Z3424⟩⟩,⟨⟨(R u91 Z531 91),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u1 Z1677 1),Z5266,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u56 Z2678 56),Z6111,(R u56 Z2678 56),(R u56 Z2678 56)⟩,⟨Z3645,(R Z6922 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z749 71),(R Z4921 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 Z1856 104),Z5519,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u57 Z2939 57),(R Z6334 u44 44),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3864,Z7155,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4187 u20 20) u84 84),(R (R Z7639 u44 44) u85 85),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1101 u30 30),(R (R (R Z5074 u20 20) u84 84) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2204,(R (R Z5756 u106 106) u107 107),Z2204,Z2204⟩,⟨(R u126 Z3210 126),(R Z6638 u44 44),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4618 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5165 u20 20) u84 84) u109 109),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2535 121),Z5974,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3469,(R Z6827 u85 85),Z3469,Z3469⟩⟩,⟨⟨Z626,(R (R Z4822 u76 76) u117 117),Z626,Z626⟩,⟨Z1724,(R Z5308 u117 117),Z1724,Z1724⟩,⟨Z2740,(R Z6155 u44 44),Z2740,Z2740⟩,⟨Z3710,Z6984,Z3710,Z3710⟩⟩,⟨⟨Z794,(R Z4945 u90 90),Z794,Z794⟩,⟨Z1893,(R Z5560 u109 109),Z1893,Z1893⟩,⟨(R u121 Z2956 121),Z6400,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z3886,Z7200,Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4042 u76 76),(R Z7287 u44 44),(R u1 Z18 1)⟩,⟨(R u65 Z847 65),(R Z4994 u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u104 Z1963 104),(R (R Z5609 u106 106) u109 109),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 Z3045 121),(R Z6484 u85 85),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4306 u90 90),(R Z7751 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5111 u20 20) u84 84) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u126 Z2388 126),(R Z5796 u107 107),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨(R u126 Z3306 126),Z6708,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4720 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1555,(R Z5196 u90 90),Z1555,Z1555⟩,⟨Z2619,Z6028,Z2619,Z2619⟩,⟨Z3548,(R Z6879 u44 44),Z3548,Z3548⟩⟩,⟨⟨Z684,(R (R Z4870 u76 76) u107 107),Z684,Z684⟩,⟨Z1787,(R (R Z5369 u90 90) u117 117),Z1787,Z1787⟩,⟨(R u56 Z2826 56),(R Z6218 u44 44),(R u56 Z2826 56),(R u56 Z2826 56)⟩,⟨Z3762,Z7065,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4122 u20 20) u84 84),(R Z7445 u28 28),(R u65 Z34 65)⟩,⟨Z917,(R Z5023 u107 107),Z917,Z917⟩,⟨(R u71 Z2019 71),(R (R Z5664 u106 106) u109 109),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3118,Z6524,Z3118,Z3118⟩⟩,⟨⟨Z296,Z4420,Z7832,Z296⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5129 u20 20) u84 84) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2450 u107 107) u109 109),(R Z5839 u117 117),(R (R Z2450 u107 107) u109 109),(R (R Z2450 u107 107) u109 109)⟩,⟨Z3372,Z6745,Z3372,Z3372⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4750 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1650,Z5236,Z1650,Z1650⟩,⟨Z2660,Z6080,Z2660,Z2660⟩,⟨Z3613,Z6899,Z3613,Z3613⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4905 u20 20) u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R (R Z5393 u90 90) u109 109) u117 117),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u56 Z2879 56),Z6292,(R u56 Z2879 56),(R u56 Z2879 56)⟩,⟨Z3827,(R Z7130 u28 28),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4156 u20 20) u84 84) u107 107),Z7514,(R u65 Z66 65)⟩,⟨Z1047,(R (R Z5059 u20 20) u84 84),Z1047,Z1047⟩,⟨(R u57 Z2086 57),(R Z5716 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3198 126),(R Z6580 u95 95),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4570 u106 106),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5151 u20 20) u84 84) u106 106),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u104 Z2489 104),(R Z5915 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3430,Z6780,Z3430,Z3430⟩⟩,⟨⟨Z551,(R (R Z4768 u76 76) u90 90),Z551,Z551⟩,⟨(R u65 Z1692 65),(R Z5275 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2700,Z6120,Z2700,Z2700⟩,⟨Z3653,(R Z6949 u28 28),Z3653,Z3653⟩⟩,⟨⟨Z770,(R Z4927 u106 106),Z770,Z770⟩,⟨Z1860,(R Z5533 u107 107),Z1860,Z1860⟩,⟨(R u57 Z2943 57),Z6348,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3874,Z7173,Z3874,Z3874⟩⟩⟩,⟨⟨⟨Z156,(R Z4218 u107 107),(R (R Z7683 u44 44) u85 85),Z156⟩,⟨Z1115,(R (R (R (R Z5078 u20 20) u84 84) u90 90) u106 106),Z1115,Z1115⟩,⟨(R Z2210 u44 44),(R (R Z5766 u106 106) u109 109),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3230,Z6646,Z3230,Z3230⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4633 u109 109) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1461,(R (R (R Z5170 u20 20) u84 84) u109 109),Z1461,Z1461⟩,⟨(R Z2556 u117 117),Z5988,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3489,(R (R Z6839 u28 28) u95 95),Z3489,Z3489⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4830 u76 76) u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1741,(R Z5335 u90 90),Z1741,Z1741⟩,⟨Z2745,Z6168,Z2745,Z2745⟩,⟨Z3716,(R Z6994 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z804,(R Z4950 u90 90),Z804,Z804⟩,⟨(R Z1919 u109 109),(R Z5565 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2961 121),Z6420,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z3975 u76 76),Z7212,(R Z3975 u76 76),(R Z3975 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4058 u90 90),(R Z7298 u95 95),(R u65 Z22 65)⟩,⟨Z864,Z5006,Z864,Z864⟩,⟨(R u7 Z1990 7),(R Z5626 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 (R u91 Z3057 91) 121),(R Z6493 u28 28),(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨Z265,Z4371,(R (R Z7765 u28 28) u44 44),Z265⟩,⟨(R u7 Z1149 7),(R (R Z5116 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2402,(R Z5806 u107 107),Z2402,Z2402⟩,⟨Z3322,Z6714,Z3322,Z3322⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4735 u76 76) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1577,(R (R Z5200 u90 90) u109 109),Z1577,Z1577⟩,⟨Z2632,Z6032,Z2632,Z2632⟩,⟨Z3566,Z6886,Z3566,Z3566⟩⟩,⟨⟨Z690,(R (R (R Z4879 u76 76) u109 109) u117 117),Z690,Z690⟩,⟨Z1797,(R (R Z5376 u90 90) u106 106),Z1797,Z1797⟩,⟨(R u56 Z2833 56),Z6232,(R u56 Z2833 56),(R u56 Z2833 56)⟩,⟨Z3778,Z7075,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z4127 u20 20) u84 84) u90 90),(R (R Z7457 u44 44) u95 95),(R u1 Z38 1)⟩,⟨(R (R Z942 u20 20) u27 27),(R Z5029 u109 109),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R u104 Z2057 104),(R (R Z5676 u107 107) u117 117),(R u104 Z2057 104),(R u104 Z2057 104)⟩,⟨Z3123,(R (R Z6536 u28 28) u95 95),Z3123,Z3123⟩⟩,⟨⟨(R u7 Z305 7),(R Z4439 u109 109),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1235,(R (R (R Z5134 u20 20) u84 84) u117 117),Z1235,Z1235⟩,⟨Z2454,Z5856,Z2454,Z2454⟩,⟨Z3378,Z6750,Z3378,Z3378⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z4755 u20 20) u76 76) u84 84),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R Z1655 u95 95),Z5246,(R Z1655 u95 95),(R Z1655 u95 95)⟩,⟨Z2664,Z6094,Z2664,Z2664⟩,⟨Z3618,(R Z6905 u85 85),Z3618,Z3618⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4910 u20 20) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1848,(R Z5406 u90 90),Z1848,Z1848⟩,⟨(R (R u56 (R Z2899 u40 40) 56) u64 64),(R Z6304 u85 85),(R (R u56 (R Z2899 u40 40) 56) u64 64),(R (R u56 (R Z2899 u40 40) 56) u64 64)⟩,⟨Z3833,(R Z7136 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4170 u20 20) u84 84),(R Z7548 u44 44),(R u65 Z70 65)⟩,⟨Z1079,(R (R (R Z5064 u20 20) u84 84) u107 107),Z1079,Z1079⟩,⟨(R u57 Z2102 57),(R Z5726 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3202 126),(R Z6596 u95 95),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4586 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1376 91),(R (R (R Z5156 u20 20) u84 84) u106 106),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u104 Z2497 104),Z5956,(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3446,(R Z6789 u44 44),Z3446,Z3446⟩⟩,⟨⟨Z605,(R Z4782 u76 76),Z605,Z605⟩,⟨(R u65 Z1700 65),(R Z5283 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z6130 u28 28),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3665,(R (R Z6973 u85 85) u95 95),Z3665,Z3665⟩⟩,⟨⟨Z776,Z4932,Z776,Z776⟩,⟨Z1864,(R (R Z5543 u106 106) u109 109),Z1864,Z1864⟩,⟨(R u57 Z2947 57),(R Z6362 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3878,Z7189,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4248,(R Z7695 u28 28),(R Z164 u20 20)⟩,⟨(R Z1123 u85 85),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z1123 u85 85),(R Z1123 u85 85)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R Z5775 u106 106) u117 117),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R Z3234 u64 64),Z6661,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4644 u109 109),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1471 u30 30),(R (R (R Z5174 u20 20) u84 84) u117 117),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2581,(R Z5996 u95 95),Z2581,Z2581⟩,⟨Z3503,(R (R Z6844 u28 28) u44 44),Z3503,Z3503⟩⟩,⟨⟨Z652,(R Z4843 u76 76),Z652,Z652⟩,⟨Z1757,(R (R Z5344 u90 90) u109 109),Z1757,Z1757⟩,⟨(R u62 Z2780 62),Z6178,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3733,Z7039,Z3733,Z3733⟩⟩,⟨⟨(R Z809 u76 76),(R Z4970 u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5577 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6436 u44 44),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z3983 u76 76),Z7240,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4002 u76 76),(R Z7255 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R Z4981 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1951 104),(R Z5590 u109 109),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6452 u85 85),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z4274 u90 90) u106 106),(R Z7728 u44 44),(R (R Z191 u76 76) u84 84)⟩,⟨Z1128,(R (R Z5102 u20 20) u84 84),Z1128,Z1128⟩,⟨Z2310,(R (R Z5785 u106 106) u117 117),Z2310,Z2310⟩,⟨(R Z3261 u95 95),(R Z6692 u44 44),(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4667,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1499 u85 85) u95 95),(R (R Z5182 u20 20) u84 84),(R (R Z1499 u85 85) u95 95),(R (R Z1499 u85 85) u95 95)⟩,⟨Z2602,Z6008,Z2602,Z2602⟩,⟨Z3522,(R Z6854 u95 95),Z3522,Z3522⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z4862 u76 76) u106 106),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1764 u106 106),(R (R Z5355 u90 90) u109 109),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u62 Z2789 62),(R Z6194 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3741,Z7046,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4083 u106 106),(R Z7393 u44 44),(R u65 Z27 65)⟩,⟨Z909,(R (R Z5013 u106 106) u109 109),Z909,Z909⟩,⟨(R u7 Z1997 7),Z5638,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6502,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z287,(R Z4392 u109 109),(R (R Z7778 u44 44) u95 95),Z287⟩,⟨Z1182,(R (R Z5121 u20 20) u84 84),Z1182,Z1182⟩,⟨Z2425,(R (R Z5824 u109 109) u117 117),Z2425,Z2425⟩,⟨Z3337,Z6731,Z3337,Z3337⟩⟩,⟨⟨Z436,(R (R Z4742 u76 76) u107 107),Z436,Z436⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5222,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2649,Z6052,Z2649,Z2649⟩,⟨Z3591,(R Z6891 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z702,(R Z4888 u76 76),Z702,Z702⟩,⟨(R Z1817 u107 107),(R (R (R Z5382 u90 90) u107 107) u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2869,Z6252,Z2869,Z2869⟩,⟨Z3803,(R Z7103 u44 44),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4138 u20 20) u84 84),(R Z7483 u44 44),(R u1 Z43 1)⟩,⟨(R Z966 u84 84),Z5037,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R u104 Z2077 104) u120 120),(R Z5686 u109 109),(R (R u104 Z2077 104) u120 120),(R (R u104 Z2077 104) u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R (R Z6556 u28 28) u44 44),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4539 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R (R Z5142 u20 20) u84 84),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R Z5871 u117 117),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3388,Z6757,Z3388,Z3388⟩⟩,⟨⟨Z515,(R (R (R (R Z4760 u20 20) u76 76) u84 84) u109 109),Z515,Z515⟩,⟨(R u1 Z1663 1),(R Z5260 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u56 Z2671 56),Z6106,(R u56 Z2671 56),(R u56 Z2671 56)⟩,⟨Z3633,Z6914,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1853,(R Z5512 u107 107),Z1853,Z1853⟩,⟨(R u57 Z2935 57),Z6324,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z3861,Z7149,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4182 u20 20) u84 84),(R Z7627 u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1095,(R (R (R Z5069 u20 20) u84 84) u117 117),Z1095,Z1095⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5748 u117 117),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3207 126),Z6622,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z334,(R Z4598 u107 107),Z334,Z334⟩,⟨(R (R u91 Z1392 91) u95 95),(R (R (R (R Z5161 u20 20) u84 84) u107 107) u117 117),(R (R u91 Z1392 91) u95 95),(R (R u91 Z1392 91) u95 95)⟩,⟨(R u57 Z2509 57),Z5968,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3454,Z6804,Z3454,Z3454⟩⟩,⟨⟨Z621,(R (R (R Z4795 u76 76) u90 90) u117 117),Z621,Z621⟩,⟨Z1712,(R Z5290 u109 109),Z1712,Z1712⟩,⟨Z2731,Z6144,Z2731,Z2731⟩,⟨Z3677,(R Z6980 u85 85),Z3677,Z3677⟩⟩,⟨⟨Z783,(R Z4940 u90 90),Z783,Z783⟩,⟨Z1879,(R Z5557 u107 107),Z1879,Z1879⟩,⟨(R u121 Z2953 121),(R Z6386 u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z3883,Z7195,Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4019 u76 76) u109 109),Z7269,(R u1 Z15 1)⟩,⟨(R u1 Z830 1),(R Z4987 u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1957,(R Z5604 u117 117),Z1957,Z1957⟩,⟨(R u57 Z3029 57),(R Z6468 u85 85),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4283 u90 90) u109 109),(R Z7747 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5107 u20 20) u84 84) u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2319 u46 46),(R (R (R Z5792 u107 107) u109 109) u117 117),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u126 Z3294 126),Z6702,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4691,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1541 126),(R (R (R Z5188 u20 20) u84 84) u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2611,Z6020,Z2611,Z2611⟩,⟨Z3534,(R Z6865 u44 44),Z3534,Z3534⟩⟩,⟨⟨Z679,(R (R Z4867 u76 76) u106 106),Z679,Z679⟩,⟨Z1771,(R (R Z5365 u90 90) u109 109),Z1771,Z1771⟩,⟨(R u126 Z2816 126),Z6204,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3758,(R Z7058 u28 28),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4115,(R Z7419 u44 44),(R u65 Z31 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5019 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z5654 u107 107),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3107,(R Z6519 u44 44),Z3107,Z3107⟩⟩,⟨⟨Z293,Z4413,(R Z7819 u44 44),Z293⟩,⟨Z1222,(R (R Z5126 u20 20) u84 84),Z1222,Z1222⟩,⟨Z2437,(R (R Z5833 u109 109) u117 117),Z2437,Z2437⟩,⟨Z3353,Z6740,Z3353,Z3353⟩⟩,⟨⟨Z453,(R Z4746 u76 76),Z453,Z453⟩,⟨Z1644,(R Z5231 u117 117),Z1644,Z1644⟩,⟨Z2656,(R Z6068 u95 95),Z2656,Z2656⟩,⟨Z3609,Z6895,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4894 u76 76) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1828,(R (R Z5389 u90 90) u107 107),Z1828,Z1828⟩,⟨(R (R Z2875 u117 117) u120 120),Z6268,(R (R Z2875 u117 117) u120 120),(R (R Z2875 u117 117) u120 120)⟩,⟨Z3809,(R Z7124 u44 44),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4151 u20 20) u84 84) u106 106),(R (R Z7508 u44 44) u85 85),(R u65 Z63 65)⟩,⟨Z1041,(R Z5053 u117 117),Z1041,Z1041⟩,⟨(R (R u104 Z2081 104) u120 120),(R Z5712 u106 106),(R (R u104 Z2081 104) u120 120),(R (R u104 Z2081 104) u120 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R Z6568 u28 28),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4554 u106 106) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R (R (R Z5148 u20 20) u84 84) u106 106) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u104 Z2485 104),Z5902,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3425,Z6762,Z3425,Z3425⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u1 Z1678 1),(R (R Z5268 u106 106) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u56 Z2683 56),Z6112,(R u56 Z2683 56),(R u56 Z2683 56)⟩,⟨Z3647,(R Z6928 u44 44),Z3647,Z3647⟩⟩,⟨⟨(R Z754 u95 95),Z4923,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u104 Z1857 104),Z5520,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u57 Z2940 57),Z6337,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3866,(R Z7167 u44 44),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4191 u90 90),(R Z7641 u85 85),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1102 u30 30),(R (R (R Z5075 u20 20) u84 84) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2206,(R (R Z5759 u106 106) u107 107),Z2206,Z2206⟩,⟨Z3211,(R Z6640 u44 44),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z339 7),(R Z4619 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1447,(R (R (R Z5166 u20 20) u84 84) u109 109),Z1447,Z1447⟩,⟨(R u121 Z2541 121),Z5976,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3470,(R Z6829 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z628,(R Z4825 u76 76),Z628,Z628⟩,⟨Z1726,(R Z5309 u117 117),Z1726,Z1726⟩,⟨Z2741,Z6160,Z2741,Z2741⟩,⟨Z3712,(R Z6988 u44 44),Z3712,Z3712⟩⟩,⟨⟨Z798,(R Z4946 u90 90),Z798,Z798⟩,⟨Z1894,(R Z5561 u109 109),Z1894,Z1894⟩,⟨(R u121 Z2957 121),(R Z6404 u85 85),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z3895 u76 76),(R Z7205 u28 28),(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4043 u76 76),(R Z7288 u44 44),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z4996,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u104 Z1966 104),(R (R Z5613 u106 106) u117 117),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z3046 121),(R Z6486 u85 85),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4307 u90 90),(R Z7753 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5113 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u126 Z2390 126),(R (R Z5798 u107 107) u117 117),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3318,Z6710,Z3318,Z3318⟩⟩,⟨⟨(R u65 Z418 65),Z4730,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1557,(R Z5197 u90 90),Z1557,Z1557⟩,⟨Z2620,Z6029,Z2620,Z2620⟩,⟨Z3550,Z6881,Z3550,Z3550⟩⟩,⟨⟨Z686,(R (R Z4875 u76 76) u107 107),Z686,Z686⟩,⟨Z1788,(R Z5371 u90 90),Z1788,Z1788⟩,⟨(R u56 Z2827 56),Z6224,(R u56 Z2827 56),(R u56 Z2827 56)⟩,⟨Z3763,Z7071,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4123 u20 20) u84 84),(R Z7446 u28 28),Z35⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5024 u107 107),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u71 Z2021 71),(R Z5666 u106 106),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3119,Z6526,Z3119,Z3119⟩⟩,⟨⟨Z297,(R Z4431 u106 106),(R Z7849 u44 44),Z297⟩,⟨(R Z1232 u120 120),(R (R (R Z5130 u20 20) u84 84) u109 109),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2451 u109 109),Z5842,(R Z2451 u109 109),(R Z2451 u109 109)⟩,⟨Z3373,Z6746,Z3373,Z3373⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R (R Z4751 u20 20) u76 76) u84 84),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1652,(R Z5239 u109 109),Z1652,Z1652⟩,⟨Z2661,(R Z6086 u44 44),Z2661,Z2661⟩,⟨Z3615,Z6900,Z3615,Z3615⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4907 u20 20) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u104 Z1845 104),(R (R Z5395 u90 90) u109 109),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u56 Z2882 56),Z6294,(R u56 Z2882 56),(R u56 Z2882 56)⟩,⟨Z3828,(R Z7131 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4162 u20 20) u84 84),(R Z7518 u44 44),(R u65 Z67 65)⟩,⟨Z1049,(R (R Z5060 u20 20) u84 84),Z1049,Z1049⟩,⟨(R u57 Z2089 57),(R (R Z5717 u107 107) u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3199 126),(R (R Z6588 u44 44) u95 95),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4575 u106 106) u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u91 Z1369 91),(R (R (R Z5152 u20 20) u84 84) u106 106),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u104 Z2491 104),(R Z5918 u95 95),(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3433,(R Z6783 u28 28),Z3433,Z3433⟩⟩,⟨⟨Z557,(R (R Z4774 u76 76) u106 106),Z557,Z557⟩,⟨(R u65 Z1694 65),(R Z5276 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2706,(R Z6124 u85 85),Z2706,Z2706⟩,⟨Z3656,(R Z6955 u44 44),Z3656,Z3656⟩⟩,⟨⟨Z771,(R Z4928 u107 107),Z771,Z771⟩,⟨(R u104 Z1861 104),(R Z5534 u109 109),(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u57 Z2944 57),Z6352,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z3875,(R Z7179 u95 95),Z3875,Z3875⟩⟩⟩,⟨⟨⟨Z159,Z4228,(R Z7689 u28 28),Z159⟩,⟨Z1118,(R (R (R (R Z5079 u20 20) u84 84) u90 90) u107 107),Z1118,Z1118⟩,⟨(R Z2212 u44 44),(R (R Z5770 u106 106) u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3231,Z6652,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4635 u109 109) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1464,(R (R (R Z5171 u20 20) u84 84) u109 109),Z1464,Z1464⟩,⟨Z2560,(R Z5990 u28 28),Z2560,Z2560⟩,⟨Z3498,(R Z6840 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z649 u109 109),(R Z4833 u76 76),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1744,(R (R Z5336 u90 90) u117 117),Z1744,Z1744⟩,⟨Z2772,Z6172,Z2772,Z2772⟩,⟨Z3718,(R Z7018 u44 44),Z3718,Z3718⟩⟩,⟨⟨(R Z805 u76 76),(R Z4951 u90 90),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1920 u117 117),(R Z5568 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2962 121),Z6424,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R (R Z3978 u20 20) u76 76) u84 84),Z7219,(R (R (R Z3978 u20 20) u76 76) u84 84),(R (R (R Z3978 u20 20) u76 76) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4059 u90 90),(R Z7303 u44 44),(R u65 Z23 65)⟩,⟨Z881,Z5007,Z881,Z881⟩,⟨(R u7 Z1992 7),(R (R Z5628 u109 109) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z6494 u28 28),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨Z267,(R Z4383 u106 106),(R Z7766 u28 28),Z267⟩,⟨(R u71 Z1161 71),(R (R (R Z5117 u20 20) u84 84) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2404,(R Z5810 u107 107),Z2404,Z2404⟩,⟨Z3323,(R Z6719 u85 85),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z427 65),(R Z4738 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1578 u27 27),(R Z5203 u90 90),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨Z2634,Z6036,Z2634,Z2634⟩,⟨Z3568,Z6887,Z3568,Z3568⟩⟩,⟨⟨Z695,(R (R Z4881 u76 76) u109 109),Z695,Z695⟩,⟨(R Z1813 u107 107),(R (R Z5377 u90 90) u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u56 Z2834 56),Z6236,(R u56 Z2834 56),(R u56 Z2834 56)⟩,⟨Z3780,(R Z7078 u44 44),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4128 u20 20) u84 84) u90 90),(R Z7459 u95 95),(R u1 Z39 1)⟩,⟨(R Z943 u27 27),(R Z5030 u109 109),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u104 Z2058 104),(R Z5678 u107 107),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨Z3124,(R Z6538 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u7 Z306 7),(R Z4455 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u57 Z1242 57),(R (R Z5136 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R Z5858 u117 117),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64),(R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64)⟩,⟨Z3382,Z6751,Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z4756 u20 20) u76 76) u84 84),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨(R Z1656 u95 95),(R Z5249 u107 107),(R Z1656 u95 95),(R Z1656 u95 95)⟩,⟨Z2665,Z6095,Z2665,Z2665⟩,⟨Z3619,Z6906,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4911 u20 20) u84 84) u106 106),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u104 Z1849 104),(R Z5407 u90 90),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R (R u56 Z2900 56) u64 64),Z6308,(R (R u56 Z2900 56) u64 64),(R (R u56 Z2900 56) u64 64)⟩,⟨Z3854,(R Z7138 u95 95),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4171 u20 20) u84 84),(R Z7562 u44 44),(R u65 Z71 65)⟩,⟨Z1080,(R (R (R Z5065 u20 20) u84 84) u109 109),Z1080,Z1080⟩,⟨(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R Z5728 u109 109) u117 117),(R (R (R Z2131 u106 106) u107 107) u109 109),(R (R (R Z2131 u106 106) u107 107) u109 109)⟩,⟨(R u126 Z3203 126),(R Z6600 u95 95),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4587 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1387 91),(R (R (R (R Z5157 u20 20) u84 84) u107 107) u109 109),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u104 Z2498 104),Z5958,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3447,Z6790,Z3447,Z3447⟩⟩,⟨⟨Z606,(R (R (R Z4791 u76 76) u90 90) u109 109),Z606,Z606⟩,⟨(R u65 Z1701 65),(R Z5285 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6131 u28 28),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3666,(R Z6975 u85 85),Z3666,Z3666⟩⟩,⟨⟨Z777,(R Z4933 u117 117),Z777,Z777⟩,⟨Z1868,(R (R Z5547 u106 106) u117 117),Z1868,Z1868⟩,⟨(R u57 Z2948 57),(R Z6368 u95 95),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3879,Z7191,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4259 u90 90),(R Z7696 u28 28),(R Z166 u20 20)⟩,⟨(R Z1124 u85 85),(R (R (R Z5083 u20 20) u84 84) u90 90),(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z5777 u106 106),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R Z3235 u64 64),Z6664,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4646 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1472 u30 30),(R (R Z5176 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2582,Z5998,Z2582,Z2582⟩,⟨Z3505,(R Z6845 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z653,(R (R Z4849 u76 76) u106 106),Z653,Z653⟩,⟨(R Z1759 u106 106),(R Z5346 u90 90),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u62 Z2781 62),Z6180,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3735,Z7040,Z3735,Z3735⟩⟩,⟨⟨(R Z810 u76 76),(R Z4971 u109 109),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1924,Z5580,Z1924,Z1924⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6440,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z3986 u76 76) u90 90),(R Z7244 u44 44),(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32840 ok32840)
