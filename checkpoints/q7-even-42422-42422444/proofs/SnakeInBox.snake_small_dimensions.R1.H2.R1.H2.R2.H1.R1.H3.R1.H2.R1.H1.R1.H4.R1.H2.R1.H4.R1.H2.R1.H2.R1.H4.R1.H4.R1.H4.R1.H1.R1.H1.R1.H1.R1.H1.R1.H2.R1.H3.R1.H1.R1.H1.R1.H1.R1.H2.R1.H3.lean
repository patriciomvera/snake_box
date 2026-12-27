import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s24813 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 125351439925259) (lf 57349) (lf 57349)) (node (lf 1035927981061849222) (lf 1008906379203444790) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 51132727140427) (lf 747674506507845644) (lf 51132727140427) (lf 51132727140427)) (node (lf 2105581) (lf 1044953874765119568) (lf 2105581) (lf 2105581))) (node (node (lf 112710479126669) (lf 1026906483659030556) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879702695) (lf 1035940071327055948) (lf 11879702695) (lf 11879702695)) (node (lf 53332287348809) (lf 936849887495585812) (lf 53332287348809) (lf 53332287348809)) (lf 3457325)) (node (node (lf 5838921751) (lf 13690830888) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 891789696731021320) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1603345246266892324) (lf 738675003700281370) (lf 1603345246266892324) (lf 1603345246266892324)) (lf 3342703)) (node (node (lf 6375858207) (lf 1116987273641803820) (lf 6375858207) (lf 6375858207)) (node (lf 1153027620231151800) (lf 101166210138120) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 61030076833871) (lf 1044943976207532068) (lf 61030076833871) (lf 61030076833871)) (lf 9060565032))) (node (node (node (lf 1597575) (lf 85767678656540) (lf 1597575) (lf 1597575)) (node (lf 90068884478223274941366282) (lf 9150503897146556252218) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 7453277316283856453644) (lf 5436465223) (lf 5436465223)) (lf 3482023)) (node (node (lf 1433745) (lf 900814488306286632) (lf 1433745) (lf 1433745)) (node (lf 4362477609) (lf 123152416637014) (lf 4362477609) (lf 4362477609)) (node (lf 1818826) (lf 738672804677025814) (lf 1818826) (lf 1818826)) (lf 3359035)) (node (node (lf 5972860937) (lf 16643981352) (lf 5972860937) (lf 5972860937)) (node (lf 105016045559963) (lf 936830091722391560) (lf 105016045559963) (lf 105016045559963)) (node (lf 131407277777095) (lf 792724797103849504) (lf 131407277777095) (lf 131407277777095)) (lf 3187075)) (node (node (lf 6510092321) (lf 12885426228) (lf 6510092321) (lf 6510092321)) (node (lf 1876163) (lf 127555160375304) (lf 1876163) (lf 1876163)) (node (lf 974899) (lf 7969885243834116915238) (lf 974899) (lf 974899)) (lf 105557411659787))) (node (node (node (lf 1155205) (lf 94568469331996) (lf 1155205) (lf 1155205)) (node (lf 11068262641749675245580) (lf 12885606464) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1712209) (lf 828744804740546580) (lf 1712209) (lf 1712209)) (lf 3227927)) (node (node (lf 3288473609) (lf 126450682724392) (lf 3288473609) (lf 3288473609)) (node (lf 12550856883) (lf 15301689444) (lf 12550856883) (lf 12550856883)) (node (lf 53332555735073) (lf 7969732112650693017622) (lf 53332555735073) (lf 53332555735073)) (lf 3227975)) (node (node (lf 12550627475) (lf 7379535393577343860780) (lf 12550627475) (lf 12550627475)) (node (lf 1564735) (lf 999881586956746760) (lf 1564735) (lf 1564735)) (node (lf 136904835915977) (lf 130854232637472) (lf 136904835915977) (lf 136904835915977)) (lf 774704906874748956)) (node (node (lf 8338730055520019054755) (lf 126450683002932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 56630687948871) (lf 999913472794427400) (lf 56630687948871) (lf 56630687948871)) (node (lf 7986798679) (lf 1071957878195994672) (lf 7986798679) (lf 7986798679)) (lf 900825487650652224))) (node (node (node (lf 79791760605864921497911300) (lf 8264979100320919928860) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6936768500368374268044) (lf 109958277021768) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229322158224) (lf 738671705165398036) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3195173)) (node (node (lf 10403111059) (lf 1116994970222805032) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 127554355683364) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6913040483) (lf 936849887629803542) (lf 6913040483) (lf 6913040483)) (lf 3490145)) (node (node (lf 103914386186389) (lf 8265060173910305767468) (lf 103914386186389) (lf 103914386186389)) (node (lf 864796144299262110) (lf 104457765650440) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 7315742797) (lf 1044926384021225508) (lf 7315742797) (lf 7315742797)) (lf 100064618266664)) (node (node (lf 1026915284114751620) (lf 7379562420672666271798) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14027399367) (lf 6272568601973985820684) (lf 14027399367) (lf 14027399367)) (node (lf 136905775325369) (lf 972891881070067792) (lf 136905775325369) (lf 136905775325369)) (lf 112157300195339)))) (node (node (node (node (lf 286739) (lf 15436144742) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 126456051843126) (lf 22542605918217) (lf 22542605918217)) (node (lf 100344827939109294114947084) (lf 972854491231813644) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 17249018081)) (node (node (lf 112711552966797) (lf 8412724189696705167388) (lf 112711552966797) (lf 112711552966797)) (node (lf 12819226795) (lf 1008918473831350348) (lf 12819226795) (lf 12819226795)) (node (lf 5973401673) (lf 7674737328758622568468) (lf 5973401673) (lf 5973401673)) (lf 3211569)) (node (node (lf 86871553228934) (lf 1026943867054456872) (lf 86871553228934) (lf 86871553228934)) (node (lf 136902151184567) (lf 127552744161288) (lf 136902151184567) (lf 136902151184567)) (node (lf 130307766132901) (lf 7674611231267590848538) (lf 130307766132901) (lf 130307766132901)) (lf 3457393)) (node (node (lf 12819095703) (lf 900819985864507444) (lf 12819095703) (lf 12819095703)) (node (lf 5033746499) (lf 999890383049900040) (lf 5033746499) (lf 5033746499)) (node (lf 16040902830) (lf 1044953871812329508) (lf 16040902830) (lf 16040902830)) (lf 1105960))) (node (node (node (lf 1335443) (lf 85769020833820) (lf 1335443) (lf 1335443)) (node (lf 783720904639398026) (lf 123157785346106) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731143) (lf 972878683977744396) (lf 7449731143) (lf 7449731143)) (lf 3227913)) (node (node (lf 1695883) (lf 1026915279751708712) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 15301640278) (lf 106114751766673) (lf 106114751766673)) (node (lf 6510321741) (lf 855766396733489174) (lf 6510321741) (lf 6510321741)) (lf 3211583)) (node (node (lf 1261056276323008520) (lf 918828887084269612) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 102816351084699) (lf 693636807732150280) (lf 102816351084699) (lf 102816351084699)) (node (lf 128108608413863) (lf 127554489204768) (lf 128108608413863) (lf 128108608413863)) (lf 3416479)) (node (node (lf 2886000675) (lf 1026930672914726964) (lf 2886000675) (lf 2886000675)) (node (lf 1646725) (lf 118759604551688) (lf 1646725) (lf 1646725)) (node (lf 111830139851395718072385586) (lf 8191327237512327004198) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 1105972))) (node (node (node (lf 1105927) (lf 1008892084880834588) (lf 1105927) (lf 1105927)) (node (lf 11068532859376786243596) (lf 1026926275271098432) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6510223437) (lf 8191029990041315360788) (lf 6510223437) (lf 6510223437)) (lf 3195163)) (node (node (lf 5436219409) (lf 900819985864507432) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 16643981418) (lf 12550824083) (lf 12550824083)) (node (lf 12986944728738600452128) (lf 7969741119849947774998) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3490121)) (node (node (lf 18143888236557) (lf 864785692227010604) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893667069982) (lf 747682203089190920) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 128108541542600) (lf 127556636950560) (lf 128108541542600) (lf 128108541542600)) (lf 1008892087498440732)) (node (node (lf 55528894275619) (lf 15033172020) (lf 55528894275619) (lf 55528894275619)) (node (lf 927851487757353094) (lf 1071975465952673800) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16712130743) (lf 7969930285327948841008) (lf 16712130743) (lf 16712130743)) (lf 12885426187))) (node (node (node (lf 614411) (lf 864776897476165660) (lf 614411) (lf 614411)) (node (lf 8707709974640019669132) (lf 8486511190180933402696) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1777813) (lf 855765297221861396) (lf 1777813) (lf 1777813)) (lf 3227943)) (node (node (lf 3556941843) (lf 1008911876090232872) (lf 3556941843) (lf 3556941843)) (node (lf 105015777091751) (lf 118759604838488) (lf 105015777091751) (lf 105015777091751)) (node (lf 7181492323) (lf 7969849206241004863510) (lf 7181492323) (lf 7181492323)) (lf 3391845)) (node (node (lf 103364630364308) (lf 1026915279752052780) (lf 103364630364308) (lf 103364630364308)) (node (lf 35738356162593) (lf 122052099178504) (lf 35738356162593) (lf 35738356162593)) (node (lf 892973) (lf 7305703376888051138596) (lf 892973) (lf 892973)) (lf 105562176487464)) (node (node (lf 1368103) (lf 8265042165009354391606) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 7969669056758351577100) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835801273) (lf 127557845844056) (lf 136904835801273) (lf 136904835801273)) (lf 123154362794070)))) (node (node (node (node (lf 1106053) (lf 16644104312) (lf 1106053) (lf 1106053)) (node (lf 1333088032240467976) (lf 8412580091001303466042) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 15906480331) (lf 7969732107153134878732) (lf 15906480331) (lf 15906480331)) (lf 3162371)) (node (node (lf 7527046286980976582794) (lf 125354795368476) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040583343) (lf 9150611993433217990732) (lf 16040583343) (lf 16040583343)) (node (lf 8120967257) (lf 7969930269934786052116) (lf 8120967257) (lf 8120967257)) (lf 3391797)) (node (node (lf 2214780949) (lf 15033172008) (lf 2214780949) (lf 2214780949)) (node (lf 16644513974) (lf 738671705165299720) (lf 16644513974) (lf 16644513974)) (node (lf 1892455) (lf 7969885237237047148570) (lf 1892455) (lf 1892455)) (lf 3252619)) (node (node (lf 53328528793629) (lf 1026920777309929524) (lf 53328528793629) (lf 53328528793629)) (node (lf 1663171) (lf 909820588183601160) (lf 1663171) (lf 1663171)) (node (lf 131407076245678) (lf 7674638259462424887334) (lf 131407076245678) (lf 131407076245678)) (lf 837764092583575563))) (node (node (node (lf 872488965) (lf 7084324429206577840156) (lf 872488965) (lf 872488965)) (node (lf 1417261) (lf 136351925076026) (lf 1417261) (lf 1417261)) (node (lf 14966989007) (lf 7969885229540465754124) (lf 14966989007) (lf 14966989007)) (lf 3260685)) (node (node (lf 1433759) (lf 11543085096) (lf 1433759) (lf 1433759)) (node (lf 864788446912544912) (lf 16643981398) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101321423) (lf 999881586956828694) (lf 15101321423) (lf 15101321423)) (lf 3375425)) (node (node (lf 10404224882845061103626) (lf 1116987273641361452) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 846779546229620890) (lf 765694402843820040) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 9076870068535266394310) (lf 101166881308704) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539325)) (node (node (lf 11476967587) (lf 112155958018100) (lf 11476967587) (lf 11476967587)) (node (lf 1876101) (lf 972881979022753800) (lf 1876101) (lf 1876101)) (node (lf 16510632114) (lf 1044931881982099498) (lf 16510632114) (lf 16510632114)) (lf 100064618528822))) (node (node (node (lf 581639) (lf 7527091322972686172188) (lf 581639) (lf 581639)) (node (lf 103915460059277) (lf 136352327729216) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085573321) (lf 6272586620770541846548) (lf 123709085573321) (lf 123709085573321)) (lf 3440925)) (node (node (lf 114361021636748) (lf 1035927976698888232) (lf 114361021636748) (lf 114361021636748)) (node (lf 11363716796102272647188) (lf 82471626653704) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 141302345490649) (lf 7674611229068567592982) (lf 141302345490649) (lf 141302345490649)) (lf 3391821)) (node (node (lf 51129505521677) (lf 105564659515436) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115691405471) (lf 909811792090447880) (lf 106115691405471) (lf 106115691405471)) (node (lf 61030076604459) (lf 127557845057568) (lf 61030076604459) (lf 61030076604459)) (lf 10469212171)) (node (node (lf 55528894341157) (lf 868404) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 666609712812425228) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 206716307161204) (lf 1071984266475061296) (lf 206716307161204) (lf 206716307161204)) (lf 1008916276754251848))) (node (node (node (lf 1663115) (lf 8265042150715703230492) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 9150611991234194735176) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 999880487445200916) (lf 52232775721031) (lf 52232775721031)) (lf 3457321)) (node (node (lf 10537312403) (lf 12885426216) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669479) (lf 127557845344344) (lf 135802102669479) (lf 135802102669479)) (node (lf 15369789603) (lf 7674755344256643710998) (lf 15369789603) (lf 15369789603)) (lf 3359079)) (node (node (lf 1302559) (lf 8412724198492798189612) (lf 1302559) (lf 1302559)) (node (lf 106115691421881) (lf 765702099425329160) (lf 106115691421881) (lf 106115691421881)) (node (lf 15906676941) (lf 855785095276511268) (lf 15906676941) (lf 15906676941)) (lf 112159246352424)) (node (node (lf 88858040197222780681601030) (lf 918834386655871030) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 6272586616372495335436) (lf 1663051) (lf 1663051)) (node (lf 1121531562716496056) (lf 8191291226307494019142) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 1106006)))) (node (node (node (node (lf 1597573) (lf 85765396955164) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 8486403096093294919738) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027432077) (lf 7453250294686092181516) (lf 14027432077) (lf 14027432077)) (lf 3285391)) (node (node (lf 81605370723245044590002182) (lf 94561490010152) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416605737) (lf 13691076684) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711885001) (lf 1071984264596013076) (lf 16711885001) (lf 16711885001)) (lf 3522869)) (node (node (lf 5972959255) (lf 15301640232) (lf 5972959255) (lf 5972959255)) (node (lf 34638576050203) (lf 101165002031112) (lf 34638576050203) (lf 34638576050203)) (node (lf 131407277777123) (lf 101166075904032) (lf 131407277777123) (lf 131407277777123)) (lf 3449251)) (node (node (lf 53328528777233) (lf 12482723892) (lf 53328528777233) (lf 53328528777233)) (node (lf 15235375299) (lf 891809487940616200) (lf 15235375299) (lf 15235375299)) (node (lf 202317522370608) (lf 972878685722574886) (lf 202317522370608) (lf 202317522370608)) (lf 1008900883591462956))) (node (node (node (lf 2483134469) (lf 8264916049926136627228) (lf 2483134469) (lf 2483134469)) (node (lf 26941055082509) (lf 8412634137495366893632) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 675621310113693716) (lf 16040714443) (lf 16040714443)) (lf 3211535)) (node (node (lf 1140957193) (lf 112155286732840) (lf 1140957193) (lf 1140957193)) (node (lf 3691421747) (lf 136354475212896) (lf 3691421747) (lf 3691421747)) (node (lf 53332690051153) (lf 6272631657866327261206) (lf 53332690051153) (lf 53332690051153)) (lf 3506497)) (node (node (lf 10537361555) (lf 819749695953223724) (lf 10537361555) (lf 10537361555)) (node (lf 12685107357) (lf 891795194289242120) (lf 12685107357) (lf 12685107357)) (node (lf 9076870068535266164902) (lf 111063023042592) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 9060401163)) (node (node (lf 12013854883) (lf 1117004865827602484) (lf 12013854883) (lf 12013854883)) (node (lf 56629748359235) (lf 999907975236206600) (lf 56629748359235) (lf 56629748359235)) (node (lf 2023543) (lf 936849889374634032) (lf 2023543) (lf 2023543)) (lf 900822184887795723))) (node (node (node (lf 2751537157) (lf 9150404801462079504412) (lf 2751537157) (lf 2751537157)) (node (lf 103915728511117) (lf 918844282260521032) (lf 103915728511117) (lf 103915728511117)) (node (lf 1008921229322191048) (lf 7305604288900155785236) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3211553)) (node (node (lf 5570207763) (lf 918836583665713192) (lf 5570207763) (lf 5570207763)) (node (lf 34638307581975) (lf 936830094608564244) (lf 34638307581975) (lf 34638307581975)) (node (lf 140752589668568) (lf 7674638250666331865110) (lf 140752589668568) (lf 140752589668568)) (lf 3359063)) (node (node (lf 10478164982626875817996) (lf 8412616112101741101100) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 105015911309471) (lf 90162369658888) (lf 105015911309471) (lf 105015911309471)) (node (lf 109412288167125515646877738) (lf 828753601907441700) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3489988615)) (node (node (lf 125905692565667) (lf 8412553067204515938358) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933166964745) (lf 7010429357724455305228) (lf 48933166964745) (lf 48933166964745)) (node (lf 141303956299993) (lf 972886383511928902) (lf 141303956299993) (lf 141303956299993)) (lf 13422878792))) (node (node (node (lf 81000833945388945089052676) (lf 8265060165114212745244) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228243499) (lf 13422641224) (lf 4228243499) (lf 4228243499)) (node (lf 52232641372183) (lf 7674593213570546450452) (lf 52232641372183) (lf 52232641372183)) (lf 3244331)) (node (node (lf 3691175955) (lf 1026932871938015272) (lf 3691175955) (lf 3691175955)) (node (lf 100617327796375) (lf 76967961526280) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876069) (lf 1044953870872805398) (lf 1876069) (lf 1876069)) (lf 3441003)) (node (node (lf 6375612447) (lf 9150611975841031946284) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171377) (lf 936838887815544840) (lf 106115557171377) (lf 106115557171377)) (node (lf 1957999) (lf 127555698196516) (lf 1957999) (lf 1957999)) (lf 125353386082344)) (node (node (lf 127005875298467) (lf 1035927976699150390) (lf 127005875298467) (lf 127005875298467)) (node (lf 13758980291) (lf 7453178237092054122508) (lf 13758980291) (lf 13758980291)) (node (lf 1007725) (lf 8781623065464292442182) (lf 1007725) (lf 1007725)) (lf 1117015861950873696))))) (node (node (node (node (node (lf 286725) (lf 1117018060974129252) (lf 286725) (lf 286725)) (node (lf 1035927981531652230) (lf 123157516910646) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535388921869) (lf 101164465258508) (lf 44535388921869) (lf 44535388921869)) (node (lf 2105533) (lf 1044957173836922968) (lf 2105533) (lf 2105533))) (node (node (lf 112711552868493) (lf 1035913683047989276) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819243183) (lf 112157300277324) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769431) (lf 972878684514615316) (lf 66526963769431) (lf 66526963769431)) (lf 3506477)) (node (node (lf 84023517546408279781031942) (lf 123151745466408) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076626847213796245654) (lf 909804095508938760) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15638241507) (lf 747682203089240090) (lf 15638241507) (lf 15638241507)) (lf 3375473)) (node (node (lf 10671579287) (lf 11543593004) (lf 10671579287) (lf 10671579287)) (node (lf 1153027620231151792) (lf 891803990382395400) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 61030076833839) (lf 7969930278730879074340) (lf 61030076833839) (lf 61030076833839)) (lf 7113867275))) (node (node (node (lf 1204363) (lf 1008892084880736284) (lf 1204363) (lf 1204363)) (node (lf 102816082665643) (lf 112162668904506) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449747535) (lf 7969786150348663422988) (lf 7449747535) (lf 7449747535)) (lf 3514795)) (node (node (lf 1695889) (lf 918828887084204072) (lf 1695889) (lf 1695889)) (node (lf 4362477585) (lf 1117015860944044118) (lf 4362477585) (lf 4362477585)) (node (lf 1818778) (lf 747680004065984534) (lf 1818778) (lf 1818778)) (lf 3391803)) (node (node (lf 5972959241) (lf 819749693805723692) (lf 5972959241) (lf 5972959241)) (node (lf 103916399583387) (lf 972858889278226440) (lf 103916399583387) (lf 103916399583387)) (node (lf 131407277777063) (lf 101166210138144) (lf 131407277777063) (lf 131407277777063)) (lf 3219847)) (node (node (lf 87046201075363972919820304) (lf 918844280247222324) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1679561) (lf 104465953177608) (lf 1679561) (lf 1679561)) (node (lf 1007715) (lf 8191246172719034187814) (lf 1007715) (lf 1007715)) (lf 109960223064116))) (node (node (node (lf 11074183301) (lf 864776894657495068) (lf 11074183301) (lf 11074183301)) (node (lf 11068532859376786292772) (lf 8412724209487914467392) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436465225) (lf 7305586274501646270484) (lf 5436465225) (lf 5436465225)) (lf 3408153)) (node (node (lf 5435957257) (lf 136347495333928) (lf 5435957257) (lf 5435957257)) (node (lf 12282388643) (lf 136354743648356) (lf 12282388643) (lf 12282388643)) (node (lf 53332287299617) (lf 1044925283570057238) (lf 53332287299617) (lf 53332287299617)) (lf 3293511)) (node (node (lf 6862900449933387776138) (lf 837764095804915756) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 35738356244535) (lf 127553415331848) (lf 35738356244535) (lf 35738356244535)) (node (lf 136904835899593) (lf 127556100014112) (lf 136904835899593) (lf 136904835899593)) (lf 774704900767711243)) (node (node (lf 1351717) (lf 136347495612468) (lf 1351717) (lf 1351717)) (node (lf 98531217785703672605851654) (lf 127557308121096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7986798647) (lf 7674737344151785357360) (lf 7986798647) (lf 7986798647)) (lf 900825487919087680))) (node (node (node (lf 106507) (lf 9150422815860589019164) (lf 106507) (lf 106507)) (node (lf 8707709976289488486564) (lf 1117002666804428872) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1008921229187940496) (lf 747678904554356756) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3309861)) (node (node (lf 12013723795) (lf 12482723880) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091763) (lf 101166881923120) (lf 105015777091763) (lf 105015777091763)) (node (lf 7181475939) (lf 972878684648833046) (lf 7181475939) (lf 7181475939)) (lf 3514795)) (node (node (lf 103914386186381) (lf 8412634126500250615852) (lf 103914386186381) (lf 103914386186381)) (node (lf 864796144030826654) (lf 108856349032456) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 7315742765) (lf 7969759141945038684196) (lf 7315742765) (lf 7315742765)) (lf 100059182333963)) (node (node (lf 125355399856260) (lf 105565330604086) (lf 125355399856260) (lf 125355399856260)) (node (lf 14564270279) (lf 6493929530858903093260) (lf 14564270279) (lf 14564270279)) (node (lf 141303956185305) (lf 999913478834339920) (lf 141303956185305) (lf 141303956185305)) (lf 1117004867103031372)))) (node (node (node (node (lf 548883) (lf 15435874315) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 12214681654) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124504285802504204) (lf 127552744325132) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 17249018049)) (node (node (lf 6346382602072256233604) (lf 1008892085552283676) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 9150593979034708475980) (lf 16040452267) (lf 16040452267)) (node (lf 8120901719) (lf 7969885233938512265236) (lf 8120901719) (lf 8120901719)) (lf 3260721)) (node (node (lf 100065692762246) (lf 1035951066443415592) (lf 100065692762246) (lf 100065692762246)) (node (lf 12886417590) (lf 675621309442588680) (lf 12886417590) (lf 12886417590)) (node (lf 15638241445) (lf 891813891624452122) (lf 15638241445) (lf 15638241445)) (lf 3482023)) (node (node (lf 14966579351) (lf 918834384642424884) (lf 14966579351) (lf 14966579351)) (node (lf 5570617411) (lf 127554489204744) (lf 5570617411) (lf 5570617411)) (node (lf 131407076245678) (lf 1071984265669754916) (lf 131407076245678) (lf 131407076245678)) (lf 327691))) (node (node (node (lf 1597587) (lf 1116978477548240924) (lf 1597587) (lf 1597587)) (node (lf 837765199746654346) (lf 125356808634426) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449862223) (lf 127555697999884) (lf 7449862223) (lf 7449862223)) (lf 3178765)) (node (node (lf 1302663) (lf 1035922479140667432) (lf 1302663) (lf 1302663)) (node (lf 864788446912544912) (lf 126450951569494) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510321693) (lf 891795194289324054) (lf 6510321693) (lf 6510321693)) (lf 3244351)) (node (node (lf 1269787) (lf 94563771777068) (lf 1269787) (lf 1269787)) (node (lf 855787295844221098) (lf 82465519747080) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 127008828350631) (lf 101166478606368) (lf 127008828350631) (lf 127008828350631)) (lf 3441021)) (node (node (lf 3422871587) (lf 1035937872303685684) (lf 3422871587) (lf 3422871587)) (node (lf 1876173) (lf 122058139484168) (lf 1876173) (lf 1876173)) (node (lf 2023651) (lf 1044953871946547238) (lf 2023651) (lf 2023651)) (lf 425995))) (node (node (node (lf 73735) (lf 1026906483658752028) (lf 73735) (lf 73735)) (node (lf 97318390292621) (lf 125357211287616) (lf 97318390292621) (lf 97318390292621)) (node (lf 6510223433) (lf 1044917586854330388) (lf 6510223433) (lf 6510223433)) (lf 3277083)) (node (node (lf 11879456909) (lf 918834384642424872) (lf 11879456909) (lf 11879456909)) (node (lf 837769598262853778) (lf 81371712356360) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12986944728738332016672) (lf 8191102048734865047574) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3162443)) (node (node (lf 15944730714125) (lf 8265006130714777223212) (lf 15944730714125) (lf 15944730714125)) (node (lf 11732412989545260630046) (lf 101165404733448) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1117020816129425608) (lf 972891874627551264) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 1026906483658555403)) (node (node (lf 29140078370853) (lf 1117018059967332404) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486430125394151096454) (lf 127558247759880) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781943) (lf 1044949474571059248) (lf 16577781943) (lf 16577781943)) (lf 918844280247222283))) (node (node (node (lf 1155211) (lf 105563585773596) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488437388) (lf 1008916274808094792) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1769620) (lf 891794094777696276) (lf 1769620) (lf 1769620)) (lf 3309863)) (node (node (lf 29139004465171) (lf 1026926274868150312) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015777091735) (lf 122058139721822) (lf 105015777091735) (lf 105015777091735)) (node (lf 7181459523) (lf 7674737329858134196246) (lf 7181459523) (lf 7181459523)) (lf 3424613)) (node (node (lf 103364630364300) (lf 1035922479141011500) (lf 103364630364300) (lf 103364630364300)) (node (lf 175926223028272) (lf 15569518600) (lf 175926223028272) (lf 175926223028272)) (node (lf 7315693645) (lf 7674638258362913259556) (lf 7315693645) (lf 7315693645)) (lf 105557411561483)) (node (node (lf 56628540153895) (lf 109963377180726) (lf 56628540153895) (lf 56628540153895)) (node (lf 15638077641) (lf 1044917586317459468) (lf 15638077641) (lf 15638077641)) (node (lf 1153058410315186392) (lf 1071975470918910040) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 125353386082390)))) (node (node (node (node (lf 1138821) (lf 16643981323) (lf 1138821) (lf 1138821)) (node (lf 1333091880732508168) (lf 105565599039546) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 13758980237) (lf 1044925282898968588) (lf 13758980237) (lf 13758980237)) (lf 3187075)) (node (node (lf 7527046286980775231620) (lf 126454307012636) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450033) (lf 125358016593996) (lf 1450033) (lf 1450033)) (node (lf 8120901705) (lf 1044949472692011028) (lf 8120901705) (lf 8120901705)) (lf 3424565)) (node (node (lf 1543675913) (lf 1035953265466703912) (lf 1543675913) (lf 1543675913)) (node (lf 136352328261814) (lf 747678904554258440) (lf 136352328261814) (lf 136352328261814)) (node (lf 61029808136231) (lf 1044949473094664218) (lf 61029808136231) (lf 61029808136231)) (lf 3375481)) (node (node (lf 4362346527) (lf 1116992771199516724) (lf 4362346527) (lf 4362346527)) (node (lf 1859779) (lf 972870983906312200) (lf 1859779) (lf 1859779)) (node (lf 7449747505) (lf 7969786164642314584102) (lf 7449747505) (lf 7449747505)) (lf 864785690750451723))) (node (node (node (lf 1409359877) (lf 7379472334386467536924) (lf 1409359877) (lf 1409359877)) (node (lf 26941055131685) (lf 900825484362317888) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040730831) (lf 7969930265536739541004) (lf 16040730831) (lf 16040730831)) (lf 3293453)) (node (node (lf 1695903) (lf 100059182432296) (lf 1695903) (lf 1695903)) (node (lf 105564995960976) (lf 125359358771296) (lf 105564995960976) (lf 105564995960976)) (node (lf 15101321375) (lf 127553415413782) (lf 15101321375) (lf 15101321375)) (lf 3408193)) (node (node (lf 102815008792731) (lf 11543150636) (lf 102815008792731) (lf 102815008792731)) (node (lf 855786745484361882) (lf 792716001010696200) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 9076870068535266394278) (lf 972874282441244704) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3383707)) (node (node (lf 12013838499) (lf 1008918473160097844) (lf 12013838499) (lf 12013838499)) (node (lf 1026932878649868420) (lf 127556100014088) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 991349) (lf 7969903260431649685546) (lf 991349) (lf 991349)) (lf 1008906381149601846))) (node (node (node (lf 1237127) (lf 819740899860201500) (lf 1237127) (lf 1237127)) (node (lf 130303739125901) (lf 918844280918343752) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085556937) (lf 6493947549655459119124) (lf 123709085556937) (lf 123709085556937)) (lf 3490077)) (node (node (lf 1204243) (lf 100062672109608) (lf 1204243) (lf 1204243)) (node (lf 1387172460461588500) (lf 675621316220600340) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 141302345490641) (lf 7969759134248457289750) (lf 141302345490641) (lf 141302345490641)) (lf 3457357)) (node (node (lf 51129237020685) (lf 7527172396562072010796) (lf 51129237020685) (lf 51129237020685)) (node (lf 106115691372719) (lf 936833390257324040) (lf 106115691372719) (lf 106115691372719)) (node (lf 109412288176133265261609034) (lf 1071975465952673824) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 94567060045864)) (node (node (lf 55528894275589) (lf 16643981364) (lf 55528894275589) (lf 55528894275589)) (node (lf 1646665) (lf 6051198665889813790732) (lf 1646665) (lf 1646665)) (node (lf 1693419988264583256) (lf 972881985465417790) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1026930675263766600))) (node (node (node (lf 1155085) (lf 8486403079600620503068) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 125357748158536) (lf 4228259887) (lf 4228259887)) (node (lf 52232775720983) (lf 127553281196052) (lf 52232775720983) (lf 52232775720983)) (lf 3522857)) (node (node (lf 10537312389) (lf 918844280247222312) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669463) (lf 666609712007053320) (lf 135802102669463) (lf 135802102669463)) (node (lf 15504007363) (lf 7969930271034297679894) (lf 15504007363) (lf 15504007363)) (lf 3457383)) (node (node (lf 2214846491) (lf 1008900881645305900) (lf 2214846491) (lf 2214846491)) (node (lf 106115691421873) (lf 792723697592205320) (lf 106115691421873) (lf 106115691421873)) (node (lf 15906676909) (lf 891813892295540772) (lf 15906676909) (lf 15906676909)) (lf 112155286634507)) (node (node (lf 88859811084653856798556166) (lf 112162400469046) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829174317131) (lf 828747003226963980) (lf 58829174317131) (lf 58829174317131)) (node (lf 1153058409375531192) (lf 1044949476047454278) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 704523)))) (node (node (node (node (lf 1138823) (lf 819740897712603164) (lf 1138823) (lf 1138823)) (node (lf 58827831877675) (lf 109963645616186) (lf 58827831877675) (lf 58827831877675)) (node (lf 130306155323533) (lf 7969759128750899150860) (lf 130306155323533) (lf 130306155323533)) (lf 3318163)) (node (node (lf 1187979) (lf 819749693805658152) (lf 1187979) (lf 1187979)) (node (lf 3288703017) (lf 136353133035596) (lf 3288703017) (lf 3288703017)) (node (lf 136904298930377) (lf 693636808134836246) (lf 136904298930377) (lf 136904298930377)) (lf 3359031)) (node (node (lf 5972877321) (lf 126450951569448) (lf 5972877321) (lf 5972877321)) (node (lf 11585104751532957909034) (lf 855765297221763080) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 128108608643271) (lf 936838887815544864) (lf 128108608643271) (lf 128108608643271)) (lf 3473785)) (node (node (lf 53330676293661) (lf 918839882200645684) (lf 53330676293661) (lf 53330676293661)) (node (lf 1646787) (lf 936845484885409800) (lf 1646787) (lf 1646787)) (node (lf 202317387923504) (lf 999900283486847014) (lf 202317387923504) (lf 202317387923504)) (lf 94565113888779))) (node (node (node (lf 2483200005) (lf 8412490002516081475612) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416805) (lf 918839884214009920) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972615) (lf 6051207677487115059220) (lf 14966972615) (lf 14966972615)) (lf 3244303)) (node (node (lf 2214731789) (lf 5771788328) (lf 2214731789) (lf 2214731789)) (node (lf 3959857203) (lf 1035953265735155812) (lf 3959857203) (lf 3959857203)) (node (lf 53332690018385) (lf 6493992586751244533782) (lf 53332690018385) (lf 53332690018385)) (lf 3522881)) (node (node (lf 12550643867) (lf 8264961094718503436332) (lf 12550643867) (lf 12550643867)) (node (lf 12953559213) (lf 909809593067159560) (lf 12953559213) (lf 12953559213)) (node (lf 9076870067985174806694) (lf 114361557975072) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1105931)) (node (node (lf 15235080355) (lf 13690830900) (lf 15235080355) (lf 15235080355)) (node (lf 47834058006599) (lf 127556636950536) (lf 47834058006599) (lf 47834058006599)) (node (lf 8121147495) (lf 972878686393663536) (lf 8121147495) (lf 8121147495)) (lf 102260353220619))) (node (node (node (lf 4899020805) (lf 100066027552796) (lf 4899020805) (lf 4899020805)) (node (lf 130304007577741) (lf 9150503904843137646664) (lf 130304007577741) (lf 130304007577741)) (node (lf 8265082710607389065360) (lf 7674539170375017906196) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3277089)) (node (node (lf 10134659219) (lf 1026922976333217832) (lf 10134659219) (lf 10134659219)) (node (lf 65424633159703) (lf 82471626735638) (lf 65424633159703) (lf 65424633159703)) (node (lf 140752589668560) (lf 7969786155846221561878) (lf 140752589668560) (lf 140752589668560)) (lf 3318163)) (node (node (lf 10478164980977407000588) (lf 9150485875051465343020) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 7084410014100092207262) (lf 91262015504392) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1941613) (lf 7305658340891777351716) (lf 1941613) (lf 1941613)) (lf 3489988619)) (node (node (lf 125905692565637) (lf 837769593363054646) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933703852041) (lf 7674512144379207122956) (lf 48933703852041) (lf 48933703852041)) (node (lf 141303956299961) (lf 999907981276201030) (lf 141303956299961) (lf 141303956299961)) (lf 112159246434380))) (node (node (node (lf 81000834017446539126980612) (lf 8412634117704157593628) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 136352864600136) (lf 4228243495) (lf 4228243495)) (node (lf 65426780905495) (lf 7674638249566820237332) (lf 65426780905495) (lf 65426780905495)) (lf 3309867)) (node (node (lf 5838659603) (lf 1035940071326973992) (lf 5838659603) (lf 5838659603)) (node (lf 135802505322663) (lf 738667307118723080) (lf 135802505322663) (lf 135802505322663)) (node (lf 1603345246266892386) (lf 8781623039076013375510) (lf 1603345246266892386) (lf 1603345246266892386)) (lf 3457387)) (node (node (lf 4228112411) (lf 125355869110316) (lf 4228112411) (lf 4228112411)) (node (lf 141300197695665) (lf 972867685371379720) (lf 141300197695665) (lf 141300197695665)) (node (lf 7449960551) (lf 1071957877390688292) (lf 7449960551) (lf 7449960551)) (lf 125351036780555)) (node (node (lf 127005875364007) (lf 100062672371766) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198019) (lf 1044919785340747788) (lf 13893198019) (lf 13893198019)) (node (lf 1007709) (lf 1044957172628963398) (lf 1007709) (lf 1007709)) (lf 15033491552))))) (node (node (node (node (node (lf 548869) (lf 15301927012) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 8486529194683838267446) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132727140365) (lf 855760899175350284) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941693) (lf 1071984269159415896) (lf 1941693) (lf 1941693))) (node (node (lf 95118293049477) (lf 1116978477548617756) (lf 95118293049477) (lf 95118293049477)) (node (lf 16040468655) (lf 13690912844) (lf 16040468655) (lf 16040468655)) (node (lf 6510288983) (lf 127555698065428) (lf 6510288983) (lf 6510288983)) (lf 3522861)) (node (node (lf 100615985488019) (lf 125351037157416) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076653869361651826838) (lf 936825693675814920) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15906676963) (lf 101165404782618) (lf 15906676963) (lf 15906676963)) (lf 3408241)) (node (node (lf 12819095707) (lf 136350985551916) (lf 12819095707) (lf 12819095707)) (node (lf 1153027620231119024) (lf 936839987327189000) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 13503516619794991923246) (lf 1044949473765752868) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 136348502523944))) (node (node (node (lf 1335435) (lf 1026906483658653724) (lf 1335435) (lf 1335435)) (node (lf 102815948431523) (lf 102261695627322) (lf 102815948431523) (lf 102815948431523)) (node (lf 5302214727) (lf 1044931879968833548) (lf 5302214727) (lf 5302214727)) (lf 3547567)) (node (node (lf 1302667) (lf 94563771711528) (lf 1302667) (lf 1302667)) (node (lf 91880723694654925561987088) (lf 15033172054) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14899822746) (lf 792716001010778134) (lf 14899822746) (lf 14899822746)) (lf 3440955)) (node (node (lf 1261056276323024916) (lf 864785690750517292) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 105015911276699) (lf 999880487445102600) (lf 105015911276699) (lf 105015911276699)) (node (lf 135805324288199) (lf 936839987327189024) (lf 135805324288199) (lf 135805324288199)) (lf 3375485)) (node (node (lf 2617548835) (lf 109956934729780) (lf 2617548835) (lf 2617548835)) (node (lf 15369609417) (lf 108863999754248) (lf 15369609417) (lf 15369609417)) (node (lf 1007667) (lf 7969930279830390702118) (lf 1007667) (lf 1007667)) (lf 9060401204))) (node (node (node (lf 1220741) (lf 900805692213329948) (lf 1220741) (lf 1220741)) (node (lf 11068532859376786292748) (lf 1008911876761583680) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 53331750395977) (lf 7674521155976508391444) (lf 53331750395977) (lf 53331750395977)) (lf 3424537)) (node (node (lf 3288604689) (lf 426024) (lf 3288604689) (lf 3288604689)) (node (lf 12282388627) (lf 15435907174) (lf 12282388627) (lf 12282388627)) (node (lf 12986944728738600517712) (lf 6494001593950499291158) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3424585)) (node (node (lf 1286173) (lf 9150422824656682041388) (lf 1286173) (lf 1286173)) (node (lf 35738356244527) (lf 1071939182068416520) (lf 35738356244527) (lf 35738356244527)) (node (lf 1117020816129425608) (lf 936857579513495584) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 774704907143184412)) (node (node (lf 29140078338083) (lf 704564) (lf 29140078338083) (lf 29140078338083)) (node (lf 98531217821735768159698950) (lf 999917870841004040) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986667575) (lf 7969885249331675054128) (lf 7986667575) (lf 7986667575)) (lf 105562176667712))) (node (node (node (lf 221195) (lf 102265050841116) (lf 221195) (lf 221195)) (node (lf 8707655931444491223180) (lf 13422477384) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5839151171) (lf 792714901499150356) (lf 5839151171) (lf 5839151171)) (lf 3162407)) (node (node (lf 12013756563) (lf 900825483422728232) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957927) (lf 936845487771353136) (lf 101717107957927) (lf 101717107957927)) (node (lf 6778806339) (lf 999900282413105174) (lf 6778806339) (lf 6778806339)) (lf 3539297)) (node (node (lf 103914386137229) (lf 918828889097732140) (lf 103914386137229) (lf 103914386137229)) (node (lf 860289795624386718) (lf 114354578259976) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 893029) (lf 1044928583044513828) (lf 893029) (lf 893029)) (lf 100064886702120)) (node (node (lf 1026915284114751620) (lf 7527172402059630149686) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15638012103) (lf 828744804203675660) (lf 15638012103) (lf 15638012103)) (node (lf 141303956185273) (lf 127557308973136) (lf 141303956185273) (lf 141303956185273)) (lf 13691314252)))) (node (node (node (node (lf 548899) (lf 868359) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 136351656640566) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027432139) (lf 7453223273088327909388) (lf 14027432139) (lf 14027432139)) (lf 17248821441)) (node (node (lf 7526974222789667537028) (lf 123155772080156) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 123158993305676) (lf 12819226791) (lf 12819226791)) (node (lf 66526963769417) (lf 1044943975133790228) (lf 66526963769417) (lf 66526963769417)) (lf 3309873)) (node (node (lf 100066162565254) (lf 123152416636968) (lf 100066162565254) (lf 100066162565254)) (node (lf 136352328261814) (lf 693635708220506120) (lf 136352328261814) (lf 136352328261814)) (node (lf 15906676901) (lf 936849887898239002) (lf 15906676901) (lf 15906676901)) (lf 3539313)) (node (node (lf 14966841503) (lf 100061329932340) (lf 14966841503) (lf 14966841503)) (node (lf 6644359235) (lf 792726996127137800) (lf 6644359235) (lf 6644359235)) (node (lf 16040706222) (lf 828759099599880230) (lf 16040706222) (lf 16040706222)) (lf 1138728))) (node (node (node (lf 1597603) (lf 10469310492) (lf 1597603) (lf 1597603)) (node (lf 837764100167843978) (lf 126456320278586) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14027448523) (lf 7453340366678639755276) (lf 14027448523) (lf 14027448523)) (lf 3195149)) (node (node (lf 1433735) (lf 94565113888808) (lf 1433735) (lf 1433735)) (node (lf 105564995961004) (lf 15435874390) (lf 105564995961004) (lf 105564995961004)) (node (lf 6241755165) (lf 936831191234117654) (lf 6241755165) (lf 6241755165)) (lf 3277119)) (node (node (lf 85231410240267290920763402) (lf 1008900880973856812) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 855787295844221082) (lf 738672804676943880) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 131407143297191) (lf 909820588183601184) (lf 131407143297191) (lf 131407143297191)) (lf 3473789)) (node (node (lf 6644097059) (lf 1117002666804314164) (lf 6644097059) (lf 6644097059)) (node (lf 1679493) (lf 15570763784) (lf 1679493) (lf 1679493)) (node (lf 2023603) (lf 1071984265803972646) (lf 2023603) (lf 2023603)) (lf 900819990092513334))) (node (node (node (lf 188423) (lf 1116978477548339228) (lf 188423) (lf 188423)) (node (lf 130304007577771) (lf 126456722931776) (lf 130304007577771) (lf 130304007577771)) (node (lf 101553310987325458780586000) (lf 6051225691885624573972) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 3375389)) (node (node (lf 14026940557) (lf 1008906378532012072) (lf 14026940557) (lf 14026940557)) (node (lf 1387172460461703204) (lf 81372115009544) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 12986944727638820388896) (lf 1044926383081701398) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3260747)) (node (node (lf 18143888187405) (lf 8412580083304722071596) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405495) (lf 855768595756695560) (lf 106115691405495) (lf 106115691405495)) (node (lf 136355080093896) (lf 127557308121120) (lf 136355080093896) (lf 136355080093896)) (lf 85769020735499)) (node (node (lf 55528357437477) (lf 15301640244) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035937878814244998) (lf 130857453862920) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2039929) (lf 8191327243009885143088) (lf 2039929) (lf 2039929)) (lf 109960223178824))) (node (node (node (lf 1269899) (lf 7527172387765978988572) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 9150593976835685220424) (lf 1433647) (lf 1433647)) (node (lf 48934106587207) (lf 936830091722489876) (lf 48934106587207) (lf 48934106587207)) (lf 3408169)) (node (node (lf 3557007381) (lf 105560230330408) (lf 3557007381) (lf 3557007381)) (node (lf 135802505339063) (lf 15570763899) (lf 135802505339063) (lf 135802505339063)) (node (lf 15504023779) (lf 7969885235038023893014) (lf 15504023779) (lf 15504023779)) (lf 3457381)) (node (node (lf 846763051944411276) (lf 1116987273641639980) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 175926223028256) (lf 130849265942536) (lf 175926223028256) (lf 175926223028256)) (node (lf 7315693613) (lf 7969786163542802956324) (lf 7315693613) (lf 7315693613)) (lf 105562444922920)) (node (node (lf 56628540137507) (lf 918834385313693750) (lf 56628540137507) (lf 56628540137507)) (node (lf 15638143177) (lf 6051225687487578062860) (lf 15638143177) (lf 15638143177)) (node (lf 1153058410315186360) (lf 130857454469230) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 126452897726550)))) (node (node (node (node (lf 1204357) (lf 16644137080) (lf 1204357) (lf 1204357)) (node (lf 1333091880732491784) (lf 7527172404258653405242) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 130305886871693) (lf 1044926382410612748) (lf 130305886871693) (lf 130305886871693)) (lf 3195139)) (node (node (lf 253969) (lf 10469851164) (lf 253969) (lf 253969)) (node (lf 3288719405) (lf 126457528238156) (lf 3288719405) (lf 3288719405)) (node (lf 15101272265) (lf 1044953870738587668) (lf 15101272265) (lf 15101272265)) (lf 3473717)) (node (node (lf 5972877333) (lf 125351439925288) (lf 5972877333) (lf 5972877333)) (node (lf 16644571321) (lf 765693303332175880) (lf 16644571321) (lf 16644571321)) (node (lf 13208400242012121219142) (lf 747687700647411744) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408249)) (node (node (lf 4362346525) (lf 12214255668) (lf 4362346525) (lf 4362346525)) (node (lf 13624729795) (lf 127554757672968) (lf 13624729795) (lf 13624729795)) (node (lf 7315529777) (lf 1044931881713664038) (lf 7315529777) (lf 7315529777)) (lf 900814492534374444))) (node (node (node (lf 2483101701) (lf 7527046286976412385308) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131661) (lf 900825485704495168) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893198023) (lf 8191327223218675843084) (lf 13893198023) (lf 13893198023)) (lf 3326221)) (node (node (lf 1695919) (lf 105557411659816) (lf 1695919) (lf 1695919)) (node (lf 105564995944592) (lf 126458870415456) (lf 105564995944592) (lf 105564995944592)) (node (lf 123160269275294) (lf 1071939182068498454) (lf 123160269275294) (lf 123160269275294)) (lf 3440961)) (node (node (lf 10671595675) (lf 7379517379178834346028) (lf 10671595675) (lf 10671595675)) (node (lf 12953559227) (lf 101165136265224) (lf 12953559227) (lf 12953559227)) (node (lf 8781695141208057757862) (lf 127555160375328) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 9060024331)) (node (node (lf 15235063971) (lf 1026932871938015284) (lf 15235063971) (lf 15235063971)) (node (lf 1630279) (lf 936857579513495560) (lf 1630279) (lf 1630279)) (node (lf 958565) (lf 855785096081817648) (lf 958565) (lf 958565)) (lf 12214919222))) (node (node (node (lf 1368199) (lf 8264961085922410414108) (lf 1368199) (lf 1368199)) (node (lf 97318390243469) (lf 8265060189303468556360) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085556881) (lf 828747003763834900) (lf 123709085556881) (lf 123709085556881)) (lf 3522845)) (node (node (lf 1543675923) (lf 12214255656) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 693635714730115092) (lf 1499191) (lf 1499191)) (node (lf 141302345441489) (lf 828759098526138390) (lf 141302345441489) (lf 141302345441489)) (lf 3490125)) (node (node (lf 10477894764999764770828) (lf 900814489246040108) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 106115691372703) (lf 972862187813158920) (lf 106115691372703) (lf 106115691372703)) (node (lf 109412288176133265261609002) (lf 127558247759904) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 94560953106443)) (node (node (lf 88253503491431971867082756) (lf 7527109351664846848054) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 48933703852103) (lf 6124985642184786214924) (lf 48933703852103) (lf 48933703852103)) (node (lf 206716307144792) (lf 127556101013566) (lf 206716307144792) (lf 206716307144792)) (lf 1035937874518523976))) (node (node (node (lf 42334217805837) (lf 900805694495195164) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449485359) (lf 1035937872572366920) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 7674584206371291693076) (lf 48934106488855) (lf 48934106488855)) (lf 3162411)) (node (node (lf 85771907383428) (lf 13422362664) (lf 85771907383428) (lf 85771907383428)) (node (lf 105015642841255) (lf 675616911396012040) (lf 105015642841255) (lf 105015642841255)) (node (lf 15504007331) (lf 8191291199919214952470) (lf 15504007331) (lf 15504007331)) (lf 3359083)) (node (node (lf 2214846487) (lf 123156845821996) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389105) (lf 101166075904008) (lf 106115691389105) (lf 106115691389105)) (node (lf 15906480301) (lf 936849888569327652) (lf 15906480301) (lf 15906480301)) (lf 9060401192)) (node (node (lf 88859811120682653817520134) (lf 1008906378532274230) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12175202411205714526218) (lf 7010456379322219577356) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1007723) (lf 8191327255104513048646) (lf 1007723) (lf 1007723)) (lf 1026943869403299936)))) (node (node (node (node (lf 1204359) (lf 864776894657396764) (lf 1204359) (lf 1204359)) (node (lf 58827831894059) (lf 8265060181606887161914) (lf 58827831894059) (lf 58827831894059)) (node (lf 15906480269) (lf 8191120057635816423436) (lf 15906480269) (lf 15906480269)) (lf 3326211)) (node (node (lf 1187975) (lf 837764092583575592) (lf 1187975) (lf 1187975)) (node (lf 4362477613) (lf 1026943867054456918) (lf 4362477613) (lf 4362477613)) (node (lf 136354476007624) (lf 7305604289999667413014) (lf 136354476007624) (lf 136354476007624)) (lf 3408183)) (node (node (lf 2214764553) (lf 15435874344) (lf 2214764553) (lf 2214764553)) (node (lf 11585104751532957909018) (lf 891794094777597960) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 128108608643239) (lf 972867685371379744) (lf 128108608643239) (lf 128108608643239)) (lf 3506553)) (node (node (lf 4362346513) (lf 1008911876090232884) (lf 4362346513) (lf 4362346513)) (node (lf 1679555) (lf 972874282441244680) (lf 1679555) (lf 1679555)) (node (lf 1007735) (lf 127555698212902) (lf 1007735) (lf 1007735)) (lf 11543085067))) (node (node (node (lf 10000375941) (lf 774704904928591900) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416781) (lf 112163071557696) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040714439) (lf 6124994653782087483412) (lf 16040714439) (lf 16040714439)) (lf 3260687)) (node (node (lf 3288473613) (lf 123151745187880) (lf 3288473613) (lf 3288473613)) (node (lf 3557187603) (lf 126459138850916) (lf 3557187603) (lf 3557187603)) (node (lf 53332690018337) (lf 828752501456273430) (lf 53332690018337) (lf 53332690018337)) (lf 3547567)) (node (node (lf 102815008776339) (lf 8412535047308448284716) (lf 102815008776339) (lf 102815008776339)) (node (lf 12953559197) (lf 936831191234035720) (lf 12953559197) (lf 12953559197)) (node (lf 136904835916005) (lf 118759604551712) (lf 136904835916005) (lf 136904835916005)) (lf 85770966990876)) (node (node (lf 12013887651) (lf 123151745466420) (lf 12013887651) (lf 12013887651)) (node (lf 56630151028807) (lf 972888576092618760) (lf 56630151028807) (lf 56630151028807)) (node (lf 8121147479) (lf 999900284157935664) (lf 8121147479) (lf 8121147479)) (lf 12483354682))) (node (node (node (lf 4899086345) (lf 7379535384781250838556) (lf 4899086345) (lf 4899086345)) (node (lf 103915460010125) (lf 112163608428616) (lf 103915460010125) (lf 103915460010125)) (node (lf 941365585509941392) (lf 8191048004439824875540) (lf 941365585509941392) (lf 941365585509941392)) (lf 3293473)) (node (node (lf 10403094675) (lf 1035930175722176552) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 972859991139221526) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140752589619408) (lf 855785094336987158) (lf 140752589619408) (lf 140752589619408)) (lf 3408225)) (node (node (lf 10478164982626875768844) (lf 109962706092076) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 864796144299327662) (lf 96760244731912) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 893035) (lf 7674593222366639472676) (lf 893035) (lf 893035)) (lf 9328558120)) (node (node (lf 94569074278532) (lf 9150422830154240180278) (lf 94569074278532) (lf 94569074278532)) (node (lf 1477229061658452038) (lf 675616912067182604) (lf 1477229061658452038) (lf 1477229061658452038)) (node (lf 136905775456473) (lf 127556637884486) (lf 136905775456473) (lf 136905775456473)) (lf 112155958018059))) (node (node (node (lf 81000834017453136398098442) (lf 918820093004709916) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449468967) (lf 1008918473160179788) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151126) (lf 7969786154746709934100) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3391789)) (node (node (lf 3691241495) (lf 112157300195368) (lf 3691241495) (lf 3691241495)) (node (lf 7010591510958326464662) (lf 765688905285599240) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 13134604257418382426148) (lf 1044957169407737878) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3539307)) (node (node (lf 6375596059) (lf 9150620983040286703660) (lf 6375596059) (lf 6375596059)) (node (lf 869299194305118384) (lf 127554354970632) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7449960527) (lf 7674737337554715590692) (lf 7449960527) (lf 7449960527)) (lf 125353654517800)) (node (node (lf 819750800901554310) (lf 12214517814) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 927853687049044106) (lf 8781343810401557757964) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 893021) (lf 1071984267951456326) (lf 893021) (lf 893021)) (lf 15033171979))))) (node (node (node (node (node (lf 548871) (lf 15301640203) (lf 548871) (lf 548871)) (node (lf 26940786663461) (lf 125356540198966) (lf 26940786663461) (lf 26940786663461)) (node (lf 12249124504285802504266) (lf 909804095509102604) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 17181802684)) (node (node (lf 112710479093893) (lf 10469687324) (lf 112710479093893) (lf 112710479093893)) (node (lf 11745452199) (lf 8412724216084984234060) (lf 11745452199) (lf 11745452199)) (node (lf 66526426882121) (lf 1044939577087213588) (lf 66526426882121) (lf 66526426882121)) (lf 3178801)) (node (node (lf 819742003734659206) (lf 704552) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 9076653868811560468630) (lf 972854491231649800) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15906709733) (lf 855768595756744730) (lf 15906709733) (lf 15906709733)) (lf 3441009)) (node (node (lf 14966579355) (lf 837769590141796404) (lf 14966579355) (lf 14966579355)) (node (lf 1153027620096901296) (lf 972868784883023880) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040902862) (lf 8191327236412815376420) (lf 16040902862) (lf 16040902862)) (lf 327687))) (node (node (node (lf 1597579) (lf 1035913683047612444) (lf 1597579) (lf 1597579)) (node (lf 6862972516324592599178) (lf 12482953274) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989319) (lf 936849886958714892) (lf 6375989319) (lf 6375989319)) (lf 3178761)) (node (node (lf 1433739) (lf 1008900880973791272) (lf 1433739) (lf 1433739)) (node (lf 106114751783085) (lf 1035953265466703958) (lf 106114751783085) (lf 106114751783085)) (node (lf 1654938) (lf 101165136347158) (lf 1654938) (lf 1654938)) (lf 3473723)) (node (node (lf 1261056276323024904) (lf 900814488306352172) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 105015911211163) (lf 127553281097736) (lf 105015911211163) (lf 105015911211163)) (node (lf 135805324288167) (lf 972868784883023904) (lf 135805324288167) (lf 135805324288167)) (lf 3391869)) (node (node (lf 2885984291) (lf 1008916274136809524) (lf 2885984291) (lf 2885984291)) (node (lf 1876169) (lf 114361557975048) (lf 1876169) (lf 1876169)) (node (lf 811059) (lf 1044949473899970598) (lf 811059) (lf 811059)) (lf 123154362794036))) (node (node (node (lf 1351813) (lf 918820090991247388) (lf 1351813) (lf 1351813)) (node (lf 11068532857727317475340) (lf 123158187999296) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436448841) (lf 7969669061156398088212) (lf 5436448841) (lf 5436448841)) (lf 3490073)) (node (node (lf 5436088337) (lf 837769590141796392) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 136354877866086) (lf 12550824099) (lf 12550824099)) (node (lf 12986944728738600517664) (lf 7305658333195195957270) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3457353)) (node (node (lf 18143888236565) (lf 102266124582956) (lf 18143888236565) (lf 18143888236565)) (node (lf 34638576148511) (lf 84664543035400) (lf 34638576148511) (lf 34638576148511)) (node (lf 136355080093924) (lf 972886377069330464) (lf 136355080093924) (lf 136355080093924)) (lf 918820090991050763)) (node (node (lf 55528357404707) (lf 1026943867054456884) (lf 55528357404707) (lf 55528357404707)) (node (lf 127007486189767) (lf 127557845057544) (lf 127007486189767) (lf 127007486189767)) (node (lf 16712130791) (lf 8191246178216592326704) (lf 16712130791) (lf 16712130791)) (lf 12886007872))) (node (node (node (lf 352267) (lf 8412580074508629049372) (lf 352267) (lf 352267)) (node (lf 8707709976289488486540) (lf 8412724213885960978504) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839151123) (lf 101165002129428) (lf 5839151123) (lf 5839151123)) (lf 3211559)) (node (node (lf 1220629) (lf 105558888153128) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 114361558327376) (lf 101717107957911) (lf 101717107957911)) (node (lf 6778806307) (lf 127555698081814) (lf 6778806307) (lf 6778806307)) (lf 3375461)) (node (node (lf 86321998758028) (lf 112161729380396) (lf 86321998758028) (lf 86321998758028)) (node (lf 1581121) (lf 118753161641992) (lf 1581121) (lf 1581121)) (node (lf 893005) (lf 828759099465662500) (lf 893005) (lf 893005)) (lf 102258474024971)) (node (node (lf 125355869642884) (lf 900819986804178998) (lf 125355869642884) (lf 125355869642884)) (node (lf 119311039013063) (lf 7674521151578461880332) (lf 119311039013063) (lf 119311039013063)) (node (lf 141303956054201) (lf 999917876880851032) (lf 141303956054201) (lf 141303956054201)) (lf 13690830859)))) (node (node (node (node (lf 77978150488493595035746308) (lf 868363) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333091880732508196) (lf 7379562422871689527354) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 114912724082829) (lf 7674584201973245181964) (lf 114912724082829) (lf 114912724082829)) (lf 141303889002688)) (node (node (lf 7527046280383705464964) (lf 1026906484061798428) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 1026932872340865100) (lf 16040452263) (lf 16040452263)) (node (lf 6510288969) (lf 7674755343157132083220) (lf 6510288969) (lf 6510288969)) (lf 3375413)) (node (node (lf 819742003734659206) (lf 1117015860944044072) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 81366008102920) (lf 136352328261814) (lf 136352328261814)) (node (lf 1062977070778040484) (lf 972878684917268506) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3359091)) (node (node (lf 2214846493) (lf 1008906378532012084) (lf 2214846493) (lf 2214846493)) (node (lf 1630403) (lf 101166478606344) (lf 1630403) (lf 1630403)) (node (lf 131407076245678) (lf 7305703377987562766374) (lf 131407076245678) (lf 131407076245678)) (lf 94561490010123))) (node (node (node (lf 7158066364012550996100) (lf 774704901304713244) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 12483117114) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027448519) (lf 7674737324360576057356) (lf 14027448519) (lf 14027448519)) (lf 3244301)) (node (node (lf 1695879) (lf 1116987273641295912) (lf 1695879) (lf 1695879)) (node (lf 97318457409680) (lf 868438) (lf 97318457409680) (lf 97318457409680)) (node (lf 1826911) (lf 972859988789952534) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 10404098780955983101962) (lf 94565113954348) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 855787295844155546) (lf 747680004065902600) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 135805189808295) (lf 127554757672992) (lf 135805189808295) (lf 135805189808295)) (lf 3506557)) (node (node (lf 11208532131) (lf 13422362676) (lf 11208532131) (lf 11208532131)) (node (lf 15369609349) (lf 130854232637448) (lf 15369609349) (lf 15369609349)) (node (lf 1859763) (lf 7969786166841337839658) (lf 1859763) (lf 1859763)) (lf 918834384642424843))) (node (node (node (lf 319495) (lf 10469408796) (lf 319495) (lf 319495)) (node (lf 130303739125925) (lf 12885770304) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573325) (lf 6125012668180596998164) (lf 123709085573325) (lf 123709085573325)) (lf 3391773)) (node (node (lf 14027202705) (lf 1026920777309929512) (lf 14027202705) (lf 14027202705)) (node (lf 1387172460461703188) (lf 82471224000520) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123710025179345) (lf 6494019608349008805910) (lf 123710025179345) (lf 123710025179345)) (lf 3375437)) (node (node (lf 51129505521685) (lf 9150449846254446313516) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691405487) (lf 891797393312530440) (lf 106115691405487) (lf 106115691405487)) (node (lf 136355080077512) (lf 999917870841004064) (lf 136355080077512) (lf 136355080077512)) (lf 10470088732)) (node (node (lf 55528894308389) (lf 15435874356) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035941177416278150) (lf 5534689831825006821388) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1693419988264583256) (lf 1044953872617635888) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 109960491614280))) (node (node (node (lf 1400971) (lf 900805693153017884) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 123158724870216) (lf 3288719403) (lf 3288719403)) (node (lf 48934106587159) (lf 972858889278324756) (lf 48934106587159) (lf 48934106587159)) (lf 3424553)) (node (node (lf 3556941829) (lf 1116998268757737512) (lf 3556941829) (lf 3556941829)) (node (lf 101717107859607) (lf 972891876976427088) (lf 101717107859607) (lf 101717107859607)) (node (lf 15369789635) (lf 1044943975268007958) (lf 15369789635) (lf 15369789635)) (lf 3539301)) (node (node (lf 103364630315148) (lf 11543429164) (lf 103364630315148) (lf 103364630315148)) (node (lf 175926222913568) (lf 747687700647411720) (lf 175926222913568) (lf 175926222913568)) (node (lf 7315497005) (lf 1044931881579446308) (lf 7315497005) (lf 7315497005)) (lf 109960223064104)) (node (node (lf 56628540203047) (lf 8265060179407863906358) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044953874766045382) (lf 6125012663782550487052) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 1153058410315055288) (lf 7969930297422576746566) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 136348502523990)))) (node (node (node (node (lf 1335429) (lf 774704900767809564) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 8265042167208377647162) (lf 1400875) (lf 1400875)) (node (lf 15906513101) (lf 7305676342096147333132) (lf 15906513101) (lf 15906513101)) (lf 3219847)) (node (node (lf 385055) (lf 136349911810076) (lf 385055) (lf 385055)) (node (lf 3288719401) (lf 1117004865827848268) (lf 3288719401) (lf 3288719401)) (node (lf 16711950553) (lf 1044957169273520148) (lf 16711950553) (lf 16711950553)) (lf 3506485)) (node (node (lf 2214780937) (lf 1117018059967332392) (lf 2214780937) (lf 2214780937)) (node (lf 1531963) (lf 792714901499052040) (lf 1531963) (lf 1531963)) (node (lf 13208400242012121219110) (lf 792723697592205344) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424633)) (node (node (lf 6509830173) (lf 900822184887795764) (lf 6509830173) (lf 6509830173)) (node (lf 15235342531) (lf 101166881308680) (lf 15235342531) (lf 15235342531)) (node (lf 202317522370640) (lf 936849888703545382) (lf 202317522370640) (lf 202317522370640)) (lf 94567060389932))) (node (node (node (lf 1409392645) (lf 774704903586414620) (lf 1409392645) (lf 1409392645)) (node (lf 24741897609229) (lf 109964048269376) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 1071984264059142156) (lf 14966972619) (lf 14966972619)) (lf 3162383)) (node (node (lf 7600842271574581133446) (lf 109955995041832) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466419) (lf 15033253984) (lf 1466419) (lf 1466419)) (node (lf 1843297) (lf 6125057705276382412822) (lf 1843297) (lf 1843297)) (lf 3473729)) (node (node (lf 102814874558611) (lf 7527091331768779194412) (lf 102814874558611) (lf 102814874558611)) (node (lf 12685107373) (lf 855766396733407240) (lf 12685107373) (lf 12685107373)) (node (lf 9076843046387410583718) (lf 108863999754272) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 105562176487435)) (node (node (lf 11476983971) (lf 112157300195380) (lf 11476983971) (lf 11476983971)) (node (lf 47833655337027) (lf 972886377069330440) (lf 47833655337027) (lf 47833655337027)) (node (lf 958517) (lf 891813893100847152) (lf 958517) (lf 958517)) (lf 864793387331960843))) (node (node (node (lf 1630343) (lf 8412535038512355262492) (lf 1630343) (lf 1630343)) (node (lf 130304007577765) (lf 8486421118188385828936) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085524113) (lf 7010456383720266088468) (lf 123709085524113) (lf 123709085524113)) (lf 3178785)) (node (node (lf 1812111379) (lf 864793387331960872) (lf 1812111379) (lf 1812111379)) (node (lf 30239992635415) (lf 936830094205911060) (lf 30239992635415) (lf 30239992635415)) (node (lf 1153045214564909264) (lf 7305703369191469744150) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3342673)) (node (node (lf 10478164982626875818004) (lf 8265042159511796252716) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 105015911309487) (lf 127553683800072) (lf 105015911309487) (lf 105015911309487)) (node (lf 109412288176133265261412394) (lf 130857453862944) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 94567328481320)) (node (node (lf 88255274378863047984037892) (lf 8264979114614571089974) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535120453641) (lf 828743704692031500) (lf 44535120453641) (lf 44535120453641)) (node (lf 141303956300009) (lf 936857586492899398) (lf 141303956300009) (lf 141303956300009)) (lf 1117002667811340360))) (node (node (node (lf 80999653353768227677749252) (lf 109961632350236) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3154468903) (lf 126457259802696) (lf 3154468903) (lf 3154468903)) (node (lf 47834326425623) (lf 828753600833699860) (lf 47834326425623) (lf 47834326425623)) (lf 3195179)) (node (node (lf 1237015) (lf 1008918473160097832) (lf 1237015) (lf 1237015)) (node (lf 105015642841239) (lf 693631310173929480) (lf 105015642841239) (lf 105015642841239)) (node (lf 1035953273856082082) (lf 8191327228716233981974) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391851)) (node (node (lf 4228128799) (lf 1026915280154820652) (lf 4228128799) (lf 4228128799)) (node (lf 141300197744817) (lf 891802890870751240) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307430383788) (lf 972878685588357156) (lf 130307430383788) (lf 130307430383788)) (lf 123154362794024)) (node (node (lf 88859811120685952352403462) (lf 1026920777310191670) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893214411) (lf 7305604284502109274124) (lf 13893214411) (lf 13893214411)) (node (lf 1007675) (lf 1044953874094030918) (lf 1007675) (lf 1007675)) (lf 1035951068658057312)))) (node (node (node (node (lf 1335431) (lf 918820090991149084) (lf 1335431) (lf 1335431)) (node (lf 90067113590792198824411146) (lf 918836585679126586) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1062963875027697804) (lf 1044928581433901068) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 3449251)) (node (node (lf 1302673) (lf 864785690750451752) (lf 1302673) (lf 1302673)) (node (lf 3288702993) (lf 1035951066443415638) (lf 3288702993) (lf 3288702993)) (node (lf 14966939803) (lf 7969687076654419230742) (lf 14966939803) (lf 14966939803)) (lf 3522871)) (node (node (lf 5972959253) (lf 868392) (lf 5972959253) (lf 5972959253)) (node (lf 11585104749883086422042) (lf 909808493555515400) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 135805726957799) (lf 127554354970656) (lf 135805726957799) (lf 135805726957799)) (lf 3539321)) (node (node (lf 6509830161) (lf 1026926274868150324) (lf 6509830161) (lf 6509830161)) (node (lf 15369609411) (lf 999895880608120840) (lf 15369609411) (lf 15369609411)) (node (lf 974947) (lf 7674737338654227218470) (lf 974947) (lf 974947)) (lf 102258474123275))) (node (node (node (lf 11074117765) (lf 9150359765465805717532) (lf 11074117765) (lf 11074117765)) (node (lf 59926403915789) (lf 1026926274868330560) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845519) (lf 6493929535256949604372) (lf 16040845519) (lf 16040845519)) (lf 3293455)) (node (node (lf 2214731785) (lf 125351036878888) (lf 2214731785) (lf 2214731785)) (node (lf 3959873587) (lf 1117018059967381604) (lf 3959873587) (lf 3959873587)) (node (lf 53332689952801) (lf 7674584207470803320854) (lf 53332689952801) (lf 53332689952801)) (lf 3162439)) (node (node (lf 12550660251) (lf 100067101294636) (lf 12550660251) (lf 12550660251)) (node (lf 12684992669) (lf 972859988789870600) (lf 12684992669) (lf 12684992669)) (node (lf 128108608659657) (lf 15570763808) (lf 128108608659657) (lf 128108608659657)) (lf 85764591550475)) (node (node (lf 15235113123) (lf 125351037157428) (lf 15235113123) (lf 15235113123)) (node (lf 56630687899719) (lf 972891874627551240) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121147447) (lf 127555698294832) (lf 8121147447) (lf 8121147447)) (lf 12482723851))) (node (node (node (lf 4899282953) (lf 7527109337371195686940) (lf 4899282953) (lf 4899282953)) (node (lf 130303739076749) (lf 1008916274136924232) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322190992) (lf 1044919785877618708) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3178789)) (node (node (lf 12013707411) (lf 102261695397928) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 118755510911008) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1859683) (lf 891813891356016662) (lf 1859683) (lf 1859683)) (lf 3440993)) (node (node (lf 86322065875085) (lf 918828887755554860) (lf 86322065875085) (lf 86322065875085)) (node (lf 864796144299327646) (lf 12348293128) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7315742821) (lf 7969741127546529169444) (lf 7315742821) (lf 7315742821)) (lf 100059182333959)) (node (node (lf 125355869642914) (lf 102266795671606) (lf 125355869642914) (lf 125355869642914)) (node (lf 1477229061658451976) (lf 6051207673089068548108) (lf 1477229061658451976) (lf 1477229061658451976)) (node (lf 136905775456441) (lf 127556906319946) (lf 136905775456441) (lf 136905775456441)) (lf 1026932874287022156))) (node (node (node (lf 95118293082253) (lf 112160655638556) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702699) (lf 1026932871938097228) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 1044931880505704468) (lf 1777753) (lf 1777753)) (lf 3440941)) (node (node (lf 5838725143) (lf 1117004865827602472) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361651925158) (lf 792710503452475400) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1603345245797105700) (lf 1071984264730230806) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 3285391)) (node (node (lf 6375596055) (lf 126455380754476) (lf 6375596055) (lf 6375596055)) (node (lf 9445602264933595545776) (lf 765703198936973320) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 7449960495) (lf 7969885242734605287460) (lf 7449960495) (lf 7449960495)) (lf 126452897726504)) (node (node (lf 1035923583015338118) (lf 8412724203990356328502) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1679437) (lf 738667307118886924) (lf 1679437) (lf 1679437)) (node (lf 1711434936395595868) (lf 8191327260602071187536) (lf 1711434936395595868) (lf 1711434936395595868)) (lf 15033524320))))))
set_option maxRecDepth 524288 in
private def p24813 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1da1e2c051078907d602781f483ef013c0fb41f3809e07ca1fac06907e901e6031807880fb018c03e44078892101a168c5b705a10b3e2db82ce85a716dc16942cd8b6e0b322e8c5b30ba10c6e2fb831a863f17dc18f431d8bee0c722eac5b30ba914062da850089f716d427d44fd8b6a13f2362c7190d8919be38c866e8c8b1c6432246e38e321baa368c7290e4d1b2e39486d08cfb1ca433e464f8e52193a31bc7210c6d184639086108d7b1c8436546bb8d7a1aea34cc6bd0d311a1635e86848ce71af433946558d7a1952370c6e30dc11b5637186d48d931b8c36446538dc6194a37ac70b0df51bce38586f28da71c2c36946c78e161b1a376c70b0dd916a639985a88de31ccc37a46db8e661bc2357c6af0e011b5e35786d68cc71b6c331465b8dfe196a30ac7230c29198639186608bff1cc42ff472b8e5e17fa393c7270bfd1c3e39685fe8c3b1cac2ff45a98e1e16a2007c61d001d185630a800e8c2318440074e9980aa3a62743c5b71d0d39b62e38e6c9c9b01bc726409380d6024a047c06b011d07f602a81fc87fb01c41fe420180aa08020ffc05503fd080e02a8202845f01bc117422780de089a114c06f045108ae037822a9c3b01bc70e422d80de08b21e5c0570795043e029810e811b01ac046408b80d6022a048c06b012104260298108828701b40a143cd80ae0f321e7c057079d38c61ca8e30840b01541024ee58ae2181a771c41908b93b8634a86818e161a0276fc5750676098a741c273018a0da415246779d0619da388c60d06763852355c0a10b1d0f4602b83d08cd317a424e43858cd21c44355437d870a180c1be4edd80c602f411c803900ed3b6e1348ed981960aca76bc1af03c5164614585909dab10ec29d463d847202f434340998c7a0262769c57b1415189e0678431016d184e309807a8c3318643134ed18e1a1af435d836e9d9f01bc13f80b69d9b028c05a82ae9d9700c403d4ec981460aca763c4390b193b1606d8ec3808a03d2760c09f01620aba75fc29b053a23c231bc63701313af673b81f29d7706c41354eb9808603d275bc0b301621632356c6ff0d59185e00780990c2e185233dc6db0cf53ad606d8eb08217014c0854eb3816a1182758c05303160422757c1b104cd3ab606d81069d570dd415946138c260262754c1b103b918e631c80989d4f0ba41c14e7f835e39fa752c18505060d82750c0b11d41087e033821e9d470a641b74e9d84c609a40658e9c8d471ca43514ea1813e0aca74fc5e906290f2602b842f071e0f22319c67b0db618ca74ec28105653a6e38b86b49d330a040fe4e978ba23a562ff87150e521c9a749c6950ce31c2c3384e759cea068a748c05301b6042a747c53d0a1d3a36150836a8e2f1c6438b463f8c7e0262745c5b702220b3a744c5b705760b3a743c2bb059939ee219858c8d870a442c6410780a6062408346758e4219d2320c7110cd118a63888628821b014c0864103809a026432081028d431ccc350466b8b6e0b3473385d08c5b1c8c31646658b5239ec373461b8cce1c8c33b46138c6e1c8431540058cca19ac309861b0c4e1b0c002463b8c760262002c00500c11b0638886c09d0b01dc152862d1d071c8c3444e8180e210b405b46418c821c4431d468d8c361a32002c005078539fe146805505d207f2366c3e107651afe0e78a9c8c971c8433246498e46192230cc7210d7d185e3918638800f04bc324864b0c2e186431c86cd0132001c1fa4e75813239d432b4e7d86ca0a0c1c34e7b8e661c3a0f3c06f03cd39e630d866a8def1ca437b410785d6041a73bc66b0132186c31f41e7851208aa0efc1df002e079a343c2a501321a1c73ac7210c6d1c2602a828d035e07f2310c6210e1139ce02b838f079939c600c802d03b91c9639285fe86bf10ec26b435d86be02c41ae469f81660d82312c6250d3d396672c86a0837706e40dd85b09cdf040459f4e6d893239ae2a085ea9cd312ac0cb84c69ccf1c54348c7290d21187e38b861f0d6a0daa72dc18d1cba0d82264c5ff0992396c3934e658b92182c18485ee8c471b8431186b906d9398e719802e9cc311fc2354e5f83420db2358c6b10d371ccc34d4e5d816a12d272dc7290db93966399868e9c6b0b3c349c5ff1c6a1a4a72bc10105bd191e31186469cab017c2448b3e8db31ccc36c4e53865a0cbc16382289ca31c643494e4f805200ac27b4081810205aa0cec2a3033a0dba726c2870451392e24b86090bd51b7e2e78463898a1c5c38c86de88b311640518462836706cc0d883309c93036c07a4e478c1217ca722c0f50052078a721c3370661390619d86069c7f0f545dd4e3d80ae0f22292c51b0a4a16c271dc0a9015e00ba71cc5650b6a140471bc5ff0dd638d638c872a9c6706cc0da85b09c63015c21a83c89c5f015c2f585c707a138b621f80b69c57171c2f84e2988621182713c2850b1d389626986069c4710bc02b83e1071e0f2a710c33f0c0d387e19e86069c3b06dc1134e1b8b66174427e8e198e2a1ba639486e89c2f17fc340870b0e5938562ba86068ba716cc2de848b0ba5384e2d9848d0ba938462d985bf0ba5383e2b4829d0b3538362fb82bf06860c6a102c1b7050e0812203c5670952101a705ce0b13ce12344fa4e0b8906121c4f44e09853a15a412145cf8b66173a545c44708962a2a703c3bf07b9) (q (ReplayFast.packedGroup 6 0x3c3c3ba82a11b79412605780ab0969411e05780ab00a6411c824811b096a3392824c0af015612d46f35047815e02ac25a8baaa08b2ea408c8b3499fb02bc05584b519f9410680e90411632014c821c111166941060298b5f203b407408b811d188140766338113194d355659e8111164133f624c901d0bd233f480d8bc099fb355467e501d893240726aac1171aa931c6089811718e140fe0298b41207e2da267ec05319f940fe0888b24a07b163429c503b80ae376a81cc20717413dae19f8f6aa06f04ec0b450358fa206843e05033822e0474622476186121d82818c1010f9940be056809d056540b65e18da7041236123b0c77502021d82815c20b0412359a814c76f204f1eb40f587d4a04b015c02a902389da14da810c20b1b6d407e008801f03c540766f1901b815e0274230501984e21c2a002c00503e51ac6358836ca02f0cdc19641838306042280acd35041634a2809c2872023093415746ab81461aaa807c0d7029604ba806c1bb03f9402e19c8606a01301340bf863ea00f037c802c01701e9400e04e809b07220114017500184ee07da7ffc045076611a41f74ffd82be3d7a7fdc1611ebd3fe608483069edb0cd47b64ff78e2a1ba427d4e418c1a39027fac5c90a9217aa7f9c4e309f53fc67f886ed09fa167c2d385d11cce0b427f8c6950e360b442d085d09fdf1c142cd4fed8c0a05ac0b4803d011d3fae2b780750dab1c3c369840a880f12a436a84069fd315ec27485529fcf0cfc2ba808904cd3f9602080929f8b16dc7e24fe38b8e3f8630585ec9fbf187472882cc9fbb125c2f74fdb888e165a7ecc33d02d5114e22984dc97af319c62a814917ad3f5e1678fd58d321c7c2e74fd38ae6181a7e8c55d1d2d3f3e27e8fcd8dda1a527e5c2b901da0b3a7e4c2b9059d3f1e7288e8697a731840a48bd29f8b1a4c7434fc381520294038806d096a12927e0c7150d223a1a7dfc5bf1d2f16cc74b4fbd867a3ee272bc5c51cad3eee038806d094d3ee6035806d02d53ede28c85b09f6b18842cb4fb38e1e1bb427d4fb184ce341e053809b056531a6009802503c5301679c855497eb17dc3684bd997b22fd2312c5bf0c492f665ec8c69029630125facbf51a0d1cae2b3872a98af1a6462b462585be173c312871e9f5f118420f4fad857638d27d5c0a701360aba7d4c6210e1d315e38f85d097eb315c0a68bf497b3051c0a48bd89f4f0a1c0db81fe9f4b0a047cf4fa38082023a11fc5b70d221b4411f82d2837b06f40df85b09f43019c137863e9f3f06bc0ff4f9d9e960cfc0464f9b896a3e6604f845e8c23013c0d28610898702f40628af8897b12f42618bc09f2f061419381429f2b10f41e74f9384fe0aba7c8c5651ec93e3e7028dab0a2637da7c6c5011f1738642e84f8989c613f2797cf2f0aa93e1e2cc8f858c421c6a7c1c30b0bdd3e06119821e9eff1b843954f7d851a07f27bdc1a7046e087a7bcc4f31eef172c2d8467784de0a9433b821e9eeb060c070810e86b70614193828906b53dce1b083251e053dc612d82b58196023a156c2b501420ab27b7ce510d693db61a682c106553dae044816e9ed30a0c1b24f67870e3c0426e4f6589c213f27b1c6db0dcd3d8630586069ebf03740a1464f8c9e1b727aec28906c53d6e25883fc9eb3125c2354f57887e163a7aac0cd08bd3d4e37186f89ea316dc3874f4f881a11627a6c70f0c42166a7a5c0cd011d3d262af8f308e4b022409d816c8aaf158c39286f10aad3d1e3528e511d113d16329872a9e8711242b3840889df13c4277802e82b312ac0ac4f418276128a74dce9b06d93cfe14e82449e7b0cdc3034f3b8d0a091a79cc6f50e1d3cde2ff859d0b9d3cd619a86069e670aec18f4f2b80d2018c7954f3180d2019c7944f2f8e2e1be2796ce950b9d3cae224840882b30194031819b02b13ca627185589e4f00540ee43e3871e0f8c71e4f258082023230cc04303c50f0e1e1861900c1162e219858a9e47060c07081429e43028c050858c9e3f0a0c1574f1d855e3c6e05a845c9e33027c1574f178312042278ac0cf055d3c4e21884b4872f0e5c2d8426584b60992788c64103e13c3e06782b29e1b1bec785c02901e93c261bc86069e070d841b183391e053c1e14282ae9e0b033c22e4f0385820cc21a8c351016d3c06141818d0c4d0a460c682909c5b10ec1e84291852238b277fc43b079d3bf61c78efb887638f2397c2370e5d3be61d9802d03c53bde16686910d660daa77ac50b1de717a42a7425d84be09743034ef1871e38f2777c2d506193bb601683b29dd7133c23041b383660772774c65703453b9e1c783d09d97007c0ee4ebd813e0d92742ce3303c9099620d808e84c3099430282609c8b15943684e3f85220d82399ce3709f91cc60c4810c8e5f00e40d380770c660882396c5ff0d760db21c9c3930b611ca634d868e8e4f1cac37084c48e4709c41038721817a00e411c87188dab1b54395430581b6042217ec2fd0b5a0c12003c069000d1c660318e848c7b018c31e461380c6184a385c04f1d79001602880048e03010c72246ff80c63b2a37dc04303b91bae1ed8e3e80c3012c03045578bea155a2acc5f50ab115562fa85548aa717d42a944ff8b6a13fa096c065025907c602781f080f7018c03d422180ce0882097c065025d04c60328130878701441e1407780c6) (ReplayFast.packedGroup 6 0x1c543488fc888ef015c02a801f1b3e2ed423484769637121c3f44803976e11de31f905b08ee200a565c05700aa36848278d9e900735fc1ed8d7c8c7f37cc1ed8df6835b06b423dc057163a014c621811718d50e2e1e9901a835b0f4c057809d035a0f5c1ec838b192a324c7758c96871706b423183d30716406c1eb847b208231d223dc05518f211de1048776871706b41eb805307160e348198c6c871b133c235438b80a631c462442db815e027422e42d78a162c420d6cb2507a606b400687d1093a2c8a0d6c0551626014c5858b1900922c3c08c8b23099e2c845938421018e1fc41df847708f606b416d82d700d2019458f849f16190b6e02a8b13015a027413d827116363aac58b42d782ea18fc73c82da835b2c8c58c85e9159a01545898acb034a06b416b8b110dce1c4c28584ff0b9e200a16dc10103ed0b5e0d681ab0b51002e289827d0c761b041e2800b071a0e2c08182db05ae173c2d48712a0cb2c8c1ea8b20a0c711845904463896e118a7f0c33d01e9118e0068fe108c5084634a86710421118e006844b08c60f4c057809d08c212745df506189c6157c27e505989da143a81cd03917151b26364871ca0af02b404e854f0ae60aba07cc271009218fc73c80f903e1118e23184cb87a6003424e446388960f4c82c83d908c6175438e86e120ae132a82fc4e109f5415e057809d00a6118408b8cf288c741641ec905708c6112c1e9800d015e027402a801f08c2369482d8d8304121e1282eccf3022e352a82dc50b0c3141660068fe108960f4c057809d00ae416a82bd05720b1416e2308deea0b30f4c0068fe100ae003424e8df6a0af0f64231844b07a602bc04e846908c23802231c44b07a602bc04e846320ab118464945398d220b4a29ac5390b5614d2231c44b07a602bc04e805708c61184644446388960f4c1ec901b08c600342a7446380aa31e400683ab0a1631d410487850ee217542548462a0a3338c08b8d3ca093059404550418a16407a81dc5070c0d40d602b80531956044c6354fe1891a12043f74b478756153a1a2c34506352bce05680ab06e20d8a3fbc7150f631a4416647a5839e3a1a3b0c761161e2bcc0a48b0c8ec31d8457c814b168d1d860a6814715ed0f0e0e8856d0a0100363d887a5001a17a47f0400d8f4a40ec0068117022611a4639400d8fee1d843d29035015e02ac02984b51961000e0068003078540ee05580af207612d45b4503b8fee1d843d29035893240d23fbc0ab0f6202bc25a87f6a06f014c5a15031867240da812c05320811d863d287610bd21ec47f0c0af0156126425a87d920760f5c5d540f981fa03e430b47618f4a1f5424c87608fab17241848fe08ec31e943d887d5204a014c3b083d7168611a45938dfb82222daa3b0c0571776015c029805f0ec233ba3fbc0570fee37ea812c7b1209240ec3fbc3d717951f563d68053206201543ea8ccc8fd73f4c0f147d58f46014c008801f0ede07ac3ea85c7204a1f4c0f181cf19851e963d8844100ae014c3d2905120ae39943f583ef0f5a41243e6810119ed1fae3f590571cca41443d287b100aa014c82c87ad20aa1fdc8188cc8a0b3150c82ac7eb20aa1e94008801f03c637346edc2091bb51fae82887eb0f61415e82a90510f4a1ec422080570fd6415c1f790352092353a82bc09d015a004400f8dcd0412082c6ed81e30a8640d41598d32a0ab1e948248bc4a0a31e943d8904920a1414e1508b9ca0a3015c5e283d71be9411e02b805307ae332e67687f5822e351a3f5c7eb0eed1e963d887a50eee1dd424087eb8ede0e8c22487708fbf1ecc597811916b51ece02a80530f4f046c0918ca28f4b1e943d8844100ae1e9c3e883ef0bbe411a3d3ce650c1617ac3e88ccb0f651e963d8844100ae004400f87d10f4a0fbc3ef854303c641443f547a58f4e12143d247df8882015c1f785430fea11241d187dea0a3073c04e80ad0566014c8288b73023632ea828c05700a6082c596905116ed3bde15c8ef6a04f0a841b747f78a7a409c22587f6996f11d465b505188ea36f26c7c05700aa2e0c6adcd5b041a363a827c05700aa0f541ed8b82a04f14f42a19026a09b081c1048b9c9bc73f341664ddb80a633966608b7b022e34723f5c011003e078c6e68ce50fd612143bb87a7039e1fd26e6c05500a62e1c67eccc9022e349a672c05500a633923d9c7d10a861fac008801f03c6015402984850f661ddc3d387f50202073c65b47eb8022007c0f1805500a61dd43d287eb039e33965b7811b196d332e2a08ce520951f463e887e9091e1f323e8c48509121f423fbc7b303d61fda3d8d04919fa332c0298cf70f621fb408b8d4e9b8f3c3c6e64ccb99fa1ec466587ed00a6048c6584ce5890a1ecc3fb81eb0eed332e67e87b102361fb25c4cf0f1b8d1fb602b8053178a2d0423a8bb88f6333f43d88bc500a62d0408c8b688f6333f46728b8900ae02bc056805519960c243ba87b100be07ac3e687ed0b8e150481e4ccb8fd21f146658053034232c2665ccfd0f8a1fa40d0811b1a9d2e2602980551b522e2408d8cca9b7b0a843e24ce599fa41246724cf580a6015c057809d08c237fc67a8df107b2366e23a87cc99cb014c02b80551bce378c6ed8ce51b3611d46de85c70b92412e3f687b103d61dd26decde700ae376c0298ce508ea02b42f7860b0f8a))) (q (q (ReplayFast.packedGroup 6 0x134c2f481ad08f61f4402d80f908f205fc21383d300aa2ed40f083c50832104c63c8c7b191e01a41c48008878b045c5e841e187a60ffc07c85e9176a02e4018817f07a60154024854f0a16078402f811718c60ef463041e1822e319207cc3ff084e0f4c0568053188a1f1420c84d5179e30e4303817901f22e7c61f40f980a62c2c05c80311896015461e80490022007c1058271077a184c0f08c3a80b71f4423d83d3035a014c02d84792036311202dc7d1035a11ec21384d307a6118c02a80530fd21fd480d8c4518f205fc5658bdb082610746478389176231ec034800984e2082c06080490c76016c36080f9078a00240f6810295970f4c80d85e907fe2b2c63d8bb5a0ae2ec68178b8986f63c22565c0b90062015463c80490022007c1058271077a184c63a81e18462142c0f047f5815e027482a47e9815e027483147d1875611ec1eb84d3164e118c3cbc5e908ed11ee231846908f51b2636483dc8e6f1a6416944d388c611a463380531882045c58c44bd8b7a173a231c1ad095e0154029801f08c61fd43cb8b89097a1fa421387370fa22e745df8b3f170e032413884790e72416c8048b7b1cf2069410381f105aa0b645d884d3192e135a3e8c7e90e6e12bc1e9847115961f423f4c057095e014c5da8bb716722eec25d84730fd22b2e26b85e509261fba25ec05700a612f45658c3507b633ac6e18473191130d602b805319951fd623181ad07a602bc04e80530092007c61a87f507b233dc6388c4719b633e4060820b20b6330422e8caf006a0ffc20c8179077a2fa2638c1ad18e21fd267bc05500a631c466447f5986a015c02987f519da048c65547f5986a015c08d87f499bf174473382ce992f02b4055860d06c532261058774986b0e2c0d6805700a630d45db8b3f18e311e43f84c35835a118c257805700a631c45cc8b3908e630d426c4c7188e21fc261ac60d1b7a1dd25cdc60d09b12e2602b8b891736322c1ed8c8897370f641eb8c909713015c8328b1c88c7014c2318b89166a35f45d44b8980ae014c5c48dd90236337a5c4c05307b241423cbc0571afe1e5c1ec8b1b87ae37823cbcdd90ed30f6c6eb473785b62f1c1ea8bc288c706b4231837b205d118e25784d908c50b6e1ec82da88c70f4c80d8463097a1f44269c05316ce2efc59f84bf08f21fa225ec05307ae0f6482e446387a6406c02b84630fa2411c6f74463895e015c0298b63176e12f459c84730fd10b6e1eb8e00835b06b42318b1b0e6e134c16d84dd07a6134c056809d003a00443e286070ed23f8415842db8e6e06b42318b1b09a6137458d87370f2e0f6402982db1aa21cee08b8cf885b706b42318b1b0e6e1e5c1ec873b00aa014c00f82db19b6332482d820b19821da464b8be904721d4a3b4c01d00220cfc07a42db96361cdc3cb83d905b6045c69942db96361cdc3cb83d91b9a1cdc3cb8b1b035a0b6c3b4841904622e223b4c737041606b43b48b9a986715b40e882d317973f34280476997961da216dc3d305b52e6e105875297130f641ff8b89022e30225c4c271041603041ec8049003e00c403d862f0c82045c82d8d1d034a0ef407e81f08e77134c39d83d3170b1f14303473b87b20f5c1e9805500a601240108011003e38046d28cf31b92181c82d80c10416141c6c183b3006a0ffc2ba841d186608e439d83bc8f2f06b42318b1b0e6e134c26e8b1b00a6015c3cb8ced0fea1cda3cbc73700ae014c3cb8d49022e33ba3e2c0af013a31c23cbc09d07a602bc22e8463035a2c6c39b84d3003e416c20b86070f2e2f2c3e28b85067e1d4c3b4c29d0ed12e160d6801d002203d23e2c2930416363a3cbc607003a00447f0805700a640bc08d8cd689a702b402b860d0f2e1f145c284d317112e1602b902f1b860f6c6e247c58c1a02b41eb83d90f8a134c8178dc88f8b371c6ff479787a602bc04e805500a6012400f80c10f2e0f5c1ec87c504162e146ff8cf71c06416c22e8d871a9e0ffc20c803502ea0ef461a4b8580a6134c82e47c59b52134c6d2479780ae01543cb8da309a62b2a3cbc20b0f111cde58d8463035a015c00f87c50e6e2b2c5dd905b16ee1374306902f1b3e2e6239bc01f170a2efc5e3842120b62dec39b84dc8e7703fc3cb473780aa2e1c0d28053167e02b405580490c1a40bc5b38b9d02ea031c13882070e6e2ec41b182d503e2190439d863a8e6f09c40ba804905b20da40f887371ced2e1602a801f07aa2e145e1905b16f21374306902f1736367e10387889aff015c5d28ba907aa2e9a6bec11916bd1f161e980af013a1f1422e4cf5866e050a344c6610d110ef613881a504720ef264bc09d002241221dec61300f60ef4317864103e52f2e00e80111fc12e7e1bc8f0e8fdb081c80c47c5835a118c58d87c5082e389400e8011173e06b42318b1b0f8a103420b87ec973f0ce407a47ed9c4a02ac7fd84a68f8b0f4c05780ad013a015c00f8bc517721fb41ea8bc11796416c26c86010c06183478787c508ba2e7c20c829d04d61e5a638c41708b931ae09d82c106592c6e23481ac89973f5474444638996118c1e980af01562c6c1eb84b519e92c6e05780ab163612d45e24803867e1e6223bc3d30a9d118e23181ad00ae007c23b844108d22b2c58d880288ef118c0d680af013a0f4c2308476989316841674b1b88c6003458d87f8964b) (ReplayFast.packedGroup 6 0xe441fe4611802e006411480b507f9000e28980028b2b04ec252459180ca019c79945578142028c114802d07f9135e21d83e28813112426242458f5609144074247892a135a122c55b048e09142048f310aad16260d781fc8aaf1e742b988068813156c2fa85b71e7109162fa85b700d2019c2ab806900c6019c70b82450b261c3c3698408848f091c2b887e6848f091c40345879e62074479d86fc848f156c12385870aea1f8479884e30df21b8c2698772848f156c033806303a2091c33f8e510d0a16dc16685a50bfd161e2ad879b1e62138c37c86e309a61d5226ac2c105fd134e0e784fc89870a4c1c3447d8502080a23dc029002a078a231c2e5040110e60d7820087eb159427d43c58b5e14da1dcc59b1f0a17521c5c0cd0121001621c85908007000c002438983524002191c55d0ace15945474321a03a2ea216dca770af629e2128c5cb09da14c20ebc1d717861bac5e341d785b618fa0d6c1871ebd06062d8839302ff13d4017417d836e3932083cd5b0416118a081c0e1020d03e607c8103105e073c41d41038396073442540f9902e20940e8881881ab161c05a8588812b010404540498b7613847fb85d08013014c02480d5035a002404a83d901b30474657409580a62cfc02dc11f1655012602980d5035a012402d8b2b07a602bc04e846107ae014c656405b8012047400480d500a6025457a814d00b6012407383d3015e02740b784d308c22cf204ac0d500a62b3c568804908fe1fa400483d307162cf481b844b0bd22ed43fc8b3301b202543a4814f0baa1c542ca86d081b340dc0298055165e0f4c01080110766142c59682070eed025606a805307a61fa4024838b167a40dc2f48bb51666112c044879905361dda02dc04900a603540d6800907a602bc04e805b1656025459e845b0fa20ffc2068af5167600dc212838903c218ac35e83f4812b03540298055165e1fa40d68009084240dc22580c720822cb401d81a5012a2ccc13880d915ea11ec0818b29067e051c3a440d9889600240a682391006134a04ac6051761016e02980e707ae0e2c07c404981aa1fa40d6800907a6036402d804909aa2e12024c033099e0f4c024811d012a014c0558055003a328c6598cb10fa217a4565904102fa06045ee8ca51942326c654820b0642050c0a28640809300cc267805307a60154024811d194632cc65887d11596109c5ee8ca500c602e410582710c7218b433090411942069411c863b01da075202dc0d900a603541e9817f15b21f4456b8af500a6035406c81ad0fd2133c5a0805b084e2cac00483d3006e02ec0a68b4300a60154597804915962ccc13886390c5a18ec03b8b2d04620f120bfc3d30f89040e081809d00a60124008847b011e2ca420980d716762cac1c481730c2d040e0568053003e019c031806516622bd459482510646089a06cc0d50206014c81b80d920822cb206cc05301aa040c59e83d30fd206b481b85e900122ed459980c908420154597847f009200ec0d282070f0a1cd43ba8271077e0edc2de901903e6173c33387130e3a185436c864701b2049c0bc847c820706b406a80530012039c1eb80f9a06632b206ac00902221fbc3f48611001206b40eb83d301aa039c057809d00aa01240898b5b16ca1f143e88acb15f22d7401b84c30206116c1ff83ab01f20ee2081c05516b609c40318ad9099e40fc0bf842708f2040c16a82d915e62d82308c0090c22044c5b54611822200220ebc0090222075a23bc1a50fd9075e0d683d707a61fbc3f481d70cd22daa1dcd01f16b1075e1dc81ad0fde1fa40eb8008877b141c2a741d787a610841eb809d00aa00840088b5b16d62be42f48bb516ba032413883bd0766023c04684f90a0e142c118833f16b2181c01d81a5040e13440eb8b690cc611e439c9008877b0f5c1e98b6b0bd22d1a0f8c66703e10ee60d687ef001203543f4803707ae0f4c010801116d617a41de83b30a0e0ee21dec3ab07ae11dc5b543b989f2018c1eb805516b62dac28580fd16b22d740d28271040e08e40eb865f0c9618441dc81f281fb2e2418a40f9834a09c410380f9077a18bc07e8f1095ef3dfc2664ad989aa181a56bc06500c6019c05680ab003a007c56b8af715fa0c8c113833f02852b5e0328069013a004423d8f9d081e2d4233dc21f0cf63e82565c0ad0bd23c3c82b8b888fdf00240898009022a1fba3fac36f099a1b8435c47ef801204445b347e980121f6e07390248fa302bc04e8ee28d83103422e4641834a09c4390863b06ce18bc3208eef03e118ee11c80768c270a741b741ad801206b430980e72069184e0d6811d0011134e225874888f702ac04e801d0022058c67a808a88c708246b443c580223b2a0f0c14d017601e20d6c0570012014c59c811116c503e611c807a80171c6c2ea400988c6014c234800900160784625400b88d22c9a004c46309a617a41e9800908d206b423d842708fe02bc04e805500a6012407c83d708ba311463c8ad915ae05fc23c87db0e721fbc2ea805d0ace1c6c0058fb481f3118c004846908f606b40298b0b08f21f6c1e980af013a11742238b208013118c234800880b7014c0bc817f165500260d6847b09a6118c3e8805b01f2002459381e1822e31ca004c1ad08f6118c26987d100b603e423c847f0bd200241ef86c70e3617543f7400988c6)) (q (ReplayFast.packedGroup 6 0x42c62b681d105723f3c1664de39bc64182857c29d1c1e13041b750ad8b6a0744855c61d0dc63944854c2cd0b4e13f2742c0471d09429e33e86b297a30a6c10a49818ada157c4c0400b8dda002a2aacbd10aa9386670c85d48cf709bc33d4b618b6a2d8270cce191f113cae1608f2b09a9415619c802920a9021e043816e9afb07446be50a5825605a26becd7d1265428e2248af6a1431b4435986128aab138c2aa509b839e426a84fc57b139d427609d83391e82129c80c9068911f15744474da38bea368a1fcc3f9209d105620a816aa13732a484ccfcd1f11425e15c909583a2424e6f18f889da33b442cd50918d22190a7fdc6e31ff5170e27485c30af607ac28b49778276129a4b1c96312ed423e1cb83d0a11b0a3c8064df7877e37da845c2a107711ad60d086b50bfd422614d859aa10f0a6c2cc508585360ee2841c2e90655420683484a69ebb0cc47ae832c8e930a742cc470385721d2416646db8db61c0a729c3631ca541fe2fa8ac89eef10dc1fe4c9b857238d24dbc1a106dd24be64d89b7125d3cde2768f769e5b3cdc34c82cd0b4a1684796497392e615842b1896092e72a242b78972a0fb16941664f2f9e5e174216ec2b90b7e0b7283dc29906d5406605290189f5f01ac038809b01523eba00dc06d0036418a83cd04f065541de71e8534a0eb01b405280a706c6418a839c06d004a3ca2838c5bf0b762822837c4490896268a836c483134941ae274857b0aa941a621b84b4a0cf0ce40b450658dd61bfe2d986fe936f15bc4db5063865a0cbc037904ea0bb01b4037832ea0af0ce4827802f20ab04dc79450518916124c52f504f858e0b2401744098952102271ac5b71c693cde38f8f36a093033423050478b7a16fc4fa4727889212a43935041875618ba7dac55d1f6940fe241848d14c940de29e85f092cb15744b24ff9869a0b047fc503583960b32812c7070e2e174280fc5370a66406e21e8e3ca03302c40c68e52a01315c48054eeb842e3baa800c5bf0ba13cee2e482c106723cea7fdc29d067219fc124807302dd3fde0e58ca898f316fc63c4ff18da21956359836e82bb066c32a815c9e770cb41958133026e3cea7f5c02f058e06027f4c65502b53f8607682d29fbf08e41694fb58ad2260a4b2c5670ad225927d6c5bf14153e8613a86869f3b120c55746338c6616742d28fd69f37386c38a85a70f613e360e885691f1a0f0c7c5c5a11bc53dfe01e808a8fdb1fb42ea4157832e055a447c9830ada2b0232ac5b70ca2195472885ff0b4a0b3a392c4ab0e4920f6447856d1079193e255864e9edf07440e788a69e7705f47fc4f398b9613d42d84f3183a2073c4574f2b82fa0caa794c331065a0a2411446338b6618ca788c44509893c262dd85bd15593bbe2d98f2c9dd70d041974ee38dc613f2765ce190b9d3aae2358e79872239de02283b29cb3039c7e4474992ea072c488463398f218742d0874880f718cc03d4d5b89d2356a726c1cb121138de67a90609077157c2b1883a9c3b3f3c1694e0385820d5c1954a879bde3f2223bc0c508ed21ee54384a9095621ea6f7c0e708d5375e2568822950f2a1c25688889b8f371c54684ad1119371e25484ab10fd371655984a91525211e42389b3095a2122423c4a90956211a6e1c2c10b9216c230fc61f0ba136f62af8f8b1fe536a60e78ef6913f07440e7889e9b4738dc7f94d9f8b5a07f429d4d8f8d3216841664d87927e04044b74d7f8b6e3f7a6bec1cf1161356e1df84870b9e1c6c37985149a9f13842dd8e1a99ef0ae42e185a899eb3f341694ceb8582332e2e583028d6b1aec75146458d6a191409447f78fee3842658c03f012532a615c82cc8e6f1cdc2ff49638abe258a64dc5630ac224a2547c33505820d34196497792ee15b42b5896492ef25dc2b78a8e92c7158c2b08962992f00fc0464c8f8b7a221a644c141094531ee21683fc98f316dc7964c7585823de2638c395086a0ff2633c2c106b20caa3fbc2b90fed31962e3853a98933a2416782b913b130fe038846b072203c40174c3d8b9e30ee2de85bf13f930d60388391005d2f760cb886694cf12442498a6697b70cec7b04bd18df21b8c7f94bcf81ba03d23a5c3430e952ed600487d88faf00243eb46d98b7a1b625d8c27f045d2e7e144818506c12e160738e8896d304ac7994b618aca1bfa5a8c6090c0d2d1e2de8aa8964b157c7944af98bee16dc7d641bf837e06c42874af38fee175256bc6d10c3a1c547288c490ba11fe629e84ed0ff12b3e0cd815c959713842b28fb290971bdc3828596905f17a45af480389c6134a3fcc5c70a611fbe34782cc8fdb14e438a47e99ede0dba3e8c01903c51f1600f80ad045d1e8e7998e591d0d1e6e1df85148f33173c3bbc5bd13891dce34c82ce8e9b2c94708474b9d3638423a4ce51059d1d0e2d3831e8e7300243d147358896166a392c19b02ad193e0cd84cd0c9e055a38cc1b7050e08ba387c565157d1bfe74a85d48dfb16fc4ca46eb8bea274236cc4831e591af60cd8af68cd312b47f54663817a1c62330c5651fe1197e2188f9a89a71594269464b8ace3caa320c3390e49118e0dc846283c300dc0f0418381c2060a31fc55d1fd118ee0668f9c84cb0334132463981721bfa308c2871c39155e20a82530aad161e03180670e9a1d0c2c3874a8aaf155c308808e8c5f) (ReplayFast.packedGroup 6 0x14523d4c11719810b666cc82d91ba51b6602b8053195e11e46a344cb8b7a132a239c7a908e61f9440887f10db211fc25e87150d2217340558055003a127418a83111ff21e243de8e87039e0e9c40247b58b9a0c4236cc7fb001202bc05584b50db21f6408088088db311fc3ed87fb001202ac02a801d0f6a1f647fc86d88fb7331c3da85bd05721f6c7eb4cc7815a01540298cc720ad20463f288111b4312645da4cc785820c0a3f2c7e50fe21fec0298485188d1f9605780ab096a1fec00e80110f5216dc00487d901ea12847a083a307e21ef43f285f7080f159c20341ef83de145a447c13b06720cb2241c0090f9911ce3fd8473092202bc05584b509061fec23987f10ba6002438e87d90dc239a4663431d85760c72241c4830fe11d3e24890ea89071fec23980090fb2120c36cc7bd0bee0e8c1d387e5100a12a42b586d8890711cc3fd848300121f6425787a90b723d043a784ab01da3f5c2d283a3111e1f92404c483097a1c7432387150d2220240768cc78e9e0e8c1d38f410fca20143de84a90ad617dc36c4809824a3a240cb87bd1e821d3a239c05700aa014c0048811001a17242e387b50fb212643f8847310121e240f58cc7199111ce02b805508f211cc404878903d6368287bc2d5062137ee0898dfaa1eb16bc2d58302a1a32e042898ba4998f11c4663507389da015c02a9072a16f157c85b4ff38c1a136a7efc55f1fe5192e254864a8fd315cc8684655847a3f7a11fc7e91d1108f62fc823d047e19527efc6d10c3a1acc7288fdf06dd43ce15482a7016d43c608b8ceca1df088c1974e9b9d361742876c2bb21d703b47eb44c7833612ac2634a978aba159c54b50e984d609a4153822e9e070bb42d8401b867201b403780a5014e3c0c00d50e7823a044459947cf8916124c3e750e5867a05ba871c4a90db1419e833802ea1a313c40ec850e837f06fc1174daba1a229426c4cd89178e08246d550e18436090a821c8b7091a22f280ed01d16be410c58c50df877e2ac286ec23306d5436e2fb85f5145d36be036806f0661308e301816e983706341964c11982236bc61182371ad9304660882330472306a608cc11046a358a252cf13094941461a1899484ff072c828422b84fe08aa793c27f044d0c6e10d831a98df00a47934c4781b231bc5918117188d036686c80d9167d4366088811316cd435e144822e9e2f0c0c78b82fea1ab2ea46dd820b1b31434e14681fea1a328c41a18a0ca19f04e486590cd9eee129a865c4a109460ff409c8e3aa19304d4251506781e204dc83350c78b9642e42d848d791ae22d2828c9a11d0e284a815c56f049136360e587a29ab336345ba902b1ab140fe81f9050a18b072c10750c383963a1a85cc2c32185363685c8d8ca1870b1401750c180121dba85fc4a702be11aa85ec4a9088a133285dcd991aee08245d450b9841a081c5c050b1975a36fc1058d9ca13300bc078846aa12f022420f4e07888e381a6c6cd8d20562e5a849c2cb0725235e74388d6a0eb037c2d850738a7a171c29b505780a602ac1b082fc9f0701fc0b547c180121f04150876e92fb159c7a6488f8ace3bba1a8c34f06a1020604083a3111e40644be488f81020e8c447897d1e523e0c27190569e7728dc2438a4092fb02041d1897d1e7629ec2448ab09e770b0479d505783a2415670d85a1212538760e88e1c94c310ec1f7497d810225f41d18f29010229844be501994f23fee2438aae94c30e8c5304f83935e121c4e24f298916124c4aa4a6189163ca42498a609e53124c27189e7216226924bec88f1e522b244be89d29e53020423f909d06722d4430490188103427419c80810c1a181c79485769eb72f2c1664f29a13a0ce4040860d082a181a729c6fd1b792bce234816e92fb261484b8a0c87f30eb409d83f8810302044be888f15e525f6447808112fa27426fbc54f1bd12bce6fb87d715e537de2718d7d001525f63cc87150dd23fca3ebc1d113051e5600487948b2b427c6f640818fae0b040408133a13a0ce409d8f29005a3d6a040c08115921f5c16090550b2a0ce46fb897d02d204cc08483209bef020418a497d81021f5c16089d30b2a039c07983a3073a204471b905703a20f342a2897d12da37dc4ad47d7867202043eb85770c0e394c7c147d78fae3e0a7c4cdbb1bc2164c6f54f83867204ec7a08f891eb91f5e19c83a3075a0e743eb9075209d02062ca909d0c1202042d682c11f05020684e833916a215dc0408ffa9e77427419c8b510aee020679d835906ae020280cc41709b93fee84e860906722d442bb813b1ff53d6e7a08f5b094d0fe67dd83f9094d165684e84971302165484e849701ce2b2484e84971302274c7989018a0af0ce48399056a03342641694ffba13a0ce47ae90191ff51656564898513a607442ca50b789c6154a2cac9850b2a294285ac10119c50d8e141836295e72bcc2d3800a9ff73fec0b54e53a13a1834160833902763d0425384b3096201c41fe816b1ca60064050808e9ff7181c20d84da882b0ce409d8415094d1e6e2bd879a9f130ce409990188b2b3fec7c444558b8e182424d8e6a88a7182424d845281030ce4839909d02763ca4040801f016e0fdc2588594889f115422780b6a1672aa436cc5b30db13e2e7c584fc82ff13cc0bf50ad8ada42b2005c00b09f9415e7bc8f3920ad)))) (q (q (ReplayFast.packedGroup 6 0xe347938b8f06322e8a0f2c29107a6183426c84dd01760d9c25b81e5082e09b42128edd047208b4318865b034605d472a8836884b109409187a8845b02ec76e87210c62025c32d81a283cb011405d83671e6a06b407a8941005205cc0d186590cba18b43468edd084e08b44ac81e485230a4408b844d82322e720f2c1e50246045c669442780be31bc212cb7b02322cb20f2cb7103ca2e521c6c123022e338a178c20303fe0bc40dd42d797960b42148ccdb16660f6466b426d808a143477c4227804e0eca10ccb3f176e2ef40ba84250c6d078683a80f4825f38cc30c40f7806e183423480d79d6a136203ec1bd044d00de306803700f313741c684d8806f01f405d8099096e0d9c08880f700c604bc26784d7006e060c87e80d7169e2d2c5a9805108420bac1778b4d169205dc13d8e74806f02ec0398367096e2cf459c901d084200dc0bb8173166e2ca41ba806d01a2439c24f8b3b0806078431a86d7089a00242c98291168900de01b80bb03461964324862d00f2100c59d849f201e2ca2097c07d0176026401b84b706ce044407b860d09b6132c5a0817903461964316807907fe316a06bc1730346196432480d681ef047403ec0990c1a109c26e8495163e01f430684db09ba135c07b817302ea440c0c18ad5188903de30684db09ba135c05d8367096e068c32c86490d5a060c758910301a604ba03ec099084e183426e8495163e136c25b807d01ee2c2a03ecb2109ae2c74593842100a202ec0318367030643f47589103151e00a400a802b01a605cc0d186590cae19243168637025a086403e807707fe00e416b83b2843309b41188219162903de04c84270c1a137424a84b706ce02ec0ba81a30cb218b407b8b27203a3bcc283850b17122c4476e8b16963f01cc87288768997060c2514427884e11aa1b8c119161502661b8846b0132109e2678349894210341a44371884e05140a484cb07a60264306846909b210c44aa8371066a0e1c58f80dd1d85256611a826f05491f6602283b30aee00b430c826086e3183404c84cb028a0524213846909b206b45ec83710fb225645a541e58a1607924acc14912b20f646854bd98c1a11a426c8145035a026426583d30292109c2188955070e2c7e756894092ab0dcc538442789960264306842707020cd44aa846909b20514234804507a60f2407a8145035a052403980db163e051408c8c2892ab109c0a68149220118f6216845c884f18344aa84d90132132c24b846907a60f242138183029a18f45938797822e312a31ec63d0f2d152e188854b16ab0b941788b0d8a3a16c231ec3ab18b5109e0a483d3029a01cc1b38c5d161a2f6462c8179084e012c62f805f16aa3144629863d1dea3132628c3bd17112d56139827b04f2314c6278c51019e404c5c449558132133c235860d0132132c1e9814508622b341c18335035a05140a484cb0132133c1e98b55008a320c08c812312a9320e77e8d1096ab01141da80f501b62d5262ac3b3005603d25aacb1f022e04645aa4b1f9652327c1ec8c9c959b0de4538c607082e3c124aace491651132e2658469008a05145e78954942b09ec31b4955808a25524adc3e1079125560a4814501ea036c4a0c955128125660a28c8292ab048c08c8b2892832d5408b8c9e899705340a881490c1a11ac23f8495092e3e6c79a8e4109960eac4a0895b135a29c456690ac928325043198c550b7a26924a0c5690aca2562265c14d12aa2c7c4a08a150996268a4a0c0751282132c4934f9b813211ac267841718b70d24250495594a601d44aa4c55959a3bba621c09f016611721a4c42d0c5d026630684dd092a125c1a4809914f52c7e4ad807514b5026630684dd09b6135c2348495092e02640a4814d2206060c35683bd164d02663068f350c0e390404c4ad587ae310a04cc60d09ba136c26b80988693183426e8469092e125426d84d715aa3cd43038e41013302640a6814500e6061c0c18143093e005401580e5083e0ecc1a48c55163a2c845858b1f20ae100c79b8a85077e2a5262ac14d0d5b40cc1eb811718850d264ae807514b902660a68149017601cc031836718b2316c62a805108420de41b88c5317b209cc0bb80990d5a43dc1a44ad58c1a1374234814d02a20524566855b0c1a1374234849515aa167c2d085bd14ca271448382cf00be1a5459386ed0a0e13ec5544ad58ab6183426e847f1ddd2b4e00a8f9a959b2b3456a811703062b4a881cc5918b60f5c5865101a03a060c62a4b15844e2c5287fc187028543f60c5810ca1f723ec03a88aaa1f3011c01783a103c9424e033806517e119de0d382330ced415e6c3807513e604045424f9b80560eca7c5c02d0056424a747c60909b90a1e2768e8e836f06dc14381fc9c4f080c058810c886b10d41ca83d0880b1014124488d911a291c0cb886a911b06840ca888c850b0a147648e269eab129c25184c587223dda211c42b084613122c2c42b0b09343e026804f05c130a66148d3d190705340a48c83035a343a734c2930b35212e425859f1f15212e7cd85d083cb011c0f246c98d92173a2a9c84b0aa5331e2078f549023182424d85ea9013144c6ee48058aba159c47e47e58aea0ab23edc1bb04011d5e037806b04c21d5a231c46307a2423c01682f104011f661f08efc81af035c0b9812e8993112426447bd8db6) (q (ReplayFast.packedGroup 6 0x11720f2c1e517291c0e15c90ea8d273b84166453f8aba41aa25ec57b0b2d0fde3498ff6875f0ce4622439f939212f4552848b0b96280c2dc85cf0e2a1a441cf85730e050e7e2e58a03057216e4552848b0b8e12f42e787150d220b340e1871b0d8e1ffc3fd90590a7e24445378ff712ea0cfc303860f1fae039c6268a8d073e02241d783f702d931362b384470772312e10683de988b3d046258976897b2acc4e48aa5091612f438a86e91889312e1529068988b159428081cf122130e60c684b4985315d484e4c1b819a022a601c575212d30062d785ab05fd2ffe19e8382846b08d46d882371add08d611c82351ac92fce2098fa297c71174388846097bf15ec48f4bd9837607fa586c52716192f5e1179017045114be295852f0b610cce80b817d06652f560de822e87cf0f9c0ba410f8312043a5e9c0e30b61030e070810880c3030c03040c9819209f410583d700050a46741836902ee0a4228fc51f1f6d03de07b8bd6977b281c525834314552e5669e8b5f0236329a5c9ce11140d2e3e08d8121024630e25b8c33716e12e365c6823704662f8a5c6cbdf046a32ea3fac4ab0fe92dfe6bc8d9d04122eb25b8ce43030a0caa01bcc25006e2c22474d01516d5207647481a1032e2072474c8e9032a208a072c0e50285289e51389fd068629025a9c8b5113e23aa5a7c4a921452d3622484cc8c6703b43194b4b8b9a0c525a4c49508d52d063018fb8967701ac03786010c0609a259bc6031cd92cc62ba8e208a6316b42d785308cc700c43314b2997a631320a5cbff1a02052c6304b218ae6390258fc2c11b5d01b6037806d0582390a57fc14b18012bf657e8b1f15f608cc57f4b1f846a08dc5b946bd89561af21e2c5ad07892c7605480a509692c5e037806d066e0cba57ecafd16e208e45c64b1585660982168c0a9014e1632108c21105a12c462fa8561095a1b42585c55f21351dce7ef8dbd0dde16843b94ad5894e2b3687f84a093973b2c7ef49c78bfa152a1fbc33f011215d409c8135005e0fdc75d8fe68c4f0cdc313822520f1189e017814120c50fde2ba82a721e60fdc2508627083d26461fb84b10941218625484ad10c125c61348959819602324aac337027605aa15ec5f50aba3bba075c2bd01d60b3a4a0c4ab0da11ec63d885a709fd06ae0d281ab059907d60d2820903e924f62df8c57195120ce45e89c7039a24b23eccf6f1c9a25c235fc6bf12051ea62d382cc8e8b04ec547463d8aca1404377869920fa38e2207c40f019a18f2332c66509f51b0e1f786c30e83106479247218abe368a36bc5bf1d351b0e06683ee8d5b0aec10d831e8d1b13a42bd8f2e8d173a4c8624689894e06b425046598376196233ac2251c85197600b8eec8cb30a3417a81fc8caf00f40494635807a00bc07880928a97073c42544d78ae6143a226c4470b350a960c38c1a83ab075481c8b7c83ab075410582091add07566b0820d1b290306060826f034e00d4119820d054a1a240ea44298c0a05aa012c02d004a007c00b833920f1109e0d78618863300fc7a5412d887e1b0a07bc31901ee04b21c6c0dd09450c660a6812c851705340a38bee800710a4001422d851608ba0bac42f079d05c66bc8dbf040e36720a4cbd5189e0524631412d9806051c5f940f78296341204cc917118607444574097839607344e54059a04a166a01cc0391322072c49e4039839e0734491403784163052000c60d06ce12dc03980bb013200dc23484dd09b203dc0f2812d067a3f64303849f0002109401c837504da3b74391822d0c62083432d81a302ea2d0c59783eb0a0e1524174828d201a171c2a54039817600dc23480f7013204b4306833d0c0e13640398fd9093e0004212803909ba105c0f2843106ce12dc1c18acd074e0fac02c8577046201dc318865b034605dc0ba8b3680b3045c18c40018c1a0cf428680010706095c0ef40018a1a079430684dd01760d9c25b83751cfe09b402c8231049e00040d1809702ea05c401881230cc608661058cc882e3105c0398b4307d61f62000c24f046209b405d86590c5a000403b826f04e200c45bf40598a1a105c2bb40018cba1a3432c862d0cae09b42868417017601cc0318231049e01dc152800100b21f641f583e1043204645a1412d806e11a407b809906ce12dc09682311c8215cc0b8870108490a460d1865b0d1505c605d803900ee18ac31886750cb6068c0b8809702ee05cc0ba894101ba3d7c18b8f7b0522048c669832719d10a4659b8f97166104b601b846901ee04b4148842483cb0e34822412d825a03dc306803708d2136426e8099096e07941f5842683cb0d9c01c81e5046e10c40228a71159a0cd407a80291e4e0e345c74427896e0d9c04c803708d2183426e84d901ee04b401c81e5046e033c213811702323e4c5c9442786323e4c5984319824633e20f2c0bb0e821d1403b8f010c62196c0d1817702ea2cdc0918ce8825b04b407b860d006e11a426e809906ce12dc13681e50522109411c822d106608341f58b42852300dc0228f0c83cb02ec01b846901ee011404c8367096e05d40d186590c5a3b747868424825b00dc23480f70c1a137426c8099096e0f4c09683c903c909b61368123022e336a136c44d166504b61e98431008a02ec1b38a71159a255419a80f5035a00a4069894102e6068c32c8649025a) (ReplayFast.packedGroup 6 0x15c155800d04322dec82b902f1739086610c800d041640bc3c242198556373202bc01f00ae00440f187710432338a155c0570ee2338c029801f0f820aac7eb86d88f8340bc006805500a61e5662d826d024604642128207165d0aae30c82198a860c5202bc473205e003400487c700ae014c10c82ab05422ccc6cd8b988557003410c90530f8d0866155800d19c6007400f87950432044c3e0878518fa3ae430c90390629086602a80530432336a3cac00d0f8e0a8408d812300a63292155c00d0f8e02b404e805305561e5414c87f184da2d74652811b1a651e1600680550f0a046c6b682091b251e1602a805319761e061048cc48eff2bf4608811b17191de602a87759a3e2dac1048d288ee3015400680ad013a0acc67187c700a60a8418a88e91b4209b23b7c57b0e911d4e19c8c6a8b1b15cc710400d80121dbc2398b4b001a126c3c2400d8b1a0024006877f16961e1439ec5410edd163639e80ad00ae015429a80af0b191cf63bf800d801a02b428880af0b1e01540298f8f0e7a1d4c666851319fd1d4e23a87f08e7b015c0298bbb023633ba006cb4b001a1e1236cc053171e2cac08a8b0e801b43048358ce30f8e17943bc84e10f021d4c3b88b310e7a114c0ca87fb001a1dd424286d88f0302b404e82b320d21acc37483f48ee31dc483587790f0215942da85f50af6403c382859715961004594506b874e4302834c7c700a60a7413686129c1b0d0c86e8e0c96972d2c671505780aa08341038b868b7716ec82b47a98dd21a443d484d2a0af15742bd8e16a0a3138427f5045867e02242ba826aa0730cfc2b98b5099c72ed402981e5092a11ca16cc2d919c53e3e02b80551f1d12f62ae84bc8a6f08345c345318b5e16b429b908d0a612b965728f4ca04b359c2f48d6c888715f422185969fb7159c7ed4f53a0ea1b02394c72905c12fb627881af0a1d2ca67ef8f53216d20ce3ec883282972ca40a5814d028e2fb2450c8a5090e2282811cc2b029a34fa5fcc06300d22fe21b4c3691b7d405e19b832a9833019c031806918314056150829d102d404e6db847519a923be457829d11dd3a4e78780b51d25403e3748fde8d1b16ec3464dd7807e078a13bc4a91bad08862fb8a30835306a413b82209ceb028c73a50059742164c5e14d538236354a05cc11b1a4d000e05c800290d7027c059846090cb21ac4324ff189c2134a7e0cfc10b9d3d166be88c51bdb07340e78932901337b44048d9c9e0742e47814ed7808e3b5a749c0cf08c1305e81f848514d92afe0338063182d298e74982148e4b1c942558f44930340fc531848f154506b60d6846a8ac726044bc8563157d1c862da856517e9108e2da872084eb09d421186869b530a846d44fe78892166a56bc5b315ad089e00982269faf2e3c08f837086bf180c217835e9f6f15744e84f9b804603d27ccc55f0a953e5e2b28d169f0f073c667486b9f0e21aa50ed05113311896088862490bf2874255885e9f2724841508a509f0f0d0c42d4f7b854223127b7cc731bf632ca7b3c2bb039e378a522c56511f1222e2df89f290d321a452281951115043e071810e9ecb16bc2d681bd0e3208b42994f5b8b8a28323a4c5690e91038616280e09e6b158c8704cc780523cd2040c4f90101009e2168cc68037009c00d4f4380c6424a3a0c0cd0e813ce619d90e89e5b16dc7964f35802a433a797c56321293c9e08a90d88037004c00d4f1189523d0a2aac55f0aa9398e1618f38879338c41e4841e8d83010c731441380820e4420983b286ef10b4360437386e60ddc3034f0d81e603c40bf4f01851a080a366c38f0d9921a60cb81a110d11fd60cd87f4969b12a45a64ef58882166a779c5e70bca3812776c3431c993b7684e8ecb8aea402a75dc2a11fe131060808c409d37171c3fc902320b20a3c2c44e8380fe034273fcee707dd38a671484311ceb027c25a4e559a9a17a469d4c598ace3162727c1f90381390e2208e429c9b0afc72b4e43892e3a3a71cc4970212036c2354c4d8c1a0cf47b38c4c9c2f3e1c2e84db181ce429230bc05f07bd03fe2ba8f3c81f703fc07d86169b5f122c85a4dad8a7a1f526d1cac70af62b22219c43308c132e603a84ad1c2e092227ac4f5045d2e3665c8b8d17c131860808c609b2b06dc101828d065533d667a8f649adf33d47c84d6586020c0c1468bd89ac3141c2a44d3d892e391a690c2a11b7d345e0e785b7215534562b681d10dd21a448544d0b839e2292682c4a91e21340609d8364960f045c08c8b0689ef006427b8e4f2009333e15d8f5a997301cc5c68cb90472333a1cbc3971c7933863068f3499af0d0c51b4ca781663e6264fc16b007a05a264ec043007e05b2641c61d0b4613ea2b0c56b0ac22b02631c03d01193186076812521223f2262fc88d1a79317625990c889ff073c27f82d298b7316c62e8b5d0412348262ec20d040e2d6a62dcd1716b2082c68a4c598892165a62bcdad1b1608245e640e1951e3db41a680e11f4e0c1a629c5a31c3531460ca80ed047d313e19f816889ff3f3427f4c418baa0494323871c983f15942a54b1980be2eb200cc02b003203d211ac235184a304c1198c1e86ff1804302837e864333846408113174d04861908b191882048459a4b198236045458c4c4d8c1a0cf41c04c458b92060c1804adf83362b7c35e4b958aea))) (q (q (ReplayFast.packedGroup 6 0x14564df8fcb11010f062748581078214520f7c4e90b0607ba5eec5b317ba1fda0f9c7150d221c4c65481f31f912f760f9874c90cf219c0ca8bdd148504f6011813c9eb716dc5884e9b86763e0a663c5bd1eb5314e2ce8c528d1b15743464c838c1a13725fcc56520bd0bde0158cc6821f01945fc40fb85ee043a026c04d01f519562db8654980b17d46024c458612311241dc5b51905154e2ae85528b0f20ec2c34d0f8a7a3a6a629c5f918a51c0e2df870285230314148463580d618d258bc5f71f89189e58b86268fd741743f5479b8b821e6a0f9c03b0d360ae468785f503e5411e27284fa928705a47ba901c91130d0c4a1486790ce0684444484983422122807c5d51d03403c38a46898d120ff40598f5f1d0140be116853490cb0dbc1b5819510c940a624890469ff3028404f8d0117fd36be87280dd1fb129fe24a8311141d276e24a8aff1b5d16a62fb85f513b507ce07481f289d722042568a7e88cb2a4c170c4ad112107ce34d81011cae0b840d2827b03e6199c30a84eb08ca16a209ac09f0269340e300860304c50ad612a82b495ff3a44235487b8e620e023d6c3a310f50a2e24589f6827b0cdc01580150fd61eb4111813d016d05260a4828b15fe340a7f8c5f70bea237a7f5c967095225d27edca290952288a428c851095612b44f7427784ee23dc255881e907b31c47ff483b907620f2428c851095221527ebc5f5141520a647e84ad105123ee41384ad11f529a619f813702d1295e53484a914ad3f36344846a9f1f21dc2568a5c86cb032c1b28aca9f0b0e843e64f538bee17d44a14f0d9f4e3c32021c03f008605ba76dc3a11db53cbe3068e1e9e4302d41e84f1f8bea247a78dc0a11e493c360ff828104c53c0e05080b508bd3b6e27683b10ff53b3e1d5845888673c842194ebb8966136a199c0db01ba0cca71fc0a31cfd2fb60c28e3e860316bc1804303876213ba180c5ab06062fb41804eab85020bc25f6cbed21a52e165c28a2a9d3f0e6c3e64633895a18ca740c4a3086e1a2227bc4f703c104d619e8135193e023c7ec417d82fa2a3c09f8ff89cdf26ec70cc4a91391376e6d0802e89eb15845494359851213d21abc35706b202da6ebc4b5030e129a6e6cafd08d5099e1318dd704cd3686022846a9b37124c5324cb9831a02da63dc56f19710fee25884a113223fcc1fd8c7a9b13060c1834d299cc60ea41d1839b1a3b331c0174cff8bee438c1d18a38969f159c5a74cf78bea2b021aac355016d338e149805899af29ac2548a5899ab0c446f44ccd867e3316044816a997b29cc4d785650a9623d2565c60d17fd283e7de8acb1735278663089e118c2335c5074c6194360d0c4f5433386660c1a592c5b51f651ad62b686b494ab065c2428c60942f065475d438d871a3b0a42ec85d0956285a438c21b164921b643684ad09562952436c871095221b2650c0a11e3510962128b591a3a046c6504b59884a2d62652cf1f070131f615d8f2e98d7164c5d74c4d99aa32f41068b34988301040b749ad9d5625da4d2c9ad0916269261fcfc9186b039c7b54a538916294a136c26d1a651ac61a181a10d62393260bc84b1c322742608c041076502b619f80ac97d73b6c1314be3830605a25e9cf7502d12ed60658090971b3f347f8400980123d4a360c0090d812d2e0048f0295fb00247864acb801231320bfc00902fd26060048e808c4f002431347fb8012431a277c00909dd18d600486348fdf002487c47eb801241e23efc00921e51f4e004906686a300241a847cd80124262227c009089d1f1e00490b887f300241fc47c58012413a3d6c00920c51e260048fea8ef3002461f4771801230d20c0c00903011cf60048ece816f002405b402f801200ba392c12b0e491ce60cd90268c4706541b7408181fe0202241c56f21c511ce62184da855f15d45ed40af839e138415c8cf70fdd02b62ba808904d102762fa8a7880af1c143a440558a9a143a029c5030b61008660b8980803f125c26c401d8c461332008c5cf1f0a3f6a006cbd30211002602a8053003a1f7c2398ce3002200243b88778801311cc006802119c600443e28e8f00120c2400f80af015a027402990730a821cf439c84830f5a1f4c5f181cf00ae04041578cbb084a082c5ac401d801a008467180110f8a0024184801f00a6373400e87890a821cf43d68ddb1cdd1e263e2801108e600846718e8f1b9a0fac3bcc009001a00841849028803b11cc01087cd08aa412a008c0210f8a0034239801f00aa014c00e801108d603d419e8b511d1e1e240ea877904ca00045838bea8f8b11cc24b8020803f0034010860b003d1e6e274879a800709f400147c1891631023d9c0e719bd008601087888f0b37646cc85131bd51b66306833d070d00865da802108e507765af8bab097e2e9a00fc011003e1b640ee402180aa007c008802103ba02b404e82af03aa1dc600682ab8c1a02ae24a83eb09b900860068e41001a183436c805500a6008412d849509ba0fac3bc80011b1204645f54021804215d405783fd001a183415586d9015a007c0558bff069a08bc1308495217d02ae2b9805503aa151c2e58575001a02ac04e801d002202341308ff90f891b66006833b0022007c3f542ab80a60c4424a81e4843316fc02c405780aa014c0808cc900aa014c08087b3165d003667187711d3e) (ReplayFast.packedGroup 6 0x20d2530cd1f1986045c5be4a5f853a227252dc29b1c2d050e05981429493122c55048a38ad2159c451470f8aba1c3a521d0df14f528fe5308e7e94773d7c25148798896111c43c4a39a066355251ac60321fa11cc0864a33813e050a064cd4b1a8e349c69980c916cd279e0d089e69423167c3994a0b88921af24f3c195107100760d0801c93c312344b048db8e3240ba195c32b030a0cc23cbcab102022832136c8db19ca08e4136414b8f2e052c59349db9766350c08e8c8686bf0d7c1e749cb9eea269687e84a292e325c4131488f9516223a4cec5670aca2a424cdc6090bdd1cce2da8732932f15ec55e4977a102128a4a5cbad1a7e045c673494997aa0982410c82113c9250e26e84d9122b033c218845c8ec301d4815414982921d82476cce5041233f23cbcf6f023a1e5a474c44b088e23da472c493091e243a46dcbe9160e3022447ca5b089229b20a5cdfb168505260a5820902911da63b4888e904311244f44021804240fc410489f8a262f22447cdd916362ea239dcd510e762f1a444ce991efa0e0a29bc537209a2dec1058d6c8a6f364c29b8d5e90cb41c477748498862136201bc8e9000200da41dc0cf1e3920be8028bcc904b000469f4821891e122455147698ed22e9c1ea8ba48ed30f643b447c1975a37941eb8ddc8f5b111c22589ee8e970e1c1c08f6905063c6239fcb6b105e2d9a36bc48b15511a367bc817f0ff50d162de8d5a843b08741a246878ace27c233dc29b1e6918a62e887150e2e1ba441d451580de01ac7d8436b89523a5a187c5f509c6199215fc55d0da10a2e2ae83f883e717d47e84121a19a128a019c03303e6048424589fa824300cc0f985bf08fe173457f85d10e2a1a4423f830f13a23f24073812083e700cc0f9848b09260a2c1d389e6851700cc0f9848b08fe0a2c4c6846b01ce1dca0f9c0330926122c0f985bf0b9a174438a8691057e0e9c4d28fcb10dd0afe2df85d10e2a1a446de851483e700cc24985bf03e61744389869b0e2a1a441b58629074e278436b811f02323f2416f82bf132d18a631484910926122c1d38a5e86d700cc245847f0b7e0b746de89be85bb16fc151c5d10e2a1a4454341f38066124c24581f3074e28ca0f9c5bf1b7a28fa019c033141607cc01985bf0b9e1c5434882a313a107ce1b581f30b7e173c38f86bb0e261a6c38a86a30d2200cc4e8867b19521a1c16e8ff711111a1e4568e0d11bd19ee2df85cf0e2a1a4401989d10cf33f24073903086d700cc1b589d08c83159448a436b8b7e173c38a86910b9a0c4c7e480e7067e250a0f9c03311da16fc2e7871b0d8e07cc1d583a714760dac51a41f391da16fc2e787150d2229244e88127839e32a2019c55d024e00cc0f983ab13e507ce09381f3006623548458447074e27aa314cf4112ee12c48204127806618a44ca8127140d18a62ea87150dd23f7c46741f38066278a093c4e30abe073c0054061829e3f22019c03300c2049c2df85cf0e3e1aec38a869103e60a84311884f1fee21020f9c5bf0b9e1c7c35d87150d2207cc7e581950c2622620f9c5bf0b9e16cc80a88190e7e16ec0f98820824f00cc03085cd062616fc2e7871f0d761c5434886290542188c42782a105723f248138e8b023a2cd4093810d021621940718b708c531a444168fcb1189187e0cb894a85bb16fc654861f040e0b72312c29b1291160e4dd8447135d00ce2e683130b7e173c38a86910e3e1aec01980610b0618942ae908b074e26bc22383ab137518961508fc9204e039c088811d0c4a0ab45cb46258cf6313a2c1c8c50b6616fc2e7803307560e9c38d86c70f1623d448089071c0e07ca030c0330b7e173c389871b0de6018436383ab074e28dc51e836b80be111c1ef40618b7e1dac45a83a711ca239c3cd8bdc8067160c03080330c5216fc2e7871f0d761c54348836b0542188c448436b904a3f2c45f43438226339a030c0330c82160c2df85cf0e3e1aec38a86910b9a0c4c1a183a30a9e01846738101120a26fc6908c3f05590d0e33c834305422ef41b5434391b622fc15f83430e96189474446798aba173418983391232422c33c82b91f92409c0738e8b023a05a433dcf75166919e64da8447137e276c4d446418066160c314c8eb0b9a0c4c51f89db0c5118fe1348bb104d500ce2e68313006616fc2fa858310ce34fc2a787ad1fa1160e2df89ca89830fb42a740338b9a0c4c019854f093a37a21e0c4c1204d00ce01983c10b7e173c38f86bb0e2a1ba4150836f03423f7c559403387820f4c80785bf0b9e16cc3bd8905117e00cc0f943c18b9a0c4c2c183c10c5332f42a78b188783160c2df85cf0e2a1ba43148691078217d4807899f147e15747e48cff21c6039c50886411472200c4cd46299486200c4ce45838b7e173c38a86e91fbe23aa28bc10b203910063b88c0287f312ac37f43c1878223ac4a68ff7133d0f068308369913e2d4c0e6892485630fe444742a39f96225210fc4ad00ea111c20541ef889612f20f6c8470da1067e31f84010979064e0cf8686824f042c0868f750e62038c01480b117ad01860868f750e623a44058809f1baa34fc62782b106d100ce0808e110e261a6c776871d0c8e1c6c31086f30b7e13a40f783c10ede1a342bd85bb097a145c151804f03da19ec10f81930cf21f040938629006601822c0c1951091)) (q (ReplayFast.packedGroup 6 0x135c1d383a108b21534017839f04ee0fe452e82dd0a4e06ea1fcc55d153109de2b38449095209da1cfc39f037a098c1498a8d0ace2cd41dc434592ca20e484e8f530b7e3fac74b42df800600cc19e81f3057216fc2e6860d06220e04507834108fe173c41c858d0e261a6c6c382de868715cc27884ef010a3ce213ac567143d07ce4dd85bf000600cc0f9827513a20cf41d385d10e2a1b2c2b9855d10ca386413b41f38b7e0d0c4dd8e1903e50d0e001803313a2173453f8311141e11fc15ec55d137624cc3e089ae84eb15cc79741f383e6274210cc55d0d0d06662ae856710f9000e1d380028323159c7f3401196222742001c0030022382c2df85d10e2a1a44008847f150e09d2008c2190ae600cc19d83b112e206dc00184590022175438d86c7032206644f789e505ba15744f841998322175438d86c7043215cc019833b076225c40db800308b209d40088199057a0d0c16ec44b07be0ee4106820b1ab90af615e855d14b10af62ea87150d2232a438d86c70ae6116422583df041a08246cb8b891b2106662df819100062a246e382bc8323175438a86cb043215cc019833b00060b7442881990ace2c6c2ea871b0c421c5436584451cd206420ccc9e9088e066216ec56704ea000c16e8343813a21b463c42dd84ea175438a85670e361b1c34880110b7e32a42238c4b00b109d601982190676000c42382751316263c4c48e13091a111438a86cb0ae606662b3819884eb000c4de85bf0ba21c6c3638003002209d442288790c2d09d600182750b7e174438e86e1108e41bc0cb84cc84ef338c0c842758b7e17440018847043200cc19d89b30e2a1b2c2b9859510ca06661dc8293032309ac039840a8023086400882750462000c019836704ee123447485d505ba1c6c38e88cb0ec6206c3af86210dc2159c85e8d0518b2166c0c8819908563e8213bc277013a23cc2b3840285bb16fc2e8871b0c42004413a82dd052620141a1873511e50d0e2df85d10e3618847f342dd8b7e004415c8003043209d42b98033067609ac039880505ba1d3c40f42dd8b7e174438a86cb04ee2c6c474840a84eb000c41188cd11ee16fc2e887151eb62432008c00304ee0864118803306ce410c45e87590eb622dc40c88b3117217542df871d0dc242f40c881990baa1c7437084450ace0ee413a80108433000c1fc8829052616cc10c848d013a21b416e89e5104225f216ec48d10da02744f08fbe8433000c22c834307f220a45da829304320b7449d89ef10aa27a40e5844700ea303a16ec47f0b7e174438a86911fee25cc16e4219868a16544c7886504310fe60018965106a0d0c41284590bf60fe241ac8250686000c2b48834907316fc7ea8ff6904b000c41248358baa399c41a48298686000c414896511420fe441c82dd85ba123404e886d1f7e24d216ec2dd127520e62e6829b03960c446b343f988b2175438a8691106a20e458d844b15de0fe437f4839907224ec4ab8961095a31e42238aee914311642d98847104a0d144328ae50536249c246892c90cb111c83789a69053000c22c834308fe175438a86911052259441a85fb90ca11fc2ea87150d2220d458d844b114217ec1fcc8510b7e0fe2450c47f0b9a1bfc1888ae690cb000c4ba483583963fdc4288f2c905311fc412c92f108e41923e0c447210916562b389b288071bfc7df88cd091a23221a1c003114609dc2e683110686239404e8fbf11910d0e451845904ee1bfc58d88e915cd087e4128c2a833f35dc5d4820d1b75000e1d380330c1a000c072c33b1fa5000e001847f00661834072883b09b9039600180330c1a11fc1c585cd06220394235850719c224a2072cc2b1af236fc5d68239041a2282001c3a700662c842e68311033e3b345da883b106a0a4c1dc85d50e3618842cc80030af203943388033043e37a461583a120820f8c83b8ddf0f8207a420188f5218a254a10fc83b0b9a0c443068ebb021a087c2838ce0843f24a480e40038a9a11f46158d9d079e37745d68b7f0f82000a0cfc8350b9a0c44019819f043e37a482c8bad08d20dfc39882338686321210fc0330c1a1734188895f0a0e1734019860d0622181c51a83a10d1240720cfc5d50e36188438a86f70b9a15345768d791b7e2eb41068865105223ec0cf823311e5039641a80e50526160c1dc40e58baa1c5436588350b9a0c440728d791b7e2eb4106821e81cb20d42ca85d50e2a1b2c27685cd062200cc30680e512bf0cd41c3492980321a22072cf55043e3564293900d0b6202c407245958b9a0c442a689d101aa165210fc8b9113222dc10f8818868b26cc24689a2846715ec29f83450b3226c44af89ed04661fda41ac5670ad224a441a8703126d2cd65378447151927862b3856913c2254a4dec9bd091a41b24dec9bd090e269a58dc09d10da1bfa58ac187016d28ce79c8f1b045d259e4b38a3d152a1dbc54c494f9f4e420a430c60d0c0d217e430885e91df253c47746418aba1902053c4ef0b61026e037806b0136029c58a40918126024400a8a328c373c0c78741a98c3606a21c5c38b09b92c1e1268aca954720ac47f8075115d2a460838b83040e2e624a7c2a1129d090e12190a720f50906853824094b715a452d4a8b836e3322536c47d17fd0ad601f82b4929f0a6c4a74a458ace2912123ca3f048d0fe61fc8eef0952) (ReplayFast.packedGroup 6 0x10245a6857f0afa05e40c9400b839e002c27190548017073c6a789c7156e203440784490cc20e2c2ea800b077203a4077871b0b3e139427382970c421b7c0078c590d5e1612222ca9319ee2acc6e28561216502460488445123e241c2de8dbc888b10ac60f8090857b15942a58901105a247c2568422812310ac1a28003088a02445158aa90ba61c5434886a3057911160018a930ac233dc2328b471d2d0e7e2a58900857b183419d8e8901ce43940b4812b063a0d04565825b1c41024630685cd20160e7c53f844504b60af4048444595961b641a683108857000c4e683f993a21ddc6de439f8c1a402c1a68b071ed90e2e7ce8a4886d702841b542a5854a12d21b5cebd07050d16001834506d6258c7c6854b11610dae001834512c623144dd8ded06d62724254837998a6284474b436b92662314001834512c60dac37686e90e361c141bc89af092a320c220908886f3124c3cc436b918a37b428043458006258c4e6891912f6072c1a28ab31b8a0de21a2c00312c625ec4e68919068a12546418441053601642cd85a106d61c121a2ca9312f6258c1a28a7286f31244796436b8d2240d21a2c4930f8105f67b68a8f028205f21a1c29b0491092e0e888aa80070dac00142338542297a0f9c7710941000e1d3823303e6000c2e6860f0b1a08cc2e6849d049508ce1d380030b9a07cc119809b07620bdc277839e85bb0b046c4832c8467000c2e6824b08d207cc17b8c5d0212153418a82331759092e0018f090ba21c6c310824b09263ca479d82db0e91092e2e68003049509de42484dc8497153418a8de883e70e9c0f9827700063c242e8871b0c4211fc16e806f12ce15cc12542dd9e12174438d86f30e2a16cc80c85f516223a5c7c788870f36224a13bc3a70ace1574541848714b107ce1d385d50e361bcc0f98a99150a2a543cd8a5c83e73c242ea87150b6609dc58881f284ef159c4e886331129092e19b83b107423d544b883270c4d075e0a08f54837f122c6cd41358bee17d451240a7816a1a7a02ac10715222dda001c3a700aa11fc001903f0123320c48a8b9a80df3f3423583910d11000e03780550006029c81f406f8006173409a85730676098c135809100de13b4222413580aa40fc02a80030f9e3b6c02a800308fe04d4794834504ee01d486d860d071617342d980d50a9a309461b85930cd104d6306833507f103862358da1179d0156070833d00aa000c2e6842b026a0b741d883a1037e01ac12581d70052120a0ebc343005e135c0eb854c837f15cc153826906f215340df413581c210ac09a8054890712743e641359d9a04d41d0848288572c8407080551076183426e833d0762181c7b882bd88d24392117c9d1057a2312070c0550006038411782a91e4a0de62b9833b04d201bc76d422f8006038402a8fab1db5038602a80030b9a0de42b9833b05520a9c2a68f250762135c3f482690b5608bc03780e109dd0de62e6837908b2259458d854d08550de61bc8055176a17342a6821e86f3183402a83791f5620ec26e86070b9a153400183b1074211a428287c70b620bcc0a54483896a0ff4250422d8e3208b429d44458082100e1d087fa86ff18141c3436b8602000a02ac00300aa0c0627683a107620b8e7dd87fa83af0b0c727405580aa173400180a708b2153406a83a1093a0f3470281d705b5029e19e860d0db22b2c17182ed0c0e14142d840558006173402a80918ae60cec131836b0ae60cec053826a80ab000c78484030b9a01542a680031f763d541d08f2301220ec418087c706fe35940f382fb046a05c440b889921da2272201c5cd0a9a25942018459163610ae24e840b9ce6075a201c5cd0a9a100c19a89291eaa3c8c0a54403800618343038fbb074214141d88b4b07050fe61a68382814f029c2d5839f8a9a135a02ac335069a3cac1bf85ab00a90dae2a687e914650c06180850e814f038419a8b1f0582010405343658316128a1a2c493091621ba13bc49314a507ce4498877110e21fc22383bf0d9104ce306833d0e95000e0f9800300660cf410c8133164215cc7eb827705ba0e9c7aa89df06ca04ac38a86910d463a2479980e7042e11ac131847f05260ee43d6882085bb15cc19e82dc826707cc0018133213a0d141d3909d0b52086470585d50dfe3d5438a812b0d460dac4ea84a913ad0dae1b584a913e21ab449b436b94021ab449d427793161bf41b5898e826707cc0018133006626544ef82bb04ee039c61d8cde8267000c0f98c3b132a04cc81882b70f650dce2548f4c86cb382c2ea43459316261c491898f131a17dc24142dd9c422cec1d083b10546089413183730fd50a8e3e6802f08d229a20f9c34500060bdc019833f1fa62cec16e836506860ec41d0802f074e135c0f982a284eb157413a42a3a1b616fc2e887150ae617342d9854d100a1b441cf847f0546410a1cfc33f073e12a4480436582763d521a2c00305ba07cc2df8965213a3fc474b85d10e2a1a8c7aa812b118a3f6c799891f043622c216fc3b11f090b7600182dd08fe00cc3da8a0e85bb0b742b98003067e218401942dd800600cc2df85cf0e2a1a440f988c505ba1c54348867885bb396413bc13521ca3e8c050836483e707cc2df827708fe0a8a13bcfbb00060ec417b84ef05be00cc19e81f30b7e17342e787150e361b2c36383450ae6))))) (q (q (q (ReplayFast.packedGroup 6 0x273240bc9d10dd21c14406d09f0b3109966418f2f04ca2b2a402c4a708223d521b5c60d1c3e320c19e83fb082e250c1b54443888625223fccf8b1ced1e6e29e879a8fd715942da861c8e631cc41c147d7982630541048b088fa737046bd820d175d00e601c88b31136074446747d19e8a24644bd81cb13991a0e1ce8dda85f70bec5ec415b80ea1d840ad86530d05106e7488bd2819b05ac64f80cd083502f60c68d00817702ec05e8d34869f0cd4111834f065d00f601e80dd02be03d20b6c33f011205b405647cf9da6282230bcbaf04163702260d0d1175d0fde2db83f6817302e45ad43ed87ca39ca1b4c2ad03be1f44260836907da3e343e7829d053622d21f6c7d1098215941b483ed03be0ab418a8d670542212c49243ed909622621b4c7d106d20fb414e82a10982185c38a86e91fbe0b1230bc5d10b7a22921f6c3ed09821f440e68f8d1a150fb63e882ad0c2e1f4c156831507da36fa3e9c2ad0a9e1f4a30bc315091636ea0e6c8bb039a24aa260c2ad0c2e130418a8d308983130430b82ad062a048c5cb47d3862a36fa260c617055a0c546df84c11b751f4615681df11de025c3e7c3151acd1f066e88bcd041a362a3d9c6050c0232941bf441b88362e547a547538ea6348a221cc6908851d4e5c081231b3204742348c7684870ce4160813b0ea60cc41a0821704851eb679a8fc70cfd05b60b6821716d10c7e744868f0d420aec19f80ad042e0c7c0958cc48cdf072c14c87050e0e1c34348866f0d760b4c10a811d1d451e963598705215d1e6e2e385ea8f331574602434d8ace282a1a1c5691fee072c34a8681068502661a68fa701311e562db8bf486ef10341bb84590cba2b4c8018f588e93250c3a4836b86d611723c3c55d0ace29623c0cda51b92082c5df4537820e14da3bbc43119711d8e16a81010ec617a41e9875f1d222edc6a3811d19150f4e1e98e728ec70f4c739875f1d223524646811d17751d7e67785e919d91cd60cb84ab0999123600b8f0a81331cd4246409781321d7c04b8f3112611d7e48b809712f11d3e2d9874e8eb3171c81b474f8bfe363c74b47498c12320c5cd89430862107c1a8813b019a3f6239bc4ed0a7a171c80f8589016a0a3c71e87f88e6b0cd4393468b853607ac3458ff68e4f0b044a782dc80af345402b47198536072c79a8ee12185185e30b87188e4316d42db89a88e3323ac14d894c8e2726bc7438a1a8dff076c0ec802e8dfb0c2c2e483148dbf20cc0d0836986d22d4c4cf81cb1299107e3058bfe80e301ac038841e8db7046408d8b6a8d9716dc0e587368d932e343d246a58c1a3b9231dc5b70e6d0c6677186a4807f00fc31d831904be3892334c18b001911d62908f9486e3070c103c3ab0005041e334810706e2081c5488475165d0dc65bb84751659041e083820d041632da02dcc47171e0dc4793805a86e32e3c1b88b0e8cd319a423a8cbb0f022cca357c7950a6d189631288a5053a239a312c2a10c49090e14c82428d3f02d47644687836e11f41304679919a04044814669952235a2332cc6d16ca044c65646618b92266a028c04b00a22e92314cef11bb1091e24a8246887f10fc76a461785420a7445445fb830610a22e9cd4d1aae164c69a45a9877e01d461844e79c66139a2cac435094103462e480d08b0b13a4602457f8ad23ea484345618b6e22fa068c6091fb9020e04180d0858b1f5c4e842c385860b146d0846b1d3e03d229cc5c917b20bf2293c30517c51416160834d188a2a3a14bc485052d0dfe300837e86cb060c1b289768a030eb43e944f1873a0eb43e6423d89c208f2277c1ef0db61e6a273c1bd12e104f61ab813c89cb290c56344d5957212a454d436989f20da217fd0d70e320bfa248c0a91c7912361a684d4863b1a44351831c890704cc0194445826e0cc21c5ce7d070104ce15e838b026615d4797838b057a04cc22287150dd20cf47de8f6b010e039c078839d1fbe00bc34889d10a72073c74481c3015a089446f4473882e3cba099c5cd08e6183415e838b01020c44099408781e6021a239c44508571c543748fdf08562742222c5d520521742221c3b90d810e2e00581c30716110c22285651116386a222c56b1876386a221c59f0b4e19aa1c5c00b0386159437e838a877300b43e8431d9d1236c418e41039d5a040c0b4438d830e11ca1bcc1df00150af6019838d0abe0af41bc85bf1406216c255840886f336f41c642bd857a1c441bc8e53071b0af42218575112a0ee46708ab70aca12ac1c643b99f5a28bc7208ab70ba212ac1dc444386f22742215cf8d13050de61bc8d7d12790de67c6893e857b0af42b28379131616fc17081c30717386c27189d086f30b840e1856b109615ac17081c308860de2170c2e1000610ac54942e18856000c17080030856159c44889cd01da0e2a215c42b073f15941cf89ba885710ac2568895191e36f2221c4ad109d10ae2b584098b6618a42cf859d1f650d162b2834487731c8438a438d987618a21c5cad70b3a169466f43458ace26d2199c46b1b42315214bc5670e4d08f62da8664832717f411e417985920cca057c5b7015d03be2ae844281d315947c34091871a11aa007c29b18f5002e21583450462000c0488445001624047cc8a98801715841b3800b0f161e1c488891f092211242ea83b90e361c7431086e118b2) (q (ReplayFast.packedGroup 6 0x5141b38b3f009602fc124825b049a2fa4669806300ee09e4397862b0c6218dc32d83f3080e068a0a8c60b04ae387a018cb3f006a00c4660825517d1052600b8101022b399446a40e58cc62fa205ec60b01262cc40ef833d1ec2399400b841b01b202f40728115020233046698149113222a44568fc90d2a1bb47ef4149846e10745f4411583be234c463889b0072086c6b140e583ce08ac20f40bd8c163b74229815281270cf43058ee4802f005c483408b891e112c39a401788d6271400b860b0b8e17ac2a08a650a7a02f473280191cee017c04589f70572209415789688117399400b860b0b8e17ac29e89c50a82299405e805f0e023a440e78b58802f399405e809301ca399400b89f91382024c5538b0b1555005e08a80e70126022c73289c5002e27b44fb856b019b073c67a401783d6399405e8115091a080400b80cd0172047e08f8b8702322cba08fc7a711d9045605e80171cca016c066cf751d22042c01482010292221a049c3a70199022e1d180cc802f033405e860b1cca04540498205040210e4101847d002e02840468edf011504562a185eb0d8616ac1d28fe509ae0f8471f8c96812702f4732809301cb1c0423d8150812703341d180bd0c16399408a810b01ca005419d8092822b02f402089590d5d03960858731002a2562027c04f1429033653280cd017a399402f80e5022a07ac0738e65023e080401481518216016a08fcb87023e2d6a08ac98d01da214a072ca6500be033405e84651cca039408a848d040205440f5885313ea123c0cb8b6682a312345328b8b170e177c82d848f108a2dbc4e483ab0d7d045602f8b23164e123c2ef89f503d61f6c58940e5938a299402f80cd017a3994072885303d60ae410881cf03962204590883681cb299402f8e6501ca045436a8938822b39944fd815105a61a5437690610229054673281cf022b2c844fb40e59cca1194532805f019a07ac15c8fcb02a2084434a81cb0ce2084c149860b07060cec4b740cd94ca033423589c1017a39944fc8a8110322a9c02f860b008a03d40728a811382220c32b896b18de072c03a8afa819b02f473289f91382220c7e586950dda27041d582af154e0f0c4b540bd817a16e40668541155903362dc860b0bd6171c55640bd8b72182c7328a65017a17ac2e389c113f21d2415c805f104a25aa05eca651cca02f406682490aea15c40ef805f022a123c5bd814f829e07344df414f839e053a08ac9c913ea2a845858a9c819b02f42398c82817b0cf43058e65022a2e6c641827716a2250c066845d083e028405e41158b721b5c29e845914ca0cf4732841b00be1d844e48a9d14fa111c5df8b3d022a0b5c4fa4761891e112c5df46d788b229945408a9f00be111c36b4749867a182c7328b31081611647de82770e911b5e2478bbe8dab072c16986950ce22f42360cf0114d916e62dc89c51cca25bc34589fc8b7b0754780841e8b73271473282490ae627f45548aaf09c2134c7b185c28ad30cf473281691eea016a1e9c101077e12241e98ced1d22322a2b0c41708b1119623281e487ef15a41fb42d785720b5a275c3fd15a9122e14d876088cb399457f42bd8dfa392a0dfc5b50ac1053e0e5896880df053c36b81bf00de108a0dfc48b155d01be03786d7029f0e9c0df406f88fe11ac07385fd09060124245806f0ee62712037c06f1f7611fc7fd8aab14ca37340a7406f837e11fc27585bd1f7611ac1d1806f008a0e6c1d382e103ae1b042d585fd08ca0af46de82e300922b12275c47f1f7611ac1d1806f008a0e6c1d382e103ae00bc36081b50b7213ac2fe82bd1b7a0b8c0248aaa887f3a24514407382de01cc36a417f815205fc21f4879841a35ca2e9c81d0ba502e605c8ca290632db46a98cb48c3f279c30f883090df3a1c514426f9f2e23d20d3c26f034e3e02436c5c71cd521962da8e4490c317ac37e85f2829f172c0a7485585420642093c4e1024e073c7e7406f874601ba425c56d050d201609d8804909312a468b47b18dd2073c3d8484787561522422c045003203d473b850320e909b630484971eb2231448084ad105a3174078884512320e9c2c688f51162042448384891eaa18240b0813b1ffa2d444a1850d04d921167ac80e7123e3d54271813b11c63a2434a86ed07e91fe62e48e4a8ec714f47254687916a230418483bf0ec622ca187c5b5061d157e21c868680db01b43fd430f8abe0c3a39bc5691e7d1cae254872a8cff125c30484d909ba3bfc6218bb71a8e38e487843259736399487e805b067a2d4407980f1141e177c5cd8c830862399430684730156141c6b08943019a1fe40c08325083d08ee2558239047605720abc0ed0956055a309c41b19b915b61d0873686e711241b94249867a3d820a9c4971736320c218833d19c204ec06641519e022d6c5c3811f02322c4c7568b2e829f0b0c2d8414d829e15b40e8829d049216dc0a882d3029a054c85041518d321a442ff86b302a2184a0a7c1d10ada16dc33f86850d02394435b82d3059a184c2d2814f0bfd20ee0a582eb13b520e634f8ea1019e3c3c39e8e02906b1a7c782482994c63a1a412c29b0396298c81a42d78aca073c16b45a389fe168c7cb4823990217a46484821972e17a45d0444d8542113240fc1cf054208543d4866c903315ac0e78bcb024d205e4e888171fbe) (ReplayFast.packedGroup 6 0xce43ce81cd02c61eec24487b882c70ce430481cd0f6e058c2e3879b0bd608cc156876703be072c812416386721ee43dd806500c6202c1af83bf1862058c68841cd80ca018c03385910f461a9c0e586810e6e1daa0dfc1bf1026071e24b801683833d1c2c841bf90261ff40e383350c160d943038505002e09143d584ab095212640df82af185207020e3c7bf0ffa1eac03280670b221e8c35386d30dea192c0e38f490fce0eac40341c78fc20abc1d582c51001071625584a90e8d07062b88586837f01a403180670f5e1f743e58459089604046788be70aae33420dbc4f906d1004e0098f9a83470d4c1aa419789860dca0c7c43f139105461c78e76829328e4332411f9d5e09aa08ac02f0f8a19d2062c7df06fd02fe05f80c51741036602381e2819f00bc7dc80f4812727242c081971085024639d86db029101de2ff8e350d320aec16988e10396251201bc70f07562a5a018cea7070d00666638ab0802f01dc3058093002e141c70f40179cca005c3058077003221b436040199cca005c305809100ee0cf432e8888802f024400b860b10da01dc3cd89ad00ee005c048860b0f3621b41138dcd15a6197423280930bbe399416585b0802f024c0a880771cca005c19e841b006e006430583ed0a6e387c149855b0a0e109406a8817039e2acc242803111da2edc5c3889f1409024e04880370c1617ac2e3809301b2116420540939cca006403b81510c1617ac2e3846b01e236841cd80930b7a01dc3058da1067a17ac30385ab0b5a054401b80911cca04540678fb908be3b343e6824d0381024e03b860b067a17ac30385c70b5616b40a8801908ca399473f83ef016a028c71d8093038240440ea40d99cca0064048803700ee054430585eb0b8e036419e841b0cba29cc10084250eea073c08f89ab03d6262206cc3a708b2035420582db01b1054603b833d0c160544286860682a3119463483b903be01dc19e860b008e078c0da81510bbe002412e816e82a3182c1dc8091008e0ecc436803708d605440a9c65f147d054625083491079045623e8e990f3621b432e40938126171c29485ea81cb20cc0cb80f88097012c77d40c187ca3bea03bc0e101223d5201bc077006e02440608b210665030630584dd006e09dc048845d0142005c7328aff00ee3bc44a1801901821e6c101853718de3ae47ac40c1806e02441998077806e39940a9836a807f0d4419640378c16136426e83a700ee077c5ed825708aa399421c8091007e0064155803680ef182c05580c10c16137422b80171cca119403b84550122006423583a9022a14dc072837504ca318a08ac6c1091a0802072c77500021f5a06ccc5708fa1f02060c60b12b61372049c203016a118a048c3ab1cca024487e80c0812339944e580910126030615780bd83be1f442124077a1fa136202ec1b708fa098a025c43b1c5a1504717403981423aca018c10111da2cfa00cc0170032122447a83a301b211aa00cc60b00320cec2358e1501b1006623580bd0062119400b860b1cca0d9c0738e91091a006437d8115007217140808cc1009623d403b8b3f0a22017406088990eaa22a415c8a551f921f640e480e48183182c1b38e6508ca005c05e8e910062123400c86fb022a00e40808cc101ce012c47a8077167e017428885c5195e065c0608833117e1dec15c8fc9038a03960728728818302f4657819711ea0174732836703a2071c3ad89c901ca33240db8e9919a6030466d40e588ca23d405e80170c1632bc13b818f1c7a1d7c1dd870b08ee09ec66d837519d1012e24686fb1d2204046608019022a39b4072804b118103967488101091a39b41008cc90df6330400c811501ce03940a8889914aa02ac3ec415182020064736848d0df633040f3875f0a2633ec3558f7f1e0e2fa411c8cda8073399445980e70062182c00b80bd1d22123400c811500720b4c34a86ed119e4184469411581ce1e6c1d383ab11ea0f3431a81151196226c2d488d0822b04041e990fb17d1036601880191d86075c34440bd905a00c62b480e7017a399400b833d083600c424488f50c1639b42428e1f0ab6036446088d112160ae4229826d039a38d206cc1150c1602f47328017067a106c70f80f30062122447a8e6d01b20e9c2428fb91d3e00b40a889c9039a06fc23681a303cf10d471684a0837f24242ad81be839b2b6c0918ad0837f0ae411e41a39956048c59c4151867a3ee405e8e65083600c419281499686048c65940bd802e00c42428e650202046c08c86790eca0c945b54031802e182c73280bd00621e6c1d388f51c3e11ac07381490202234446983bf09de19fc46641498a0e039667c8e91192903662e085c511a100c67328aff017a00c445c88f90c16291470f80d911fa138c27d86ef0d323a2440288d880ef0f4c343804b8496244a018ce6515fe04540a4833d028a119400b8e6506ce32bc018834106ea336c062804b01ca330403b8b3f0492094c66986770182393418e869c81cb0d9c732846502920dd466d8231028a1c246648b3f049209c412f80e480ef2fa466d81c30e462a2c130404b8292077c3e88cc08063052420f80311d8201dc05e8ecd019e077c660805b0492012c458407783be33046418cf3089220ca025c73d1fda334c0af823717d100c60a4841f02a233040188231195e33a40bb8add037e))) (q (q (ReplayFast.packedGroup 6 0x75a121c8f50486070c0cb807502ee073c539828714ed090e47a8e870d221acc53782a1136d06fe0bb81bf135e182c03a8a651c3e29bc4f58a5510ed06fe51b89af13d629bc121887704c606fc65486910d66397c1a082b118c106fe4d78255037e075e0eb8a7284c726bc5378255037e29cc04e8a5d095209ba0dfc9eb057229bc0df807502ee027414381c31afe12a41d58a5c8487090c12ac55d14f1090e2db809d12821acc39c88f4847b409c47a41bf94ee065e4d78a790aba06fc4f58197013a3d4437985c311e906fe53c84e9037e065c288807502ee02744d785b711ea0b6c2ae80c30f3217fc38282170d32166414982a1146e0cec282826303861c4a0dfc9af11ea065c288895d0b6e027416d857e832f065c0bb860b002e01d470f8877095609520cbc197135e01d40bb81bf0c122d4479e833f14363e3c1d58a730d9223d20dfca370a2201d40bb8a6f095621dc7108a65090a068406a82db1de635020cbca37135e23d44ae8a790cde1dba03ac9af00ea28dc302819714e618047e9895d04f608f4302819714e618047e9895d053a15c452e8a790b6e02743d68c7b143621dc09d81be847b18140cb8a730c023f4c4ae857114ba16dc2ad809d13d623d40e58289001e090c43b4197832e257403a8a3702ee027411e8d1514de1c147218e0e832f02742ba8197057a335c13742bd857a23d215fc4e316490af60cb857500ea200c3748705146e297442a8a6e832f05dc2ba84f9013a29e424b88f51ece3e5c50d89ad1f1d01d653c82bd0ae218143008fd311ea065c0bb89af13d6257452e83430d16072c03a8a7710ee14f420d856d14c10af647a819714e626bc58589ea832f23d415e85730e4229cc30281770aea0c24300855b013a0afc1628a59032e29aa162c1770a0a286c7b389ae857f071c0bb42bd91ea05dc282828994f226bc50d871912b9095624b8a6e835741bc4e4417794f616cc04e817704aa29ec0bb81ab057a29ca0d5c09d003e219438a4177935e29ec0bb828914e505de15f8a7b135e29e41628033146e0b5400f87150e361c7c47a86910ce21aec15090271d1a16ec0bb837103550b1611b89eb003e1c5434883710e8a1c4a15fc3ab1f1d0af61d5878685233a0400f4289938e23d213dc1cb11e909e61568d6684eb1b442fc85f503e22742138cfb71d0e09d2057c0af0bf2049a132c5670991097e24e8459111e00846f042559d2a007a127c56703e105562e68cd4828739c4637815502860482126c4690a2d07b634885f71d0e07b20f9cc8903e5092e43789c88493230474388dc848b0af469e42419f4e3a720d4c1a9071108f668a87a5215908de1b8893c846717942f38bc684573adc00642278b9605f210dc4ed0b960b042d842139c1e2682108c8c5126619ec4cc41f18e9e16742d2866a809f08440f84005800a013a026c00500990846002861483ef3afc4a882a11161075e0e788f4839b15942da8a16838b3bc4059810880bb10e402e41bf85720a7477b8eeb037d07060e5848a837f1a4c70441ab841e3a1c0d5827b06960e140fb418790422e720b6c33916a1059620683fc82c70e541cc853a82b30cec30587d510f6252a0aace7118de13aa087c431162902fe04490e48177039c0b640699372213403a893080cf20c408c81231689019605f80bb1815018e302841d15e50016031871500ca203c00280670df21c5c00f4067800a01a4033855d100e15642cf85a70ba21c5434887ab06e20b32061c5f5057d01962b286f71e9200144e8854b0f05018e002801f80de1752002c0c3000a007c3c7801f02c600140328063032a03b40aa86530d72409c3aa401f82c6018c033829d0e6e1a0435b8622800b058c40981bf0f92001430487fd02b2066c32986b9204e1e2a002c01f0f7e0cdc0028165021e1ff20b2c01f0f7e0cdc0b1881316a203fc12284ad0fcd058e0028750821f181c70a81c50489007e00287511026043c3fe8f5901ce007a087c0c302b2193435085910f55030e0df87c8802b125474f4005902606fc0028014804f17243934015802a42740618015021e019403380270f39043e00a8a290f22018c033879f0ece068414c81cb04823a8a061c0150f261edc03280670f421e8c0e5876a804f1eac6c6878a802b00544aa8015067e05bc07387bf003f07043d54015802a02243fe801f0112009c22487e6804f0cfc03280671a12094c3038d0d0bca344a00fc027194e129200ac7fd027602243f3880f00d2018c78886cf0de21a842b3806500ce15643a187be800b06fc0348067000a0cfc5a8801504a6007c69684971b66048c5c8401f8c122cc4262860909b2136c24d840e802b1824598806300ce00547a18c1918e22afc24f8c1d03062f8423c87f2802b018c0348015021e0cfc5a8824f181a09346108231096e051400f8c2d01860a4460340c380d2018c1068b02803f0a241ad83270b92252200ac33f02d6182424f801e800b06fc0b181cd000a0e9c2bb4005839a058c24d860916a23a3c26c800502c2061c061805a800b182424d84d90672115400281651e960054758805a800b202c032806300ce2fc40878611000a2fbc5fe851317ee0fa45fd41cd88a6058e3d5849702c607344028b50839b125c0b1879d16a2156c0e687b703ae1a143868609053a081677a84dc83af018c033873682c7) (ReplayFast.packedGroup 6 0x2b045598cf70515002e061804900b200c40058ab280b301244e68ac10186043c13d87451455002e0248ac10aba273406184b70016007c3a2871514561a44351810f0f2a02ec6e2400b80b20e8c02480c30016070c05f40c38b9a0da40618033003e1c5435186910092273405d8a2b1ed603c42ba833f01ce011416981c304c6411411288390801030e019801f0e36188402480110646026c5608a931496113415080750b7634a455e408b87560b82008c91f0186010c00f871b0c42022c137821b00ea00440f7891c8187247c00885b3074601bc2ea8715120212a4061408b84de231400f87150d220554471401184de0eac0b6801f0e2a16cc04580111171022e04582e10386007c38a86911fc105b6416808b80922464488808b067a183470f86a50a1a002a045c08b067e24442b985150756000c0ec81db0b1a0e8486584d11f09022e04583010756000c0c980030386007c38a8691049205b446b419382760ce464e81b282ab0dc4743408b806608dc0d1808b12220cf42e6860d02a9022e0d18033118a064c04583a3032e002a045c247011508de11b81a3806601240d18b2104df012448c4237806609bc13b82370327064c02c4237866a1a9400588c5032f070c1438237032e206a143c8b9046e232a13bc049034509be019804904de068e4e481a3121109be2e688c504de29fc02c426f8c1a40240058247838624f446a41a3846e23320b6c01f0e361884458876f123d0126024801f0e2a1ba47ef89d1039e247a024c0490ad601bc60b404980920e7a036c0e71691012600f871507f21ec402484f90c821022024c29107f2120c2fe89c70346012400f87150dd20e741d684fb20be137c036891a826b02b4112839d04dd012600f87150dd23f7c241801f0e2a1ba409a85fd009205b42e58ac4826b091c037813516c1091e86d83a300ea121c5b0409b98d2026a0d1c42b003d064e1d1837882db3eec1ce83ad0f8e0a1c27d410f939a25ec38c891882071fec18840c5808e3be205fc16d140d00c659080bf0556043c56581a3017e0314096833d0db2040c7de82771d06091c0c980c50db2183419e83c70a6a00c41884247817e18341234277899e02420d1c0bf021e031456586d91f7a3fcc22b84510327068c188410f854e0aa47de833d1c82096c0b581931906043c5cd4193892a02fa062c49b002d02fe0e3833d017e031403f8fbd0c1a0c440c98acb0206068c13b854f047711a40a54193817e096c79740c58db2096c72040bf867a02fc3068daf02d60e3408480c5038e153c188894a818b183419e86071b5e43947de874507f603143ef8acb05da0d4c221415d832619540ae41938bfa064c56786510ca6394435c82d304760dba143c4df0b6109be1d682a284c70cdc7018bea80af1d5c3ae876d00ae1df2117c3931ced087e0098845089e13720c8c705032102ee7438e89038602ea10cc5b50d6906ae4e982bb14610556188874a826728c44e98ac3130a31f45644063938603b44424043806604cc021808b00b2173418881551962018c10f80330a1233840a14063811604cc2e683110086018c02c41558b9a0c4401981330086022c02c8b2100c7142c22c8075175a37941ed8062811f0f24217904880c7022c0e181ab0baa1c5434887f700c63f5c42882191d2d010e04580590b9a00cc0218b2100de0c4424e850b1bd1010e09980750086124c1174043826601d404580330386173404780e708d6010c24e408f89261fb2021c33d008618348728169011e0ad47fc413387560162045c20700b1018e2d085bf059a265202cc03302660164131807500c6299c5c987150e3a1a4437081551d121d344ff89d9213a022c42b415581ce11ac2e6849d00c704cc1318155050e1c543488c4901ce04cc131826f08d6018c076889080c7018c797428780ea124c61e415580ea124c02c826306f2338420a813302a909ee50387d1127909be02c837882ab281c381889080b3016409985cd14ce153c24e8154817f1834598405984de1834131813300ea281c2df85d10e2a1a4402c8a9301fe2e1405f40598266281c2df8ac10aba111c02c82930f6a1b62137c2630266281c44882b90b7e03b466f4263826622fc2e6854f00ea17341888b1884ab17242f6424f87420ec43e342438f620a847f7423d839e0952102c48f00e900561d4801483af30d418f41bf888e01d20cbc4ad049d05de0e88d6e82db24f44e6414d8af62b0204ec997157501d60cb8a7703ae01d40bb884b02ee26bc0eb88f5037e182403a809d14e627ac24b8017146e36a4630816d1e7a21dc0a6895c83af075c0df80d102ed075e0cb8a7702ee0c2447a89af037e18240eb8a73146e073c11e85e90aca0a843d48705040908f60bb87f9037d075e0bb81bf0b921d8a0dfc9af032e29dc0df81d7146d06fe537817711ea075c11e8a73037e01d404e860b0a0a387c7cb84ab10ba3d9c43a423d82ee06fc03a8dad050e13b43e180470805075e1318a730aca06fc0cb824303ae28641608a6f0b6e027411e8941075e21ca11ec6b314de068411e426383ae29bc47a82a104c609bc35989b684df065c2db809d0da20eac52b4263832e157453a41d7837e01d40bb81d7050e13b402383a105c5075e0eb88f514de027453982558aca0a843d48f970d661c141e0859a83af01d40bb81c3050e)) (q (ReplayFast.packedGroup 6 0x10604b854f03be35e2000c0e7038e000402082da80d70e1c30380cb04b61eca020c33d005705a40c1901c8003183400084db01ce071c03683110056256c0a5854f0a9a01041d585cb194239ec29d82e51e6d00ae00084ca800b017c0d940018c1a039c0e3807900da0d9c25b84cf00023ac40c190fd004600ac1798efb00d6047406380051775031e2a78edb0a99001608e82ef01ce2f0c5ab883b1716031c210814702e60014774406b8cd20104031cd4d1a92074c5b540418a06153a000c0e700da3bf43068079099e05240a58001038e18341de8e1e8003071c073806d0296018c0df80010082044c5b1815b0516153c27683ab0762084408140419656074c6554001838e039c031806d02960474088800116722bd40ad806b00820a2c17084ed02050b860e3806d0a9d040e1d0810285b7007c07681408473309c6dc82391ae90b5e6498c7f0b263262162c5c709da14c42d842bd81ca219c0498e3710d10aae00181cf003d045e1d38ece80cf019c4188cfb022e2f22148c1c7048909960e98de480eb0f7403a422787be01d210ec3b700e907ce1ea807483a70f5c03a41c987b201d202fc05f00e906de2258074833b0f6c03a4165891201d20adc3bf00e905362408074807f0cd401f413d885a059207ec0fd1e0103061c780c082670ce41484125895a056a07ec28d05f503be0cd826481771274278408389c6074418c86ac80c312a40e0404d858a018402c804d029a0eac00181ed1ece0272026c083055601841d180750bfa065c244819909f201640d5801f01da3a246f181330d2a1a3c34b869103a6072438886ed0c421a8432386b30362411c0778195043a0674026812480c30184041c3ab0005018600f805909c60aac0a085fd010602ec388839d075a13ec31386ef06821aec34c81b1008601841b640bb828203b402c84e309fe0b2c05d4083857a020c11381b681070aac15e8e631f7631d41d185cb13220b041cb80750aea0cdc07f83ad03e600bc2688e25027a020c07e8768859717f470e42bd857a0b160a084ad03450af61d18e730512091c06a83ab056b15146fe42b19ece0162155c19309560502154cd370bd2351a153c40b00e90a8e234901c853b38cc06c415585760ae40aa4291859211120aec19b02b9000e0018ac28267000c09941ab800606aa031c00300c5097e001825e80d3000c03440198006006203bc00300ed0a2e0018ac6812f000c04b428980061392143c003154509ee00184d484ef000c52142758006223a138c003133909be001879684c7000c2b1422180060882125c00311dd09260018f92848f000c6d14237800636aa109c00320fd084600187e2840f000c40a41f18006270a0f7c003137107b6001882a83b7000c41f41d98006264a0e0c003121d06ce00189208363000c52841a380062a6a0ccc0031461065e0018ab08327000c55c416d800628820aac00313b9053600188628287000c47041418006225a087c00311fd030e001896c817f000c49840bb800622ba04ec0031099022e00188c280e7000c42c406f889201ca02cc0031591012687780b6806f000c01b404380062832019c0031309007e00189d280230c9c5cf400f829a0272005c2a113c5000e00580430602003c0058059040e000c1d583a10185000e00582070386003c00f87150d22000c86d871b0c4200442d9803300920eac7438fda800701640018745008501660218003001601647b68a8f0282022c7dd804703620e8401740598086007c38a8691001e002c00885b321b60eac04580bb00de3c240e1824b00b23f044a0885f017d010e00583a70085030e17b8fc30dfd02fe2d981990da1016600f871b0c42274402c909f18b100ce7da86d080071734007800b0c1e00cc05f80c3075615cc00181c3003e1c542d981ed04ea3cf442f40c38b9a183c2c640bf8016159c2ae83ab153102ee00181c304e100ce007800b002207dc1d58fb5003e1c542d98003038609d400181c31f6a00cc7f58e6f018602fa024cfb51266274414d880c801f003c1d5800a801f002c05d83010016003c59080bb003e1c6c31080030386004402c8567074e01d42268447149e12f4526400f92ca02ec00f871b0c421c5433e800b0006070c00885b3017e012400781f701861bac10984050da1030e00f87150cfa1c6c31081f1080a166a024c011001602ec05f801f0e2a1a4400181c3130624cc7ad8e871082064c4a3400f8022002c05d80bf0006007c38a867d038616cc02486eb13a2003c1088745109d012605d801f0e2a1a4400580030386004474390350b420c040618193145e012451640c38176002c001804702863aa47b640bf8006070c18080588177002c00181c3017627cc49e89ba8177002c0198b210006070c00880bb017e01bc61d85cf0e2a19f43488ca910b6070449f40bf801600cc59080030386064c0378c3b1f8224f44ef40bb801600cc5908003038600442d986eb126626544e8800f2002213c38a81930cfa084202cc01f0e2a1bdc3488a9913762a5474385bb0a7e288c15082171eda28f2024c57b14b5002e024800b1122016400f87150d2201243e88fe113990166024800b002201644e6889101760e8c0378a9309ea18ca05dc049112203b403a805f0926007c38a871d0d22191c16981290386065417087111495016603780491122) (ReplayFast.packedGroup 6 0x3ebc04480bb093a008408f837b1bed02fe01b8087000a007c0aa85b7044217fc30e86990d8a02fc00181b302220b3407383ab08d609d423f8227041a3d3205fc01f010e08840994097839e06ca043c087000a02fc00f4005813a172c002810102f901867b38061021d022e00180971bc500160618005055606ca002c0c3000a09c4065810f038212a404540cb8186000c06589c9056228a2065c01f0186001413880cb04f62c5a065c0c3000a09c40018221109205b2061c09d09da0e841d88fc30ff500161d583a30a9e12740108005178d02fe0cb819302822954021409d813a030c05f83a70a9a39cc1d580ca8187030c1d3809c818715340a180d5048e362c739828b0a9a06cc6fe815b03e2072c06141438516153473883cd0366058c0ad814303e1058e02f8bba828739c41e6809d075606cc0a18001038600cc14d82d30d2a19c402f821482871534065c45904ea0a246f9409d8a8e0274145800309c2050c00f81b309a60aac2b286ef0d323a1c0cc81010195050e00184e1012e077c131801f15c213f439986ef009a1a6404381ab0599022e0458b17028504ae0588e5c82072be40a140fb825a0da207cc15b00e903de3de84bc81c704ac25784a2815b39845a64079829a2bda035c541038e01ac4358f130a8201ac29e8377094101ae00b85e90c1611a403c833d00d501e600b8469015a150429e85e90b8e03ec19d809500f2146c07183e280f3077c151818301ee03e403c40fb802e11a405685410a7a17a430585c707023d8406487b31c2a2b4c07d8f17049903ee07d901c80d701ac0b740e38166034e006901c8193196458640ad802e17a415181c7030639d4251403587fe14f42a085c7055e0144292851f0b622c343018337067e137c06c80350bd211ac06d830b060e0d6405682610832058c35780670fe220742c980c9013602e60e48d44815b0c2c16a854101ce17a419f8603046214f42e3851104b23a841418f0f043e1094056881d0172026c0fa86670c5a18e40818c08815b017c04d809309fe219a04dc73f16ca07cc5b140358b8e180c2f78469006a4072028c39d075a0abc2ba85c70c0e14542f285e308d6014401780db03c9014601481bd1c6606040569006809f099c0d78d02806b14f41d6804f01b200d2027c0291cc6042a01ac6030b8e17bc0c1833f073a0cec29e809b066e08c401780d301c6149428f8b0d0ea6269424b853d0a82171c28882d505fe00d40278093103a073c063404f96be350469b8d2b03a606a472a8551081a34e201ac05110ce34645af8d411a6e00d40d2805f04fa013c10e890482c7106426e408f811e11620a3c265175904d61d581a28203141402440998b5e16b4299843d0789012600f8049025a16dc0268059042615747a886ed026a3db410b81b30202200c2e58099000504d602c855d0b6e01240a0804d042617fc34c8fcb008504ce7cb81b2825b04b40248213000604cc371805909c6007c26981b2825b007c02c855d042601240a081b1009a16dc7a8812d0dea0b0410d828b0a7e085c80b8341032a1cb2096c049003e013410982db025904ce02687ea825b326c02141259ad606745b94113833a2e92081c10316020674617410383e60724582406f8b6e12a471a80e700dd04061458059048e1612065c043024e06ca05bc4a3094e12c431740878092427203fc2530851012609d833902d6021c018801b067201fc25184b1016e12cc02440b7894601fc25383f1010e00c400d803f0196000c19c84b11eee04b40c6805918e20d5c1cc80b71eba0a342d6853b048e2ca205dc3a30175021e043860f0672181c09d84a7094610dc61c832f04a605aa043c13b0196021c1a78339151e129c2518c711d8e3ddc21b802d09e6367c1524087807e040409d803f00b2021c1f884a68203068c12380d505160e8c73982770569021e001828b09c2021c1238552819b0ce4198832f031a3dca01fc03f00360ce409d8f411fa6183c25984b1193e05ac03f80b70446380c0998331065e04542d6812d05060a342538163048e0c341248dc0807f04ec7a0803f086e129a01fcf41006204ec74d8b1d067200fc16482c7193e1dc425340999eda086c04c40878892064a012c3a30aea3ebc09a833f0756009404381e2804b3b2c30583a30aea3ebc09a8089067e0b1c112811f036a00941958dc306c5032e09d8ccc817f2c8404ec0bf0e22027205fc00304e206cc1458001019a007a04ec28b00060004081406980d243f4188807385460792034c06900821834188838b067a01cc79184a280e728ec80e40699d8212cc188837d030a128a020c069008233842ad8001151e084c09d804d03da076c365809c80d301041098069009a07b40ed809d07ee01ca034c3350276032c0b5404180b233842ad80010bea0104547812b00d202fc080801f039600ca080c145009a022c1438fe8817f04040f7808b017e0a6c0924101828a013431d406999c2156c19a80010d4a000c27180331c3a007a020c33500d21a9418883a3008101a60a2811300d2044c0ec8113028a051c18884a31eea04020a3d0fd028a0c44080c1f102023f945f24113866a0004306831100863f2415c868f0d360e041a081128207040c00f41139cae065a088c155059d040e0bb803281970cf4306831100d5031e02f8b7480f335cc5ba81d31ae9)))) (q (q (ReplayFast.packedGroup 6 0x944168059003a427407388e3034207dc11f4059a13a3fc200ec017000a22c447888c50b6e0084488846b08fe068402c8901003a0eac48c4059895215bc8514025802e00144588907118a23c40108911095603b4242815d0112169434b82ce800b005c78f891f120e23c446285b7004224442ae8025105a12ac0cd8059000a0e8c4804025802e000401288e31e3e241c47888c50b6e008448881a1090a1ac45a788d5120217240eb83ab0539009600b891f0aba3c7c48388f1118a16dc0108911004a240402c882d0276128c257829680b31cac37084a9033603bc05684af00b2128a012c0170002241c46285b70042244447883a3004a05340db86bd1059021e00b81df0fa207dc1568d6c804302ec0008081004211ac07385a5010e246422a891d17f21bbc34c82cf118900860438919004224042b5891f013a0afa05dc0871232008405d88c4810f0e9c000802112021824040879b123a06fc48385c102b6021a04ec001004209b2043c91f17be13a407b4081892e0002010c001092e000430480210f3624741d180d517be24744838e7302ca021a010c8c5123200761d1801d0006000400e86090aca020459888e31e8a333a00ec001002e241c4788049034200842b2801d11aa1ac44718025036e0272010c01711e20084416401d809206dc00b88f10342007205dc01711e216dc480856b120e059405d8049034212a42248f1f15ed02ee000826d0846247a00ec017000217243c684f9003a182424b82451eb236841ce80e70f8e30cc4588b31091a03d401a8ff4803b0124102801d105a13e414e80170aca3b44149904503ed02760fb8ed080ff005c09d8f41025601fc0664049802e291c4e480491566244402f881e80eb0ab402f81868093005c523804905422442024c0010756020c59a83b10742012455287ff0b361c1c36280f900ea2ad41da853d09da1fec16240498ace0eac5464021802e0084446808301da02740248910813b020c0db801c8113194c370815701c6131a00ec4ab01da133400e87f50c9e1b74139817b0d223f2c0758e8906961aa43248130810705941028aa4804300040458195138a00844e7808902ca056c041408981160e8c1d389bb139a12b446286eb0399008600089c50116008424c83a3074e11544dd8345139a272422485b5090a2b7a010c0211376159c0108583011606547bd8ed0804327140b2808b032a0224000849700422312044c9c50112022a04bc05f0e7d022e00b89a081132724255819b029a06dc26686e50d76409c46240839ce6020a043c15b1bf1020e1548d4880f303d406e812080df000430484d880b3039c392404980be19148134041830200bc1c78530802f000402c8017008217a42f0830909320124085810d005202c405981fd1de240f2024c001002e012402040598002005c020830900b20cec30584990bd238547e98ad3021608ea02cc0591d82000400b8499008201642f48e73016201bc05984690b1e018c03bc82f023a0b5a037c001002e12640e3886a80d706f4114406998de38cc3f74059800201041848017021a01262f4823a8083000400b8049008201ac7f283ab0e82126402c80690a9101ae035800080930004024806b8676005c7b08069093235840ac4049809201a6000806b1fc5012600080170092010424c81c7022e15240ef8d3f01ca35e2024c001002e126402c85dd00d6152428183a1076216c402480619f761f1a024c001002e126402c806b0a92142c1d585dd08d2071c3ed80611ab2012447b88a7037e08e2030c001002e126402c85dd00d6152428184691d82034a02cc001002e12647f1804d9ce600ca024c00108fe06dc6f28823064243f472a811d03b9010e4c084a08083000419e8f610002005c02087d5067a106c11d4041800201ac00b84991ac100fe5ef891c806f2e8c6b8820d1b6900ce0a38ddc8063017c5ae40218746017c5b3401f874e116200acdf11bfe07245e040038006000424b8e8f01c2000425383ab06ed000e000849701c202da000c021003e00040968199000605040d8824918a1000e018802100060cfc01f83ab0346081c0cb801f0332064c1d381bf002a05940198def049e3a2479b869505161b1c07c4033800600842c6833f0ae62b6426884a3030611a40a440318042000c018833f007e0eac0d1801f044206ac2b3806e8063000c1d38003026a0004010812d0362065c0a08221029a007c2db834c8043000c1d3800104960ab40d98001062a006602f8b96800f38c42504003800203ec00f8003000e066200ac001046e0d7413783130c25001e07481b2800b06dc03c40018002012400280410003007c02c8007000a000400c80150006022c27184ff05760b2c44e4015813a00140038001003201340348fbd1cc6005479b82b70366017c4128032803315742db822100ed001e0028001003e00c401b8b21009a000c2d18102800b001400f83a3074e09c4001808700b2001c0308018800f138c00f80870442025c3994005800a013405f4005800a001c0444019945212a40b64007817e021c010800500b2007c1d5800307fe17f40a28007036e064a003c01902aa0c3c27183f50dce1a840cb84670dd21c14378859b0b2e00cc0218199053e0a542be831b010621c41a38006804302fc002804d00420226188825e80430cec2ba8e150756) (q (ReplayFast.packedGroup 6 0x2013c0270001029e00b80a6828f005c5f64145802e1892008c0170021050e00b8d0682831e6c0004093802e024a09dc01703ed04e600b8834826b005c30f4133802e1bf2098c0170d3d04b600b8ea081a3034400041298eb20002092c0171d25047e3308000823b14e4000411b802e186a088c017144d043e00b8868821b005c433410b9a1e0002083c0170509040e72580008203005c44640fb9d1e000200dc017003503e66e1800081ef319400040ef96a20002076ce6d000103ae00b8e5a81cb391c00040e39c560002070c5f3000103662f5800081af179400040d38c120002066c5df0001032e2ed8000818f172400040c58b8e0002061c4990001030600b8a3c817f005c1b040bb802e0aca05bc541000102b600b82ac8147150c000409d8bd2000204bc5f1000102462f780008113005c5254085802e293203cc017148d010e2f38000801301bc0428089001240b400b802b0dfa0e9c097400980020024042806f0086126400080170b9220441f78045071e341c34f80790f8e16c457e908e801300240428dca81130214004802b1b963aac0448b3700010226042806f0012372c021802b05d20b94000801705023b6415681f90b9201141c980cf1e6e14bc23d81791ffe1f9431f40858002002401585e90a820224021808505de3aac6e4811b19b10216000802b0bd20212044c00900de00141048088811b0ee41e840898002150c0448017055a077c6b54089800200ac2a185e50bd2022412e87011c42095c2fd87f08113360c0918d1a801300241058004801301bc0448001074e00ac2138619036a0ee46348da70bbe0022044c005041a36146ae80010a8200ac2ef84991b061f6c177811b197d02166d281231a4901e600b881d1c92352c08d8cac80eb005c185406f8002324c01585e908d5010e00b80428097005c5204043861600aa020ce7708d500c600b8240805f128c2538437187100ae69d8ba7024604746f0846919010076041804908b206dc5778019803a000c00c40258166028c05a84310085000e00b800100560104001839b074636842358fbb000a00941f286cd1d1e223401886010c06079c2e384e70e0200bc3ba80df0a5d00c6000839b10da012c2ca4025802e00040018031004a2232018c0010006010423580310c12035c0558090806300ac02080031b4211ac002801700020e6c1d1870101ea03742518e750256197c04682b31ffe098462d85411f4d000e00b80050006223404180308083000400b8499092e223423f80050063025c000402b802e000400283a7005611fc24b888d012d00ae00b83a71f7611ac02080030106317a003cefd000d006600b802b074e0ab40fb801d1f76001401880190083005c00083a706161bf423483ab108a3b6c1228459054d00c6000801700560e9c15681f7003a00147ac888d006100ae00e8041005611ac6d0839b074601e2026c01703ee09e2020c01d005611ac6d0833301ea0374253840d002e077c3e881f7055a0494043402b8002005c24b888d0fa2077c68c85e91a3d00760008005003a11ac24c802b00821f440ef804d0bd2031a026c0010056007423584990082077c3e8800500be2df2020c001002e11ac24c8fbb000a0eac1d081f7055a00642f0830b049e16c40908139060500ae00e8fbb000a00ac02083ab07420ec43f48d1c8083000400b846b009a179c2ec8601067e12647dd829d1ed6308c5bf865d15a602142098f0d094e010434681fb02763d945f5404d800211ac24c8f591c42158403785c70bc20132037c001002e2cc4710858d08d612642f680c5061601bc0428f7107660754172839280df0cfc0b7402b8002007423585e9067e00aa00ec01d004311a4000801700b221847dd805900ea008419f80f30c0202242788e9f0ef203640a88459094e01bc153813b11b5022600080170112172437e8aff03c90226300829d011101d63f482de80b30004010833f1f76016430085d700ea0b7c2858089837a01ba03ac021067e03cc7dd829d00de06f42788e9f0f9a1de40a88549045e13cc2538329045901be00b8beb04d204ac01e84a280b3005c01080f101e63eec2c68e21166201fc02c8e9f073604840c1815f00de1bf40f2406f8002005c0c18fbb0bde04bc0de81bb061609841618ea5060d01660008fbb1ac239dc73c85c703023e2c2508dd70bde0b940bf4021802e000419f8609092e40e41228b51166202dc09d815f1d1e02ac4a18ca11ac239dc2e383b91291007600b800101ce001400e8609092e01bc12280d7018201a402c89a105360082034c0170002125c1228005126601a422a83a712fe41444bd4069802e00044b78fbb000a059402f8ba9176e1bf40ad806912fe2dec29e87d080b3005c0008497000a0a6401089c500b2059403a40598002005c012c2450c1202aa010c017000a30cc0e582d30d2a19c410a90c500be07a41d381df15520ab40838086803b4274000801701ce00740108499074e1f440ef81f7055a021c0918b728043005c002804900be06844d089511426072c0fb8828803b001400e83a3074e1f4400b8963004a00844d08a47147a12a431d4025928e24cc7f58af880433a8c3598691031e0b4c737821913990076041805f0252190c32386910d720074751801704fe268200ec9471d1224ca002c01711e2008448888c5000a) (ReplayFast.packedGroup 6 0xbd4297402b806e00ac01a80c70192011c053800b01d60f8c2518183028e43d407b4047806a0ce45f18cea808b116401c886b1dba02fa01bc00b018639cc022803709f215240194045801600dc27c8035018e0f9c22c80390b1611a420c8549024a0a745ec8157190a408c0b888091846209a01bc0370016030c016c3ab005900de00580c3011201240d0800500be2d7a01ac9cb00e500b60248459005900c6061800a805711a4005c0310056002c0238107026200d404b80e5018e11f401b8ee7101100de55a8485155900d6018800b005604c40968047000a028c01a84b5006e273c0428abd156a159411e824309762baa01bc02b006a00c40058293000a011401b89c90746018422489ba808b00d401580a315660e8c0308449152500de0e785651f221bbc37486bb0ce61c1410a859b0142048c81340358056028c0058047000a047c23e8753006e07ac4ca8a07039e01b46b74031805637a40518047000a00c408f8035006f2af45048ac51616273a01ac00b0056011c018811f08fa041c6f58131019e1e12015c00b006e00d407280450056211c09c4045806a039401b808a806b012401a800a806f002c062809101a6012401ac125005b06dc015400b8016031407180b70122034c01a400b800a002c042802d054236ec01b80551b6d00de0e48b96805b00b400589cf010a00140518abd054215945718243047a110407d8ab4805b002c04289cf000a039455a803505422b8c11e83a71579002e02880b50016038404b86010b56031c016850f1dce10e406a8808805b002c04b80c701c2180c3008005009a0174858400b805a001400580d500e100b601680a3000a002c02880b5011a3562016c09b00170144146828f016a013c100802d0016370401b8549079601bc6db40379b6a36ec10081b9005a3e9c051804d202e0f4471390130221002e028828d009e08040dc84391f4e001409d800b202e340c2af80570146389c21c8051051a0a3c002819f0fa600dc626800f0222011423780ae80af02d400285490b1a067c02b87410055013e7d380c7023e024401a86030c02028c027804c80a3023c02882031f3e031c08f80970276359c3e880a30069028603c84490746030204dc0050ea607ac01a811f13fa002c0ad8e731b6d023e06a800521aa42c43a9861700e2023c1f2805582ea0152047c5931c4600aa038c7530136185a030c0050056046c22c8f03008e162c030804d00a21d4c03883e90c2e023c04dc4c10a264082047ca95139e2af40428567048501c608d8459008e3c0c0028061009a01448584061808e028c04b80c7040642c2026c1df0fa20132028cfa704063e7c0638d030121011e05b80e2806b00d4023802b01160a9a023c03102ea11641d585491bba07245d64035818a024430080e3006200d4290808f005601540ce8c6a806b031404886030c02038c0948031008e00d4015886b1e26001422c841904d601445d288791b6d01460e48bab172e11c40a240478772011c1d9805103bd00c6018812900c2001486a8ed7033d018601880e3016e04c4092802b00e218a2018c0311bce39d4095809b017637ac7c48e7502562c7478987770316047410182d90f9d00c605c803102620184050802b0746046a050c4410142028c73f40a1800a2ba455a84b9139e3e5c55e406182620494030802a8063001401890d5033e37a47cf808b014202d4230802a8063035400280db033e37a421c80a3018e0244300803081b7435400240b981aa02e46ec87851bd637a4002806f0062156c30086050122003c2d680c701fa36543e78dd3024e0112018c087000a3e9c6f58031012216b406380fd0872374c80b800f1aee073c022406f8146056c03740318c063e9c04380311f4a013a05ccdeb1bd202e406380910c02180c06d83cf07a2033c05183b90062021a05ccdeb1bd202e406780db826210bc7c440cf879e0f4405183b921762f7a05cc201040600b4790409b82563d5a045c07107da044c6ec407183e6074c5d4406f8af62aba030c0571752074c1e78dd880af06740f983cf17490156015819d172d011650e808a806b06740f98ba4803b026c0ce81d302b9005600a800980122ee40f98bc4801306740e98df4800301bc01580090266020406d806100ea053c06c8141008a058c7318b55000215e423a851f0a32037c17381e10ee200743418c030286015402b401d8012053c040801c800300ac037800900c201d4099808101b6053c06c8b55008a05040a8839d0002146c77880a90ff500060a7802b00de0024099806100ea020406d814102a20e74731804501b202e407b85af00e203d4000803480e303c457e80cf0c0a01c20a8c22f02a216bc17280f680c301bc01580090266020406d814f01b201842a440b996ca02e46a5406181b201d40228503074201842d8414f88d201ba040c08101f501563c0853700aa053c0af41638a1604ba0afc1c916f104662b8854881b7036c004802b01ae017c5e140db801200ac06b80431c0208140b289028013002403780db167a04645b240db81b6060c75884a28233030c08c8bbe802305ac00882612139005e0158d85013a360a005c017001500d600b82bc800300d4000405180a200020aec2a90001026e04d800082b3005c2e94057802e015a0abc2550001055600b86de829b0a4400041498466))) (q (q (ReplayFast.packedGroup 5 0x16a000c001000600ac0638005018602ac06c40018006001401583a30186001c1cd800901ce031c06c83eb000203b406a800301b2016409080ad030600b2004c005018611aa003c005018611ac0158005018e030c00982c307522f3c7248007005e0c1a003c00507522f3c001848d01da07fc09584a2800b00ac00480c7000600940028037001611ac75a80e702c6001c7148015094e06b40b0803d00b203bc5388417194201f43bf8068802b00dc6d08fbb018e0e4420687c700a60102002c02b000a031c081804880130014004400b806e36842358003094612845e78161072200c43038411008100260408048800b001401b80090946060c11d40098012001401b84b70016018c0808005096e11a473a8015093e313c5f98166802b001401b8469094e060c0a5400b887638c46eb4009896e38a425b8f4f0941001625b8003000a11ac6d08e290ac2128c3038161179d001601580090166000c06380d9096e11ac0738163060a001c000801d097e005421b84a7000a06b4018805902aa1092004c003018e036425b8fbb08d6368407380070002007425f8009187204ac6eb8eb507221f1c183800b0099001606e81611599000e01580030746034c041800500be013a00cc1d502b1000e00f8003008e034c019802100f2121457880188043001402380d300660a8401089bb139212142248e010236373a010c0050542180c0698043039e1ec433686b3041e3a340f4834101d218f416e8fda803f000c025856501a600145528a85138a11241214003803e000c554401f808e034c01983a7003e014415382d11db5000e0698003090a2aca001c033010e11ac010800280a3011c0698033074e0e8400f82a704a2124476d400b96aa002a027c1490015009e013800a809b0bc4005404781ae002a022c0cd0015010e065800a806f0274005403585d6002a019c043001500c600580d7207500b63f8859300cd00ae03a800a801b2a542bd8a98801700d4068800b018600b40068035018e001402f8b5f021a024c0e7829d16e900360158035006e01140188073006621ac023800d0a3a055c3018526806700d4063804d016604140198c01038a14ea019c035018e0be41cb8b0d00650136023800d0a3a14ac019400d806a031c0064047806a031c0234045801601140618432808b00d401580c7008a300411582fc808b00dc00585230089011e600800c808b14b406180328057002c0618037006a00ac22c803910d6011405f8b41008e07e401a8c750a01011e01b802b008a180c01c886b017e00d40268cea805700d401b800b0056055c0198603008e0134665809907c501360c48526808f) (ReplayFast.packedGroup 4 0x3e002800d000e031408181170012000c0768001062e116401c83ff01fe0e741d68e851e2a306c2b080651f5e1e240148229046a04d46398d351a3e302c697803b00f6069a006c003000a001c062846901b1002e0048005000e031408180928013000419c800b02d203c400480008017000409b800980120b0401540098006001c00280c501b2000419c8fb908d231040c04007800e00140a64007800a00242508435000e030c1cd813d07dd001e00484a11e9e001400484a1086a018c00381008013001c0028009087600940068005018628fa004c0050016129c73a84b50316003c00480c302a50026002845b00120a9a007c435000e00141d1886b001b0404031400b800204fc25a4009800a08ea003c0010006402c03f909c800b00dc2358007000a000c02283a7075203b427b40078002011400283a7025e00dc00180ab07360ea41d180ed067203c4191802b1f72009c07c909d006a035426f8115007a0044149842500ce003c006803f09f6073c3748191139100160008003000e402c00480f101e60014000802b058201142838181023208ba004c0010672000c805802b058201140b783930a0e10746084007800e3b1400380450002000c42280ff006e00ac00080f90a0602f2003c03708d5001600080370046029400d81090026)) (q (ReplayFast.packedGroup 3 0x240018005000e031408180ed000221ac031800f066e3f4c086810f0022085c2aa857900ed004600280070006002c04f80090002003c19b8e151e4a02c45b88c6704c216241e2400f800a000c00380ed018a040c005886b00c6027c0588009012a004c09a806b0469002e00a8011000e031400283ab0002000c07f8e85001e002406c847f020603b4031810d001604d40e880171b02074c5be40158022001c06280050756000400180ff1d0a0eb40768009073a003c0818ef1203602a476687c50a5e0062009c007018a0004742821b0a1a042a008c011000e000410d802a802300340018005000e03b456981090295) (ReplayFast.packedGroup 0 0x58003000e03b405980051c7a000463a802a800b002c096800b001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24813 : (runProg 6 (evenMask 217) (s24813,get4 s24813 0) p24813).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h63 h64 h68 h76 h80 h84 h90 h98 h106 h107 h109 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s24813 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4679 u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z967 u84 84),(R Z5490 u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1926,(R Z6933 u80 80),Z1926,Z1926⟩,⟨(R u126 Z3201 126),(R Z7844 u52 52),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z288,(R Z5023 u107 107),Z288,Z288⟩,⟨(R u71 Z1161 71),(R Z5720 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2247,(R Z7132 u28 28),Z2247,Z2247⟩,Z3531⟩,⟨⟨(R u12 Z503 12),(R (R (R Z5147 u63 63) u84 84) u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1390,(R Z6724 u68 68),Z1390,Z1390⟩,⟨(R (R Z2586 u34 34) u52 52),(R Z7293 u80 80),(R (R Z2586 u34 34) u52 52),(R (R Z2586 u34 34) u52 52)⟩,Z3825⟩,⟨⟨(R u7 Z725 7),(R Z5308 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1655 u80 80),(R (R Z6808 u28 28) u68 68),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2837,(R Z7550 u52 52),Z2837,Z2837⟩,(R (R Z4174 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4912 u84 84) u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1046,Z5540,Z1046,Z1046⟩,⟨(R u7 Z1984 7),Z6986,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3335⟩,⟨⟨(R u71 Z321 71),(R Z5061 u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u56 Z1200 56),(R (R Z5798 u107 107) u117 117),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z7188 u80 80),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3589⟩,⟨⟨(R u12 Z561 12),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1476,(R Z6743 u68 68),Z1476,Z1476⟩,⟨Z2645,(R Z7412 u80 80),Z2645,Z2645⟩,Z3866⟩,⟨⟨(R u12 Z777 12),(R (R (R Z5351 u63 63) u90 90) u127 127),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u106 (R u98 Z1746 98) 106),(R (R Z6837 u52 52) u68 68),(R u106 (R u98 Z1746 98) 106),(R u106 (R u98 Z1746 98) 106)⟩,⟨(R u57 Z2941 57),Z7614,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4936 u63 63) u127 127),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R Z1097 u30 30),(R (R (R Z5624 u63 63) u107 107) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2030,(R Z7043 u28 28),Z2030,Z2030⟩,Z3425⟩,⟨⟨(R u7 Z340 7),(R (R Z5083 u84 84) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1274 121),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2469,Z7211,Z2469,Z2469⟩,Z3645⟩,⟨⟨(R u109 Z644 109),Z5223,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1553,(R Z6761 u68 68),Z1553,Z1553⟩,⟨Z2700,(R (R Z7452 u28 28) u80 80),Z2700,Z2700⟩,Z4054⟩,⟨⟨Z859,(R (R Z5385 u90 90) u107 107),Z859,Z859⟩,⟨Z1782,(R Z6875 u68 68),Z1782,Z1782⟩,⟨(R u57 Z3032 57),(R Z7696 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4422⟩⟩,⟨⟨⟨Z164,Z4972,Z164,Z164⟩,⟨Z1123,(R (R Z5676 u107 107) u117 117),Z1123,Z1123⟩,⟨(R Z2081 u120 120),(R Z7068 u80 80),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3489⟩,⟨⟨(R u65 Z424 65),(R Z5113 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),(R Z6395 u52 52),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2509 57),(R Z7252 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3762⟩,⟨⟨Z684,Z5261,Z684,Z684⟩,⟨(R Z1603 u127 127),(R (R Z6784 u68 68) u80 80),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u62 Z2780 62),(R Z7499 u52 52),(R u62 Z2780 62),(R u62 Z2780 62)⟩,(R Z4130 u84 84)⟩,⟨⟨(R Z913 u84 84),Z5431,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u98 Z1845 98),Z6905,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z3107,(R Z7759 u28 28),Z3107,Z3107⟩,(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4706 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,(R (R Z5502 u63 63) u127 127),Z973,Z973⟩,⟨Z1948,(R Z6942 u80 80),Z1948,Z1948⟩,(R u126 Z3302 126)⟩,⟨⟨Z293,Z5036,Z293,Z293⟩,⟨(R u71 Z1169 71),(R Z5734 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u12 Z2251 12),Z7153,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3546⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5172 u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1427,(R (R Z6729 u52 52) u68 68),Z1427,Z1427⟩,⟨Z2599,Z7338,Z2599,Z2599⟩,Z3829⟩,⟨⟨(R u71 Z748 71),(R Z5315 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u1 Z1672 1),(R Z6815 u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7562 u52 52),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R (R (R Z4186 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4917 u84 84) u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1072 u117 117),(R (R Z5571 u63 63) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1996 7),(R Z6997 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3353⟩,⟨⟨(R u71 Z326 71),(R Z5067 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1222,Z1222⟩,⟨(R u62 Z2362 62),(R Z7193 u80 80),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3608⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5197 u90 90),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1490,(R Z6748 u68 68),Z1490,Z1490⟩,⟨Z2649,(R (R Z7421 u52 52) u80 80),Z2649,Z2649⟩,Z3875⟩,⟨⟨(R u1 Z823 1),(R Z5357 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u106 (R u98 Z1753 98) 106),(R (R Z6844 u28 28) u68 68),(R u106 (R u98 Z1753 98) 106),(R u106 (R u98 Z1753 98) 106)⟩,⟨(R u57 Z2948 57),Z7627,(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R (R Z4310 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨Z88,(R Z4945 u90 90),Z88,Z88⟩,⟨(R Z1102 u30 30),(R Z5639 u117 117),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u56 Z2044 56),Z7050,(R u56 Z2044 56),(R u56 Z2044 56)⟩,Z3443⟩,⟨⟨(R u7 Z344 7),(R Z5090 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1280 121),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2478 u64 64),Z7223,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3658⟩,⟨⟨Z654,(R Z5238 u107 107),Z654,Z654⟩,⟨(R Z1578 u63 63),(R Z6766 u68 68),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2715 u84 84) u120 120),(R (R Z7472 u52 52) u80 80),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z4094⟩,⟨⟨Z873,(R (R (R Z5402 u63 63) u90 90) u127 127),Z873,Z873⟩,⟨(R Z1813 u107 107),(R Z6880 u68 68),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u121 Z3048 121),Z7723,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4467 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4987 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,Z5688,Z1127,Z1127⟩,⟨(R u106 (R u98 Z2177 98) 106),(R Z7073 u80 80),(R u106 (R u98 Z2177 98) 106),(R u106 (R u98 Z2177 98) 106)⟩,Z3501⟩,⟨⟨(R u12 Z443 12),(R Z5120 u84 84),(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1372,(R Z6555 u28 28),Z1372,Z1372⟩,⟨(R u57 Z2518 57),Z7261,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3776⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5279 u107 107),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1614,(R (R Z6790 u68 68) u80 80),Z1614,Z1614⟩,⟨(R u62 (R u56 Z2787 56) 62),Z7515,(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R Z4138 u84 84)⟩,⟨⟨Z917,Z5447,Z917,Z917⟩,⟨Z1850,Z6913,Z1850,Z1850⟩,⟨Z3117,(R (R Z7764 u28 28) u52 52),Z3117,Z3117⟩,(R Z4594 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4730 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z5515,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u98 Z1956 98),Z6955,(R u98 Z1956 98),(R u98 Z1956 98)⟩,Z3317⟩,⟨⟨Z297,(R (R Z5046 u63 63) u127 127),Z297,Z297⟩,⟨(R u71 Z1175 71),Z5741,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2261 12),Z7163,(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3564⟩,⟨⟨(R u12 Z547 12),(R (R (R Z5177 u63 63) u84 84) u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z6734 u68 68),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2613,Z7379,Z2613,Z2613⟩,Z3854⟩,⟨⟨Z762,(R Z5321 u90 90),Z762,Z762⟩,⟨(R u98 (R u65 Z1692 65) 98),(R Z6823 u68 68),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7583,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4199⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4924,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1076,(R (R Z5586 u63 63) u127 127),Z1076,Z1076⟩,⟨(R u71 Z2012 71),Z7018,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3376⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1232 u120 120),(R (R (R Z5816 u63 63) u107 107) u127 127),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u109 Z2429 109),(R Z7199 u80 80),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3614⟩,⟨⟨(R Z625 u45 45),(R Z5206 u90 90),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R Z1498 u125 125),(R Z6752 u68 68),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2660,(R (R Z7434 u28 28) u80 80),Z2660,Z2660⟩,Z3879⟩,⟨⟨(R u65 Z843 65),(R (R Z5364 u90 90) u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 (R u98 Z1758 98) 106),(R Z6852 u68 68),(R u106 (R u98 Z1758 98) 106),(R u106 (R u98 Z1758 98) 106)⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z7641 u52 52),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩,(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4955,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1110,(R (R Z5652 u63 63) u127 127),Z1110,Z1110⟩,⟨Z2061,Z7056,Z2061,Z2061⟩,Z3454⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R Z5097 u84 84),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨(R Z1312 u28 28),(R Z5963 u68 68),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2486,Z7233,Z2486,Z2486⟩,Z3672⟩,⟨⟨Z667,(R (R Z5246 u63 63) u127 127),Z667,Z667⟩,⟨Z1582,(R Z6773 u68 68),Z1582,Z1582⟩,⟨Z2735,(R (R Z7484 u52 52) u80 80),Z2735,Z2735⟩,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z882,(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),Z882,Z882⟩,⟨(R Z1817 u107 107),(R Z6886 u80 80),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z7732 u52 52),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩,Z4486⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4995,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),Z5696,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,(R Z7079 u80 80),Z2194,Z2194⟩,Z3512⟩,⟨⟨(R u106 Z473 106),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1376,(R Z6695 u52 52),Z1376,Z1376⟩,⟨(R u121 Z2542 121),Z7278,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3784⟩,⟨⟨Z705,Z5292,Z705,Z705⟩,⟨Z1633,(R Z6794 u68 68),Z1633,Z1633⟩,⟨(R u126 Z2815 126),(R Z7522 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4146 u84 84)⟩,⟨⟨Z938,(R Z5460 u117 117),Z938,Z938⟩,⟨Z1871,Z6920,Z1871,Z1871⟩,⟨(R Z3121 u122 122),Z7824,(R Z3121 u122 122),(R Z3121 u122 122)⟩,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4905 u84 84) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,Z5527,Z1025,Z1025⟩,⟨(R u98 Z1963 98),Z6976,(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3324⟩,⟨⟨(R u7 Z317 7),(R (R Z5057 u84 84) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1193,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1193,Z1193⟩,⟨(R u106 Z2282 106),(R Z7172 u52 52),(R u106 Z2282 106),(R u106 Z2282 106)⟩,Z3570⟩,⟨⟨(R u12 Z553 12),(R (R (R Z5182 u63 63) u84 84) u127 127),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1461,(R (R Z6738 u28 28) u68 68),Z1461,Z1461⟩,⟨Z2640,(R (R Z7401 u28 28) u80 80),Z2640,Z2640⟩,Z3861⟩,⟨⟨Z773,(R (R (R Z5339 u63 63) u90 90) u127 127),Z773,Z773⟩,⟨(R u65 Z1704 65),(R Z6832 u68 68),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z7593 u28 28),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,Z4226⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4930,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1088,Z5602,Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R Z7038 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3384⟩,⟨⟨(R u7 Z335 7),(R (R Z5077 u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1239 57),(R (R Z5852 u63 63) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2456,Z7203,Z2456,Z2456⟩,Z3618⟩,⟨⟨(R u109 Z632 109),(R Z5213 u107 107),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u126 Z1536 126),(R Z6757 u68 68),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2664,(R (R Z7447 u28 28) u80 80),Z2664,Z2664⟩,(R Z3939 u107 107)⟩,⟨⟨(R u65 Z851 65),(R Z5371 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1768,(R Z6866 u68 68),Z1768,Z1768⟩,⟨Z3018,(R Z7692 u28 28),Z3018,Z3018⟩,Z4375⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4964,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨Z1116,(R Z5659 u117 117),Z1116,Z1116⟩,⟨(R Z2077 u120 120),Z7061,(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3470⟩,⟨⟨(R u1 Z396 1),(R Z5104 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1358,Z6151,Z1358,Z1358⟩,⟨(R (R Z2503 u80 80) u110 110),Z7243,(R (R Z2503 u80 80) u110 110),(R (R Z2503 u80 80) u110 110)⟩,Z3716⟩,⟨⟨(R Z676 u30 30),Z5252,(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1591,(R (R Z6779 u68 68) u80 80),Z1591,Z1591⟩,⟨Z2744,(R Z7491 u28 28),Z2744,Z2744⟩,(R (R Z4125 u84 84) u90 90)⟩,⟨⟨Z897,Z5425,Z897,Z897⟩,⟨Z1827,Z6892,Z1827,Z1827⟩,⟨Z3103,(R Z7750 u28 28),Z3103,Z3103⟩,(R (R Z4510 u63 63) u127 127)⟩⟩,⟨⟨⟨Z269,Z5005,Z269,Z269⟩,⟨(R u7 Z1143 7),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2207,Z7102,Z2207,Z2207⟩,Z3521⟩,⟨⟨(R u12 Z496 12),(R Z5142 u84 84),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1381,(R (R Z6716 u68 68) u80 80),Z1381,Z1381⟩,⟨Z2560,(R Z7288 u52 52),Z2560,Z2560⟩,Z3805⟩,⟨⟨(R u7 Z714 7),Z5301,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1643,(R Z6801 u68 68),Z1643,Z1643⟩,⟨Z2825,(R (R Z7529 u28 28) u52 52),Z2825,Z2825⟩,(R Z4166 u84 84)⟩,⟨⟨Z958,(R Z5476 u107 107),Z958,Z958⟩,⟨(R u109 Z1902 109),Z6926,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u62 Z3181 62),Z7829,(R u62 Z3181 62),(R u62 Z3181 62)⟩,Z4666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4686,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z968 u84 84),(R (R Z5493 u63 63) u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1928,(R (R Z6936 u28 28) u80 80),Z1928,Z1928⟩,⟨(R u126 Z3203 126),(R Z7849 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z289,(R Z5024 u107 107),Z289,Z289⟩,⟨(R u71 Z1163 71),(R (R Z5721 u107 107) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2248,(R Z7133 u28 28),Z2248,Z2248⟩,Z3533⟩,⟨⟨Z519,(R (R Z5158 u84 84) u107 107),Z519,Z519⟩,⟨Z1391,(R Z6725 u68 68),Z1391,Z1391⟩,⟨(R u98 Z2589 98),(R Z7294 u80 80),(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3826⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1656 u80 80),(R Z6811 u68 68),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2838,Z7557,Z2838,Z2838⟩,(R (R Z4175 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4914 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1051,(R (R Z5541 u63 63) u127 127),Z1051,Z1051⟩,⟨(R u7 Z1987 7),Z6988,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3337⟩,⟨⟨(R u71 Z322 71),(R Z5062 u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1202 56),(R Z5800 u107 107),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z7189 u80 80),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3591⟩,⟨⟨(R u12 Z564 12),(R Z5193 u90 90),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1481,(R Z6744 u68 68),Z1481,Z1481⟩,⟨Z2646,(R (R Z7413 u28 28) u80 80),Z2646,Z2646⟩,Z3868⟩,⟨⟨Z782,(R Z5352 u90 90),Z782,Z782⟩,⟨(R u106 (R u98 Z1749 98) 106),(R (R Z6839 u28 28) u68 68),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,⟨(R u57 Z2942 57),Z7615,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4266 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4939 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1098 u30 30),Z5632,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u56 Z2036 56),Z7046,(R u56 Z2036 56),(R u56 Z2036 56)⟩,Z3433⟩,⟨⟨(R u7 Z341 7),(R (R Z5086 u84 84) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1276 121),(R (R Z5862 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2472,(R Z7213 u52 52),Z2472,Z2472⟩,Z3649⟩,⟨⟨Z646,(R Z5231 u117 117),Z646,Z646⟩,⟨Z1554,(R (R Z6762 u52 52) u68 68),Z1554,Z1554⟩,⟨Z2706,(R (R Z7459 u52 52) u80 80),Z2706,Z2706⟩,Z4055⟩,⟨⟨Z864,(R (R Z5388 u90 90) u107 107),Z864,Z864⟩,⟨Z1788,(R (R Z6876 u52 52) u68 68),Z1788,Z1788⟩,⟨(R u57 Z3033 57),Z7713,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4424⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4977,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,(R Z5678 u107 107),Z1124,Z1124⟩,⟨(R Z2082 u120 120),(R Z7069 u80 80),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3495⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5114 u63 63) u84 84) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1368,(R Z6495 u28 28),Z1368,Z1368⟩,⟨(R u57 Z2512 57),(R Z7253 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3763⟩,⟨⟨Z686,Z5262,Z686,Z686⟩,⟨(R Z1604 u127 127),(R (R Z6786 u68 68) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u62 Z2781 62),Z7508,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4131 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5442 u63 63) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u98 Z1846 98),Z6906,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z3114,(R Z7760 u28 28),Z3114,Z3114⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4707 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z976,(R (R (R Z5505 u63 63) u117 117) u127 127),Z976,Z976⟩,⟨(R Z1950 u34 34),(R (R Z6944 u52 52) u80 80),(R Z1950 u34 34),(R Z1950 u34 34)⟩,(R u126 Z3303 126)⟩,⟨⟨Z294,(R Z5038 u117 117),Z294,Z294⟩,⟨(R u71 Z1171 71),Z5736,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u12 Z2252 12),Z7154,(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3548⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z5173 u84 84),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6731 u68 68),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u98 Z2602 98),(R Z7355 u28 28),(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3830⟩,⟨⟨(R u71 Z749 71),(R Z5316 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u1 Z1674 1),(R (R Z6816 u52 52) u68 68),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2874 u117 117) u120 120),(R Z7566 u52 52),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,(R (R (R Z4187 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4919 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1073 u117 117),(R (R Z5576 u63 63) u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1997 7),(R (R Z6999 u28 28) u52 52),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3372⟩,⟨⟨(R u71 Z327 71),(R Z5068 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),(R (R Z5807 u107 107) u117 117),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2364 62),(R Z7195 u80 80),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3609⟩,⟨⟨Z599,(R (R Z5199 u90 90) u107 107),Z599,Z599⟩,⟨(R Z1495 u125 125),(R (R Z6749 u68 68) u80 80),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2655,(R (R Z7424 u28 28) u80 80),Z2655,Z2655⟩,Z3876⟩,⟨⟨(R u1 Z825 1),(R Z5358 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 (R u98 Z1755 98) 106),(R (R Z6845 u28 28) u68 68),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,⟨(R u121 Z2955 121),(R Z7628 u52 52),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4311 u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4946 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1105,(R (R Z5642 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u56 Z2047 56),(R Z7051 u52 52),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3446⟩,⟨⟨(R u71 Z363 71),(R Z5091 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1282 u90 90),(R Z5957 u68 68),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2479 u64 64),Z7224,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3661⟩,⟨⟨Z657,Z5240,Z657,Z657⟩,⟨(R Z1579 u63 63),(R (R Z6769 u28 28) u68 68),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2716 u84 84),(R Z7479 u80 80),(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z4099⟩,⟨⟨Z875,(R Z5406 u90 90),Z875,Z875⟩,⟨Z1814,(R (R Z6881 u52 52) u68 68),Z1814,Z1814⟩,⟨(R u121 Z3059 121),(R Z7725 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4471⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4990 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1128,(R Z5689 u117 117),Z1128,Z1128⟩,⟨(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R Z7075 u80 80),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122)⟩,Z3505⟩,⟨⟨Z446,(R Z5121 u84 84),Z446,Z446⟩,⟨Z1373,(R Z6559 u28 28),Z1373,Z1373⟩,⟨(R u57 Z2524 57),Z7273,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3778⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5280 u107 107),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z6791 u52 52) u68 68) u80 80),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2789 62),Z7517,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R Z4139 u84 84)⟩,⟨⟨Z926,(R (R Z5453 u63 63) u127 127),Z926,Z926⟩,⟨(R u98 Z1856 98),(R Z6915 u52 52),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R Z3118 u122 122),(R Z7765 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩,(R Z4598 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4731 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5520 u63 63) u127 127),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u98 Z1957 98),(R Z6957 u52 52),(R u98 Z1957 98),(R u98 Z1957 98)⟩,Z3318⟩,⟨⟨Z298,(R (R Z5050 u63 63) u127 127),Z298,Z298⟩,⟨Z1182,(R (R Z5742 u63 63) u127 127),Z1182,Z1182⟩,⟨(R u12 Z2262 12),(R Z7165 u52 52),(R u12 Z2262 12),(R u12 Z2262 12)⟩,Z3566⟩,⟨⟨(R u12 Z548 12),(R Z5178 u84 84),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z6735 u68 68),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2632,(R Z7390 u52 52),Z2632,Z2632⟩,Z3858⟩,⟨⟨(R u12 Z764 12),(R Z5325 u90 90),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z6825 u68 68),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R u56 Z2888 56),Z7584,(R u56 Z2888 56),(R u56 Z2888 56)⟩,Z4203⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4925,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1077,(R Z5589 u107 107),Z1077,Z1077⟩,⟨(R u71 Z2013 71),Z7027,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3378⟩,⟨⟨(R u71 Z331 71),(R (R Z5073 u84 84) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5842 u63 63) u127 127),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u109 Z2431 109),(R (R Z7200 u52 52) u80 80),(R u109 Z2431 109),(R u109 Z2431 109)⟩,Z3615⟩,⟨⟨Z628,(R (R (R Z5207 u63 63) u90 90) u127 127),Z628,Z628⟩,⟨(R Z1499 u125 125),(R Z6753 u68 68),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2661,(R Z7440 u80 80),Z2661,Z2661⟩,Z3881⟩,⟨⟨(R u65 Z845 65),(R Z5366 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u98 Z1761 98),(R (R Z6854 u52 52) u68 68),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7674,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4342⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4957 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1112,(R Z5654 u107 107),Z1112,Z1112⟩,⟨Z2067,Z7057,Z2067,Z2067⟩,Z3456⟩,⟨⟨Z387,(R (R Z5098 u84 84) u117 117),Z387,Z387⟩,⟨(R (R Z1314 u28 28) u30 30),Z6103,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2488,Z7234,Z2488,Z2488⟩,Z3675⟩,⟨⟨Z670,Z5247,Z670,Z670⟩,⟨Z1584,(R Z6774 u68 68),Z1584,Z1584⟩,⟨Z2740,(R Z7485 u80 80),Z2740,Z2740⟩,(R Z4122 u84 84)⟩,⟨⟨Z884,(R (R (R Z5417 u63 63) u90 90) u127 127),Z884,Z884⟩,⟨Z1818,Z6887,Z1818,Z1818⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7737 u28 28),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4490⟩⟩,⟨⟨⟨Z247,Z4997,Z247,Z247⟩,⟨(R u7 Z1137 7),(R (R Z5697 u63 63) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2196,(R (R Z7080 u52 52) u80 80),Z2196,Z2196⟩,Z3515⟩,⟨⟨(R u106 Z484 106),(R Z5127 u84 84),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1377,(R Z6713 u68 68),Z1377,Z1377⟩,⟨(R u121 Z2547 121),Z7283,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3789⟩,⟨⟨(R u7 Z707 7),(R Z5294 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1634,(R Z6795 u68 68),Z1634,Z1634⟩,⟨(R u126 Z2816 126),(R Z7524 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4147 u84 84)⟩,⟨⟨Z940,(R (R Z5463 u63 63) u127 127),Z940,Z940⟩,⟨Z1874,(R Z6922 u28 28),Z1874,Z1874⟩,⟨(R Z3123 u122 122),(R Z7825 u52 52),(R Z3123 u122 122),(R Z3123 u122 122)⟩,(R (R (R Z4619 u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4906 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1032,(R (R Z5531 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1966,Z6978,Z1966,Z1966⟩,Z3326⟩,⟨⟨(R u71 Z318 71),(R Z5058 u84 84),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u56 Z1195 56),(R (R Z5752 u63 63) u127 127),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2285,(R Z7173 u80 80),Z2285,Z2285⟩,Z3572⟩,⟨⟨(R u12 Z555 12),(R (R Z5183 u84 84) u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R Z1469 u30 30),(R Z6739 u68 68),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2642,(R Z7406 u80 80),Z2642,Z2642⟩,Z3862⟩,⟨⟨Z774,(R Z5341 u90 90),Z774,Z774⟩,⟨(R u106 (R u98 Z1740 98) 106),(R Z6834 u68 68),(R u106 (R u98 Z1740 98) 106),(R u106 (R u98 Z1740 98) 106)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z7594 u28 28),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4931,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1089,(R Z5604 u117 117),Z1089,Z1089⟩,⟨(R u71 Z2021 71),Z7039,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3385⟩,⟨⟨(R u7 Z336 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1242 57),(R Z5853 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2459,Z7204,Z2459,Z2459⟩,Z3619⟩,⟨⟨(R u109 Z635 109),Z5215,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R u126 Z1541 126),(R Z6758 u68 68),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2665,(R (R Z7448 u28 28) u80 80),Z2665,Z2665⟩,(R (R Z3971 u63 63) u127 127)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5372 u63 63) u90 90) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1770,(R (R Z6867 u52 52) u68 68),Z1770,Z1770⟩,⟨(R u57 Z3020 57),(R Z7693 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4387 u107 107)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4965 u63 63) u127 127),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1118,Z5661,Z1118,Z1118⟩,⟨Z2078,Z7063,Z2078,Z2078⟩,Z3472⟩,⟨⟨(R u65 Z415 65),(R Z5109 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1361,(R Z6175 u80 80),Z1361,Z1361⟩,⟨(R (R Z2504 u80 80) u110 110),Z7244,(R (R Z2504 u80 80) u110 110),(R (R Z2504 u80 80) u110 110)⟩,Z3756⟩,⟨⟨(R Z677 u30 30),Z5256,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1600,(R (R Z6780 u68 68) u80 80),Z1600,Z1600⟩,⟨Z2772,Z7494,Z2772,Z2772⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨Z909,(R Z5427 u117 117),Z909,Z909⟩,⟨Z1836,Z6896,Z1836,Z1836⟩,⟨Z3104,(R Z7751 u28 28),Z3104,Z3104⟩,(R Z4518 u107 107)⟩⟩,⟨⟨⟨Z270,Z5006,Z270,Z270⟩,⟨(R u7 Z1146 7),(R (R Z5707 u63 63) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2209,Z7123,Z2209,Z2209⟩,Z3524⟩,⟨⟨(R u12 Z497 12),(R Z5143 u84 84),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1385,(R Z6717 u68 68),Z1385,Z1385⟩,⟨(R (R Z2581 u34 34) u52 52),Z7289,(R (R Z2581 u34 34) u52 52),(R (R Z2581 u34 34) u52 52)⟩,Z3806⟩,⟨⟨(R u7 Z719 7),(R (R Z5302 u63 63) u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1650,(R Z6802 u68 68),Z1650,Z1650⟩,⟨(R u56 Z2826 56),(R Z7530 u28 28),(R u56 Z2826 56),(R u56 Z2826 56)⟩,(R Z4167 u84 84)⟩,⟨⟨Z961,(R (R Z5477 u107 107) u117 117),Z961,Z961⟩,⟨(R u109 Z1908 109),(R Z6930 u52 52),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u62 Z3182 62),(R Z7830 u52 52),(R u62 Z3182 62),(R u62 Z3182 62)⟩,(R (R Z4670 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4690 u63 63) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,Z5494,Z969,Z969⟩,⟨Z1939,(R Z6937 u80 80),Z1939,Z1939⟩,⟨(R u126 Z3208 126),(R Z7851 u52 52),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z290,(R Z5027 u107 107),Z290,Z290⟩,⟨(R u71 Z1165 71),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u12 Z2249 12),(R (R Z7135 u28 28) u52 52),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3534⟩,⟨⟨Z531,(R (R Z5159 u84 84) u107 107),Z531,Z531⟩,⟨Z1392,(R Z6726 u68 68),Z1392,Z1392⟩,⟨(R u98 Z2592 98),(R (R Z7297 u28 28) u80 80),(R u98 Z2592 98),(R u98 Z2592 98)⟩,Z3827⟩,⟨⟨(R u71 Z745 71),(R (R Z5312 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1657 u80 80),(R Z6813 u68 68),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R Z2851 u63 63),(R Z7559 u52 52),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4915 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1054,(R (R Z5555 u107 107) u117 117),Z1054,Z1054⟩,⟨(R u7 Z1990 7),(R Z6990 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3339⟩,⟨⟨(R u71 Z324 71),(R (R Z5064 u84 84) u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1203,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1203,Z1203⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),(R Z7191 u80 80),(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3593⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5195 u90 90),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1485,(R Z6745 u68 68),Z1485,Z1485⟩,⟨Z2647,(R Z7418 u80 80),Z2647,Z2647⟩,Z3873⟩,⟨⟨(R u1 Z814 1),(R (R Z5354 u90 90) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u98 Z1750 98),(R (R Z6841 u28 28) u68 68),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R u57 Z2944 57),Z7623,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R Z4940 u90 90),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R Z1100 u30 30),(R Z5634 u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2041,Z7048,Z2041,Z2041⟩,Z3434⟩,⟨⟨(R u7 Z342 7),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5865 u63 63) u117 117) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2475 u64 64),Z7216,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3654⟩,⟨⟨Z652,Z5233,Z652,Z652⟩,⟨Z1555,(R Z6763 u68 68),Z1555,Z1555⟩,⟨(R Z2713 u120 120),(R Z7469 u80 80),(R Z2713 u120 120),(R Z2713 u120 120)⟩,Z4056⟩,⟨⟨Z869,(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),Z869,Z869⟩,⟨Z1791,(R Z6878 u68 68),Z1791,Z1791⟩,⟨(R u57 Z3034 57),Z7714,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4978 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1125,Z1125⟩,⟨(R u57 Z2097 57),(R Z7071 u80 80),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3498⟩,⟨⟨(R u65 Z430 65),(R Z5115 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1369,Z6515,Z1369,Z1369⟩,⟨(R u57 Z2515 57),(R Z7254 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3764⟩,⟨⟨Z695,(R Z5264 u117 117),Z695,Z695⟩,⟨(R Z1605 u127 127),(R (R Z6788 u68 68) u80 80),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 (R u56 Z2783 56) 62),(R Z7510 u52 52),(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩,(R Z4132 u84 84)⟩,⟨⟨(R Z915 u90 90),Z5443,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u98 Z1847 98),(R Z6907 u28 28),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z3115,(R (R Z7761 u28 28) u52 52),Z3115,Z3115⟩,(R (R Z4550 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4717 u63 63) u117 117) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,(R (R Z5508 u63 63) u127 127),Z982,Z982⟩,⟨(R u98 Z1951 98),Z6953,(R u98 Z1951 98),(R u98 Z1951 98)⟩,(R u126 Z3306 126)⟩,⟨⟨Z295,(R (R Z5041 u63 63) u127 127),Z295,Z295⟩,⟨(R u71 Z1172 71),(R (R Z5737 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2259,(R Z7156 u52 52),Z2259,Z2259⟩,Z3550⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z5174 u84 84) u117 117),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6732 u68 68),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u98 Z2605 98),(R Z7357 u28 28),(R u98 Z2605 98),(R u98 Z2605 98)⟩,Z3832⟩,⟨⟨(R u71 Z751 71),(R (R Z5318 u90 90) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u1 Z1675 1),(R Z6818 u68 68),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z7578 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R (R (R Z4188 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1074 u117 117),(R (R Z5580 u63 63) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2007 71),Z7003,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3373⟩,⟨⟨(R u71 Z328 71),(R (R Z5069 u84 84) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R (R Z5810 u63 63) u107 107) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u62 Z2368 62),(R Z7197 u80 80),(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3610⟩,⟨⟨Z620,(R Z5201 u90 90),Z620,Z620⟩,⟨(R Z1496 u125 125),(R Z6750 u68 68),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2658,(R Z7428 u80 80),Z2658,Z2658⟩,Z3877⟩,⟨⟨(R u1 Z827 1),(R Z5361 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u106 (R u98 Z1756 98) 106),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u106 (R u98 Z1756 98) 106),(R u106 (R u98 Z1756 98) 106)⟩,⟨(R u121 Z2957 121),(R Z7632 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4322⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4950 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1106,(R (R Z5646 u63 63) u127 127),Z1106,Z1106⟩,⟨Z2052,Z7054,Z2052,Z2052⟩,Z3451⟩,⟨⟨(R u71 Z364 71),(R Z5095 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5959 u68 68),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2480 u64 64),(R Z7225 u52 52),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3666⟩,⟨⟨Z663,Z5241,Z663,Z663⟩,⟨Z1580,(R Z6770 u68 68),Z1580,Z1580⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7481 u52 52) u80 80),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,(R Z4107 u117 117)⟩,⟨⟨Z877,(R (R (R Z5407 u63 63) u90 90) u127 127),Z877,Z877⟩,⟨(R Z1815 u107 107),(R (R Z6883 u52 52) u68 68),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z3071,Z7727,Z3071,Z3071⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4991,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,Z5691,Z1129,Z1129⟩,⟨Z2191,(R Z7077 u80 80),Z2191,Z2191⟩,Z3509⟩,⟨⟨(R u12 Z452 12),(R (R Z5123 u84 84) u117 117),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1374,(R (R Z6563 u28 28) u52 52),Z1374,Z1374⟩,⟨(R u121 Z2535 121),Z7274,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3780⟩,⟨⟨(R Z703 u110 110),(R Z5283 u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z6792 u68 68) u80 80),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2790 62),Z7518,(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z4140 u84 84)⟩,⟨⟨Z932,(R Z5455 u107 107),Z932,Z932⟩,⟨(R u98 Z1858 98),Z6918,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R Z3119 u122 122),(R (R Z7768 u28 28) u52 52),(R Z3119 u122 122),(R Z3119 u122 122)⟩,(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4732 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5521,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1960,(R Z6969 u52 52),Z1960,Z1960⟩,Z3319⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u56 Z1186 56),(R (R Z5746 u63 63) u127 127),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u106 Z2279 106),(R Z7168 u52 52),(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3568⟩,⟨⟨(R u12 Z550 12),(R (R Z5179 u84 84) u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z6736 u68 68),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R Z2634 u52 52),(R Z7398 u80 80),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3859⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5326 u63 63) u90 90) u127 127),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u65 Z1698 65),(R (R Z6827 u52 52) u68 68),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u56 Z2894 56),(R Z7586 u52 52),(R u56 Z2894 56),(R u56 Z2894 56)⟩,Z4206⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4926,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1079,(R Z5594 u117 117),Z1079,Z1079⟩,⟨(R u71 Z2016 71),Z7031,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3380⟩,⟨⟨(R u71 Z332 71),(R (R Z5075 u84 84) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5846 u63 63) u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7201 u80 80),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3616⟩,⟨⟨(R u109 Z629 109),Z5210,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u126 Z1530 126),(R (R Z6754 u28 28) u68 68),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2662,(R (R Z7442 u52 52) u80 80),Z2662,Z2662⟩,(R Z3903 u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z5367 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1765,(R Z6864 u68 68),Z1765,Z1765⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7688 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4366 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4959,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1114,Z5656,Z1114,Z1114⟩,⟨Z2071,(R Z7058 u28 28),Z2071,Z2071⟩,Z3458⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,Z6107,Z1341,Z1341⟩,⟨Z2497,(R Z7238 u28 28),Z2497,Z2497⟩,Z3677⟩,⟨⟨(R Z673 u30 30),(R Z5249 u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1585,(R Z6775 u68 68),Z1585,Z1585⟩,⟨Z2741,(R (R Z7486 u52 52) u80 80),Z2741,Z2741⟩,(R Z4123 u84 84)⟩,⟨⟨Z885,Z5420,Z885,Z885⟩,⟨Z1823,Z6888,Z1823,Z1823⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z7739 u28 28) u52 52),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩,Z4494⟩⟩,⟨⟨⟨Z267,(R Z4998 u117 117),Z267,Z267⟩,⟨(R u7 Z1139 7),(R Z5698 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,Z7090,Z2198,Z2198⟩,Z3517⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z5137 u63 63) u84 84) u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1378,(R Z6714 u68 68),Z1378,Z1378⟩,⟨(R u121 Z2548 121),Z7284,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3801⟩,⟨⟨(R u7 Z710 7),(R (R Z5297 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1637,(R (R Z6796 u28 28) u68 68),Z1637,Z1637⟩,⟨(R u126 Z2818 126),(R Z7526 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨Z941,(R Z5474 u107 107),Z941,Z941⟩,⟨(R Z1893 u45 45),Z6923,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7827,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4650⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4908 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1038,Z5535,Z1038,Z1038⟩,⟨(R u98 Z1969 98),Z6979,(R u98 Z1969 98),(R u98 Z1969 98)⟩,Z3327⟩,⟨⟨(R u71 Z319 71),(R Z5059 u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u56 Z1197 56),(R Z5796 u107 107),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R (R Z2293 u76 76) u107 107),Z7181,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3574⟩,⟨⟨(R u12 Z557 12),(R (R (R Z5186 u63 63) u84 84) u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R Z1470 u30 30),(R Z6741 u68 68),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2643,(R Z7407 u80 80),Z2643,Z2643⟩,Z3863⟩,⟨⟨(R u12 Z775 12),(R Z5345 u90 90),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u106 (R u98 Z1743 98) 106),(R Z6835 u68 68),(R u106 (R u98 Z1743 98) 106),(R u106 (R u98 Z1743 98) 106)⟩,⟨(R u57 Z2938 57),(R (R Z7595 u28 28) u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4251 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4933 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1092,(R (R Z5607 u63 63) u127 127),Z1092,Z1092⟩,⟨(R u71 Z2022 71),Z7040,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3386⟩,⟨⟨(R u7 Z337 7),(R (R Z5081 u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1245 57),(R (R Z5856 u63 63) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2461,(R Z7205 u28 28),Z2461,Z2461⟩,Z3620⟩,⟨⟨Z637,Z5216,Z637,Z637⟩,⟨(R u126 Z1542 126),(R Z6759 u68 68),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2694,(R (R Z7449 u28 28) u80 80),Z2694,Z2694⟩,(R Z4050 u84 84)⟩,⟨⟨(R u65 Z854 65),(R (R Z5383 u90 90) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1771,(R Z6870 u68 68),Z1771,Z1771⟩,⟨(R u57 Z3021 57),(R Z7694 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4967,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1119,(R (R Z5662 u63 63) u127 127),Z1119,Z1119⟩,⟨(R Z2079 u120 120),Z7065,(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3473⟩,⟨⟨(R u65 Z418 65),(R Z5110 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),Z6219,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2506 u80 80) u110 110),(R Z7248 u28 28),(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3759⟩,⟨⟨(R Z678 u30 30),(R (R Z5257 u63 63) u127 127),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R Z1601 u127 127),(R (R Z6782 u68 68) u80 80),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7496,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩,(R (R Z4128 u84 84) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5429,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R Z1839 u34 34) u52 52),(R Z6902 u80 80),(R (R Z1839 u34 34) u52 52),(R (R Z1839 u34 34) u52 52)⟩,⟨Z3105,(R (R Z7752 u28 28) u52 52),Z3105,Z3105⟩,(R Z4519 u107 107)⟩⟩,⟨⟨⟨Z271,(R Z5008 u117 117),Z271,Z271⟩,⟨(R u7 Z1148 7),(R Z5718 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2212,Z7124,Z2212,Z2212⟩,Z3528⟩,⟨⟨(R u12 Z499 12),(R (R Z5144 u84 84) u117 117),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1388,(R Z6719 u68 68),Z1388,Z1388⟩,⟨(R Z2582 u52 52),(R Z7290 u52 52),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3809⟩,⟨⟨(R u7 Z720 7),Z5305,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1653 u80 80),(R (R Z6804 u52 52) u68 68),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R u56 Z2828 56),Z7547,(R u56 Z2828 56),(R u56 Z2828 56)⟩,(R Z4168 u84 84)⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5480 u63 63) u107 107) u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1920 u117 117),Z6931,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z3191 62),(R Z7832 u52 52),(R u62 Z3191 62),(R u62 Z3191 62)⟩,(R (R Z4671 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4691 u63 63) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z971,(R (R Z5498 u63 63) u127 127),Z971,Z971⟩,⟨(R Z1945 u34 34),(R Z6940 u80 80),(R Z1945 u34 34),(R Z1945 u34 34)⟩,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,⟨⟨Z291,(R (R (R Z5028 u63 63) u107 107) u127 127),Z291,Z291⟩,⟨(R u71 Z1167 71),Z5732,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2250,(R Z7143 u52 52),Z2250,Z2250⟩,Z3545⟩,⟨⟨(R Z540 u76 76),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1393,(R Z6727 u68 68),Z1393,Z1393⟩,⟨(R u98 Z2598 98),(R Z7298 u80 80),(R u98 Z2598 98),(R u98 Z2598 98)⟩,Z3828⟩,⟨⟨(R u71 Z746 71),(R Z5313 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1658 u80 80),(R Z6814 u68 68),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7561,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,(R (R (R Z4185 u63 63) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4916 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1070,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1070,Z1070⟩,⟨(R u7 Z1995 7),(R Z6996 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3351⟩,⟨⟨(R u71 Z325 71),(R Z5066 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1210,(R Z5802 u107 107),Z1210,Z1210⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R Z7192 u28 28) u80 80),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3594⟩,⟨⟨(R (R u12 Z571 12) u28 28),(R Z5196 u90 90),(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1487,(R (R Z6746 u52 52) u68 68),Z1487,Z1487⟩,⟨Z2648,(R Z7419 u80 80),Z2648,Z2648⟩,Z3874⟩,⟨⟨(R u1 Z817 1),(R Z5356 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u106 (R u98 Z1752 98) 106),(R (R Z6843 u28 28) u68 68),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,⟨(R u57 Z2946 57),(R Z7625 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4941 u90 90),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R Z1101 u30 30),(R (R Z5637 u63 63) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u56 Z2042 56),Z7049,(R u56 Z2042 56),(R u56 Z2042 56)⟩,Z3437⟩,⟨⟨(R u7 Z343 7),(R Z5088 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 Z1279 121),(R (R Z5868 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2477 u64 64),Z7220,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3656⟩,⟨⟨Z653,(R (R Z5234 u63 63) u127 127),Z653,Z653⟩,⟨Z1565,(R (R Z6764 u68 68) u80 80),Z1565,Z1565⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7470 u80 80),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z4079⟩,⟨⟨Z871,(R Z5397 u90 90),Z871,Z871⟩,⟨Z1797,(R (R Z6879 u52 52) u68 68),Z1797,Z1797⟩,⟨(R u121 Z3046 121),Z7715,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4985,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,Z5687,Z1126,Z1126⟩,⟨(R u57 Z2099 57),(R (R Z7072 u28 28) u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3500⟩,⟨⟨Z440,(R (R Z5118 u84 84) u107 107),Z440,Z440⟩,⟨Z1370,(R Z6551 u28 28),Z1370,Z1370⟩,⟨(R u57 Z2516 57),(R (R Z7255 u28 28) u52 52),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3775⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5267 u63 63) u127 127),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1606,(R (R Z6789 u68 68) u80 80),Z1606,Z1606⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7512 u28 28),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R Z4135 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5445 u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1849,Z6912,Z1849,Z1849⟩,⟨Z3116,(R Z7763 u28 28),Z3116,Z3116⟩,(R (R Z4551 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z5509,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1954,Z6954,Z1954,Z1954⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z296,(R Z5043 u117 117),Z296,Z296⟩,⟨(R u71 Z1174 71),(R Z5739 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u12 Z2260 12),Z7158,(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3563⟩,⟨⟨(R Z545 u107 107),(R Z5176 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z6733 u68 68) u80 80),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2608 u122 122),(R Z7358 u28 28),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3833⟩,⟨⟨(R u12 Z759 12),(R Z5320 u90 90),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z6819 u28 28) u68 68),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7581,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4921 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1075 u117 117),(R (R (R Z5583 u63 63) u117 117) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2010 71),Z7017,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3375⟩,⟨⟨(R u71 Z329 71),(R Z5071 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2401,(R Z7198 u80 80),Z2401,Z2401⟩,Z3613⟩,⟨⟨(R Z621 u45 45),(R (R Z5204 u90 90) u117 117),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1497 u125 125),(R Z6751 u68 68),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2659,(R (R Z7432 u52 52) u80 80),Z2659,Z2659⟩,Z3878⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5362 u63 63) u90 90) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u98 Z1757 98),(R (R Z6847 u28 28) u68 68),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R u121 Z2962 121),Z7639,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4327⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1109,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1109,Z1109⟩,⟨Z2058,Z7055,Z2058,Z2058⟩,Z3452⟩,⟨⟨(R u71 Z370 71),(R Z5096 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5961 u68 68),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2485,Z7227,Z2485,Z2485⟩,Z3671⟩,⟨⟨Z665,Z5245,Z665,Z665⟩,⟨Z1581,(R Z6772 u68 68),Z1581,Z1581⟩,⟨(R (R Z2718 u84 84) u120 120),(R Z7483 u80 80),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R (R Z4118 u63 63) u127 127)⟩,⟨⟨Z879,(R (R (R Z5411 u63 63) u90 90) u127 127),Z879,Z879⟩,⟨(R Z1816 u107 107),Z6884,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z7728 u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩,(R Z4480 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4993 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5692 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2193,(R Z7078 u80 80),Z2193,Z2193⟩,Z3510⟩,⟨⟨(R u12 Z454 12),(R Z5125 u84 84),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1375,Z6675,Z1375,Z1375⟩,⟨(R u121 Z2541 121),(R Z7276 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3783⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R (R Z5284 u63 63) u107 107) u127 127),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6793 u68 68),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 Z2792 62),(R Z7520 u52 52),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4142 u84 84)⟩,⟨⟨Z935,Z5457,Z935,Z935⟩,⟨(R Z1869 u68 68),Z6919,(R Z1869 u68 68),(R Z1869 u68 68)⟩,⟨(R Z3120 u122 122),Z7823,(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4614 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4904 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,Z5525,Z1023,Z1023⟩,⟨(R u98 Z1962 98),Z6975,(R u98 Z1962 98),(R u98 Z1962 98)⟩,Z3320⟩,⟨⟨(R u7 Z314 7),(R (R Z5056 u63 63) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u56 Z1189 56),(R Z5748 u117 117),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u106 Z2280 106),(R Z7170 u52 52),(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3569⟩,⟨⟨(R u12 Z551 12),(R Z5181 u84 84),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1447,(R Z6737 u68 68),Z1447,Z1447⟩,⟨(R Z2635 u52 52),(R Z7400 u80 80),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3860⟩,⟨⟨(R u12 Z771 12),(R Z5328 u90 90),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u65 Z1701 65),(R (R Z6829 u28 28) u68 68),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z7592 u28 28),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4928 u107 107),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1082,(R (R Z5597 u63 63) u127 127),Z1082,Z1082⟩,⟨(R u71 Z2018 71),(R Z7036 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3382⟩,⟨⟨(R u71 Z333 71),(R (R Z5076 u84 84) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1235,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1235,Z1235⟩,⟨Z2454,Z7202,Z2454,Z2454⟩,Z3617⟩,⟨⟨Z631,Z5211,Z631,Z631⟩,⟨(R u126 Z1535 126),(R Z6755 u68 68),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2663,(R (R Z7446 u28 28) u80 80),Z2663,Z2663⟩,Z3923⟩,⟨⟨(R u65 Z849 65),(R (R Z5369 u90 90) u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1767,(R Z6865 u68 68),Z1767,Z1767⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7690 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4371⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4960,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1115,Z5658,Z1115,Z1115⟩,⟨Z2074,Z7059,Z2074,Z2074⟩,Z3469⟩,⟨⟨(R u1 Z392 1),(R Z5102 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1355,Z6149,Z1355,Z1355⟩,⟨(R Z2501 u110 110),Z7241,(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3696⟩,⟨⟨(R Z675 u30 30),Z5251,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1590,(R (R Z6777 u52 52) u68 68),Z1590,Z1590⟩,⟨Z2743,(R (R Z7488 u52 52) u80 80),Z2743,Z2743⟩,(R Z4124 u84 84)⟩,⟨⟨Z887,Z5424,Z887,Z887⟩,⟨Z1825,(R Z6891 u28 28),Z1825,Z1825⟩,⟨Z3102,(R Z7749 u28 28),Z3102,Z3102⟩,Z4506⟩⟩,⟨⟨⟨Z268,(R (R Z5001 u63 63) u127 127),Z268,Z268⟩,⟨(R u7 Z1141 7),(R (R Z5701 u63 63) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2204,(R Z7097 u28 28),Z2204,Z2204⟩,Z3519⟩,⟨⟨Z493,(R Z5141 u84 84),Z493,Z493⟩,⟨Z1379,(R Z6715 u68 68),Z1379,Z1379⟩,⟨(R Z2556 u117 117),Z7287,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3803⟩,⟨⟨(R u7 Z713 7),(R Z5299 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1641,(R Z6799 u68 68),Z1641,Z1641⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7527 u28 28),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,(R Z4162 u84 84)⟩,⟨⟨Z943,(R Z5475 u107 107),Z943,Z943⟩,⟨(R u109 Z1899 109),Z6925,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7828 u52 52),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4910 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1044,(R Z5538 u117 117),Z1044,Z1044⟩,⟨(R Z1974 u110 110),(R Z6980 u52 52),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3333⟩,⟨⟨(R u71 Z320 71),(R Z5060 u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u56 Z1198 56),(R Z5797 u107 107),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨(R u109 Z2336 109),Z7184,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3579⟩,⟨⟨(R u12 Z559 12),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R Z1472 u30 30),(R Z6742 u68 68),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2644,(R (R Z7409 u52 52) u80 80),Z2644,Z2644⟩,Z3864⟩,⟨⟨(R u12 Z776 12),(R Z5346 u90 90),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u98 Z1744 98),(R Z6836 u68 68),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨(R u57 Z2939 57),Z7613,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4259 u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4935,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1095,(R Z5619 u107 107),Z1095,Z1095⟩,⟨(R u71 Z2023 71),Z7042,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3388⟩,⟨⟨(R u7 Z339 7),(R (R Z5082 u84 84) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1248 57),(R Z5858 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2463,Z7210,Z2463,Z2463⟩,Z3642⟩,⟨⟨(R u109 Z641 109),(R (R Z5221 u63 63) u127 127),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u126 Z1546 126),(R Z6760 u68 68),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2695,(R (R (R Z7451 u28 28) u52 52) u80 80),Z2695,Z2695⟩,(R Z4051 u84 84)⟩,⟨⟨(R u65 Z856 65),(R (R Z5384 u90 90) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1773,(R Z6874 u68 68),Z1773,Z1773⟩,⟨(R u57 Z3022 57),(R (R Z7695 u28 28) u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4419 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4968,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1121,(R Z5673 u107 107),Z1121,Z1121⟩,⟨(R Z2080 u120 120),(R Z7066 u52 52),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3488⟩,⟨⟨(R u65 Z421 65),(R (R Z5111 u84 84) u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),(R Z6335 u80 80),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2507,(R Z7250 u28 28),Z2507,Z2507⟩,Z3760⟩,⟨⟨Z683,(R Z5259 u107 107),Z683,Z683⟩,⟨(R Z1602 u127 127),(R (R (R Z6783 u28 28) u68 68) u80 80),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u62 Z2777 62),Z7497,(R u62 Z2777 62),(R u62 Z2777 62)⟩,(R Z4129 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5430 u63 63) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R Z1844 u34 34) u52 52),Z6903,(R (R Z1844 u34 34) u52 52),(R (R Z1844 u34 34) u52 52)⟩,⟨Z3106,(R (R Z7757 u28 28) u52 52),Z3106,Z3106⟩,Z4530⟩⟩,⟨⟨⟨Z287,(R (R Z5011 u63 63) u127 127),Z287,Z287⟩,⟨(R u71 Z1158 71),(R Z5719 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,(R Z7126 u52 52),Z2242,Z2242⟩,Z3530⟩,⟨⟨(R u12 Z500 12),(R Z5146 u84 84),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1389,(R Z6720 u68 68),Z1389,Z1389⟩,⟨(R (R Z2584 u34 34) u52 52),(R Z7292 u52 52),(R (R Z2584 u34 34) u52 52),(R (R Z2584 u34 34) u52 52)⟩,Z3823⟩,⟨⟨(R u7 Z723 7),(R (R Z5306 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1654,(R Z6806 u68 68),Z1654,Z1654⟩,⟨(R u56 Z2829 56),Z7548,(R u56 Z2829 56),(R u56 Z2829 56)⟩,(R Z4170 u84 84)⟩,⟨⟨(R Z966 u84 84),Z5488,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1924,(R Z6932 u80 80),Z1924,Z1924⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7843,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,(R (R Z4672 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24813 ok24813)
