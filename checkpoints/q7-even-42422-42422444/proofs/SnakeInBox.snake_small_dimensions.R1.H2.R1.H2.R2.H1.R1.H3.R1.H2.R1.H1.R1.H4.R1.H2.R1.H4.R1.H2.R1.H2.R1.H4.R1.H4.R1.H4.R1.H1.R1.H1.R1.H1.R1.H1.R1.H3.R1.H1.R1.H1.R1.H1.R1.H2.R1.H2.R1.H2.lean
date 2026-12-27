import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s20714 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136347898544168) (lf 57349) (lf 57349)) (node (lf 90068884478223274941366282) (lf 738667311682322444) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1777753) (lf 3490125)) (node (node (lf 614411) (lf 136352864600136) (lf 614411) (lf 614411)) (node (lf 864788446912544912) (lf 828752501456273430) (lf 864788446912544912) (lf 864788446912544912)) (lf 129757741859012) (lf 1138712)) (node (node (lf 84022336846697872777953286) (lf 1035937873914544200) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 69823216705591) (lf 891820483057057824) (lf 69823216705591) (lf 69823216705591)) (lf 1933488) (lf 1116987273641295896)) (node (node (lf 12819095703) (lf 972852292208558088) (lf 12819095703) (lf 12819095703)) (node (lf 57729796874311) (lf 891809488611885104) (lf 57729796874311) (lf 57729796874311)) (lf 3244301) (lf 1116978477548617756))) (node (node (node (lf 1335435) (lf 837764095804915756) (lf 1335435) (lf 1335435)) (node (lf 97318390292621) (lf 828744804740546580) (lf 97318390292621) (lf 97318390292621)) (lf 136354476007624) (lf 3514795)) (node (node (lf 1187979) (lf 15301853284) (lf 1187979) (lf 1187979)) (node (lf 105015777091735) (lf 972878684648833046) (lf 105015777091735) (lf 105015777091735)) (lf 127008828350631) (lf 1138728)) (node (node (lf 48930482233353) (lf 136347898544234) (lf 48930482233353) (lf 48930482233353)) (node (lf 175926223028256) (lf 7305703376888051138596) (lf 175926223028256) (lf 175926223028256)) (lf 8523800679) (lf 1026930672914726936)) (node (node (lf 11208532131) (lf 828759097586614280) (lf 11208532131) (lf 11208532131)) (node (lf 110514274869385) (lf 111063023091786) (lf 110514274869385) (lf 110514274869385)) (lf 3162395) (lf 13422362664))) (node (node (node (lf 13221568645) (lf 102266795671606) (lf 13221568645) (lf 13221568645)) (node (lf 3288719399) (lf 855765297221861396) (lf 3288719399) (lf 3288719399)) (lf 1843297) (lf 3457387)) (node (node (lf 2214731789) (lf 8412724203990356328502) (lf 2214731789) (lf 2214731789)) (node (lf 16644513974) (lf 972859989864153110) (lf 16644513974) (lf 16644513974)) (lf 66527500738633) (lf 16644104312)) (node (node (lf 6862900449933387776138) (lf 5534689829625983565832) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 13624713411) (lf 828755801064947750) (lf 13624713411) (lf 13624713411)) (lf 16712122584) (lf 85767678656540)) (node (node (lf 125355869642914) (lf 8191246156226359771144) (lf 125355869642914) (lf 125355869642914)) (node (lf 12249124504285802479684) (lf 108858631127110) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 3457321) (lf 102260353220648))) (node (node (node (lf 1122313) (lf 12483117114) (lf 1122313) (lf 1122313)) (node (lf 12819226791) (lf 7969885233938512265236) (lf 12819226791) (lf 12819226791)) (lf 7181475939) (lf 3375485)) (node (node (lf 5570207763) (lf 9150485886046581620800) (lf 5570207763) (lf 5570207763)) (node (lf 855787295844155546) (lf 101166210138144) (lf 855787295844155546) (lf 855787295844155546)) (lf 892973) (lf 1117015861950873696)) (node (node (lf 103364630364308) (lf 7453160220494521352200) (lf 103364630364308) (lf 103364630364308)) (node (lf 98530627489893313900199942) (lf 891803991053746214) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 14093884496544902398014) (lf 126454307012636)) (node (node (lf 26940786663461) (lf 828744804203675660) (lf 26940786663461) (lf 26940786663461)) (lf 16040845519) (lf 3440955) (lf 109959619084328)))) (node (node (node (node (lf 286731) (lf 109962706092076) (lf 286731) (lf 286731)) (node (lf 837764100167843978) (lf 828759097855049740) (lf 837764100167843978) (lf 837764100167843978)) (lf 66526426882121) (lf 3293521)) (node (node (lf 1663115) (lf 15435874390) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 828753600967917590) (lf 12282388627) (lf 12282388627)) (lf 129757741613220) (lf 9060401176)) (node (node (lf 100065692762246) (lf 125352782102614) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115691405487) (lf 999907975236206624) (lf 106115691405487) (lf 106115691405487)) (lf 111830139851395718072385586) (lf 12885426200)) (node (node (lf 53328528777241) (lf 6272631650169745866760) (lf 53328528777241) (lf 53328528777241)) (node (lf 57729259986953) (lf 909831590682116158) (lf 57729259986953) (lf 57729259986953)) (lf 3244303) (lf 9150620974244193681436))) (node (node (node (lf 1597603) (lf 9150485875051465343020) (lf 1597603) (lf 1597603)) (node (lf 103915728511141) (lf 675621314945531924) (lf 103915728511141) (lf 103915728511141)) (lf 14899822746) (lf 3424613)) (node (node (lf 1695889) (lf 16643981418) (lf 1695889) (lf 1695889)) (node (lf 105015642841239) (lf 855766399552307222) (lf 105015642841239) (lf 105015642841239)) (lf 1108016365720846534) (lf 136348502523944)) (node (node (lf 1269787) (lf 675621316220600340) (lf 1269787) (lf 1269787)) (node (lf 106115691421873) (lf 891813892295540772) (lf 106115691421873) (lf 106115691421873)) (lf 7986798647) (lf 123151745466392)) (node (node (lf 11476983971) (lf 891813890416492552) (lf 11476983971) (lf 11476983971)) (node (lf 110514207752328) (lf 118759604682840) (lf 110514207752328) (lf 110514207752328)) (lf 3391773) (lf 15435874344))) (node (node (node (lf 11074183301) (lf 123157516910646) (lf 11074183301) (lf 11074183301)) (node (lf 4228243499) (lf 81370840039444) (lf 4228243499) (lf 4228243499)) (lf 53332689952801) (lf 3482023)) (node (node (lf 5435957257) (lf 7379562422871689527354) (lf 5435957257) (lf 5435957257)) (node (lf 34638576050203) (lf 747682203089240090) (lf 34638576050203) (lf 34638576050203)) (lf 13282128667113555558440) (lf 100064618528822)) (node (node (lf 15944730714125) (lf 828743704423596040) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235375299) (lf 855785095410728998) (lf 15235375299) (lf 15235375299)) (lf 16711876792) (lf 85769020833820)) (node (node (lf 125355869642884) (lf 74773770665992) (lf 125355869642884) (lf 125355869642884)) (node (lf 5436465227) (lf 118754235842640) (lf 5436465227) (lf 5436465227)) (lf 3326251) (lf 900825483422728232))) (node (node (node (lf 79791760605864921497911300) (lf 12885606464) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35737416622121) (lf 972858890352525332) (lf 35737416622121) (lf 35737416622121)) (lf 15369789603) (lf 3473789)) (node (node (lf 12013707411) (lf 8486529200181396406336) (lf 12013707411) (lf 12013707411)) (node (lf 12685107373) (lf 999890383049900064) (lf 12685107373) (lf 12685107373)) (lf 1957999) (lf 85770362912792)) (node (node (lf 2214846491) (lf 675614717875765256) (lf 2214846491) (lf 2214846491)) (node (lf 127007083520195) (lf 972868784883367974) (lf 127007083520195) (lf 127007083520195)) (lf 3449251) (lf 8412535038512355262492)) (node (node (lf 57727649128487) (lf 6125012663782550487052) (lf 57727649128487) (lf 57727649128487)) (lf 14564237461) (lf 3350935) (lf 8456421416)))) (node (node (node (node (lf 1106053) (lf 126455380754476) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 891813890684928012) (lf 26941055131661) (lf 26941055131661)) (lf 53332287234073) (lf 3178841)) (node (node (lf 95118293082253) (lf 125359358771296) (lf 95118293082253) (lf 95118293082253)) (node (lf 1499191) (lf 747680008495218710) (lf 1499191) (lf 1499191)) (lf 57731273252903) (lf 9060728856)) (node (node (lf 13745439023113) (lf 1026943868799320160) (lf 13745439023113) (lf 13745439023113)) (node (lf 864796144299327662) (lf 122052770775072) (lf 864796144299327662) (lf 864796144299327662)) (lf 16510632114) (lf 15301640216)) (node (node (lf 87046200935750735069642768) (lf 738665112659066888) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 57730333745221) (lf 1071961177267748926) (lf 57730333745221) (lf 57730333745221)) (lf 3178773) (lf 94563771711528))) (node (node (node (lf 2483101701) (lf 94566456410156) (lf 2483101701) (lf 2483101701)) (node (lf 103915460010125) (lf 828747003763834900) (lf 103915460010125) (lf 103915460010125)) (lf 6510321693) (lf 3359079)) (node (node (lf 1433735) (lf 8412553067204515938358) (lf 1433735) (lf 1433735)) (node (lf 9076653869361651925158) (lf 882787997316579350) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1108016365720617126) (lf 12886007872)) (node (node (lf 102815008792731) (lf 104461456883744) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115624304824) (lf 1071957877390688292) (lf 106115624304824) (lf 106115624304824)) (lf 16577781943) (lf 8456421400)) (node (node (lf 15235113123) (lf 7305766411889671651336) (lf 15235113123) (lf 15235113123)) (node (lf 113263322349706) (lf 891817186803892286) (lf 113263322349706) (lf 113263322349706)) (lf 3211553) (lf 837769590141796392))) (node (node (node (lf 73735) (lf 136351656640566) (lf 73735) (lf 73735)) (node (lf 7449600047) (lf 7231871355800711905300) (lf 7449600047) (lf 7449600047)) (lf 12986944728738600517664) (lf 3408249)) (node (node (lf 9731940489) (lf 1026922976333447226) (lf 9731940489) (lf 9731940489)) (node (lf 105016045559963) (lf 828753601236353050) (lf 105016045559963) (lf 105016045559963)) (lf 109412288176133265261609002) (lf 1008916276754251848)) (node (node (lf 10478164982626875818004) (lf 7969660047360073564168) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 125907571876035) (lf 101166210482214) (lf 125907571876035) (lf 125907571876035)) (lf 1007725) (lf 7379472334386467536924)) (node (node (lf 88859811084653856798556166) (lf 6051198665889813790732) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 5302214727) (lf 3178801) (lf 1035933474257109032))) (node (node (node (lf 900799099506311300) (lf 12885770304) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11215908654132681310224) (lf 891795194289324054) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 1876069) (lf 3383707)) (node (node (lf 1220629) (lf 1035937872303800392) (lf 1220629) (lf 1220629)) (node (lf 12684992669) (lf 891809487940616224) (lf 12684992669) (lf 12684992669)) (lf 16040911055) (lf 5771690008)) (node (node (lf 2080595991) (lf 7010456377123196321800) (lf 2080595991) (lf 2080595991)) (node (lf 1035937878814244998) (lf 7305703380186586021930) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 3178761) (lf 9150422815860589019164)) (node (node (lf 57727112224777) (lf 738667307118886924) (lf 57727112224777) (lf 57727112224777)) (lf 1605780) (lf 3506497) (lf 123153758814248)))) (node (node (node (node (lf 1597573) (lf 819749698637578284) (lf 1597573) (lf 1597573)) (node (lf 11068532857727317475340) (lf 891789697402585100) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 15101272265) (lf 3375457)) (node (node (lf 774704907479523466) (lf 15033417824) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11437512780695877238806) (lf 7231916392896497319958) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 108203214782563847118798886) (lf 900805692213133319)) (node (node (lf 48929945346057) (lf 1117018059967381604) (lf 48929945346057) (lf 48929945346057)) (node (lf 860289795624386718) (lf 7969741127546529169444) (lf 860289795624386718) (lf 860289795624386718)) (lf 8523817079) (lf 1032216)) (node (node (lf 1335331) (lf 7969741112153366380552) (lf 1335331) (lf 1335331)) (node (lf 48933703852041) (lf 108863999836230) (lf 48933703852041) (lf 48933703852041)) (lf 3162391) (lf 1116987273641295912))) (node (node (node (lf 4630683653) (lf 1026915281496997932) (lf 4630683653) (lf 4630683653)) (node (lf 8707709974640019669132) (lf 7969687075554907602964) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 12913153249393488019486) (lf 3309929)) (node (node (lf 1695919) (lf 9150449851752004452406) (lf 1695919) (lf 1695919)) (node (lf 9076653868811560468630) (lf 891795196571336726) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 57731273498665) (lf 15033491552)) (node (node (lf 12550643867) (lf 5460866824533992112136) (lf 12550643867) (lf 12550643867)) (node (lf 1597507) (lf 891802893152731172) (lf 1597507) (lf 1597507)) (lf 1693419988264583272) (lf 10469310492)) (node (node (lf 88255274378863047984037892) (lf 882780300735184904) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6241738765) (lf 972885277557784644) (lf 6241738765) (lf 6241738765)) (lf 3309861) (lf 1035927976698888232))) (node (node (node (lf 1122439) (lf 12482953274) (lf 1122439) (lf 1122439)) (node (lf 16040468655) (lf 891813891221798932) (lf 16040468655) (lf 16040468655)) (lf 15101313240) (lf 3506553)) (node (node (lf 1204243) (lf 1026922978078392378) (lf 1204243) (lf 1204243)) (node (lf 105015911211163) (lf 101166075904032) (lf 105015911211163) (lf 105015911211163)) (lf 893035) (lf 123154362794070)) (node (node (lf 103914386186389) (lf 6124994647185017716744) (lf 103914386186389) (lf 103914386186389)) (node (lf 125907571875973) (lf 1071957877524906022) (lf 125907571875973) (lf 125907571875973)) (lf 1933500) (lf 109961632350236)) (node (node (lf 1035923583015338118) (lf 675616912067182604) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14966972619) (lf 3424567) (lf 1008916274136809512))) (node (node (node (lf 109960827576452) (lf 123158724870216) (lf 109960827576452) (lf 109960827576452)) (node (lf 106114751766673) (lf 82470351667222) (lf 106114751766673) (lf 106114751766673)) (lf 107598678076771388835266596) (lf 3539327)) (node (node (lf 10537312403) (lf 9150593976835685220424) (lf 10537312403) (lf 10537312403)) (node (lf 35738356244527) (lf 118759604551712) (lf 35738356244527) (lf 35738356244527)) (lf 1949932) (lf 11543085080)) (node (node (lf 6375858207) (lf 747672307484590088) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453701) (lf 891806191687614506) (lf 44535120453701) (lf 44535120453701)) (lf 3293449) (lf 8265042150715703230492)) (node (node (lf 10920940892388331929608) (lf 891789696731185164) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 52232641372183) (lf 3227975) (lf 125352782102568))))) (node (node (node (node (node (lf 90117) (lf 100067101294636) (lf 90117) (lf 90117)) (node (lf 6862972516324592599178) (lf 828753600296828940) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 53332287348809) (lf 3178833)) (node (node (lf 1155211) (lf 13422805064) (lf 1155211) (lf 1155211)) (node (lf 3959873587) (lf 7231862349700968775702) (lf 3959873587) (lf 3959873587)) (lf 129757741858980) (lf 102263641554968)) (node (node (lf 84023517438318590189256710) (lf 1117002667207360584) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 96111964126363120197550110) (lf 107757508788256) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1007735) (lf 94566456066072)) (node (node (lf 14966579351) (lf 999873890375434248) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453641) (lf 891809490222497840) (lf 44535120453641) (lf 44535120453641)) (lf 3293453) (lf 8412724189696705167388))) (node (node (node (lf 1597579) (lf 8265006130714777223212) (lf 1597579) (lf 1597579)) (node (lf 130304007577771) (lf 7305586274501646270484) (lf 130304007577771) (lf 130304007577771)) (lf 14966939803) (lf 3539297)) (node (node (lf 1187975) (lf 15435907174) (lf 1187975) (lf 1187975)) (node (lf 101717107859607) (lf 999900282413105174) (lf 101717107859607) (lf 101717107859607)) (lf 135805726941383) (lf 109960223064104)) (node (node (lf 10330573015638421454868) (lf 666607519896076296) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1441187619047604256) (lf 792723701350400036) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 8523800663) (lf 1035937872303685656)) (node (node (lf 11476967587) (lf 792708308187611144) (lf 11476967587) (lf 11476967587)) (node (lf 119310502125705) (lf 111063023288394) (lf 119310502125705) (lf 119310502125705)) (lf 3195163) (lf 704552))) (node (node (node (lf 10000375941) (lf 105565330604086) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 891794094777696276) (lf 4228259887) (lf 4228259887)) (lf 53332690051161) (lf 3285391)) (node (node (lf 5435957261) (lf 1026920779055136822) (lf 5435957261) (lf 5435957261)) (node (lf 136352328261814) (lf 8781623039076013375510) (lf 136352328261814) (lf 136352328261814)) (lf 66527500738601) (lf 16644137080)) (node (node (lf 1286173) (lf 5682263782215928414216) (lf 1286173) (lf 1286173)) (node (lf 15235326147) (lf 828759099599880230) (lf 15235326147) (lf 15235326147)) (lf 16712122552) (lf 1008892084880736284)) (node (node (lf 1026915284114751620) (lf 891787499989942280) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12249124504285399777292) (lf 8191327255104513048646) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 3162411) (lf 1026922976333217832))) (node (node (node (lf 40134926082057) (lf 136351925076026) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040452263) (lf 8191246162823429537812) (lf 16040452263) (lf 16040452263)) (lf 7181492323) (lf 3391869)) (node (node (lf 1812127763) (lf 900825487046672448) (lf 1812127763) (lf 1812127763)) (node (lf 846779546229620890) (lf 891803990382395424) (lf 846779546229620890) (lf 846779546229620890)) (lf 1941733) (lf 85764591550488)) (node (node (lf 103364630364300) (lf 675614716265152520) (lf 103364630364300) (lf 103364630364300)) (node (lf 98531217785703672605851654) (lf 7969885243834116915238) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 3162371) (lf 10469851164)) (node (node (lf 22542605918217) (lf 7305586270103599759372) (lf 22542605918217) (lf 22542605918217)) (lf 6510223433) (lf 3473723) (lf 125351037157416)))) (node (node (node (node (lf 286739) (lf 11543429164) (lf 286739) (lf 286739)) (node (lf 837765199679471754) (lf 7305703363693911605260) (lf 837765199679471754) (lf 837765199679471754)) (lf 48934106505241) (lf 3342673)) (node (node (lf 1155085) (lf 868438) (lf 1155085) (lf 1155085)) (node (lf 12550824099) (lf 7010510428015306260502) (lf 12550824099) (lf 12550824099)) (lf 1892455) (lf 123154362794008)) (node (node (lf 100066162565254) (lf 1117019159478976598) (lf 100066162565254) (lf 100066162565254)) (node (lf 106115691405471) (lf 108858631045152) (lf 106115691405471) (lf 106115691405471)) (lf 2023651) (lf 13422362648)) (node (node (lf 53330676293661) (lf 6493992579054663139336) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852101) (lf 104465953325118) (lf 48933703852101) (lf 48933703852101)) (lf 3260687) (lf 1035913684658733084))) (node (node (node (lf 7158066364012550996100) (lf 900814491930394668) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390243469) (lf 6051225691885624573972) (lf 97318390243469) (lf 97318390243469)) (lf 1654938) (lf 3457381)) (node (node (lf 1302667) (lf 1032298) (lf 1302667) (lf 1302667)) (node (lf 100617327796375) (lf 7305793441184017317910) (lf 100617327796375) (lf 100617327796375)) (lf 1108016365720846502) (lf 9060728872)) (node (node (lf 85231410240267290920763402) (lf 693635714730115092) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691389105) (lf 909828290805055524) (lf 106115691389105) (lf 106115691389105)) (lf 7986667575) (lf 125351037157400)) (node (node (lf 12013854883) (lf 101164197216264) (lf 12013854883) (lf 12013854883)) (node (lf 118760746303624) (lf 130854232637544) (lf 118760746303624) (lf 118760746303624)) (lf 3490077) (lf 868392))) (node (node (node (lf 13221666949) (lf 125356540198966) (lf 13221666949) (lf 13221666949)) (node (lf 7449468971) (lf 828752501322055700) (lf 7449468971) (lf 7449468971)) (lf 53332555735073) (lf 3506547)) (node (node (lf 3288604689) (lf 8412580091001303466042) (lf 3288604689) (lf 3288604689)) (node (lf 11585104751532957909034) (lf 855768595756744730) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 13282196222757367775272) (lf 900825483422728203)) (node (node (lf 18143888187405) (lf 7305577260705321746440) (lf 18143888187405) (lf 18143888187405)) (node (lf 1613893) (lf 882806693175001126) (lf 1613893) (lf 1613893)) (lf 1040507) (lf 1116978477548240924)) (node (node (lf 1368103) (lf 8191327221019652587528) (lf 1368103) (lf 1368103)) (node (lf 5436465223) (lf 999917871512141912) (lf 5436465223) (lf 5436465223)) (lf 3391789) (lf 105558888153128))) (node (node (node (lf 79791760605869320014209030) (lf 123158187999296) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 35737416605737) (lf 7305604289999667413014) (lf 35737416605737) (lf 35737416605737)) (lf 15504007363) (lf 3506557)) (node (node (lf 10403111059) (lf 1026926276613275712) (lf 10403111059) (lf 10403111059)) (node (lf 12685107357) (lf 91266444738592) (lf 12685107357) (lf 12685107357)) (lf 69826438324327) (lf 327704)) (node (node (lf 2214846487) (lf 693629111553441800) (lf 2214846487) (lf 2214846487)) (node (lf 127007486189767) (lf 8191327237512327004198) (lf 127007486189767) (lf 127007486189767)) (lf 3514795) (lf 9150404801462079504412)) (node (node (lf 57727112241161) (lf 7010456379322219577356) (lf 57727112241161) (lf 57727112241161)) (lf 1769668) (lf 3375425) (lf 1026943867054456872)))) (node (node (node (node (lf 1138821) (lf 11543593004) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 909828289194442764) (lf 24741897609229) (lf 24741897609229)) (lf 66526963769369) (lf 3244383)) (node (node (lf 6346382602072256233604) (lf 126458870415456) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638307581975) (lf 6494019608349008805910) (lf 34638307581975) (lf 34638307581975)) (lf 61029808365639) (lf 85770966990876)) (node (node (lf 48929945346069) (lf 1035953265735155812) (lf 48929945346069) (lf 48929945346069)) (node (lf 864796144299327646) (lf 6494001601647080685604) (lf 864796144299327646) (lf 864796144299327646)) (lf 991349) (lf 15435874328)) (node (node (lf 87046201075363972919820304) (lf 6494001586253917896712) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933166948361) (lf 909834889216999492) (lf 48933166948361) (lf 48933166948361)) (lf 3195157) (lf 1026915279751708712))) (node (node (node (lf 4630585349) (lf 8412724198492798189612) (lf 4630585349) (lf 4630585349)) (node (lf 130303739076749) (lf 7010456383720266088468) (lf 130303739076749) (lf 130303739076749)) (lf 761885) (lf 3408231)) (node (node (lf 1695879) (lf 9150422830154240180278) (lf 1695879) (lf 1695879)) (node (lf 9076653869361651925142) (lf 891795194960723990) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 9076870067985174806694) (lf 13422878792)) (node (node (lf 10671595675) (lf 101166210785318) (lf 10671595675) (lf 10671595675)) (node (lf 106115624304816) (lf 7305766427282834440228) (lf 106115624304816) (lf 106115624304816)) (lf 136356019617974) (lf 1026943867054456856)) (node (node (lf 8338730055520019054755) (lf 7305793433487435923464) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436432453) (lf 891820483728162884) (lf 5436432453) (lf 5436432453)) (lf 3244321) (lf 864791188308672552))) (node (node (node (lf 188423) (lf 12214845494) (lf 188423) (lf 188423)) (node (lf 11879702699) (lf 747678907372978196) (lf 11879702699) (lf 11879702699)) (lf 12986944727638820388896) (lf 3424633)) (node (node (lf 11879456909) (lf 8412724206189379584058) (lf 11879456909) (lf 11879456909)) (node (lf 103916399583387) (lf 101165405372442) (lf 103916399583387) (lf 103916399583387)) (lf 109412288167125515646877738) (lf 1035937874518523976)) (node (node (lf 10478164982626875817996) (lf 666607518621007880) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 15369543875) (lf 972878685722574886) (lf 15369543875) (lf 15369543875)) (lf 893021) (lf 100066027552796)) (node (node (lf 127005875298467) (lf 6124985642184786214924) (lf 127005875298467) (lf 127005875298467)) (lf 7449731143) (lf 3244337) (lf 1116998268757737512))) (node (node (node (lf 900799099506311300) (lf 136352327729216) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 106114751783085) (lf 82468741054486) (lf 106114751783085) (lf 106114751783085)) (lf 57731139018789) (lf 3408255)) (node (node (lf 10182728842672787832836) (lf 1117002666804428872) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 864795044787617948) (lf 96762392346656) (lf 864795044787617948) (lf 864795044787617948)) (lf 16040911023) (lf 123151745089560)) (node (node (lf 6375596059) (lf 7305604282303086018568) (lf 6375596059) (lf 6375596059)) (node (lf 1035941177416278150) (lf 855785095679164458) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 3211529) (lf 7379562406379015110684)) (node (node (lf 57727649128457) (lf 747674506507845644) (lf 57727649128457) (lf 57727649128457)) (lf 52232775721031) (lf 3522881) (lf 1035953265466703912)))) (node (node (node (node (lf 1204359) (lf 7379535393577343860780) (lf 1204359) (lf 1204359)) (node (lf 11068532859376786243596) (lf 7969885229540465754124) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 16711950553) (lf 3408225)) (node (node (lf 774704907278172292) (lf 126459138850916) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 105015777091763) (lf 792716003158392854) (lf 105015777091763) (lf 105015777091763)) (lf 108203214755541699262988326) (lf 900805696441352220)) (node (node (lf 18143619751945) (lf 125352782151780) (lf 18143619751945) (lf 18143619751945)) (node (lf 1581121) (lf 747687705076613156) (lf 1581121) (lf 1581121)) (lf 8121147495) (lf 105561572507672)) (node (node (lf 2617548835) (lf 8191102041038283653128) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874249) (lf 999907981276201030) (lf 57729796874249) (lf 57729796874249)) (lf 3227927) (lf 12214255656))) (node (node (node (lf 9463472261) (lf 1035922479409578028) (lf 9463472261) (lf 9463472261)) (node (lf 8707709976289488437388) (lf 738671705165398036) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 15101321423) (lf 3359083)) (node (node (lf 7600842271574581133446) (lf 8412616117599299239990) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 136902151184567) (lf 972859988790345750) (lf 136902151184567) (lf 136902151184567)) (lf 66527500755017) (lf 15033524320)) (node (node (lf 10671579283) (lf 5682227753418909384712) (lf 10671579283) (lf 10671579283)) (node (lf 4765294659) (lf 90166933454884) (lf 4765294659) (lf 4765294659)) (lf 1693419988264583256) (lf 819740897712603164)) (node (node (lf 125905692565667) (lf 7453376393276635529224) (lf 125905692565667) (lf 125905692565667)) (node (lf 7315529797) (lf 107759119499332) (lf 7315529797) (lf 7315529797)) (lf 3162407) (lf 100064014286888))) (node (node (node (lf 1237127) (lf 123157785346106) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 101165002522644) (lf 11745452199) (lf 11745452199)) (lf 1843416) (lf 3539321)) (node (node (lf 1543675923) (lf 1116994970625966138) (lf 1543675923) (lf 1543675923)) (node (lf 102816351084699) (lf 891802890870751264) (lf 102816351084699) (lf 102816351084699)) (lf 7315742765) (lf 126452897726550)) (node (node (lf 103914386186381) (lf 828744803935240200) (lf 103914386186381) (lf 103914386186381)) (node (lf 15369543813) (lf 855775195645329446) (lf 15369543813) (lf 15369543813)) (lf 69826438225983) (lf 10469687324)) (node (node (lf 1035927981061849222) (lf 6051207673089068548108) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 16040714443) (lf 3522871) (lf 1026930672914726952))) (node (node (node (lf 106507) (lf 125357748158536) (lf 106507) (lf 106507)) (node (lf 12953460909) (lf 6125057705276382412822) (lf 12953460909) (lf 12953460909)) (lf 107598678076773038304034852) (lf 85770966892568)) (node (node (lf 10537312389) (lf 8486529204579442917448) (lf 10537312389) (lf 10537312389)) (node (lf 69823350956091) (lf 12348882976) (lf 69823350956091) (lf 69823350956091)) (lf 15973843120) (lf 900814488306286616)) (node (node (lf 10671579287) (lf 101164196823048) (lf 10671579287) (lf 10671579287)) (node (lf 57729259987013) (lf 855785096081817648) (lf 57729259987013) (lf 57729259987013)) (lf 3326217) (lf 8486403079600620503068)) (node (node (lf 1400875) (lf 972854491231813644) (lf 1400875) (lf 1400875)) (lf 65426780905495) (lf 3260743) (lf 1117019159478976552))))) (node (node (node (node (node (lf 155653) (lf 102266124582956) (lf 155653) (lf 155653)) (node (lf 783720904639398026) (lf 7305658327697637818380) (lf 783720904639398026) (lf 783720904639398026)) (lf 66526963769431) (lf 3244369)) (node (node (lf 1269899) (lf 15033172054) (lf 1269899) (lf 1269899)) (node (lf 12550856883) (lf 7969732112650693017622) (lf 12550856883) (lf 12550856883)) (lf 125909249589412) (lf 105562176487448)) (node (node (lf 819742003734659206) (lf 1117015860944044118) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 96114251527134608588390430) (lf 107759119400992) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 974947) (lf 12214255640)) (node (node (lf 14966841503) (lf 74773770272776) (lf 14966841503) (lf 14966841503)) (node (lf 57730333745223) (lf 882809992917844030) (lf 57730333745223) (lf 57730333745223)) (lf 3162383) (lf 1008892086894460956))) (node (node (node (lf 1335443) (lf 900814489246040108) (lf 1335443) (lf 1335443)) (node (lf 95119232770189) (lf 675621313334919188) (lf 95119232770189) (lf 95119232770189)) (lf 1818826) (lf 3375461)) (node (node (lf 1302673) (lf 136354877866086) (lf 1302673) (lf 1302673)) (node (lf 135802102669479) (lf 101165136936982) (lf 135802102669479) (lf 135802102669479)) (lf 135805726941351) (lf 9060401192)) (node (node (lf 10330573011789929414664) (lf 76973665943564) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 175926222913568) (lf 855785095276511268) (lf 175926222913568) (lf 175926222913568)) (lf 8523800631) (lf 1117002666804314136)) (node (node (lf 12013838499) (lf 855785093397463048) (lf 12013838499) (lf 12013838499)) (node (lf 119310502109321) (lf 12348883024) (lf 119310502109321) (lf 119310502109321)) (lf 3244315) (lf 15033172008))) (node (node (node (lf 11074117765) (lf 109963377180726) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 81369229426708) (lf 7449485359) (lf 7449485359)) (lf 53332690051105) (lf 3309935)) (node (node (lf 2214731785) (lf 1035927978309894198) (lf 2214731785) (lf 2214731785)) (node (lf 16644571321) (lf 999881587628425238) (lf 16644571321) (lf 16644571321)) (lf 57731139051561) (lf 1106046)) (node (node (lf 18143888236565) (lf 666607513789169672) (lf 18143888236565) (lf 18143888236565)) (node (lf 13624729795) (lf 7305703377987562766374) (lf 13624729795) (lf 13624729795)) (lf 136905708208312) (lf 1026906483658653724)) (node (node (lf 125355399856260) (lf 972852292208951304) (lf 125355399856260) (lf 125355399856260)) (node (lf 12249124504285802430476) (lf 972886378143219782) (lf 12249124504285802430476) (lf 12249124504285802430476)) (lf 3244331) (lf 1035930175722176552))) (node (node (node (lf 79790579942186610048679940) (lf 12483280954) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 16040583343) (lf 891794097059708948) (lf 16040583343) (lf 16040583343)) (lf 15504023779) (lf 3416479)) (node (node (lf 10134659219) (lf 1026926274868330560) (lf 10134659219) (lf 10134659219)) (node (lf 855786745484361882) (lf 91264834125856) (lf 855786745484361882) (lf 855786745484361882)) (lf 1941677) (lf 10469212184)) (node (node (lf 103364630315148) (lf 7969669054559328321544) (lf 103364630315148) (lf 103364630315148)) (node (lf 98531217821735768226848774) (lf 8191246172719034187814) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 3219847) (lf 136349911810076)) (node (node (lf 57727112241189) (lf 7969669056758351577100) (lf 57727112241189) (lf 57727112241189)) (lf 12396644407632502259728) (lf 3277119) (lf 126450683002920)))) (node (node (node (node (lf 548883) (lf 123156845821996) (lf 548883) (lf 548883)) (node (lf 1417261) (lf 855785093665898508) (lf 1417261) (lf 1417261)) (lf 66526426882073) (lf 3359063)) (node (node (lf 3020136461) (lf 16643981398) (lf 3020136461) (lf 3020136461)) (node (lf 12550824083) (lf 7969741119849947774998) (lf 12550824083) (lf 12550824083)) (lf 61029942616135) (lf 126452897726488)) (node (node (lf 819742003734659206) (lf 136347898544214) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691372719) (lf 6979977248) (lf 106115691372719) (lf 106115691372719)) (lf 2023603) (lf 704536)) (node (node (lf 53330676293657) (lf 828752500516749320) (lf 53330676293657) (lf 53330676293657)) (node (lf 57729796874309) (lf 972881985465417790) (lf 57729796874309) (lf 57729796874309)) (lf 3293455) (lf 11543085096))) (node (node (node (lf 872488965) (lf 1035922479141011500) (lf 872488965) (lf 872488965)) (node (lf 103915728511117) (lf 6125012668180596998164) (lf 103915728511117) (lf 103915728511117)) (lf 14899822746) (lf 3506533)) (node (node (lf 1695883) (lf 16644030584) (lf 1695883) (lf 1695883)) (node (lf 135802505322647) (lf 882787995705966614) (lf 135802505322647) (lf 135802505322647)) (lf 1071983720075411622) (lf 1008900883591462956)) (node (node (lf 10404098780955983101962) (lf 891794098334777364) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115557171377) (lf 101166076264484) (lf 106115557171377) (lf 106115557171377)) (lf 16712130791) (lf 126450683002904)) (node (node (lf 15235080355) (lf 972878683709308936) (lf 15235080355) (lf 15235080355)) (node (lf 118760746287240) (lf 7453367415764194721854) (lf 118760746287240) (lf 118760746287240)) (lf 3522845) (lf 16643981352))) (node (node (node (lf 13221798021) (lf 126456051843126) (lf 13221798021) (lf 13221798021)) (node (lf 4228243495) (lf 7969732111551181389844) (lf 4228243495) (lf 4228243495)) (lf 53332287299617) (lf 3252619)) (node (node (lf 5436088337) (lf 9150449853951027707962) (lf 5436088337) (lf 5436088337)) (node (lf 11585104751532957909018) (lf 891797393312579610) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 61030076604459) (lf 105562176667712)) (node (node (lf 51129505521685) (lf 7453151213295266594824) (lf 51129505521685) (lf 51129505521685)) (node (lf 6778593349) (lf 891813892429758502) (lf 6778593349) (lf 6778593349)) (lf 1007723) (lf 85770363011100)) (node (node (lf 56628540153895) (lf 972852293282758664) (lf 56628540153895) (lf 56628540153895)) (lf 6376005711) (lf 3457325) (lf 1008911876090232872))) (node (node (node (lf 110510650499205) (lf 125357211287616) (lf 110510650499205) (lf 110510650499205)) (node (lf 11215841098488869093392) (lf 747680004065984534) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 15504007331) (lf 3539325)) (node (node (lf 12013723795) (lf 1116998269160849472) (lf 12013723795) (lf 12013723795)) (node (lf 12953559213) (lf 891806189405683744) (lf 12953559213) (lf 12953559213)) (lf 13503516619794991923246) (lf 105557411561496)) (node (node (lf 4228128799) (lf 6125012661583527231496) (lf 4228128799) (lf 4228128799)) (node (lf 927851487757353094) (lf 972868785957175334) (lf 927851487757353094) (lf 927851487757353094)) (lf 3547567) (lf 8264979100320919928860)) (node (node (lf 26940786647049) (lf 7305604284502109274124) (lf 26940786647049) (lf 26940786647049)) (lf 1769620) (lf 3408193) (lf 1035951066443415592)))) (node (node (node (node (lf 1204357) (lf 136350985551916) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 101164465651724) (lf 26941055082509) (lf 26941055082509)) (lf 66526426767385) (lf 3318163)) (node (node (lf 702640716170477700) (lf 15033253984) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11437512784544503578662) (lf 7231889371298733047830) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 61029808136231) (lf 774704906874748956)) (node (node (lf 18143619768329) (lf 9150621013826612281444) (lf 18143619768329) (lf 18143619768329)) (node (lf 864796144299262110) (lf 828753601907441700) (lf 864796144299262110) (lf 864796144299262110)) (lf 958565) (lf 868376)) (node (node (lf 87046201075363972919787536) (lf 828753600028393480) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57729259970569) (lf 107764488208452) (lf 57729259970569) (lf 57729259970569)) (lf 3227925) (lf 1035922479140667432))) (node (node (node (lf 1409392645) (lf 1026915280154820652) (lf 1409392645) (lf 1409392645)) (node (lf 8707709976289488486564) (lf 7305604288900155785236) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1826911) (lf 3424615)) (node (node (lf 1433759) (lf 7379562420672666271798) (lf 1433759) (lf 1433759)) (node (lf 9076626847213796245654) (lf 7969885235038023893014) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 66527500755045) (lf 1106006)) (node (node (lf 102814874558611) (lf 101166210834470) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115624272048) (lf 882795693897973796) (lf 106115624272048) (lf 106115624272048)) (lf 2039929) (lf 1117015860944044056)) (node (node (lf 1351717) (lf 882780299124572168) (lf 1351717) (lf 1351717)) (node (lf 5436432397) (lf 7969885260326791331908) (lf 5436432397) (lf 5436432397)) (lf 3277089) (lf 1008906378532012072))) (node (node (node (lf 319495) (lf 105565599039546) (lf 319495) (lf 319495)) (node (lf 11879702695) (lf 7969741118750436147220) (lf 11879702695) (lf 11879702695)) (lf 15101313240) (lf 3449251)) (node (node (lf 11879456905) (lf 8486529196882861523002) (lf 11879456905) (lf 11879456905)) (node (lf 105015911276715) (lf 891797393983979546) (lf 105015911276715) (lf 105015911276715)) (lf 1941613) (lf 1117002667811340360)) (node (node (lf 10478164980977407000588) (lf 5682272789415183171592) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15369576645) (lf 999900283486847014) (lf 15369576645) (lf 15369576645)) (lf 1711434936395595868) (lf 102265050841116)) (node (node (lf 127005875364007) (lf 7010429357724455305228) (lf 127005875364007) (lf 127005875364007)) (lf 7449862223) (lf 3309873) (lf 105561572507688))) (node (node (node (lf 109960357789828) (lf 12885934144) (lf 109960357789828) (lf 109960357789828)) (node (lf 11879702701) (lf 972859988789952534) (lf 11879702701) (lf 11879702701)) (lf 107598678076773038304280644) (lf 3441023)) (node (node (lf 10182728842672787832836) (lf 8412724213885960978504) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1564735) (lf 972874282441244704) (lf 1564735) (lf 1564735)) (lf 131407076245678) (lf 126450682626072)) (node (node (lf 4228112407) (lf 693629114774667272) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177349128326) (lf 101166479114282) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 3227913) (lf 864776898818342940)) (node (node (lf 10920940892388331929636) (lf 792710503452639244) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 52232775720983) (lf 3547567) (lf 125351439925288)))) (node (node (node (node (lf 1335431) (lf 837764094462738476) (lf 1335431) (lf 1335431)) (node (lf 97318390292645) (lf 891789699013197836) (lf 97318390292645) (lf 97318390292645)) (lf 16711885001) (lf 3440993)) (node (node (lf 385055) (lf 15301689444) (lf 385055) (lf 385055)) (node (lf 101717107957927) (lf 7969786155846221561878) (lf 101717107957927) (lf 101717107957927)) (lf 131407143526599) (lf 1008892087498440732)) (node (node (lf 48930482233365) (lf 126452293779558) (lf 48930482233365) (lf 48930482233365)) (node (lf 35738356162593) (lf 828755800930730020) (lf 35738356162593) (lf 35738356162593)) (lf 8121147479) (lf 109956934729752)) (node (node (lf 2885984291) (lf 747672311913824264) (lf 2885984291) (lf 2885984291)) (node (lf 57730333745161) (lf 108864000032838) (lf 57730333745161) (lf 57730333745161)) (lf 3293463) (lf 12482723880))) (node (node (node (lf 10000343173) (lf 1116987273641803820) (lf 10000343173) (lf 10000343173)) (node (lf 1433647) (lf 747678904554356756) (lf 1433647) (lf 1433647)) (lf 15101321375) (lf 3391851)) (node (node (lf 1187857) (lf 900819989488533558) (lf 1187857) (lf 1187857)) (node (lf 12886417590) (lf 82470352060438) (lf 12886417590) (lf 12886417590)) (lf 66527500754985) (lf 15301959780)) (node (node (lf 12550660251) (lf 630578716770140168) (lf 12550660251) (lf 12550660251)) (node (lf 5033746499) (lf 972867686445547556) (lf 5033746499) (lf 5033746499)) (lf 1693419988130267224) (lf 864776894657396764)) (node (node (lf 125905692565637) (lf 891787498379329544) (lf 125905692565637) (lf 125905692565637)) (node (lf 5436383245) (lf 972885278631592004) (lf 5436383245) (lf 5436383245)) (lf 3309863) (lf 864793387331960872))) (node (node (node (lf 1368199) (lf 125356808634426) (lf 1368199) (lf 1368199)) (node (lf 12819226795) (lf 7453376399873705295892) (lf 12819226795) (lf 12819226795)) (lf 1859683) (lf 3187075)) (node (node (lf 1812111379) (lf 8412616123096857378880) (lf 1812111379) (lf 1812111379)) (node (lf 855787295844221098) (lf 972867685371379744) (lf 855787295844221098) (lf 855787295844221098)) (lf 893029) (lf 136348502523990)) (node (node (lf 103914386137229) (lf 7231799291609604079624) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026930679425286276) (lf 7305793449980110340134) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 14093884496544902529118) (lf 123155772080156)) (node (node (lf 1035927981531652230) (lf 6272568601973985820684) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 14966972615) (lf 3359035) (lf 1035937872303685672))) (node (node (node (lf 221195) (lf 126457259802696) (lf 221195) (lf 221195)) (node (lf 11879686289) (lf 6272631657866327261206) (lf 11879686289) (lf 11879686289)) (lf 125909316706469) (lf 9060024344)) (node (node (lf 85771907383428) (lf 9150611991234194735176) (lf 85771907383428) (lf 85771907383428)) (node (lf 69823350956087) (lf 891817184522125344) (lf 69823350956087) (lf 69823350956087)) (lf 15973843120) (lf 94563771711512)) (node (node (lf 12819095707) (lf 891787497707929608) (lf 12819095707) (lf 12819095707)) (node (lf 40136939708425) (lf 101166881767472) (lf 40136939708425) (lf 40136939708425)) (lf 3178765) (lf 9150485866255372320796)) (node (node (lf 58827831877675) (lf 828752500785184780) (lf 58827831877675) (lf 58827831877675)) (lf 103367511432038939215151126) (lf 3391821) (lf 126452293746728))))) (node (node (node (node (node (lf 286725) (lf 105564659515436) (lf 286725) (lf 286725)) (node (lf 837765199746654346) (lf 828755799320117260) (lf 837765199746654346) (lf 837765199746654346)) (lf 53332287348761) (lf 3260753)) (node (node (lf 1400971) (lf 15301640278) (lf 1400971) (lf 1400971)) (node (lf 12282388643) (lf 738672809240461334) (lf 12282388643) (lf 12282388643)) (lf 1062975421309026468) (lf 109960223064088)) (node (node (lf 86871553228934) (lf 1035953265466703958) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115691405495) (lf 108857020432416) (lf 106115691405495) (lf 106115691405495)) (lf 1007715) (lf 12482723864)) (node (node (lf 35736342732825) (lf 6125057697579801018376) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933166964745) (lf 891817192172601406) (lf 48933166964745) (lf 48933166964745)) (lf 3211535) (lf 8486529180390187106332))) (node (node (node (lf 1597587) (lf 900814490588217388) (lf 1597587) (lf 1597587)) (node (lf 103915460059277) (lf 7969669061156398088212) (lf 103915460059277) (lf 103915460059277)) (lf 1818778) (lf 3391845)) (node (node (lf 1433745) (lf 15436071014) (lf 1433745) (lf 1433745)) (node (lf 105015642841255) (lf 7305766419586253045782) (lf 105015642841255) (lf 105015642841255)) (lf 131407143297191) (lf 123154362794024)) (node (node (lf 10330573015638421454856) (lf 891789699885613068) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 106115691421881) (lf 882806693040783396) (lf 106115691421881) (lf 106115691421881)) (lf 7986798679) (lf 109959619084312)) (node (node (lf 15235063971) (lf 882806691161735176) (lf 15235063971) (lf 15235063971)) (node (lf 118760746303684) (lf 999917876880851032) (lf 118760746303684) (lf 118760746303684)) (lf 3326235) (lf 15301640232))) (node (node (node (lf 13221601413) (lf 12214517814) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 972858889278324756) (lf 3154468903) (lf 3154468903)) (lf 53332690018385) (lf 3342703)) (node (node (lf 3288473609) (lf 1116992771602710582) (lf 3288473609) (lf 3288473609)) (node (lf 1531963) (lf 738675003700281370) (lf 1531963) (lf 1531963)) (lf 66527500509225) (lf 900819990092513334)) (node (node (lf 18143888236557) (lf 6051198663690790535176) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 792724800862027814) (lf 15235342531) (lf 15235342531)) (lf 136905708208312) (lf 1035913683047612444)) (node (node (lf 1026915284114751620) (lf 999873890375827464) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1695823) (lf 999907975907491910) (lf 1695823) (lf 1695823)) (lf 3309867) (lf 102263037575208))) (node (node (node (lf 79791760533807327459983364) (lf 109964048269376) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1450033) (lf 81370840432660) (lf 1450033) (lf 1450033)) (lf 15369789635) (lf 3441021)) (node (node (lf 10403094675) (lf 1008911878103760960) (lf 10403094675) (lf 10403094675)) (node (lf 12953559227) (lf 972868784883023904) (lf 12953559227) (lf 12953559227)) (lf 15906676909) (lf 900805692213133336)) (node (node (lf 1302559) (lf 8191029983444245594120) (lf 1302559) (lf 1302559)) (node (lf 113812943986883) (lf 891803992664358950) (lf 113812943986883) (lf 113812943986883)) (lf 3318163) (lf 10470015004)) (node (node (lf 26940786663433) (lf 6051225687487578062860) (lf 26940786663433) (lf 26940786663433)) (lf 5839151123) (lf 3309887) (lf 136347495612456)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125355869110316) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 882806691430170636) (lf 26941055131685) (lf 26941055131685)) (lf 66526963769417) (lf 3490135)) (node (node (lf 80999653353768227677749252) (lf 1032278) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 837769598262853778) (lf 8191102048734865047574) (lf 837769598262853778) (lf 837769598262853778)) (lf 61029942616103) (lf 136348502523928)) (node (node (lf 18143619768341) (lf 8486529217773582450784) (lf 18143619768341) (lf 18143619768341)) (node (lf 7084410014100092207262) (lf 999917870841004064) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 1859763) (lf 15033171992)) (node (node (lf 87045020344130017658339344) (lf 7969732104954111623176) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 44535120437257) (lf 104465953521726) (lf 44535120437257) (lf 44535120437257)) (lf 3326223) (lf 819749693805658152))) (node (node (node (lf 1409359877) (lf 1116987273641639980) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577741) (lf 6493947549655459119124) (lf 130304007577741) (lf 130304007577741)) (lf 794717) (lf 3539301)) (node (node (lf 1302663) (lf 7379535399074901999670) (lf 1302663) (lf 1302663)) (node (lf 7010591510958326464662) (lf 7969876227838769135638) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1108012517094375590) (lf 12214919222)) (node (node (lf 10404224882845128286218) (lf 81372115501076) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 869299194305118384) (lf 101166076461092) (lf 869299194305118384) (lf 869299194305118384)) (lf 16712130743) (lf 136347495612440)) (node (node (lf 12013887651) (lf 101164197412872) (lf 12013887651) (lf 12013887651)) (node (lf 1663051) (lf 891817185193279550) (lf 1663051) (lf 1663051)) (lf 3178785) (lf 1032232))) (node (node (node (lf 1105927) (lf 12214681654) (lf 1105927) (lf 1105927)) (node (lf 7449468967) (lf 828753600833699860) (lf 7449468967) (lf 7449468967)) (lf 12986944728738600517712) (lf 3375481)) (node (node (lf 5436219409) (lf 900822188511789114) (lf 5436219409) (lf 5436219409)) (node (lf 11585104751532957843482) (lf 972862187813208090) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 109412288176133265261609034) (lf 109960223178824)) (node (node (lf 51129505521677) (lf 666607517010395144) (lf 51129505521677) (lf 51129505521677)) (node (lf 13490495683) (lf 909828290939273254) (lf 13490495683) (lf 13490495683)) (lf 1007675) (lf 94568469331996)) (node (node (lf 88858040197222780681601030) (lf 999873891047030792) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 7449747535) (lf 3522861) (lf 1026926274868150312))) (node (node (node (lf 79174032212100) (lf 126456722931776) (lf 79174032212100) (lf 79174032212100)) (node (lf 11215908654132681342992) (lf 101165136347158) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1035953273856082082) (lf 3359103)) (node (node (lf 12013756563) (lf 1008916274136924232) (lf 12013756563) (lf 12013756563)) (node (lf 12953559197) (lf 882802288551657504) (lf 12953559197) (lf 12953559197)) (lf 13503584176538181550126) (lf 109955994943512)) (node (node (lf 6375612447) (lf 828747002958528520) (lf 6375612447) (lf 6375612447)) (node (lf 8486430125394151096454) (lf 828759099868315690) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 3383707) (lf 8412553052910864777244)) (node (node (lf 57727649128485) (lf 7969687071156861091852) (lf 57727649128485) (lf 57727649128485)) (lf 14497120404) (lf 3440961) (lf 1117015860944044072)))) (node (node (node (node (lf 1335429) (lf 11543756844) (lf 1335429) (lf 1335429)) (node (lf 11068532859376786292772) (lf 101164465848332) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 12691792317210438467608) (lf 3342687)) (node (node (lf 774698310208405636) (lf 136354475212896) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11437512784544503578646) (lf 7305676347593705472022) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 108203214782563847118798918) (lf 10470088732)) (node (node (lf 48930482233367) (lf 1035953267077333092) (lf 48930482233367) (lf 48930482233367)) (node (lf 864796144030826654) (lf 7305658340891777351716) (lf 864796144030826654) (lf 864796144030826654)) (lf 2023543) (lf 16643981336)) (node (node (lf 87046201075363972785569808) (lf 7305658325498614562824) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 57730333810761) (lf 107764488405060) (lf 57730333810761) (lf 57730333810761)) (lf 3277077) (lf 94565113888808))) (node (node (node (lf 2483134469) (lf 9150611975841031946284) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486540) (lf 693635711844433940) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 69825498701911) (lf 3457383)) (node (node (lf 1695903) (lf 8412580088802280210486) (lf 1695903) (lf 1695903)) (node (lf 9076653869361651826838) (lf 8191246163922941165590) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 57731273498697) (lf 1138774)) (node (node (lf 10537361555) (lf 108864000188486) (lf 10537361555) (lf 10537361555)) (node (lf 106115490054320) (lf 891802891542118436) (lf 106115490054320) (lf 106115490054320)) (lf 13872496543863466164312) (lf 123153758814232)) (node (node (lf 55528357437477) (lf 7969876220142187741192) (lf 55528357437477) (lf 55528357437477)) (node (lf 5033730061) (lf 891820485338775620) (lf 5033730061) (lf 5033730061)) (lf 3326241) (lf 1026920777309929512))) (node (node (node (lf 581639) (lf 109963645616186) (lf 581639) (lf 581639)) (node (lf 12819243183) (lf 7969786154746709934100) (lf 12819243183) (lf 12819243183)) (lf 1843422) (lf 3473785)) (node (node (lf 96766755176584) (lf 1026922976736215098) (lf 96766755176584) (lf 96766755176584)) (node (lf 105015911276699) (lf 747687700647411744) (lf 105015911276699) (lf 105015911276699)) (lf 7315742821) (lf 109960223506504)) (node (node (lf 86322065875085) (lf 675614713043927048) (lf 86322065875085) (lf 86322065875085)) (node (lf 13490495621) (lf 101166210678822) (lf 13490495621) (lf 13490495621)) (lf 1941693) (lf 105563585773596)) (node (node (lf 819750800901554310) (lf 7969660049559096819724) (lf 819750800901554310) (lf 819750800901554310)) (lf 13893198023) (lf 3359031) (lf 109956934729768))) (node (node (node (lf 109960827576454) (lf 13422477384) (lf 109960827576454) (lf 109960827576454)) (node (lf 12953460911) (lf 999881586956828694) (lf 12953460911) (lf 12953460911)) (lf 107598678076773038304280612) (lf 3506559)) (node (node (lf 1243008891927830532) (lf 8486511190180933402696) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 35738356244535) (lf 108863999754272) (lf 35738356244535) (lf 35738356244535)) (lf 16040960177) (lf 136347495235608)) (node (node (lf 6375596055) (lf 738665108095631368) (lf 6375596055) (lf 6375596055)) (node (lf 1646665) (lf 891806190077001770) (lf 1646665) (lf 1646665)) (lf 3260681) (lf 900805693153017884)) (node (node (lf 10920940888539839889416) (lf 855760899175350284) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 48934106488855) (lf 3162439) (lf 1117018059967332392)))) (node (node (node (node (lf 1597575) (lf 8486340038001930223660) (lf 1597575) (lf 1597575)) (node (lf 103915728511147) (lf 675621310113693716) (lf 103915728511147) (lf 103915728511147)) (lf 136904298930377) (lf 3490145)) (node (node (lf 81605370723245044590002182) (lf 136354743648356) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015777091751) (lf 891813891356016662) (lf 105015777091751) (lf 105015777091751)) (lf 131407143526567) (lf 1105960)) (node (node (lf 48929945329673) (lf 1117019159881777254) (lf 48929945329673) (lf 48929945329673)) (node (lf 175926223028272) (lf 828759099465662500) (lf 175926223028272) (lf 175926223028272)) (lf 8121147447) (lf 1008916274136809496)) (node (node (lf 2886000675) (lf 828755799051681800) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125765) (lf 1071965575314260038) (lf 119310502125765) (lf 119310502125765)) (lf 3490073) (lf 12885426216))) (node (node (node (lf 11074084997) (lf 94566456573996) (lf 11074084997) (lf 11074084997)) (node (lf 3288719403) (lf 101165002129428) (lf 3288719403) (lf 3288719403)) (lf 123160269275294) (lf 3441003)) (node (node (lf 1140957193) (lf 1008906378532274230) (lf 1140957193) (lf 1140957193)) (node (lf 136352328261814) (lf 8191327228716233981974) (lf 136352328261814) (lf 136352328261814)) (lf 57731273269289) (lf 15436144742)) (node (node (lf 12550627475) (lf 7305541231908302716936) (lf 12550627475) (lf 12550627475)) (node (lf 13356277955) (lf 1071946878650482724) (lf 13356277955) (lf 13356277955)) (lf 136905775325369) (lf 900805692213231644)) (node (node (lf 94569074278532) (lf 7969885227341442498568) (lf 94569074278532) (lf 94569074278532)) (node (lf 7315529741) (lf 972886377069412422) (lf 7315529741) (lf 7315529741)) (lf 3408169) (lf 900822184887795752))) (node (node (node (lf 1630343) (lf 126456320278586) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 891794095449096212) (lf 16040452267) (lf 16040452267)) (lf 6913040483) (lf 3219847)) (node (node (lf 3422724115) (lf 8486403099391829803072) (lf 3422724115) (lf 3422724115)) (node (lf 855787295844221082) (lf 90166933094432) (lf 855787295844221082) (lf 855787295844221082)) (lf 7315693613) (lf 1117015860944044039)) (node (node (lf 86321998758028) (lf 7305586267904576503816) (lf 86321998758028) (lf 86321998758028)) (node (lf 56630687899719) (lf 7969876236634862157862) (lf 56630687899719) (lf 56630687899719)) (lf 14093884496544902529086) (lf 125354795368476)) (node (node (lf 8486322024707295297670) (lf 6493929530858903093260) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 16040714439) (lf 3391803) (lf 1117002666804314152))) (node (node (node (lf 352267) (lf 13422641224) (lf 352267) (lf 352267)) (node (lf 12953460881) (lf 6493992586751244533782) (lf 12953460881) (lf 12953460881)) (lf 130307497435301) (lf 1105944)) (node (node (lf 47832447000599) (lf 9150620998433449492552) (lf 47832447000599) (lf 47832447000599)) (node (lf 34638576148527) (lf 104460584468512) (lf 34638576148527) (lf 34638576148527)) (lf 1949872) (lf 1035922479140667416)) (node (node (lf 14966579355) (lf 74772159660040) (lf 14966579355) (lf 14966579355)) (node (lf 48933703852103) (lf 7305766433879904206896) (lf 48933703852103) (lf 48933703852103)) (lf 3195149) (lf 900805695837372444)) (node (node (lf 90067113590792198824411146) (lf 7305649320498383061004) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 103367511432038939215052822) (lf 3457357) (lf 8456585256))))))
set_option maxRecDepth 524288 in
private def p20714 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd8602b836086cb015c1b2412f80fa04ba0e8c05503a1040e02981028203014c08045398a2614e22aec54b0ab90b2e2a782ca859f153c16742cd8a9e0b3229ec5130a79157e2a5855e88f7145423d44758a2a11d223bc51508ed01be02d806e8c6b195431a45d98caa1762314c6550c51188633286628bfb19942fe45cb8cca172a2d4c6650b51165632685948beb1974646400f8cba003a2f9c5f50be5173e2fa85ce8b5b17d42d6461f8c42187a307c6210c1d180631086008b5718842d546418c92190231bc6490c6d17fe32485fe8c571924315463b8ce218ea318c6710c6117a62f486468c2f17a430b460b8bd2182a30ac6150c8918e630a86388b7318542dc45b58c8616d22aac66d0aa9199e33585548cc7198c2aa464b8cd215522b1c6670aa914263258508801f158c0074c7b818a014463d417181c6014c0b8412b82d204aa631c05d18c515862a58560994714b46114c0b810e302a04dc0830135075e02e81d6876302241d841db80ba076a0ecc05d03b1077602e81dc8417021c1054203810e080a102c0870409081e04382068413021c104436f80be0dba086c05b021901de02c80768127020c049409981060262083c05b020d01ce02c8072828302140a0437180be0dc21b9c05f06e53286296854097e30d145f84be7807e2f9a0efc05d03bd327e090819098f731ec0324c3f80b630fa095c07d01ba051409545cd8c921732628c0c718a13276176823484df0c74137437580be0dd22f3c6150bcd168632e85a09937036c08781009933039c015427187be09c25f0c08717c1325e12f84f48b17016401f807289670f74259409f8b16027a620c03b00b2310264ac03f180d01e602080788b2f190c2cb4c05841a09b22c2cc050329001e028809f0b0a19742b88069000e30c2649c27d017509c61318270800b0a4c0024c918aea1712647c05107060d8a2c4c09f0b1215d4034458f8b1e027a5f2c44917c931a608a8c68991b161404f4c31986207423d8c2fb0f6130f602480fc8ba701440f1803100c916f613d8332894f15d42e94271894e13d20e7c31d04e1002e22483e4800b014400286150b7a073c00580071879001602885790b3a00122f2c6430bc9322e1068280991303946424c8784b213d2084c05b0211321602d8183020d320e0d182369903068c0df4be5813e0f945f2858498ff096427c4593805e0144062814500ce03ce2c980f298fb31941924c7b98aa063a63cc29f066531de29a82c0820b016c0c0810498eb14d416242c98aea16020ffc2c903fd30a602e8c2898e705f4638c257062931be03f81fe98b3144c62c4c6d84d60c92635c2fb063d177e33285de98d30144062816b031e0404602c59b0b65171e02c803d1809160e2e386150b05319e069822b0501313604180d304563132632c5eb0bdd318e12a81d698c314e462fc5550ca2199433145c18c921702622cc450325317605280af00dd316e02d80e5021130a612a8c288c3b18742284c598a3214e2329c4e909f517ae32a86528b1b163404f45dd863e17ac2ee45618a4610dc2b0466f896a2f7a32fc6710cde307a2c9c5930cbe15ca625c0d11895170e32e85c298af0604150810a98ab16cc2bac64d0ae9042e02d810a98a301540f38c5098a719c42ee40978106025a628c02f00c915fe32f857e989f15bc2b04c4d808a024a625c0830076024a2fcc589013d175632685f8800b0194002810080df00f4037459b8c9a166a2b3c5670ba9312627588108b3319742cc4c3986d212a2616c09f185a15c204ac083012916ee61c85ba82e305c408045a38cbe168a2fbc65d0bed311e2d78190988b027c61685ae98870c6412b83368b0f02941404565813e161c2b285a302593106068806e987f03940824c3d8202019461dc599187319742b84c378b6230d632f85928393021c0e44c338ce618f6332863c986316f404f85670b19072612e82068383070400b81c8985f0e9403a4c2d8cba1612615c0a5014e0c62614c1a103ad01d602c8074984f2f5429b4c2580be0cfc1b84bd7803200a40df46618abe15be337856f0bb719842aa43138a322f5a188c313016a0c422b6c56d0bb506b60d581ad0a21308e20e8540984310c40c48450983f146460a4c1d817210fa60dc52f057615122b5c61f0ad617c41904c1997e600aa2f5c56f0bd5070e02281c2982f14942b045d78ce2175a60ac54b0ac114ee289853a982703fc14b459f8ad6167a2b4c5690bb20a5a306c6710c19304616f82e105160812607c27f04ee02ea606c2ef0ab1302e12d82049813113c30ec6530caa1872603c059180b03540374c03980627141c089be98072fec4e483851379300607e8025038900060038001048207442e8c26d0b7619742e84bff85d20b8a5fec2ed0ab12fee1cb837f13850db602f836c97f302b4059802a97ef145423d8bf58aaa18a432a866697e706940d3851097e3017c1eb836c97df13e4280825917db0f8405d45478a5a151a5f5c05900dd01c602c83a500e12fa620f854897cf016406a807297cb19743014be38aaa0c7c33186650bd92f8612f820697bf144c29c847717bb1944313c6650c4d2f6e10b8bd98aaa1734324866897af14e42af8bd58c9e2f4e338866e97a3144c28e840d0a752f3e289851f0a752f362a7828305ee0b2a0efc1a904b6077a29bc5130a6d) (ReplayFast.packedGroup 6 0x1b3c07f8abe935b271c4c182bd1359271e2978540931f260c3528b1100be01644e583831785260e02f805907561b32253c05f00ba01644cb8b1703da2d12136c4a704d9259e542898f022a2b7236dca8d022a2b9a352cb110d491b4608c8a7a8d9b1b3436886d908221b3a368c40708161b42366c68b0d0e100c34446a5938e1b3402d8abf0d4a1b24587811500ba2dac33e81eb17951b364e386a50d9a1b2402d805d151e29dc0908d9b0cf91b3635283f7138e1b2408c867d00ba017c5b281eb178d1b2602f805b00b2272c4b383f713811a964e380590d4a272c02d805912ce1a2408b89828d4b271c5518b9b0d9a0aec35286c9039a328436d46cd8db21b345d3868900b6063453b4ba7938e1b3436c8689031a04645874b9b80b6017402c8b6b13362a3c08c86889547271c588805b00be01745d38b9b15462d541fb85410a5a14bc36d86c9039a1a92588c0b3015e10fa4d6c0b3015e10fc5d3495b935a045c4ad49c7816602bc21f89c6947f043c4ad4a21947e045408d8a20947f28fc0888a6e958b258c087894e938f19fc20e8059138e017402d8b11158a2a3a588c05f022a36345888b0907121a8a562c05f00b62b1455b838903d61a8a6cdc1eb1589366617e86451b2f0c7c6cac5f30cf1268e0f089a295ff0a4c57f4d93822a046c5124d9187122af26c7c05f00ba0e240f58b609b1b017402c8ae9130607ac5884acb80ba0164565468d8d1a1a1c1af86889b17079c0f18b1e9b13017c02e8d8788ca12ba6c2c05f00b226a40f18b289b070ba416f417b82f6041a2e4c03b0b9130be0208c2e86df0f7c1b742238352088c6054d818152029c27a4d7f81ba05240964d7d835a075a2f4c0a301420d04025802a8b9303440394201840217242f484ec9af70f6c1a483b09af3192c32084ce9aef041c15c4d1f85ce347a6bac6510c4e11d26b9c2e70ab135c628d85369ad713746b54d6f807a01d26b6c46108e935ae1a684c108e935a628c85369acf155c0b18cc3998605826b2c4650901358e25b845f09ba11d41e086010c593586270808d078b192c2ff83c49abf0d441ac802a9abb137c0db826b0435356e17e83209ab3011c04d4d5796822d3c2668b589aab07345ab41d183a201a2503c215140d354e29685429aa334dc2284d4f88320faa4e8ca3b028e27426a6c46108ed33ce1778a3298270224042842a8a5714ac6094acb947a25140f58a48948310bc2b14a33810602140b14013802600840df49f78c9618ac23a49eb802600840e249d599e613422b6c56d13aa29040a489f68ad315a433a456d93d62b2a14bc2970ada196a4f5ca33029627aa4eac145028e27524fdc14913f5352612a8d489a9706bc0d885109a9306840ec4d4783e62d5a6a2c0d30442025a6a1c17d05b205026a0c5210abd34fe12982048cbf197c3274d3d88c22f7a69dcbdd0a7111e62308478955f0e641c78aae9a7317a42e442c984223144164808e9a6f187c3334039807203d269ac08704ba02ea648cc9118dd34ce1088d31833e31ba697c04d005534b60ce821318dd34ae2358d298a621442693c3d3091a0d8a086c17b01d60432692c4d105ea07ec16e4d23845e034c04b4d218aae058268fc307050a0b7268ec301179e2f5460a4d1b84ae0c6268cc45f08ed345e31886248cef187c33b4d158a5e150a689c0e70281344612e83169a1f10ec1d84d0d8c5218fa685c4e30a01342627185589a0f0bc4682c4e50ab117f62fe861a89a7192c32084d29a0710d460f4d01886a109a67fc139084d33f61aa83ea99f7146429d4cf981f60fc267bc46908ce00aa649c275192533d6174855898cb31941904cf38c82192a678c27b09f933be0d1820499db317c29d4ceb8316054a674c5eb0a75339e00a81be99cb0cfc1cf836c99c7011c04a4ce18066031c0f9839500d1337e0bd80eb028115fe047857f032133760ba82930201336e023809699b313dc2ac4cd78aae13e266ac22d0ab116ee20f82c4868f0d1c28841d18b760742669c3cd0be9334602d81810175333e3238ccd804a03f2665c32d0ab133261cc8067198f15ec662c60b07c9330e021809699730c5418b82eb1971330612c8280997f092c2fc4cbd8022025265dc043012908ae0698045045532e614282e2996f0bc4272823886170c2c05d422b8456025a65ac18517d932ce245836e8aff15fc2d84cb187ba0dd25f6c26517d932be0c08664995b31540c84cab867e32a61ee836c846711340c84231846608c42ac4ca7867e0db2652c1c7193700a41ae4c8f8aae14022e8c5d103a1311e2fa8c46991b0cfc1ba4c4f803a06fa5fdc43317f530f601f8bea98770a4415e4c3180760252307cbf508f114263078508982f06040854c018086026a5fdc5550ce317cc1904343868614420b9c1730be905c60328c3b02e119b62ac80450466025a335c03d17d519a6333861f089d199607281068cc7039461e42b786ee1082157c2af0a1a0ada02ac055186119762a58c4e83ff01fc0ff400b879a002a0e7c243039d164e06e85928627152c189465580923002326c16b193519261e58c8e8c8f01240df46458a96305a321c39917f501a6028806880cb0144032406780a2019a035c05100d5134e2a684d289a3153426844cf8a9a133a23cc51508f1080603f8200825b01f4096436380ae0d8a047c07b011d)) (q (ReplayFast.packedGroup 6 0x15c45d785c31a8634c45bb42318962050c366839b0296017c5668a1c82e3017c00d8241049a091c5bf8d4316e1056e36684b100be028c008823102e2050c0a2815b07360b2404a89ec82b7017c50c815b15a905c60b884410d9a12c408d80c5005e017c02d867b061e2acc169816b0cf90c3e36684b1023605c433d823108820314017805f00b60e6c16482d300ca15dc2da819102d605a453542d385de0bc405880a3127d0b2602f815b143908c60b88457086a116c36684b10236052c33d82eb05de0b241cd841b0d061a14347869105f62d120b8c6cd0962046c01780f10d2a0b4c118808b02961ab40af8997056e017402f8b610d2605c40f3893b04522e02118c69505a612c4078805f0462057c4f68a19056e1a72118c2d30aae1b34258823102e20adc35384a719961b220b8c11b018a00bc05880af00be017402d8b6115662b5459b816b028a078c63d869302e20c6c175829105260c3c5d742d38d9a017c02e815b05a6286450282b70db22dac50546d980ba017c50285570162028c66586a70502078c11489fe8d2b1b34258811b00be2e6415b868a85a712c40a5815b0d5a155c366811b005e02bc02f801b132e0adc164814105d20b4c34a86d916ed0b2602e805f16c202c4051801d05d60bc4177820316ee0b241408b808593052c08d80c5005e0b224cbc16b018a02c4051857f0d3a19f410682ef127f0a0449d84a68d5b12c402f805b153e2acc4f182b70d59056e05780a3003600440ad89ad01251ab62ab80b100be016c00e814b0d3a0bac17882030d5a2a5c36cc2110426017c49d86d916411b2605880a3162d129e364805f094e078c590493b8022313a36cc0b10146332c14042b788920ada366c05900be12c402d895f0d9a043c4be46cd8962016402f89a90d9a11044be89bd019a1b641bb855915ce24ec4d983b313751b6602c805f00b6257c0b580db00ba265c05880af009e1b640c885b30b62166c2d1864d19ba0a444d88327061e0b1c168812b12e51b6602f8059029624fc05780a300be016400d80110286051456e80928463004400e8231037d1b36258805900be016c4af83770d9a26fc21086a5137a25f408784490d1512c636c84b116bb017c02c8b6516ba26ca5b2cb0113720de44e44b5d937a0e344e14b05871a26f2580c38116c919f608a8cad00c912c633e8395071e12c402f8bc094b72ecc1cd8bb68cfb017c36c84b100ba2d7402d8aab1602045452d81eb0cf9297e2718d6494b71b64258805f176d1b761fc868889630e241be84b10db2016c55883f914b62c1236cc6d90962016c52f83e90dba0e2451483f90d12045452446dd80b20fa436e4bc58162028c6658cd50501297e02f805914be0fa436c4bc383fa2f3252dc1150d1129664a48a590706296a5d3c51d0a751b662588ba7177e017c02c843500b626f44df895f088e0fd422a86d8974f0e1c5d34bbf80be01641c38c03177e0dfc4e44bbf80be016460189cc976b067c02a4bb18036004417880fc870f0e1c1c4838317912e9e02f8a6297370a4c5d846c984ce079c25344b18d92116c2584b458cbe316256ec973135b0ba40a046e18a620afa364c9ad0d921b8456e8b4506f20fa402c89b8968b26b436486e115ba01644e44b0982720a1416f4add80b20e041bd83e913691b8636489ad00be01644de86e1071a0fa44d946e18d92016402f89c28d93017c02d86c9071e0df455986e1160d299e58486e1822a19fa364c9ad0cfe0fa402f805b0d920e0c5a28aaa8d932ab408a8b0289632b7437084b10712299a258c4b1016602bc36c843f0d911b8656e805f00b21b845d389be8dc31b8402f8ba7176a0e3c5df46e189621a943708b9b13592e9e25886a5174e1b825cdcb9b174f102436c4b9b87d2017c02c89bf14c7298c1cc839b1789298e5df839d178126b602f8059135a297e4a58a5f073629924d6c9ad0706298a5b5c1e70d4d26b602c86dd935a253a258c05908820adc258894f088212c415b805f00b21b744de4b6586f626d2588c46109ae11da587c4650905268e4d1899c8dbb12c415b86a500b22c3c36e89c4961f016415b83e9136a0dec4e44a67870e2c445e544b189620adc02f8a67161e0e741ca8bbf00be0fa45d94b0f86ee1a9436e8b6494cf0ddc352837d07120e1c53384211779299e1c3838909620adc1f48bc889630adc2588a638712299a258c0b3015e017c21f8a62895b12c428584ac959b028c65e49ed93da2b340a489f893db052c0a289ec856f2c3c1cd8399056e0ddc5b2c6a500be10845e24b45822a2c02521c05f00b629c40888a42962f08b41404b0f8d4a2c3c36ec40f08061b72587c05f056e016456e89be856f1a9415b4ae7803e0044271835c856f01641c0838306fe0adc4e6496b85f6307a49ec2eb062924ee059801f076124e649d89451272051c4a1493b927624f40a4896a9277052c0a2893a95bb0ddc3528420957f017c02c89a9070226ba4d6c05f00b2260e4a9838112951a964c186a5083a1aca352c0af0d4a02cc21f89ac9547017c02d805912d20e044af4a8580be01644c2838112f929ee271848094ef0bb413d8336939f15c42fb8360939714bc15d8542938f043c4c249ad80be01644d68bc7073627024d6c3830702273a4c7c4e70ab1260e02f805b00b2260c4c789ad18360eac34386c71622) (q (ReplayFast.packedGroup 6 0x30a25e2ca8507610876014801904392a1605c80a915092efe23184eb099d2ece1738285060e0b7a41ac4dd09c220d25d7c4c30f1927be102825313dd2a161408a84843b0d241a0821c82a7204c270808d02a52eae13384fc973712d46b84b8389d621ba191c26706452e060ba8bdd1ad12dfe2758af696ef2a141d84b7186822fe41d84b6b827e109a364c3e30d912d9e25a853896cb10dc26e8d5096c30a146954b5d89861ce259bc89d09861eaa599c4371aa12c861a283d707612c5e1d38041075519e633886789603153423084d715fb2fd423b4a0b89ae282a57bc54d08c2135c6bc47f3898e12ec3f94af18cee113a576c67718411a46044802b01fa1a42573c08907d60fb41a08c9895bb00641a08adc95c714646744add87e22b6e07380fc95ab144c28a889e94b70bdc52d46d5800a1b52567c2fd14b51b8628e86e0959b05f418a415b82b60c9255fcc7d0a752ace29282fd0abd2a8e1a48341090106c60d881a30905290e2a58a42953f11942c8c52d09510e1e1c38590952f00640e24a8587b613f232fc65f0a7529c61af849694d714dc531c51d111d296e6328bce948718843288c589433124416944d38a9a134a505c54b0c4219446b44a05800a1aca4ffc51917bd27ee21b888a8d37001434d49e38a2a278a0a8c18b02a127e60c686e493df097c27d49ed8352096c10549e38a9a135c23084d2937f152c28c8cec9377317c29e49b18a32147c42949ad913e135c45449978316054a49fc54f0a9a218249dc54b0a9a22aa370c40519d91b762198d608db3149468e457f818215fa258c0c9096103ce25a80f28d9b12f46aa46c9869a358a356c0c5193d160604185808d4f0e2458041ff849207fa005c0cd0015073e06581ce8b27046c2c943138a260c4a2f3c1ab0bcd11e626b847882f703ac0bd469d85fa191234ac095008e1a3a349c3b10d230d041f8468f80860fc2346c0a70152081401483b08d170f8412f80ba8d130f7467241538aaa16b40a946858a96192a341c41908a919f60d081d68cf70a14158466d88363282326c41908b5190e25c81b709be34622dfc25503b907de25c81b709be07dc68c86270b7d17c601280150389179e14e81da8ba706840ed45c58a620ad428784ae8b872e8c5d584cd16e9067e0cf89fb159d16761c1804e8b2f14c423284a8870f0e1c6014591870e272432189cc870f0e1c531458180b203445f644b1873211341f244a781a230c21fdc17f1a250c3e2888343060711b401542d38a32309c2ae42c98352302a15bc7390e9e06dc3af423189ca0a020bac4dd08e903ce28d845f1aea14e2002c0f3000a016c02c8aa312c5001600280f300b60e0c6c840f3800a05d41be8383071203cc5dd417596ba03ce07984b100b20adc0ba811112fd05d60ba80050462106c164423182ea0ddc1188420856f05d41bb82b70882108415b84410962043c00282c98dba1a9215bc4b1021e1a2c118c175080200141bb805f00ba106c344868d0d1e0fe41fd84ad09d21a44117c55d17aa14ea079c37702ea03cc00284b1003e0044117810f056e1a2c1ae841b0d1a2b9c2808d8919961b82117c00507062a12110cd3708a508760df8486833f052c0a289ee82eb2efc0024171864a114c0adc61f0be103ce0798059157e26aa079c00507120e0c5d2404f94b60e3c1ca8bc0803708a449d40058d9a12c402f804f15ee056c5788005003608bc5e2401b8146004404b400580be016c53880db00ba2b8c0788a43005e27e405f800500361604047820d12762b6c07985d28037017c4fc80bf00ba2b8c0788a43005e05c2002c05f13f202fc02d8a7101b6017457180f1148600bc05880af0146006c0a189ed02820b1c1108afd02ea09341498cdd000a16740f185e715b60c0c18d8281041a08740cf8aec8443006c0578141058e02c4051805f0656350c5768c8b033f017402f8ae3033e091c05f8c6f0b8a05c62ba806503d62c2a0adc4b100be016c0278a7101b6017457180f10d9a290c057801b18a209042b885c30b32337457e815b028605c44fc89ed1a86050457682c71a6505c625886cd009e017c0ad814301e2290c02e8ae318a215e42b3824103ce031c0518011180a024a0adc05f00b629c406d80f114860174571822118a1013e366805f00b605c4027815b02d62acc1cd8ab882b71b34258811b00be017402d815b16c22acc5c0823118a1056e36684b10236031402f805d07360adc0c885b30aea056c6288b6682b7017c5c1404f82e2056c36680c5096200bc02f80f10146017402d82c905a60adc0278b4d153e05ac33e81650cda3612027c2d3056e1b341cd81710962046c062804f094e05ac187832b032216cc2cd8c3b0c990ade22082b6861f056c16486cd05a60e6c33d84b1094e036c0b8811b018a00bc07880b100be0c3c18d80f502ca16442cb8c670b3215dc66e85d3166519ee02f805d16cd129e02f805b15710c3e02f8b9b18d10b4e0b886cd0962016c02f8ab301b6046c062802f1782363c0798064859305c436684b1023619ea118c0db0236088601780f282e31b34258811b018a02bc051805f00ba016c00d80110286052c0a2823116c22acc50c8ad502d6024c0a0820d058e05c46268221166e2ddc2e9819b048e32420b8c01b015e0504163805b00be2acc02e8b61170205c462881e7000a) (ReplayFast.packedGroup 6 0x2a826cdc53109550c7e17e831e9b2f029c04b4d91857a150a6c7c41f08b517fe17581310bfd35466a8821a9b1b36542af4d89886a115a370c5130dc136166b588829af3303c19b430388d60c0a3f8c4c30fe132960268ca49aef182c2db4bdd89ae06dc5ee481988c2135c40c4d758a32197a571c56115c619d256ecd2b0c962b726b8c4d51ae5206626188188b97172c2f6483d89be135c41e4d4d896a130c3f64bdd898614dc5ee8d4c91df0bac01288ee9a230bac6884d63821a0424012828d0c7d19e633c85609ac311842684d5582720bac67f842b0bfe2e0a6a8c5cf0c5d350e0e681f69a77073424c45fd827210aa1e0c5fd078120d626c8834960314545804d3984c635f2699c481009a06fa696c53b17aa157a4dfc513137d0a7e164829f05b9344668880a51acd34461718d1105bd24862a5854d124134961ec83b099d7098c0eb4c9189c62c3a63dc4e309113026604853a98d31364270881298a311946944c3388d206fa610c26b063d17fe05585fe8d0f00143434c0b950a0b725e3c36d09592ebe04280210c7d231628c851f0a3623125cdc42107d52e0e1ec843e97032e04385840710ed2e0620884030e192dfe5bf870f081a22125bfc413080a1c325b5c2eb02c126ee28989ba85c30b7c170808715092bde042808705c11c762098405081e1c7256ec2eb150a00ac477c1350c7d1ca6394840d082a23ba394c71f08121ca2542c28b051a00aa505c3410761276614584690a2120fe26c84e1107d265e23184eb1a4a3502426c4d909c220f2418cd970abd1b2618382851aed1a5e25784ab0d2b0f7c1b645ff816a061460845ad8c4217b4192430f80560a2c1874591886e30820a9c457084e04a467f83231a621644173855909c61c543b1889519ba227449d818902a516466988427025233fc191869710e21d8c44a8cdd113a24ec0c581538a2a054a0a8c43102a1115626f80f286470c8c2c8841b08a9164667f8323084e2b7459083b101720f6c542859109aa16b22c8c591095a31a423681d68b5b109c1918b2119fe2b741d883db193e2e040548a8509ca1a541d785ad18f6109c09e8b6b020e33fc5058cdd178e17fc41887610d921d62418c831102221344448713011a062407f89d88bff21e444985ff110920c628a8b7e8b5b0c8c5908cff084e2b741d883db17022a142728c9f025215341d78cdd14162f1c28a855515ee20c42d68b83181613ac4cb8760970310745b0c3ed0756171c27f4a859ae633d45424a0b9142224444d8a0b110d2d7612a84fa941710dc619464b8a6211b4288464189861ea231fc2e305be097410244ef8a2633b21e1c4c10f910c8e2a683af19fe109c09483231ae6135427284e307862b543b28815086613ba2ffc52308c213ac5df835f096e18fc31a849687870c8c6b984e319fe144c5c083c30ebe1d9c2ff86830eba19045ae8a0a8c8310143ad45ff8ebe144c57385ff0eb10f0e1918b81084e35cc27184e509aa04a42a683af17360f0c3208baf0c8235cc27284e3075e1534213812909aa2e045cd84610c961a0c406851916c2309e1f5834b18fd2d862008d690df2202c32c8189086e187c228464b95ce20242008b608c830ebc2a68427025235cc26a8b810a2613ba2ffc40119210f0e230851309ca13542a68817011a192c61385ff078611cc3204c278a262c040db87ae9737144c6998b9a980b2f7429b4b9b8c9615542ff85ad1a752e066b984e319fe335466e84610d062b9c20084330eb21d9c5b0c4c117012b9e1f583ed0682012c1ae43238d2e0c8a4f1c4e31809265e0468cea8d2f138c602860189c633d2191ccff1a62109c191854d15aa26b440a876510e604a422b8433112e02344cb4323864633fc3004667836e1e92300c45719b913be333808d0b56180469d43239a6233fc26c83230ebe33fc1d786970ec2144c57b84e909dd1a5e2a685130bb618ec5df876689df33fc34b8513084e15341e383b1005200645b08ae70802309a1e3c0b918a10c8e6988427058e136428981290a9a0ebc22b85630cce17ac31485ab0c0235446a1818b19d6054469980f115ee278c1f683f10d26092c200834b078e2e6c191847909de34e46964d439a86201a6a8c80d1a87023469dc3c302aa0d2c69bc0f107e134ce046880e9a63139467a4783885e1e0a68ec4330e851e0e219878299e314c41874ce9885e10cc3c24cdd885e10cc3ae4cd588661d7a65ec04d00920fc210ec4e30439327e27184f899330a142978510992313045054c8b89ca33c2643c4f9046213fa63fc4d71a7635b25c0c34d170130ce5df8c330ab931f626f862097db139427c4bc79132228445386c9110517be31485ee906315344068bc71125157627585210ab920660db8bde8e07206441880ff0e0519062e6864104362fb42674c7b850a347c183852f05760b241584c6f886e1572634cb2109ca12b463482c91a3d31a62988b2109ca12a4256834903aa0ec4628c0a9050213fa337c45f0a3619ba538c1b70f55156e23184eb14e10c8e274854b0aaa17cc6a8855b064613fa627cc7f0a013126643850098770a14618c5310569309e2b185eb179e33fc3a94b83970621d260fc18b030e1c3a605cc49102d301610e8bc49807107c2a04b678a362d9a5f6c4e91797099c27f4bc789b6192c3208bbe8b2f2c3c25684ff0b2e)))) (q (q (ReplayFast.packedGroup 6 0x53c39387310a3a13ba496ca35146e0e0c4a14727925e24b449183830e4d0b3614182cc8613116c200814f0a96146418484d509dd0c261848dbd0296116c1f4840108ae1a2421a822f09d213f46658a588613116c20c8401029e26fc26a8bfd011a2022139c17f010a139c184835d003e09ca184c17f010a0044139c43b04e6035c18483328b0b364c2c28a249baf060c0854795811a1e520e3c04d00560d4c0e34dbd8082116c20c807491cf11f40e34703811a1c0a3bac0db0ee91e16013835c8cbf00a4013865e8eeb05ac087814b006a36f40ca458582d61614080425b8e1e1c3421b87188467033411941a98352096c0eb473783ba02d4085471b82160424052801500e50f5e1eb834506e91ba637488e70e3606243ba46e98dd21e140c387368dd306340c586e8993b139464e4ae984c60772136c0c704da01a20e3c04d038d2b8e026869703a606fa55bc40515c50d26213842b06923492547c5130866290a2dec2ed0b79299e02680888b1301442c44a1981ba05a409649c185ea375a4cdc291058115a629185690ac11b166ca832087fb10bc31043e781b60f9c1fe46bf85d60b7a352c2f51ae91256141829481671ae435a80b3015e017c02d8059087e1b1421b8495156e299c4e044958d721ad436284370d4a101424a86b90d6a1b1421b805d00b602cc057843f151e01644cd867f022a2ba224ac05f00ba125435f84ad09d208ba24ac49514311a9635c86c10d6a1a9421b86c49bc303140c78c5500cd377e1be8bba9bbb0d5453d49c78222271a6edc05d00b6143c28582b49bb30a0c17b82949baf017c02e805b1bab14c46d5850f0571374e2718d9f86aa359263ec10f18f9133e26b84ce9ac3135c6b04d6d89ae35b22c0c1850b012f1e2738bc698fb05ac6cf4c15871e00cc0334677807e3062227c51518f909e62278677182909ce13c8273017537462ab84fc9b9f062c21884509893312427c4dcd81a2025a6e5c46706a612026e4c2fb0cb9371e17d88569b8b143c28582b29b8712942884dc185de05926dfc185062936ae29884ae986710bc37048af915e00aa5e3c4690376120a587c9ed09562a0e279820a878f0f1c476c2f11a11231e46388ec93c711a46d44669886e19a21e3cdab14be278c2008da1078e116c5414a3f83fa085a46fc4bd11bd28865978a1704262dd24f1c4e31b562c3c52f804d08ca30cc6d089e3037e0d4c0d085590d2e14c415f8425085610d421d8159021a01d45e384e912921c5c1178718929328844bd8a3f129136ae6d084e309f236ac2804dbd986e03d26ddc2eb0ab136e61af890c9867138c6dc83f10902122407d8c329b7336841e38a83884a10ac0bf8a831b4e10fa1e3ca0b07b60f1a171c085010e0b8a5b7c2fb1841281e5b78a071639362e6c084fe811302246c54db7830a0b7a6dac03f00e936ce44184c709761ff26d8c137084d094e1298206843b08741d84da78172369a6d7c04100e9161e05a85869b5b327c6d5cd81198136a627184829b4f02a41404da583460822699c50f034a34ca673c02519cd368e02684809b430bbc6844d8b868200aa4a8cd8b148e254408a8a269b3f036c0814d9784f608ea6c5c98112ca046c53a4981821e04444c04d858656342a6b5c25d0415358e67688149a5b09840ec4d2184ca13d2463c8db05ee231a190c2fb06412dae09b8b6b17f334942154b6b884a109c1d8813717f122e60998426915f03e409a8b6a852f146414b8cfa8f7b14c447785108bff17fc45c47b385f622ba3d8c02f00cd1ca63de87b10f651ace359898d1b162c5238ec71d0e51344605380a50629343e6c084fc99db218c0fe88a898230e041cd89a8966f144c4628cec91df0a1c59b451780ba02c428b46b391de1aca59bc28900552cc627a84fe8f7b0bf418087bc9557098c0ec4a958a3234b2541c42b026610fc4d0c3e109fd08be28c822e919b10bc4ae47ff897a1ffa45cc8cd060222e24aec3e308a523be0f681e1132922ce2a085490a5e0af2412c9af16fa079c5ab46fd805603e41f646fb89761e82359cb431b16268232fc28f068517fe17e82fb116517a6074851086170c2c5a181eb1341145e02d80af062a0aba185c1e903e62652184c30906150a2e1ee83aa8387070c41284150df9070e204840d0df504c66888d551ae2070c175828b1a3e0c1c1998277040a005c1428b31083200a41ae827f00ee23bc5d9813105921b2428b853b0ca2193c313863d17a61acc38a887f166e1eac1a6806313710a2e6aa82eb0ab204e467f8d0f0bfa05846b38163086a17fc145828d164217a407d80d1020e353c60882f51362197c44788530e32220c07f834d155a25741c18aaa83872cc46cb8d111aaa0bac2ac8cf30832106c6b188150d82223438b8851110203fc1a6813919fe3484687843b0bfa359c0b185ff07d20a2c607868d03862a0c54c820f15292b762308d6a932f130c3d046b385d611846c289971b3e2b746b586b29b3f35ac43e4d0f9aaa0bac09c8d0e9a2334446cbc13905d60a146aa8d0f8c7e00a467f8d0f0855344617585591a22348609c8d209a23344407d8c118272304c6084d119a220bac2ac8baf05ae359a688c2eb0ab204e46884c1185d6058c6cb8c10975f029c052831695bb0bac5d78adc9663116c6aa4b2b963a2cc42668b2a899f11842674d9d81fe) (q (ReplayFast.packedGroup 6 0x10bc1f183c112b911ee23d84c118092fee2728d6697cb354423b4be389ca2ff25e6c50717bd2ed60c38bfa97070bc40b041238a7a048c2cf865892c305ec1648960968f13942804b1b804e006407e4b1385de0cc257fc2ef05ce0502574c52f048f05ec1594009848e0022463c2a5118d266e28c83ed07e210041a5899a95af0a145504ac786aa0fba550c2eb15410a5e180828301fe103414b48c183fa0b2a3dac8c109861ed2550ccff0bfa24464958b8288f7130423d47f18fe2244253fc185087d29be287850b0561297602c83a50df928e60658a3894b30bbc1994a47819a334a044c047011116e61bb8bf083a313340e84239835230a411c4069870601a20dcc1e3033600c403481b90b7215e20d6c1ad03b128f614e8a34947701045f54a39848a17e251bc0a906d928d624f8dc285cb360c16482e4946305bc4c94a2f818a287e0908066800f07ac127800693b7352c10544a583ae12940d64589819216224cbc0ed0a21264e1e68be49317016406a80ba92f705b412185f4919701fc12485f884970d0c6974069819201a2100c0cf07c907461258200801301fc5da4007891e001c001800903a122de46188eb05ee2362458c8b1116e0c0446548b185fa0bec45848c795f225ec08c8a6e8bff17fc46349878232047c0908a1e8e870ba43a1497792ee084c10789de92ef276c1088a7e92530f2c226837f07c9242e00b8094904b265c43d4007849e07ac00343df819233221bac3df06e91f3648584c30fc905c6218817083e307c45978b5703c626ba0f8c1f103d607944c641f1962a07c44ca474397fe05f416e430b86162092376cd3303811b8e37686e28de71bcc56b81eb12ed1cf653c8aff15d51bce0f881e512f11bb6376818d03121cf2376c7cd030e1d0a371c6f30dda062c37141f381de05020f7c92903de07cc4c3892903de07cc4c547b385fa1eca0f7c92903de07c40f28992930f07a44c34451885e21e20adc18d02b61142516c38306f226e22d8c0d500ed067e0cf85b094570d546a74a298106021c65b46e78dce1a72512c50d0a1e12a2027c389009d27464e88a2a93e327c45638149147507ce0f581f303e22c4a2d6c4310a9e062c2d642e3850a0b8a4f9c14913e5288e11884f893d30c0432e49d7828e06424e9c029004e0a3a4d1c54d09b210cc310499b980a35b23b6c42f08661db24c1c0d3012925d617d8d8d064125ce218862092e31e9444881b7101925be09c8bb292db032460a496389e613ea4b0c531057114a62948d3a92b72ba42df84fa85272d5c5528293171d08ee048823a92ab153c5f1494f85e215624a6c1b71621250e00b8c9a925f010c01580f9013524b62738482925705fc6db4495839a1252494c92913462642494c92903ce078c5914929963607b45a3492388320d72408c81110be07f445141938892064a04fc051018e08fc04f482b8aae058a414c03b1b991dfe02583ea85970c0414182ca8eef039c2134775829605144f44731970e12445a44727817e01a212fc25f04151c0e29481cd1bb117765e682f70bb91c063808b2f16fa07845ab47018e0207bc0f28b428e032c7c0f48b1482eb0d340ba46e79b2a356a34cc41b0a81168e2d189d28c1b006403945b193ae28e40a38a468b4728b40a38a3c8b2b06dc44f43ff909606dc401432783e601aa184c03100cd0a964ad8121022a2a82151c1dd03b20a940d640f781ee0fa422d427385de058a0cbcd4b040503de22d8309018236f4139844106361dd407b807b08ae1a240cb817b1bae0a8c0b481930b62168c50c42a392e625bc4ba805707960a84151897112da05b41268c44832f0c6c2208963032e05a44aa8423076a25820cbc0c1032616c42d183b512c2108c6bf895481ef110418d80c1061200d4139811b032e16cc2ca80f6861336f4139845b0832106c1ff860d08ae116c344832702d205ac496817b06122892193c45708b61a240458dc101820c6c22081930b62168c372832702f6321449680d9025918366de827308b6106420d83ff08ae253c344898287ff115c22d8689080210d40458dc101820c6c22086e70eee1df41ff894f12960f2c306894102d6064c66285b68c1b03040bd8c85128603640b481930b62168c09643ff8d32030403d8441022a1c040c985af0efe14746ba822f19f6094432785f50c1a0f4c1ff470182da35d43bf45e582d604546f04585822a28a22b6cae708550c16016806684e736f422d841908360fa4182858504e61394046882884e736f422d841908360fa418285850aae115c344814b028e050c045892d02fe15b427382728adb36f422d84570d120fa420d83050ada051c0a5892d02f60c9c4a5894f0702254a2c2c14b08b6115c344814717fa2204496817b084615b419385848adb02343804327822a364c184c38314450c166de845b07d2106c20c84570d120c6c18487271ae615645fe83050296050c220817f02f6050421180d9064e15b42c2c94f076a25322b6c14b018215b4512858505221c0a2b6c383076a2972193c08d10550c160a581470182022c03d831b146a28dc518805707960cb41938a2f0ada090c0b6809f0bca266c18247278612116c1f484190802115c344814b029e051c6de87270e62298c26a845b080213ba139c27302821e1600a87848e63248c495811502f624a2393c4d50296) (ReplayFast.packedGroup 6 0x31d4149467f880a187228bc05f00b20eaa149c2930cfd0a960b7819085270a4c50286b100b6145c1528bd90d690a9602d8059054a017402d86af0d6a0abc5e882f518c9145e20c80b285271b041498ddb1932145a149c7fb016202bc18b86b100be017400286c70dae0bf414985430a5a1cc436947fb97d202ca149c05d00b60a4a0cbc51105b6065a3fbc7f70ff6245426288fe8ff712fc25c88fc8fef1f7c3fb84b70ff516762ce89c91bbe2f02427c50f0a1a12bc69c8a2484bb097444a459d8b3a213c4e149f1883a33f24f3c4690342120a267cd0d099d27464f389d08447088c68f823093cf27c40a5814513cd29262e787aa947f083c4fe4a37867e0e8451b42e985d20b72516c3cf07c9011602281c491b710bc68e468b8a96153c46d42d787b60ec2043c0870d1505ce03e8172818f05f416b81f280030904063800104d9286617382dc93f72f3c5ea8ab293af054c21247898f121d2c25a87468f1312e4261878893a71ebc4c0c1b7102d13f61f084fc80cb00bc062811b00c917e603f823f0bf11c9638e88f9080e1c9246ec4e711ba2f1c6af491989be09ac0db8be491e71c7439788f30822241241ec50d0a1e12aa41bc83d106e136c48c49778aae32444aec2290a01253e178876482eb12dc22f8174919f1ecc46746fb8df621f426387a88df712f437d4941822e250246ec94f09010f0e1e184c3098e23721e1c3c30f9d253e67b81bd091124a65e98d4091cf292445bc9c714f106b628781ac9163062c4ba48ab91221d7c0c5886c849b09341248b4091530b140d648a3916222da44ec1291a01225628689da820b03b4082488b8a1e14346a58b0e90ff29f4215461982d21862438c0cd125121862918c6e909f0e0451647ab89b628fa04fc07f013d0c9e0638326865300943d5413188e204c20f3c1e71a8d08861948220834f069c4734305817e0c12409c27b19391c9e01687268fe7051450c471589ca1c5233bc0590ced1eae00a8b6a8ec7044c4c0471585da365a325c2870c951b9e26087f28ce70cfc1f842e185ce0b82311c0491831186606089d68bfb1dfc07e4597808e0d041ae44958652156223dc4e309e20dac2cb43c18a16143c5ff42d181f603e4181426184c20772110c2d118e505c623d8895115627ec0b888a908f622544e9888b19f605c4454822108f6187444a4221892a21c423d8221112909e621b82788443063438a417191161254438847b112a08843b1818b085e228c3398c2310fe0f8c4ae86190c462f4c2f987ab02e231b4133881309ca22ac291865318dd088624a887108f6225438a818d044221fc611850d11562a8465c422188f6225424a88710e2a063421788a312ba188c2f98221113a138c4a7832519fe204a110c3e3085e14541a684dd04420f0449f83af0bf914ae17b852a8ce71254438847b112a14bc455884f086e1b9a091c0ff024512564558673109e149443084e908f6225424a876311161c54690843715da31ba339cbe31156272c45485190a262184274847b112a24ec24a8763102625dc3398c6f111527a60ec8d4908d2120a430c861193e22724eec27f1a15218643088a39a42222a430c515092a1d8c67d847b112a24ec455871503122d944454569886e27a224ac47b112a12544458437115512564458d2113ba0bd424a88a91aea22aa24acbe3092a1eaa2b0c0ff0ad1125623d8d5510c224fc40989dd05ea33ec44a88ab0a4615843398675089e17644e5889d109e342c24a832b1aa6228a4eec2ef08f622542de83311aaa21844ee82bb109e1c5407f85691155277623d8d210b7a355449f8cfb115214744ee461d8c3a2e9a49ec4e504f624f46cb41f9897a07340fc4c8d875a32341d54d2188f62254203871499ff09ac3d54cb990e211ec44a88610d8a32e22b4c301050615a2373c18b0dcd33ee23d842f112917be32185ef18d92fd60e981b28cbb145432e452b850614aa190c1870641290e2898a4297b310346ce42cd859a04a42134a718a2a12dc22f84dd17ea05d223dc47b08ad274e202888a88f711ec27c89d3115210d4274845b080208bc45549dd98d213ba4e9c41b194211ec27c83e1189111ee23d88a90836116a23dc4e51026138c44e84d508b611ec20c887e88f71004455888b0a460d34538847a843702342198bd9043525de27089728117022c4bb89dc868f274c1a34299839a03fc14c41ad85660ad413081ac99932b845448115132931862898c60888b0bec4df8cfb1aea196c22285f30641331653784aa9973222c438886119370bec2b04c83981e296249ec1c1038a1394641408584ca061449e8d2119fe326c1328185127a3324177816501ce02141f08cc50ab214c465c8511053635e267fccc904ca061449e818504ca33fc4e58d2099ff06141f08cff087d348609c831899ff0bd421a864d000a1b5436b86871aea334e20686ce999309940c2893d02720c52662c3e11a4132e6181803d09ee035a65bc16b032124f60b182731279326e0c2826507c232d469a808504e632e2549c50f05120a1c6af8a7a94fb05040bf84248117022c4bb8a7d042a2a4a64bc08b0422281a61bc34706d906c627181b091c70bdc18088e2807304741198c370071273e03483cb139d31160b1804302c1305609484350859141e2b1850708e9301664b8d2105b92ffe1a383708783))) (q (ReplayFast.packedGroup 6 0x14c40e981f3093e0a9c28841f383e6304c0ff853503aa13cc32681d305ea1a9427482c51b561714236846b0302041c18a801501ca1a6c12483ec83e7304c29881ff0a6a075427884f30c9a074c17a86a509d20b141b48271093a08dc6888cd1056a23f434781f30493100429d8a950cb61bcc3748670846f0a1428841d383aa13c429884a103a6127c2128511051208dc45c858300320ec211bc53503fe075429882c5094208dc274849f04e20e9c20087c1182613c4279864d127e074c54183770176187405e8835049230cc3f8424983822a5411788bd12e2092230ecc1308a62d1a1d3cc13074e2c5c1a786ae894314d416287e9055d07ce1ab88d1075907560ff853103aa13fc0f981850c9a128425684a90faa100417a84351aea061463882e50fe22b5c3748ce90c3912861b5843e83e714d40ff82c503aa14c43fd81f3144a12a415987d502f6060c20c843f07b210aa0f9c535058a1fec0ff86a509fe099c2988c1306d2128435788e506ae19341f584010da62afc37184c3115507564918535058a07cc31f81d5122a05f4213491593ae0c5231fc531182612ac41e846d056a05ec0c08cd709fe31c4229863e83e714d4162853103e6289415987e982f6109a0f9c535058a1fec0ea84ff0fd2304c29881ff0a6a0b143fd83690942239400f82b3050a07cc21348e591fa1442468c03d07dd1fee2988cc4846308c418b47e9814a288a3e5ca3509fd09265948b1d15b2092459647c185ca1f2c54a82fb11a2130c3e047d58942127c5b0424982f2015c03f824913251a9628c86a4846f0a1411b47cb8f96130c47246f38faa130c47546d38f3e130c43646a58a3a0b9648484c30fd1091e20484150de107fe12381ff09d213c447982e505120a1c3528435087e08bc0bf84010efe0fac5b8842a8d4b0b9414281ff11e613a41e186d308022a5417d891485cb07fc47984e9048e0b9421a871d045d07fe12381ff144a2fc421283dd0b0f10fc0bf842a83ff091c298853505ca108429a8c13058a1c740ff85870ff612a22c3c2d107d90b96123853518260b14210871d03fe36c41f5877f0b75091e1e1853508b61004162824709d223cc54a82fb05ca0a1448a42e591e610042748a9505f60bd429882b1056605ec1728914848f14d422d82c50a6224bc0ea891b09fe13e411880d3048e28945f88ce50de5091e22d845709fe14c449781d509f213942c38cd7059210d448d8535058a100461b84a90d4a0c5412383488d4b0b7435288f28cf70a1433d8237848e0b92022c235008a08da497c4ad107a30dc491c0b9123702a464348f589821f0a0ffcaf907861b8c26184c703fe23d23bfc77f07d9245642b84c110b923fe278836b095923ce44184c1114117a647985e891fb1a3c1ab8cf891f703e4311421b89c2086a2f4c41907da17f407383490bd123ce20c88f3069e0faa479c41911ba192c07d869091df10ec22b48e382f60ae246ec64b07e20d5c1a783290055235e07c83f08cc3152c33048cf8a96153448d48c98a9a235a0cfc0e5033d22f621b8405045d1dce21987728ea310cc3a848b785821b6245ac2cd0c9d1b6600d8b131a36061422b46459b1235d21eac1fb10250b361808bd318a6191421a82cc85970c04141851913f62f3c52d86510c9e196c36c816f0bbe175c2f983d505960a5463580cb00111ece3d988b50f66238c46447b3919e0bdc3d988bc915f352c10448959a0e35523fdc3dd186d1f7625e88fa8f7b137443d47798802116a392c6250c763582390c433085e1de237ec3bd172d1bce37986fd076a0ecc50746fd97260ef450946f3942a2e841db8b948daf2204385840d10ed1b5632f835c8da72b9c21246cf91ee101447846c7821a0582043c0d30131001600280868c47001431146c1800a2372170c00505c10b4600282d08d7300145494303800a0c0a35ac0051905022600280888497001412546b1800a299a357c0050f791aae0028cf68d53001449741c7800a071a34fc00518151a6e00288ae8d23001437e468f800a23ba343c0051af118be0028a84861f001418745bb800a33c22c1c0050d2115ae0028d5e8a2f001469a4453800a324a20fc00519690c960028c0e862f00145f740bb800a02ea015c00500550a4e6838130851b061c19241ff831a1c820cecb11149218ba091c4c3096a1f7204dc09b1ab21a3a059c28d01f902c639288f280bf15ac229405d806e084c0ce808f0b0607fa02cc1d31b35007e4cb8106803b10340914005800a1a7a00dc2ef066d00160028a04802310c46044005816600145f1800500be017402c801f002200740df801b0a2e07c41d4832d1a12248a051cd07012d006e02c805f0752145c00f80111a16248a002c01d0022006c002805d00b2028c0588281037e07ba02dc6f315be26140f18aea803734141498b47000a0c5c02e805b00b22ec400d8acb0de622da149c31705261ac40c3818d0d723414178869b0b76145a18bc0b30d0e0c5c20f85168d470bac58440af87960d82002c0050d4602cc35780af083e1aa218bc2c5052502be05783170d5602bc00285170daa1a1c3698cd300ba017c25684e9000a1ac44fd8a9513821b1a18bc0051942145c36940af8d5602c405786b50a8214bc18b80050d62017c02e805b0a2e1a1c36386cf05fa03fc5458aa709222aa235ac6a90d5f) (q (ReplayFast.packedGroup 6 0x122c5f184c11a62131c2dd88f303e60f0c14482ca870b0fb420085e90f5d013e02786a7160a26ca117cc1113560e245cc42238446138c52f865309f213c450584e31b96004452f84f90d2a13a41a58535078e131c28982bf045e10241cb8385126e198a117c4c70f5e08bc21a842485e70bcc2ac46538446131c32946638f221b743a0465389c635cc008879b0f5e1e8c3ce82970dd519064f381be8c7f10bc469455f8a32157a2f4c72915291716614896303ad16f653b801118ed16ee00887b7098e22ea2c1c303095515be2a7854d104115b62328d87067e1a5a1d3c42f0ade21820e9c54b0a9a2472008c1d3002228ac1d344a18e9a12f43c543a78022074c27185351826372c235868f09422f1c5f1850109f20b1425d855918a22aac2718c1308a608a41d38482894300440e984e309f2101425084bb87c2115a250c4e3189111ae00a835b0b8910162718dcb0a62297c648846515c50e9e537818107f50d46114898e8567216c17d886a833f05ec0cf40118022074c2718c1305660d441aa8ddd1b96142c47d83f08653009c19443518566074c00884e309120d44194846a856700440e983551bba138c29a83a71b9631ec28582b3080a0fc2159cc130d720acc45441d983b22aac5ae446b89c6304c24489e30ad50ace60986b909c612846c282b288330dd41d443a783a6374c00842a389b205c2150c37509f108de0c588cc80230e9c29a81d3078e36cc11b82a30a3214ec00886590542187c20c84bd11ee23c4235877a88331cfc3eb846b0fb1101607280fd009216ea151c2a3080a12f436744058fae10143ec42a3881e1062008c519098e12ec20c856d0fca1d1c21b80108543237c3e44237874e36cc29a81d3078e138c11b85e905460a842de86410b06198c23e83ee8b07074c33885ba8547074c27185830ca6143c28584690e3a18fc151465383a6138c2d68a7b09060d6c38e863f12a216f466745e983a60e9c2c182370ca629dc32085e90ce303941f645e983a611a4285850f09c6304c2dd824b0bd11906271848319ce1904083465389c616b44634641816e31222b6c3e30831128660984a114f60134347856d05711286271850f094118fe17a832b0ca62a522f4c1d309c6171660985bb090232f435543fb8a1e0fea2ddcc130912120c1ad86aa856b143c15a45ad9b6a36bc24445838b0612f426387228b071bbc25d86f48adb138c4f38aab191606fa151c2b905462aac13b84fa894311a415c8aab1a9213ea1fdc50b05650ad6699848285670ad41fd82b288d710dc6e74419898e12ec3f643fb93ce34b21d3c1d309c609ce6098a5f192211940268dcb0d5d09c61a7869083ab13741fe41d383a60fec1d381d3054e12841388419097a07542c1890683ab074c0ea84a108d6106425e8271054e09cc3c3441983a6128413882a7074e15b420c8583956e0bd4351456d83a60a9c250827103aa11ac3a282738862062c13882730cfe1062250c1d3054e152c26e84a0893f144c0ff849f0ada12f4474895511a915b63e189550f9d127e29a8513096a130c6a687890f8a16b43e8427384e609c421b841884e7353421b827288d723a425e87ce83ab074c1fd81d509d2074c24f41d583a60e9c64582a70a96146427c84d51aaa07fc235827103aa13ba1d3c3a703a60fee3268122854f0a9c1fd43a783a60e9c274849e89ef153c46444a98942106413887830dc112866a68c3304e5127e24f8d4d054e22f4139449f87f6106445e827184e21faa24ec46b113612f43d3446b896a190220cc7e3097a241a209c42707b2039a1fdc7f9097a245a1d3c1d309f2135449f83a707f610bc44843fb885e35321d3c6a516fe13ba153c4b509861ff2139c535096a1f32138c4bd121d04ce17781330491048e37381230dce1f743ed41f391ea1efa0e9c1d304e207ca124ccc304e507ce12481f3053b10f422b41f3849207cc17a864d11e6116c200864483e7074c1248c1303e6115c21d86b483e7074c12481f3054e10ec14e424983a609c40e98be3049202940f983a705de03ec04b813302c50e9e12480b703e60a9e58d83b101cf21fc073842a84930a9c0e981f30a6a108460983a705a203ec2988c13053a0fac357843f067e09221d3cd130ad90cbe13f8500854f07cc2988c13054e10fc278836b07b212a421582d107f50a9e0e981f3053b14c46098777084a109c0838b211a260b4460684a91b5613dc153829c84e309c4197436985ea16f2197c285060e2ecc4b08d1e827b2ecc68f813f059204f218ac315098626fc3d74315937e228209ecbb3027a1b22153c2a70f950a766478dd5065e0a743e541f383e60fc2172c2ed12790a2620487e284e30c1c2de424989e212a2111c4c709821e9a0f9c1d317c607cc479853107da100412484350d1208bc2748cd709fe12b425484f904fe09dc23582230f0a336c692816510fd092622b82378a6a10820f9c3f103a62f8c1f684190802304c1a783570d1e14c446e85110b760d2409f883503e607fe3c184c311b507ce49f89bf0fe21b8417241d58826101439584c30de1074e0ff8c1303aa13c40e981f3030a075429a81ff03a6304c27881f30c9a060c21a86a509d20b1429882af1b8a0acc13883a7080214ec11786590de61fc430f8dcf0ece304c47e88dd069e31741d441f38a6217a421f41d383aa) (ReplayFast.packedGroup 6 0x14dc32885df1a0e06a400e41f9821225220d4c4e31b7614d416181a9062a0f0c1e341a99b4a14d4161879f0e12215440383c303fa36d44338063133d007629a800900020b0c2718dbb1a0e0074648851f0a6e193c2eb86570c6e170432885df05320f3c235826b178606a442b885f00c607e2235c46b0dfe207c295882c88d7118c0e687030936206c1af881c879f00242718dbb0002341c64882990a3e14dc32885df062b1e345e1879c8533000428f85370c9e175c32885df0f3e1c2442a831510de0a0c14c401d9922138c27c850112b633045f0801d01a628821e1cda50002374c5ba85d30d9a204217ec2f1146606e214bcc91041a00745e381da83730f1c360835511ad00762388377175231ec5978b57185e26bc0dc8ba48013147c00085130a6e194400e83cf003a0a5c000851f0a6e196c2f9864f0bae1e9c44382fd0012203c1e18c2085ab07b4136401d80020a5c16a851f0a6e19443138d6d06962c442358d31056e127400e849f8dd606dc37c401d830e007224ec80b17ba1e8a00ecd37003911ae28f85370ca2193c2eb85130553268c15442d58002147c29b8651052e193c2eb85df1a0e04c416a81a90a5620145ee879c852f000428f85370ca2189c2358d3110d21c2442a829710e911ce2a689ba88d721b458884198f3e06dc403441383fa13ac6b042b3856622621e7c9a30ebd0dae66e86208337307c0cd435789b625ca17ec7110a56217216ac13106290aa63ad87570dca14ac3aa412382461fda067c0cf145908b6281822c832703340c9405988da016212ec2d504b90416154810485ef15344ea427585762ba212ac5150a0d093e1d78c148083010452e424184aa27a211cc383139d08b62a88bcc843f099c64b40cb819625ea0f2c16f148d074e04186a8832705bc0c941d195ee1a7a0d5cc5b0d8d06a637c8bc30e0d066e4fc875c826734f40b840e781ce0ec405b8d130825030e0888ac080ab0294099400798b60fb2000c0011a0e074a000c00703a613940008c1300aa1b046e58355008a00540618c950752059e5908cb10849030e1aa8dcb09fe36045f5841880ab074c5f1800709ca11cc5a3826704460bf417b849e808b0d5463d400783a62f8c27280011b3e122c0088535057e001c17881d109e6015417b8311008901560e984e51b76001a022ccd9008900262728dba800f074c5f1853500220afc27280011b3e122c23982f70622002400384f3008a08a42ac4045971613941068c8f16f606a402280cf16920664120846a800f2e2c5f18377182613fc2778b9104ea09f46338c2906d60f3c05d8a0d1692059c0618007134a0ef41da83a116422eb2004c01103a62f8c239831109ca00046cf82f70a6a0afc592819b191e08b45068b8b0186087c5b9805509e218740b3848b03562d240f28009076a0f2c5c48b21170d06ae008805509e612920cdcd0503a5015600881d317c611cc18884e50002367c17b8535057e2c9427f83570022074c5f18473062214d415f84e50002367c17b8b8b17220f3c27f827d0916304c11c81ab012a114c5a48a0d02ce093c0f2819b00f6030c02a435784ea2e4459284e51b3e005c1ab8c6317122c8425644739a62074a1abc01706ae082c6318b8516e62d2423984cd03ca1fd2235c1e90ba110a607e802b069e0fc217ec4dd09b21fd425e8912846b0bf43cd41a98352075c0d0823483a32fb40e941ab89fe304c0e9845304ea122c5f1820d002206a40eb81ab005206643a183b105ee0c445c58b8917222dcc1e781d0808b097c02242398172139427888ff09fe335c0eb890b0471054e0a98428862b05c4434885910162f0c42342f3896a1caa0ffc5a30eea27cc56441d38002074c0ff84e318260a9e6ee835508d6235c355422389f212ec62441ff85e612720e9c00103a628ac18a41d38002088c250840103fe0bcc67481d2844707fc17982a683ff0bcc00081ff0802088c250cddd06aa2b1c234864718f5088e2a58835095107fe0ff800106aa31ec6ee846909c611ac0df41ff85e607fc00888c5044507ce275817083a7128441f8011118a2cdc0f987ff03a5088e4df8223097a13040f984e10f2d130626c874885e700043268b7f098235540008dd3106a24fc17985c50a7610bc3f8453b8b7a147c45a853a8b8b18fc261879c8b7b004421787b48b7707a43d544ef89fe30a42564319814e029405483190d690bde00888a30b76130c37984ef05ee1eea2ddc0110e52130c45144ef8f8e130c46c44c18002374c18ac3150982130c66a44c788661da2260c4330e710c5641a831487870bf445042f3802226fc277851f05e50c5618a83c309861c44206888687871bac20687a285e71eec26188c28447138426c883a8003000437d42198b9a08620f9c5130a76268c328400185e6088c2738cf505e6088c232892d09ce2f1c6da853500220f0c15f81f30f660c444d2820d091615642e2822916920c2c0008b7a878716f4179c1f304460b2c2718535078e0f0c26084f909d20bcc263877313ae10d428082671b32220a263c93b0a26176c5e988671566220a260c01110890f0e1118c9109c614d41c2c3c71ae613e4278821d19ce21fa165c4e109b2209a144c4f109fd088e41281f3898e004429a822309ca34c40f98a5f058229dc27c84e9070a0fa41238311171a1ca43d741f38446))))) (q (q (q (ReplayFast.packedGroup 6 0x9e2020c34f0081074669f81d0851b298c63041c3925610fa0d4c2c1003501565f1832d035201540e183cf00221ebc4c0828d113210bc116c22d092e3182146c1c3035201540088719051a18ac32b82cf0c9a220a167c41514d50a363d7898100222c440b841c383520154167828d09be004462c86510a96144c0e18590851b01540d4801118b2194431383290c9a0a343d04329859e070e00881c2859f004462c85eb0a96144c26e82cf14822032167c01118b21944313864d10120a3656e8170838731643288627129a05c202ac32d114206a4196828d101e070c270801106a21af462c86510bbe25bc02a885d11de0bbc35a868702e20ca417a829b03fa0954167812918890a360d48011065a20d4146864d06a10a36008828c86a311cc448428d865a316432b86370a32226c43d81710ab6221a0e1c80f002214642a584e119aa31820d4c00103860cb428981a909de16720d4c32d03860a340d48817136215520d4c32d03860a3428c8555065a070c14684dd0a32152c0d4880c851b228428c854b051a13840d48890851b20cc21788351485070e0e1832d0f5e14d4160828d06a1070e0e185350b0a26041608b2e8b0b070c19688a0838714d40e182c1051b116c58984010b3d070e0e18519065a155414641c38a6a161432681c305822c4c2cfc2f50c891616196880f09ba16122cec7af0a963164328859187fa1e922aac81902e10d462778c590ca2152c2aa878d06a21ce22c2ca4308661d3a146c28d1ae2155666a8a4288a735dc005432d9922021a16fc28511c60b7a111c4e3044506b62298d0a810f021c1968da90a1614d41a4817b0359122609f8280835b0b140d643fb85963182196c045065a14d41e3424985de0922196cc9106590c0e14282e7060e347c1648302865b342c2718495010e342c1968489065a138c6b9828119be0fea196c32d1a1112261988557091114ee20783f0850f0a1c5fa452b8a6222ba27ec4fd087d0fee1fd848288e710bc5214087810e14d402283c6810f011404342cd88e605c2043c08701ef2f8c0044087810e14ac6348c9100020b3428d8cdd01ed14ae289808718d2000429e865119ba0f0e49d862081ef24ec6304087808a002404382ed131d021e07b85b1192203dc04385350b7e0b040f8408781ee002400084e3010e1e3439c808d1996285a07bcc910012000429a82c10786356407b8a16878714d4160852907860fc424281db18020f0435987a10f1a1ea439c87a3011a0d7c50845299b5e131e6b783f0881f2c6c07342cd90fa103c449428d98b2193c28c854b051a20d4630428d851a0b3426344ef89ba13ba283c4070b2113be2708792899f07c46038700899b19346b744c18e9602343cc4217842e172c61044bd8e4a2c4225dc5bf14b1061e2728186896b06dc20444ad811a20ba254cadf150e04544c844a5816e050224ccdb912050a2e1458c8c84cb099424c44a18a2a183a24ecd93158901a6018806886070c0c16f43cf89ba0f3a24ccacd1b7e109a24bc5050811123622f849888d713742aa43cf89c220e21c8c391079e254a227c42314f9103622f84971a2e11da204c51515f90e5e4d78afb022a2a92061ca69018627320ffc1ff1271078e4b381e30db50e4e586838316150e46473811b0b090b0e1c982c3073a0e441cb89b486af0d5c4b44393858610241c9838b139110264dc839917750ffe55d8aaf12c90b0e16183ff071a0e3c4e643ff938a0e545e443cf938e25a21e1c4e308d2121a0ffc9d103c607fa1abcabd071e2ac21a8c433089d0c0e0bd82ae85530c0c4ca40b181621c74154431f863e123c2488b9e863f2d342468b58862b2d8c5af837916d10c0e5a6838316a10b0e5de8bb9073626da13bc2770656081450c4299899e2c420cac0c50329013e027859c81ef03dc57d4297852e0a641cd838d134d0a664d7838f172d08be117829885530aa420884030e5d0aa639a840b12090a664d78ba507062e720cec1b703390a5e5d289ab072a2e52146c4330edd0a0609283410855095669583030d5d08ee29c86510bd6189c12a421d88c613ac29441a9885e31820c3ca2908a608ec05d41519b9e22740a841278a9a0d5a092cbf9084d00260b88009024a1c12004c009024a10344234125824a049c004840119fa061a092c12700120004388851f0249049e00484150a6a1b5c0048127080233f2093c009082a14d436b800100121004093840d0352147c29c864f17a61a0c21a869d1212147c61341a98012103443441878e160536204870c824f2dfc00441258802309a004c17100121c1400081250012049c0a681870a7a196c2f9880304d60a343a94187800214f4328851313461cea0a6c127001200040a684e31b76210c29e865b0be61e6c401884104d631ac429414d8a7a1944313879b07fe2c4442541278012341c000853d0ca2144c4d18752824b0024421401d8b9235bc0b24009803a002400081a9043a0494000851f0a6e1944093865b0be6144c4d1874f04d60c7c3b341278e721bac0c38acf0f5d049610e879f100e219c26d870900c61d5c28f85370cb2167c2a6886901fe0494093814d13750876271851f0a6e193c2eb86510a2633d415441a98012138c29a82c3000214045d28c4f0352369c140821d01a62e8c1da8a168353138c2808351052d0076004851f0002) (q (ReplayFast.packedGroup 6 0x2c30280698aea1062032c07b00ae2d441e68565017a091406786030bea05cc0bb83d28053014c5a68b5500522d545a7808115c2034c5a1805716a2159403282cf1681019606980d116a2029c0328069044a33ba034c9950d6601a458a40658af6182c032402996a20f342b280bd00520f92032c56516a20f3405e83e480532b84068899500ae2d441e68565017a181430185d50b06034c5a180d1132a2d440548245047e2d645a083b10d1a00a419c822704be19242458c0480a72d540298065169e0d1404e8a0301a6079a04ecb5500a601945a78345013a265406a81e78a562d0a04ec09d0aca02f457081e7149e046c0a58cad060914ae122852a83cf2d441e68565017a331c0308565014a079c182406596a20f341d186050aea01945a180d3076a280a0f3c665199101962b28b5104862d240328a0307662d2c0f38a371329079e0f3872680cb099c2b280d1132a2b845ab830b064e01946648caf149d0e8e2b28b51076a280c06982011685014e5a88b55079a014c50180d101a62d0c1d1899500a22b845a883cd0aca02f4301858383ca05cc2c18cc883cb014430286030aea07940018066874715941008b5080a72d445aa83cd017a02a403d83a31512014c0bb858f0c2e0ef45a5843907ea177e6728b5287470e8c57045db82e6160e0bd8ad0874701ec5a88b550b0607941d18595876a2d3a1d1c051132a2fc41eb83a308b217145ab854700221b7a2c1c56516a202f40548571077a0ed45a58b4f19ca2fc45a983a1132a00b450f456596a202a41bb856516a60e2c1bf8b4b194e2d322b2cb51015215945ab838d19ca2d2a2b2cb51169a0e045ab4539828e108c568452b85ae2d62239c99515c202941ff445d9992046c6448a4e88330c141ffccc90236199452743d395a205ec544439795c22654664811b187e293a1c9c9e719d50d5e30184b0859f08fc167411f85f6047a165c2cb18bd0ba601783de85c710dc57888608293052406e807d00ae0f4c122856485a30a4407f82d085ab0ddc1b98c2506e2009c08483fe85a30ddc1688373184a0dc4013810906ad0b4655c8c5b0e362c2c532811b1385005e00b8ccc856301fc65f418183020ac41c4838112fd0ac6583839b12f90aae3d685951029098e5eb84650a5a1a5c33e80b904c60db454f426d8d8a326a123c1b500a908ee14282e8841f000452141ed800227fa0f5c51510f5071629c8c590a3624020decdc710cd06ee0de81bb0055061e15e852f058906061c9898482bb08bc4404159934a2d240f58b8e81f3138c27c8d7b07b6282c53d405d8a222fcc07786b0808303140354031839a2112011c0010bae14c46838023006205c44cd89d2806311c40e080550a6a0b1459740238bae050c29a802305e20bac177815902ba0b1423881c1165e285c57d8419093e03040c68971099a0e5c295866503020172011c0f901f6175c23885350046061c11d82c50062192c5b885d70082222c15840418b8605c2018c53508e2175c011823b058a03ec07c818707d213cc3258cd913b607140208b2f16ea2df45d489af041e08fc0f68031048e09b2020c0fb17d601d40508040847703e422e420b9a0e0702011c0f901f6175c011864b14660b440158c3908e2175c011853504160b1407d80f904aa192c6b78471038a2cbc2c182ab1a0e0e5c24f420b84760152011c5d701f603e40c384710a6a1174011418785c611ca011c2c509e213cc23885db005209ec1058023014a34440c38cd916ea2cbc5be8b8f0832274c10782fb1009008e01184f109e603ec5f58cd90bbe2e6c1bb89af172e2dd45978b7d006608fc10782d48bbf02ec2ac8bfb02fe115a2edca3301f60b44357445d80aa27ac22e45d783520022282c5050f410a8615083a88ba3000428c8c6086df0dbc27c45cb8066019c4b680c515c91716084810b002a02945f545bf92a2261c2df8763023a255a2dfc9871282251210bc2171536277c1de8a98842f045c57989f5077a2bba08fc26b042d030e0618113023e25a2088ca4512fe0444539437386e60dc4054860c8b7b13bc1b8405d965e285c5ba8ad300ba2e3a2d4c3f1074a0fb2259c3e109650c4e00883128b470d7c0468a1a8b3f0f5c212459d89d622622c8c3e3092d0f061e08c250901161640084b9123d075628a81d48ad31fbc218874a8a0b06dc40445038a962cca277cb1b0ce509d6142830704ea2eca25ac557066d126620d8c1a855f30ec61882af04ca20f224bc54b0cd111d624c891e88e70a1412a42b19ad627b4158427184e20faa236cc4306611176311827b80522a5a0d4c535082a09ec0d4822c882b11c41e7c1c100a90d4626f84b4851b346449486248477322c0e0422d800208ec21984dd01e606d4116423b8ece146426e80f3036a000409940f381e60cb466a832d01e60f3c00882a3148622820a8c4d702e103ce1e78415050a054421984dd00221d9c66e8c590ca2189c11d80f308ea0d4422e8d2884770d2c1a68d4f0eb105461e7801100aa1374521876710ea08ec1a5834d11060a34281853907d60fc432886591a9e100407885a90c3e054444c4415879e00440b884dd082a11b42198767081e266a236c54f14860a3220ac755151e21921e7c055001108ee289823b0a0a140c4fb435188661d82143c46d050d0ca62918568859f033451842798a46) (ReplayFast.packedGroup 6 0x1965f8806480bb1cb4020c2f30e5d007e00f8ae080670e6c5ab401f8006007c4ca80331512043c3358a4e8067007c4ca8033149e047401ecb53006f30bc5a58b51077a31045014033803e2654001806e805b2d3c014c3b316a1007e030812116a605dc08d8a4f1992039400f88b907d22d2c07e80430291007e03083fe8007007c213802902862d4400f8b55079a000c05280ef018e05045a482db050a05e45a0802d14060344069899516862b8404f8449063a16d41cb8194805b000c0148143018e2d2407780a502820b6c5a0801f16aa05e45a883cd017a00b45a180d515c226540288069119500b60018029028603bc052814105b62d0403f80c71692093400f8b5502f2099c016899515c2052c01e8a4e805b2d4400f8b55079a000c287850d0aca01840168589076a1acc5a783bd00ba2d2a014cae10052280c5a8801f16aa0f3400180bd089205bc0198b49020a2a241de8b4b006e10e430986170b3616dc63e8191149e332408b817316a500de00f8b5501520fe41fa85df169900ce00f8b5502de2d442248003017a0294019819103260c745a180d5199203b40834033803e2d545a8856508a500a65a8801f16aa0f3400180bd01a2034c4ca8b4315c20144014810516920c7412181930bb616ba014cb51003e2d54570844901a202f45448cc9196e16cc2ba8028803f000c2b28b5115c2022400f8b4b0082265423985cb006615c42d0808f15a200dc1de8de1010a280a01bc07b14062b840478ad1028a293c021800301d200dc07e408f803e2d2c5a8842300c901ee00f8b4b15c22d4429c8064807b00f40594037803e2d2c5a8803700f62b440a1801f1696000c57080890aca2d444ca84730b9600cc1de85711bc2280c2d0808581a62d0c18e8b49020a01f609680e3151101ee00f8b4b00062b84044850f0a1a15945a880bd014e01044ca847300a2172c1de85751406034c0488b43032e108c5a08b4f079217e2020c01f04022d2a01bc0d1077a280a00fc00315c202242b28b51017a01f44ca80d501a22d0c501807b003e2d4c34483a5169a015c1e5803701b205cc527815f006a0104047857d03ce17d45a48245010a2d620b9c3a51add0366570807d132a0344501801f16a600dc1d286890006143c286856516ae12bc3bd8d81063d00de0a583e9149d007e03e899501a2280c5708b51003e14e42ca401f80fa26540688a0316a2007c0b98036803f2d4400f8ae100060224226807d132a034450180d5168615fc06c8173876a0d045a7408982da05ac5a48105151100de0688a03000614340508037006a2c5452780e90ced007e57080030a1e14340528117003e2a2203ecae1000614345a8806108e605cc544816b00fa2d4c2268545005215dc2bd85b50c161ab40a1818f169e14e450180d301120c2c0d280f30ded063e5a883c9074502260018565011203a40778a4f025f164c568407d95c205cc544816b00c211cc028800316a202f43448b4d079604bc0698b43035215d42fc8b41035e063c040807d169e2b440778088831f000c0308ae10d122d3409780d3168601440b98a8902d62d441e580bd08e606a42ba85f91682063c12e8b4883530184014418f80c22b843448b4d025e034c5a18b51079611cc02880cb0ae200a20b9c00301da321206cc003014e0284106821504222c545a081a5009a18bc10140418006143c28680a7041a0844020406587662d3a020c197168100a64ca8565060a010450180d30615000e5a88173169a0f2c0c78a0300ca2d4c06c899515c2034c5a180290aca02a40d48a2f0006073c5a4845b14fd073e02880cb06ad06a65a88173169a0f2c0328b5301b22654570857b0c1612c20b9c173169601945a980d9132a063c5018ae10242034c5a180290aca0cfc658848b16ae0c2c19385790ace18e40e784c909962d2400881a9175d05ce03280d9031e280c5a8834b02e60ecc5a783ad17e1063e57080d9132a00b40328b53005215945a8844d145e04840a3c5770b6a063a06ccb5101a2280c04e80d9146e2d3206cc0d114062b840328b5300522d441da8b4f08462b440a38169044a04b406c80e3190a2a22112c5a70c1621c2100c0d10293014c501406596a208045018065013b0ef45a54065844a2b8406a8b430402280c5a88065169a00a405e83b5169e108c56883e902d2293c0a4809d16b108961008065169a00a4570812f940626545a8856500d2035c0bb85a50b66099c1828571025e063e30c83b515a2108c5a7412f80f62d441e58057017a24cc22583b5077e2d3c2118ad1028e05a40c7812f0bea0be44aa42018052159406880d3132a2d0c0bb8201064e2d5a100cb51005201945a680d115c2034c5a183cb0aca02f405485790af6159c30583e508820c2c0e78a7f1691079e17a831d01960cd4365417795c211744ca417381a226540198b4d06760d2c0698b4316a20f2c2b28933126a2d5c1d4830b19c208e42bd84ff0c1613a410083bb074e1f82032c0290aca2d443448b4b16ae019450180d101a626541858b4319c215e41d98639169e0f5c24580010995019601486891696014e1de8b5080532d445aa802908922b82014cb5500a62d340148065140502761de809c80cb01945a883b5077a2d3c04ecb4b06820b5a034c0610aca0294034406596b201945a180d5132a2b842b28b51014a))) (q (ReplayFast.packedGroup 6 0x140b78b51006603342248a03005a2d2c6718143032216cc0058033140600b45a5800319c6011c04b82f1001a0cfc4c7835c801700340198a03169a002c2e482a88017002c5a7833d0aea17545a880cd0082293c00f80af001e1ec44ca400d96a2002c5a7806700522d341bb8033140600145a8844902de01045278003073e0e845a9899500a60032014c3770066280c0028b5102de002c5a7801f00060cf40168b4b00522d4c1f980af0bf616d4029823280530ddc0198a03000a2d4422480cd02de007c00183a500ba16cc0298190801f00141f9803c801b00bc5178c550d5900160058b4f000a0f245a84005801e2d54014806516b200d45a4816d001e2d4c5aa800b169e02040208a4f000600344ca802f018a28bc0288577049a16d40028043089a2d42006c041149e2d540328b59000600d45a4803700ae00ec126800502fe2b440a280dd03062a240b6800f16a6007c5a8844d007200345a5808f1699015e5aa800b169e015c5a68b51011e019e1d98b4a80772d540328b5907c200d45a4816d001e2d4c0058b4f0102010452780030b1a159c0198a03010600ec0338143028a024c568820d02fe02ec12c826f1685019e0b6800b169e02042fa85af003e08cc5a8406580ca00cc501405180a2019a032c00f16aa0194014c02916a1019601a8b4904a205b40078b5300162d3c0408041149e01944ca8051005e0314033cc2d145d01960168b4b006a2d24128800f16a62d540478b4d00ae2d440b6800b169e020400f8003019a113462380538286338a01bc0cd16a100d60078b530082293c00f8b51089a00d41748994806b003c5a98b5100062d540198a030106107c5ac8029089a00d45a6800b169e0cf45ab8d270baa181443840358006020c20f8b59030a002c5a783dd006a02ec11e82571686033c30483b30c2a2d2c276833f074232ca014cb5306ee0e2c1bf8b4b19562d32007cb55005200dc007803300a60aa201ac00b000616040c285171aad003e00f8041149e2d540348995005e031403385710b4216642ba803500162d3c0148b4d07a2015c04080331406011c0078a8901b605ac08085f500ca05fc0c28ad116920bfc095400f96aa00d40198a03008e020c01b887700522d340058b4f07a20cf400f8041149e01a44ca802f018a019c2b885f706c6149c2ba8057080202040018933126a060c0328169011205b45688b4901d6043420f82ad16b20d0c249802b0332003c06f80e10a120f9a032c08300162d3c1e880570102000c2fa823d00ca02ec5a183e116b20ac46a28b4080d300d401b800300f1014e2e48a02806f00d41bb800b169e00a45a6833d07a2015c0408041149e007c00183a516a226545ab80cd005e019c609805d0ae216942fb859906c60c7c20f8b4902da032c4658b41000a05fc0c18ad1151203740a2812b0bca17740804035969600b6005802c8053002c5a7868900522d2a005c041149e2b8401a800b140500d601b89951052129c01a804108462e0a01bcb5100d200d45708041149e108c097403595c22d4406680351696007c5aa816f089200dc0c88143094e26541c7806a806f007c01a8b4b0b6615d44b68995006e014a034c03516960ddc1bc8bf1169900d60208a4f00d200d450140698082293c00f8003008e02540a18069132a00bc037837716a203240338573186a03d406d80dd07a501be0238003012a336c476859680d3011c001807100a701041f6403580162b82019c041149e002e0a58b51013a2d442ca80330b72002c5a98b5115c2113403e899507422fc2019c00b16a201045278035076a2d3c1a08d2516a22d341e58b53003e000c5aa844707be28ec4ca400b96a202740058003074a01e2005cb510082293c00f899500660c142b8857b076a16843058b4f00162d542118ad10fe62b82005c00b15c100ce5a880331329012e6858be71b51010e0208a4f003e060c0bf8a8915c22b440a28cb68083010403d83ea80832d440218b4d00f62d4c1bf83cb0096110400f807f10ee105c5f483550c222d5c2fb804106c9010e5a8804314060ed40344043800632ec0298a030006010c05140538096050c2208053169601bc4ca8ae116a2021403ec0bf003e0c1403e857716aa16d4152408588b6115c34482a880df2b845a8804b00a62d2c042800302e62d4c0a18441003e11640478b4d06fe0f2c006806f151100360b58cb707ee00342d7408f874232aa042c0c115c100362fb859906c20034081407d803e051c182406b801605bc066801f0c0a181c0f285750b6a0c140358309032a280c1348b15189a2d0a032c0031472090c5ac841f169101764ca801f0aea0c140358a03061608ac0f8404b803e2d4403d8b5300ba012c38f807d169a019419f8b5100f62d4c02e844719522d52032cb5100ba01f45a680651695012e001838b07322d2c4ca804b00e501f603d8b5316a20dfc02e807f10ed017603d8b5316a2007c1f58355010a0e84047805d00fa1ccc39a8023045901765ab8b53003e3234145805d016e2d5433283f51511023e2a3828b0b3d02165ab807b16a6007c5a6807f0a920004397407f87e60fdc5aa8c89151101f62268ae080f72d441f48b4b00060ef4501804319762b840a1815715a201ec5f5899480f705a4066801f12da15c42bb85a10b6a06442248b55191201f2034cb21169d) (q (ReplayFast.packedGroup 6 0x2db454881170e7902be07f835f08160b5455a8c5b14c102b61d8887e807f310401f82e4814b13bc1b640a38ef22dfa04fc21715ea2a740878a56813b100c24b409782e20004588409598562faa029c4db00a50176232805c812700843d340918f3e1e9c3d482bb096e0d7c168879a80a3146c028408f80c2078a044c54b074d021605083188107174c0ef88128103007c5f1886b01021d740b884d9003e139444c854d110a00140cd85230ab234c442d82b30a7625d45da828109d224c411084fa8103341c00f407d804603ca03dc2f5047501be26c862080bb14b42b68484803f05c403d889300ba216c00f87a5101a07f403788970a5a150c26d82bb10d601f44488c91036a047c44c407d901a1e9403788970a5a150c15d886b04d606742628080803f01ec44987a500de225c4248ca3110a007c43c8005112225c40e08063098a03fc4c885c5150d017603d889300fa224452f806f112e138c232805d0d7632442968ce717ae0c3a03ecd5500f6224c406875d011a11c403788970f4a199c0e0807d0103328c43c407d869a13145008d59166901ee2458171101a1e940418879097e01ec271807d10b607f46e5836f110a0d7c5bc81b1041101f627187a510f212fc6aa808080f71e940418879097e05c4448897100f601f2041c7a502e2020c448897100f612e403ecb0100fa216a041c06f13e2225a040c879101a1d74046848b110a0f041af8a1d18963564027407b901a07f423887a512e212e42ce84bc80e312e43218d17043901be038880d0a6a138403d88930d7601fc037889080ff138c15383c680f701ec3d2880d1122226428c855480f701ec52f407d9aaa337203dc53500e20d541e34071901a05c426d88990a9633742e8406f92e219ba02ac29f05bd01362568780806b1184250402983aa1942002c719005200d438b80050e2200846e9825b16fe1c4c000807a806b27c420e87110c9a015403840298e161c64014870f00421c4403780050e261c5c290845f02ea12dc312870d009a18c41af849909361c140e686ea80531c2c38c842f07c600a438884e3170200d41e38dbb0e1a1c1c13c82fb060201f438440358e1600a438883e3085e01fc38b870d006a0b8c0f9871280ff1b9429a81710e2e1c2c0a680050e2200843878513000235a43288659024e187c37c823717c61c2203ec9cb0e0901ee0f982d280e31c34291825b0e1e10bc26e865c80ab001438b85410a5e1c14238830100aa1c1a014c42f08e2152c014806f8e22137400287170a2a14b465084010836308c386870f0e1610bc2c8404d809a300c0c38be8809b19b438987110e321c34291870b02ea12dc31286310ab605c201ac02108ca1c2c296870d0e1e10bc5c083e31b52297c271804d0ada1c644f382e3037e13a44c7822909f5001629a800502e2118426b8719048e07b2014ca710e25001638b8029000a1c4a014c17108c2135c38b85d700de1c245b386510c9e18f45e98719006a13ac014406f8e321c5c5b386510c7a05c423084d70002146c5ef81b5006a13ac1ea84d0806b1c5c28c80350df1015602a87130e2219340b884eb0e1a152c26e8515074e1c3a02ac6eb0e22015426184c50e2e328c385405580de1c2c02a807b0e2e14b403883e30d321c3a03dc711069a146401b40718e221c2c1a68681000a1c5c2968543057a0a145dd89430f0a092c59d8d31007501be037805597c600ec02a406f800a1c5c29680331b21015638884dd0e32015413a87050dd605c458886250c62087438987190e2205c4588862b09ba1454336870f085e1a1202ac71700aa14640da813280d7305c19940218c9a138c6e584e300d6109421d836d00de10f46098021189e1404624898b0cda0b040ae406b89c62a8c035406f80de088c27189770ab101be271822319221bb46284021804214d432683c680d7349422b402189c61564196802109020d24035806f1ae6339c227845680df0cb42718559004212041a4806b08ce297c5e2842508763122035c4e3090211a4285850f14be0bb4698822903b2002466f84fb04ca0ae2010c32d09c6156401080698452342a010c32d009a14d427181bf19ce00840d084f91a16115c14e8317190a10ec1928d8100120b14157406792fa0196087895e80bb368c241405989b6083a02bc17109d622b2029c1fd023d014629085271219010e2338486808322943f3835f0fbd00f60d189ee8077127c3884007800e279201cc0b7015202e40568230806f05c40008c7e806b05c440c86ea806714bc6114005801200040b885350e120b140198c91165e1c4424f84d708c2139438c8c590ca2193c32d863d17a617cc01484e9000a1c1c5d58c6a800b002438481710066324438880010a6a0b14597849f09ae118438c8c590ca218f43278bd3005213a402c803505ea2d1421a83231746170c002824f15a500d6298867a8053157c01484d105ea1c1c0fd823a806705c40da80330e22135c23081ed0e3100ce29a8001058a1bac00485310e121c6462c86570c9e17045e9803309d2157c01482f50cf61c1a019c465036a14c425581cb179607d2017c47d07e100b62968d9080530bec189401f8a5a3244131854109c6324452f846506b20e7c32084ae801f1e8c0db880a801b2a044c6811515b1002e45285ff0e622e3a002c2d91ad5000e570801f0006) (ReplayFast.packedGroup 6 0x14c44140c98aae342203ec171018e135400180c9058e015c5f1887b0a0a1e8423088831012211403e852511820a0c2f085e30c5217642e684770b760a52062c55709720312064c003000e100402b887b10ae0a4c06580c91105032e20d800281932f8c26a88770006001c00880050006015c0f580070802007c3ac81890a05031e4e58002818b342443d40118006106c39040039102000c43d80110bad01be05181308007008422888810006144c49d806f05960252037c881000224ec422851f07f5000e44080c510f6144c49d8003012a01bc32840c59102175c04a865108e2144c49d87bd08a21882061cb230b62264205ec513078502be0a88620815b15bc03584f68143281c0578a3f141101e6056822e80d32f5c67380a1094a049202bc9f1000a02f42718079139616b400380570a86142c6d4848119ce01a205ec07909c6332c6854065800a01943d04079817a342c02b84e300f209044f384051aca32441ac81be80f302f402b84e300f210146b28465018902f601680799a16015c6d6406987d207e202fc0071165015e6848069084a015c23284e7193e313c1ed84f480af139c241895d131d00ee3008be30042144c00480950ca217ac01d80570eda24fc2b140578a9e0daa01dc0210002154405180c2801718045f1802100ae000c273827280072f1c27380030726318c27f4003819a2f8c30082bf0012031c27383110bfe304c0dc800b1b9606ec001847b01f210b409d81ac800711945f182bf171e008405e800300f226940ac839d073615a43f787d30076017a001c2bf171e000c13e80cb16f5002e188800b0a660d1c06440cd97c6180415f8009178e324449681db08ce032600188a5062217fc0058b8f06ea0322065c1e90f5903262478b90818f3424034c4e700d200845f18c91189202dc01c84fc8187030c0b840c588f614b46508ce5095d030e66e84d91375015e4528057115901be037817080af1484040876510e6218c02b88b0817b238447c877d120621dc0c5867880f3162c03c848480870d4c021406580b60e440c0839b070201944a540b9838203ca03ec8830602215a008c09700fa00440e2864f17a6194431e888302e221f426b855d177e10d41d78424812f06d404b8651012902ce17386ed05b902be503821f04262c7a056cba50b92285c6d786fc81432f5c67380ac813f1d940468814812b004404a40978c4e025a04ac0a30a79024628a846a811f106c0034083885e0202038c445088625aa035c001010210bc5bf84df05990186186833480b71274088403f9292001201dc7d30e96062c3f7403188be12e41a8400f98f20cda003c3eb0076003c1778c1b0a821434285852d0ab20fb43bf8007188236bc51d85c7069e028452c882b01721a4404a82d90365001e2a0852d006202f40034031801e1504296845b0756225404140079836001c007803b0a82142c2968da905de06ac4a1800503b6016c030803110f900ee00782ef00760fac23f85588077082c007401792e200ec0c482b6801f003c14083ea801f1dfc56d83ec800f003c0028007080e0204205864d0f41001e059801705da027c01f806b013e00140078c1b000e01c200bcc1b0f36306c007803f013e005c0478005000f03fc5138a750b7e052c6208006811f04240cf8d5907dd005e18d8c1b0a92003c002809f18b600fc00b8b1b015e01c404787a119420242047cca30f52316c00280ff002e328c0ed8a8d163603c40478491091e2ad41ba8ac2815f03c465089f10f420dc40e980af0f1e168c3dc40af81fe02bc3ca89e4816700fc58d85fd07d61224073409f807e1ce2035cc1b021201ac0cf403f9b4200fa047cac118b629a201fc03f01f60fb201fcc1b0a92003c65080b905de28cc002831b1a0e07042a0850d0a1602443d08271016600fc0d9407198361e6a01fc1c904a62962007c7a3194201c460d809f001e19542f88109007e16fc002403f807e0702007c00f111101860478999022e2562007cc1b00e2018400b81db0186027c00280c7108e073438a800e811f023c08c812114d9003e443800f018a1b4458c4061983601c4061809f000a031c2df80610e2a0312063c10d18b604242e2802503b607fc3ad409f93e2027a062c8471112202c6a18886818701c4061804719c6260c6c540c398820eb404f406b821201ac00a89828183077c2f382611431027e0028877111212fc60d8063013e211c0e680c11b5e01dc1b985c5014e077418a811d022629b2060c0f1183603040ed80250212030a060c999023a25e204fc87700c6222425f80711836030404f80c5002e076c4ce81cd108d031603184bf12a5027e43b85b11b5e172403b8d6f1b6a171405381dd013e03140e681e1117e104452640c594a629541c58a50818321dc0318c1b1112211c0e68be3101607dc010888680e301c46508888817f11fc0e040bd870e309416140b984c212ea054c0a7015209fc59840b39b1e3552041cc1b010a059c00c836717d63232038c48b1836211c44780b312b6020c271880b110e01c40b840b38a92306c42381cd000a0bbc0598c5701722db4548811715d502e625c8d09110d02ce4478c1b108e0734059885906022d6c25f84b910ee33f444340b38a82142c2868c1b108e073435b800514321afc0868135016612fc25c8877110e29ec0d8856a8167)))) (q (q (ReplayFast.packedGroup 6 0x4fc09240d5816a3072007c00f03dd030e0db8034817b002c6aa407f80fe03ac07b89aa80ff04044d7403582e2025401a40299ae602ba00fc0c717ed006e0058d550002002c3bc8130801b006c14e800c803702f45d981390075003605e8005005a0b0401081c1018e292c61f8a81003e04e400d800d01aa01fa00fc005003e03fc01440bd82e202f45d98129005a008400080c7018603e423c40c38286037431685ab013e055205ec143013e01ec22b8dd702860014160808d01fe026c4f040bb81862cec0798b38805b115c0788005005a370432685c905de05840bd805b07e232ac023c067072100b6326808f000a011c5f1809b0042000406381c1005a27f459380bd1b5e018c4c640478c9a023c5f18021011a031c0e08047024603242de80a31671011e02380e48117022c5838b0d01d625fa045c08b01e603dc4c2408b92fa03b4585406781da03dc033404789e213cc078864d011e00840008005011637041778cf30b9205840bd85bf08020a4c22b817f07e202ec35a8047010a04dc14d8254811703c427884f30c9a023c0028be300b20234048802101361a4c2158425087a0fc40bd8325194a1e144a18aff028208141998307011603fc03d40e58c9a023c010800117c6001427f82670382031c01b80e500c6030a083c52d08ca213c28841058002040e072803681b300ec04f818b1249004607480d900221ea2074c0e901ca015c44d410181e62e9207cc021005a0002001c379000503de1c0800281eb0df400140f38706000a077c38f000503b61cd800281d70e24001406380c6000a074c4bf00050396262800281c70e3400140e186f6000a06fc3950005028e1af800280ff2f8c124402380ae01fa005cd3117c6021c037807d09ca002c56a854b0546037c31085ed0ab2008c05140df841a037c06e409397c6024a029c20d006e031c02940df9a0e016206ec4330075036e000845f018e020c20440d980ae1e9a069c34d00050346147846f0a21033e1f18002813b027400140cd885e0ca2065c08d00de020403e8523085e10dc6e4400b85fa002a000c001113d002e000800a813f000404f404d80020132020c0010081032600088a4818f000415540c5800211d205ec001098102e60008d62816700042c240af80021a2a056c001106d028e000894e812f0004676409580022482049c0011099024600086c2811b00044464087800221ca03ec00110c501ee000885080f300043f7407180022002037c001115901ae000877080d300043f340598002205201dc0010ec900de00087ac805300043c0401f80021daa008c4b7000500264d68001801200046d080110012000400f8d1f065a32f45f18c80803f00245f1800100d20cb2008c00100220cb400f8355001229ec4ee846709c630f4150401f8002374c0084009854614d40008009182601fa004c009003e337404a80bd0ca1007e0108001803e000405c401f9a6213940008d0501e608a42f8827b16ee21fa000cd07006e025432d85f3000200a400f83cf00b200ec4504059803e217201dc01f00762dbc407403b803e21b201bc001006e14d445b80088003000401d8c590c9e2f4c6988139079e002402c86a2807734c40008029003e20e405189090a3a14dc32d85f30076007c351896f05ea3084475405985ea340c0a940379a0e00dc01dc3cf001100de04a86510102007c4678513106a0ff2014c535006e1a8403f8739005210c401b87af00761e3402c8170806f007c3d340298102007c04940238642001200fc5d7012e007c68380f2803f1054116806f127e175c04a864f17a600dc0118029003e01bc23880ad03aa216a00fc06b0a26205c26e801f00e2188201bc651012a175a014c06f0bae01ac41180950ade00a2011c023006e205c453802d08a900de326851900060d3401b406f80de08b2027c04f000501561428054807b0a5c0014011802203dc271803d1922297c00480010026339c0e381a10ada13e425180030a02332c03c403d8022138c07b8535010e002401e83c70a0212540598068806309fc68740118bae212c0088be3079d00b61a6864d000500461488008800700c443e80030cda0204016886710ee00140c6888304da215c0088dbb005a1c840408b81000a1e8443b8867086e056c1358cf5101100b60638005005a00444418081108a21dc2b08d7310ad00b6001802d10fa00c6001805702e201ec26c888309d600c4290807d03d60da4330407b82e2000c02b887b011a1e8425c863300f6220c10e8844811b000c02b887b0a2a01f449d80ae80f7220c290803100fa000c02b887b03d6117c048817109ae0bdc046866103f601ea048c1f3110502360de86608063000c02b807d127621ec3d08031101101f6441807d002220245fe807d0f42000c4338057011a21ec0de81f3097214842a98d41051a20c433a81e10c6a1232046c0111a621564175875080fb0044001805710f6117c3d084b900fa35cc2ac886705d617bc48c814f0eb101f6001805710f61e8432186250c76000c02b887b10ae104c0b840118006015c4418171002221f4275846300fa219c272880910f624ec3d085050062031414c83b9123100460018ca100ae21ec27280c908020a4c008807d1276219c4048759012202342e78d5d0f4103262ab8d0500fa219c40481710f42032443d81b710ae) (q (ReplayFast.packedGroup 5 0xcdc0be8d2302c5006600082ef1396023c2368a771aa9004e00089cb05de001c1f4808f1a0a22540428cdb02c9003603f89a900fe00345ce400f9aa60002006c0ed1731002e02f80008013015c000c00b001a021c000802100de0024007809b01ba0a8c046808101b2004a007cc1300023774022846908ce00bc65e802b01cd002660980230003002400780190c9a006c01480010a2a032a00cc00f0c9a01bc00085150a960374310861b00de00ec040808d0a0e0012007c105001e007c005801b00de020400080d3015a14540678018803f002c05680af001e00045cd834b003e020c007c029005a01bc005800f00b100c65f88424805b01f4005801b01ba02b400080f900b2030c01b4029801a021a009c0cf0139003e0298170801b2f8c007800d001e004c5f180290a6222bc32680370042031c0e08005005a13346d783f0805b018c05c89888053003c5f1802d0582008436c81c1018e103c525401981ba152c04e804d0789003e5f18013005200c406381c1001e00641738171006a109406a8587008214342878d7d0965010617381c309e223fc14482c905ba0cac595403596420c8c42789108033003c0148ad501260102007c02917c6031c01a801301260064298800f04ce04f40b880af01ba2b5410d8bdb03fa01aa007c0130a6200a45f181c1006a0064021800f05ce0c1c02a400f97c6004c01a8029038200640218049018a00dc00781ef147a3742024c02917c6004c0188091006a070404d80a701ae081c0368287085216a401380e680870c0c03082070142026425a832e80830234037808100fa033403d403597c600a4063800102e2118405e8ad5012600640378081012e10bc2698685006a0edc10c403180520004081802917c60704063842101622cf2014c01309c62f8c6488dd3070900665f1805880272f8c00c80310052004c6738049004603f2014c019008a0f1c271804306e200c401480210192300404680a30162016406e84e10102027c06789270cd201ba018c04b0032138c1f88355006e0d6c15a8da908d200c40ec80730a0207c413b80408097006427183f106aa069c0258d730083006427183f106aa0f1c28084e31b9604946658cdf007d00665f180ad02e2070406380c900a200040028077003201a409180751322018c038804109d61032034c09517c602b40b880c900022b5432680db019212e4059806900f213ac044407797c602b40b881c1018e03240008ad500ee02a425c80b300d213ac044864d00f102a600280a9018a04940bd84a8818b28ec33583f080ef00140b880c902460dc459c8041018a018c2758991167e360403b402b8056) (ReplayFast.packedGroup 4 0x22c0e08017000a018c1c8805b00ce251a00ccbe30002001c20e8003184a00346d7853f05760fa4009808f003202ac00d801d04ce022c02b8785002e042405d80e900c9007600c80b5016e2cc200cc0190002001c20e8003001a35cc05f82bb05ce042c6128daf0a7e0fa4009808f003a099c195808b00ca007c00b80e90175007e1a9835b13b2074200ec001000600346b980bf05760304000800d0576001c085841d000630946d783e903de019200dcce717e6071a00cc00100ae00040018007083a003415d853f0cbe1e144a180d0801b00040018007083a36bc6a98c250019000e0008007083a131c00089cb0026001c20e801900062fc405283dd0849006662d83f08007000c00c802b1775006601180df01c226f2001c00301da038c07b89b28007006c4dc80031385004e0008007083a0bbc00c801d0a7e272c009808f004200a400f802b000603bc4e1402b978203d44e4401f8002023c003841d1396006429f801e805326e45dd80f3003e2eda010c001000e10741778019003a14fc4e581ab0026023c010802301da03dc00f89b2804726d45568b03022a0012010c001000e10741778019003a14fc4e5808f01be038407189bd003f22545f8834719521092008c0110001006e07780f3176d006600983f101f60bbc2ac80190662))) (q (ReplayFast.packedGroup 3 0x16a008c08b008e1272007c3a9009d002600480f701da252a004c95301e62992003c007002e004c00d8009003e04242f88015001e1cdc60b84cf0f5e00640078011171d007e009801b0a52004c00d803f07d200f2001c0030071000634c8000803b14bc000401b883a000200cc003046a1e7a00bcd150001004e2a48000801b00040198001083a1524003c2bd00072f8c0008019000e003429f82bb00061074009817b0212042c60b8025002a009c67380b503ae0b8402e86d48027000400c8003000e10740068daf05760fa4009808f002e0194344803100c9005e000841d07d2005c5f886890849005e0008daf020e) (q (ReplayFast.packedGroup 1 0x10940bd8bf1001e0fa400240038882000c22085290016004400783e907b210fc0c1800580120012001c58700062682008c3dd17e2161a004c0110012) (ReplayFast.packedGroup 0 0x68003000e007400080808007002c2948003084e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20714 : (runProg 6 (evenMask 217) (s20714,get4 s20714 0) p20714).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 12] [60] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h76 h80 h84 h90 h102 h104 h106 h107 h109 h116 h117 h120 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u110 := (R u126 (R u109 (R u106 Z2380 106) 109) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s20714 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5192 u84 84) u127 127),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1046,(R Z6957 u116 116),Z1046,Z1046⟩,Z2242,Z3677⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5361 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1229 u84 84),(R Z7205 u28 28),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R (R Z2607 u116 116) u122 122),(R (R (R Z3988 u26 26) u76 76) u90 90)⟩,⟨⟨Z514,(R Z5701 u127 127),Z514,Z514⟩,⟨Z1566,(R Z7461 u80 80),Z1566,Z1566⟩,(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z4782 u76 76)⟩,⟨⟨(R u71 Z748 71),(R Z6789 u80 80),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1824,(R Z7713 u104 104),Z1824,Z1824⟩,Z3375,(R Z5027 u107 107)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5231 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1105,(R Z7043 u28 28),Z1105,Z1105⟩,(R (R Z2293 u76 76) u107 107),Z3763⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5407 u26 26) u90 90) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1373,(R Z7253 u28 28),Z1373,Z1373⟩,Z2655,(R (R (R Z4128 u26 26) u84 84) u90 90)⟩,⟨⟨Z564,(R (R Z5871 u117 117) u127 127),Z564,Z564⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7515,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u57 Z3029 57),(R Z4843 u76 76)⟩,⟨⟨(R u65 Z840 65),(R Z6829 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1848,(R (R Z7754 u28 28) u104 104),Z1848,Z1848⟩,Z3441,(R (R (R Z5076 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5313 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1135 7),(R Z7073 u80 80),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2454,Z3806⟩,⟨⟨(R u7 Z336 7),Z5488,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z7288 u116 116),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2680,(R (R Z4306 u26 26) u90 90)⟩,⟨⟨Z646,Z6731,Z646,Z646⟩,⟨(R u65 Z1692 65),(R Z7568 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z4912 u84 84) u107 107)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z6866,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u38 Z1945 38),(R (R Z7825 u104 104) u116 116),(R u38 Z1945 38),(R u38 Z1945 38)⟩,Z3512,(R (R Z5106 u84 84) u107 107)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5336 u26 26) u90 90) u117 117),Z141,Z141⟩,⟨(R u71 Z1172 71),Z7154,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u57 Z2512 57),Z3873⟩,⟨⟨(R u1 Z396 1),Z5596,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1497 u125 125),(R (R Z7413 u28 28) u80 80),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u62 (R u38 Z2792 38) 62),Z4666⟩,⟨⟨(R (R Z701 u80 80) u110 110),Z6758,(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨Z1787,(R Z7613 u104 104),Z1787,Z1787⟩,(R Z3234 u64 64),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨Z971,(R Z6907 u28 28),Z971,Z971⟩,(R u71 Z2023 71),Z3593,(R (R Z5137 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5196 u26 26) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z1074 u117 117),(R Z6982 u28 28),(R Z1074 u117 117),(R Z1074 u117 117)⟩,Z2250,Z3694⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),(R Z7217 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2612 u116 116) u122 122),(R (R Z4014 u76 76) u107 107)⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z5806 u107 107) u127 127),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1581,(R Z7471 u80 80),Z1581,Z1581⟩,(R u57 Z2948 57),(R (R (R Z4786 u26 26) u76 76) u90 90)⟩,⟨⟨Z771,Z6794,Z771,Z771⟩,⟨Z1828,(R Z7735 u28 28),Z1828,Z1828⟩,Z3385,Z5049⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5256,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1113,(R Z7051 u116 116),Z1113,Z1113⟩,(R (R (R u109 Z2345 109) u110 110) u125 125),Z3778⟩,⟨⟨(R u71 Z322 71),(R (R (R Z5413 u26 26) u90 90) u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1379,(R Z7263 u116 116),Z1379,Z1379⟩,(R Z2660 u116 116),(R Z4182 u84 84)⟩,⟨⟨Z599,Z6103,Z599,Z599⟩,⟨Z1634,(R Z7524 u28 28),Z1634,Z1634⟩,(R u57 Z3033 57),(R (R Z4869 u76 76) u107 107)⟩,⟨⟨(R u65 Z849 65),(R Z6841 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z7764 u28 28) u116 116),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z3452,(R (R (R Z5083 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5320 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),(R (R Z7080 u80 80) u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2463,Z3830⟩,⟨⟨(R u7 Z341 7),Z5509,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1461,(R Z7294 u80 80),Z1461,Z1461⟩,(R Z2689 u56 56),(R Z4334 u107 107)⟩,⟨⟨Z657,(R Z6738 u28 28),Z657,Z657⟩,⟨(R u65 Z1704 65),(R Z7588 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z4917 u84 84) u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z6876 u104 104) u116 116),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),(R (R Z7844 u104 104) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3525,(R Z5115 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5343 u26 26) u90 90) u107 107),Z164,Z164⟩,⟨Z1187,(R Z7168 u116 116),Z1187,Z1187⟩,(R u121 Z2542 121),Z3877⟩,⟨⟨(R u65 Z421 65),Z5638,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u126 Z1535 126),(R Z7420 u80 80),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2825,(R (R Z4750 u76 76) u127 127)⟩,⟨⟨(R u7 Z707 7),(R Z6762 u116 116),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1794,(R Z7623 u104 104),Z1794,Z1794⟩,Z3333,Z4960⟩,⟨⟨Z977,Z6919,Z977,Z977⟩,(R u106 Z2177 106),Z3613,(R (R (R Z5164 u84 84) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5203 u26 26) u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1079,(R Z6994 u28 28),Z1079,Z1079⟩,Z2260,Z3725⟩,⟨⟨Z287,(R (R Z5397 u26 26) u90 90),Z287,Z287⟩,⟨Z1341,(R Z7225 u116 116),Z1341,Z1341⟩,Z2623,(R (R Z4046 u76 76) u127 127)⟩,⟨⟨Z548,(R Z5842 u127 127),Z548,Z548⟩,⟨(R Z1601 u127 127),(R (R Z7486 u80 80) u116 116),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R Z4793 u26 26) u76 76) u90 90)⟩,⟨⟨Z780,(R Z6804 u116 116),Z780,Z780⟩,⟨Z1832,(R Z7740 u28 28),Z1832,Z1832⟩,Z3412,(R (R Z5064 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5284 u107 107) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1119,(R Z7058 u28 28),Z1119,Z1119⟩,(R u62 Z2364 62),Z3784⟩,⟨⟨(R u71 Z328 71),Z5425,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1389,(R Z7270 u116 116),Z1389,Z1389⟩,(R Z2664 u116 116),(R (R Z4262 u26 26) u90 90)⟩,⟨⟨Z628,(R Z6313 u80 80),Z628,Z628⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z7530 u28 28),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,(R u121 Z3059 121),(R (R (R Z4875 u76 76) u107 107) u127 127)⟩,⟨⟨(R u65 Z856 65),Z6849,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z7780 u116 116),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,Z3470,(R Z5088 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5325 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1149 7),Z7099,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R Z2477 u64 64),Z3859⟩,⟨⟨(R u71 Z361 71),(R Z5553 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1476,(R Z7322 u28 28),Z1476,Z1476⟩,Z2741,Z4486⟩,⟨⟨(R Z675 u30 30),Z6744,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1741,(R (R Z7592 u28 28) u104 104),Z1741,Z1741⟩,(R u62 Z3181 62),Z4925⟩,⟨⟨Z940,Z6887,Z940,Z940⟩,(R u7 Z1990 7),Z3545,(R Z5122 u84 84)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z5348 u26 26) u90 90) u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1207 u56 56),(R Z7195 u80 80),(R Z1207 u56 56),(R Z1207 u56 56)⟩,Z2560,Z3881⟩,⟨⟨Z440,(R Z5675 u107 107),Z440,Z440⟩,⟨(R u126 Z1546 126),(R Z7437 u80 80),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u120 Z2857 120),(R (R (R Z4759 u76 76) u84 84) u107 107)⟩,⟨⟨(R u7 Z716 7),Z6770,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1815 u107 107),Z7636,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3351,Z4977⟩,⟨⟨Z986,(R Z6932 u80 80),Z986,Z986⟩,(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),Z3618,(R (R Z5177 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5221 u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1101 u30 30),(R Z7017 u104 104),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u106 Z2279 106),Z3758⟩,⟨⟨(R Z297 u102 102),(R (R (R Z5402 u26 26) u90 90) u127 127),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1365 u28 28),Z7240,(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2635,Z4073⟩,⟨⟨Z555,(R Z5858 u117 117),Z555,Z555⟩,⟨(R Z1605 u127 127),Z7497,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u57 Z3019 57),(R (R (R (R Z4798 u26 26) u76 76) u90 90) u127 127)⟩,⟨⟨Z811,Z6814,Z811,Z811⟩,⟨Z1836,(R (R Z7749 u28 28) u104 104),Z1836,Z1836⟩,Z3422,(R Z5071 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5302 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1127,Z7064,Z1127,Z1127⟩,(R Z2423 u45 45),Z3799⟩,⟨⟨(R u71 Z332 71),Z5441,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1393,(R Z7276 u116 116),Z1393,Z1393⟩,Z2670,(R (R Z4286 u26 26) u90 90)⟩,⟨⟨(R u109 Z635 109),Z6713,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1659,(R Z7550 u116 116),Z1659,Z1659⟩,(R (R Z3093 u28 28) u64 64),(R (R (R Z4905 u26 26) u84 84) u90 90)⟩,⟨⟨Z887,(R Z6861 u116 116),Z887,Z887⟩,⟨(R u38 Z1933 38),(R Z7808 u104 104),(R u38 Z1933 38),(R u38 Z1933 38)⟩,Z3495,(R Z5097 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5331 u26 26) u90 90) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1165 71),(R Z7130 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R (R Z2505 u80 80) u104 104) u128 128),Z3863⟩,⟨⟨Z387,(R Z5576 u127 127),Z387,Z387⟩,⟨Z1487,(R (R Z7401 u28 28) u80 80),Z1487,Z1487⟩,(R u62 (R u38 Z2780 38) 62),(R Z4594 u107 107)⟩,⟨⟨Z684,Z6751,Z684,Z684⟩,⟨Z1754,(R Z7596 u28 28),Z1754,Z1754⟩,(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R Z4940 u26 26) u90 90)⟩,⟨⟨(R Z966 u84 84),(R Z6902 u80 80),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u71 Z2018 71),Z3575,(R Z5131 u84 84)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5356 u26 26) u90 90),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1222,(R (R Z7200 u80 80) u116 116),Z1222,Z1222⟩,Z2585,Z3886⟩,⟨⟨(R u106 Z473 106),Z5691,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1555,(R (R Z7449 u28 28) u80 80),Z1555,Z1555⟩,(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R (R Z4768 u26 26) u76 76) u90 90)⟩,⟨⟨(R u7 Z725 7),(R Z6780 u80 80),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1819,(R Z7671 u116 116),Z1819,Z1819⟩,Z3357,Z4995⟩,⟨⟨(R Z995 u28 28),(R Z6939 u80 80),(R Z995 u28 28),(R Z995 u28 28)⟩,Z2207,Z3645,(R (R Z5182 u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5193 u26 26) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1070,(R Z6961 u28 28),Z1070,Z1070⟩,Z2247,Z3689⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5362 u26 26) u90 90) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1248 57),Z7207,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R Z2608 u116 116) u122 122),(R Z3994 u76 76)⟩,⟨⟨Z515,(R Z5707 u127 127),Z515,Z515⟩,⟨Z1574,(R (R Z7463 u80 80) u104 104),Z1574,Z1574⟩,(R u57 Z2938 57),(R (R Z4783 u76 76) u127 127)⟩,⟨⟨(R u71 Z749 71),(R Z6790 u80 80),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1825,(R Z7716 u116 116),Z1825,Z1825⟩,Z3378,Z5036⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5240,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1106,Z7046,Z1106,Z1106⟩,(R u109 Z2336 109),Z3764⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1375,(R Z7254 u28 28),Z1375,Z1375⟩,Z2656,(R Z4142 u84 84)⟩,⟨⟨(R Z569 u28 28),Z5959,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z7520 u116 116),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,(R u57 Z3030 57),(R Z4844 u76 76)⟩,⟨⟨(R u65 Z843 65),(R Z6837 u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1853,(R (R Z7757 u28 28) u116 116),Z1853,Z1853⟩,Z3443,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5314 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),(R Z7075 u80 80),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2455,Z3823⟩,⟨⟨(R u7 Z338 7),(R Z5498 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z7289,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2681,(R (R Z4308 u26 26) u90 90)⟩,⟨⟨Z652,Z6732,Z652,Z652⟩,⟨(R u65 Z1695 65),(R Z7578 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z4914 u84 84)⟩,⟨⟨(R Z913 u84 84),(R Z6867 u116 116),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u38 Z1949 38),Z7827,(R u38 Z1949 38),(R u38 Z1949 38)⟩,Z3517,(R Z5109 u84 84)⟩⟩,⟨⟨⟨Z161,(R (R Z5338 u26 26) u90 90),Z161,Z161⟩,⟨(R u71 Z1174 71),Z7155,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u57 Z2518 57),Z3874⟩,⟨⟨(R u1 Z398 1),(R Z5597 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1498 u125 125),(R Z7416 u80 80),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u126 (R u120 Z2809 120) 126),(R (R Z4733 u76 76) u84 84)⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z6759 u104 104),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨Z1788,Z7614,Z1788,Z1788⟩,Z3317,(R (R (R Z4948 u26 26) u90 90) u117 117)⟩,⟨⟨Z973,Z6910,Z973,Z973⟩,(R u38 Z2041 38),Z3594,(R (R Z5159 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1075 u117 117),Z6985,(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z2251,Z3696⟩,⟨⟨Z247,(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),Z247,Z247⟩,⟨(R u121 Z1279 121),Z7218,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2613,(R Z4022 u76 76)⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z5809 u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1582,(R (R Z7472 u80 80) u116 116),Z1582,Z1582⟩,(R u121 Z2955 121),(R (R (R Z4787 u26 26) u76 76) u90 90)⟩,⟨⟨Z774,Z6795,Z774,Z774⟩,⟨Z1829,(R (R Z7736 u28 28) u104 104),Z1829,Z1829⟩,Z3386,(R Z5050 u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5257 u127 127),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1114,Z7054,Z1114,Z1114⟩,(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),Z3780⟩,⟨⟨(R u71 Z324 71),(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1381,Z7265,Z1381,Z1381⟩,(R Z2661 u116 116),(R (R Z4186 u84 84) u127 127)⟩,⟨⟨Z620,Z6107,Z620,Z620⟩,⟨Z1637,(R Z7525 u28 28),Z1637,Z1637⟩,(R u57 Z3034 57),(R (R Z4870 u76 76) u107 107)⟩,⟨⟨(R u65 Z851 65),(R (R Z6843 u28 28) u104 104),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z7768 u28 28) u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,Z3456,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5321 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1145 7),(R Z7085 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2469,Z3840⟩,⟨⟨(R u7 Z342 7),Z5515,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1469 u30 30),(R Z7298 u80 80),(R Z1469 u30 30),(R Z1469 u30 30)⟩,(R Z2691 u56 56),Z4423⟩,⟨⟨Z663,Z6741,Z663,Z663⟩,⟨Z1712,(R Z7589 u28 28),Z1712,Z1712⟩,(R u62 (R u57 Z3125 57) 62),(R Z4919 u84 84)⟩,⟨⟨Z917,Z6878,Z917,Z917⟩,⟨(R u7 Z1984 7),(R Z7849 u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3528,(R (R Z5118 u84 84) u107 107)⟩⟩,⟨⟨⟨Z166,(R (R Z5345 u26 26) u90 90),Z166,Z166⟩,⟨Z1193,Z7181,Z1193,Z1193⟩,(R u121 Z2547 121),Z3878⟩,⟨⟨(R u65 Z424 65),(R Z5642 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1536 126),(R (R Z7421 u80 80) u116 116),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2836,(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90)⟩,⟨⟨(R u7 Z710 7),(R Z6764 u80 80),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1797,Z7627,Z1797,Z1797⟩,Z3337,Z4964⟩,⟨⟨Z980,Z6923,Z980,Z980⟩,(R (R (R u106 (R Z2183 u105 105) 106) u110 110) u122 122),Z3614,(R Z5172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,(R Z6995 u28 28),Z1082,Z1082⟩,Z2261,Z3753⟩,⟨⟨Z294,(R (R Z5398 u26 26) u90 90),Z294,Z294⟩,⟨Z1358,Z7227,Z1358,Z1358⟩,Z2625,(R Z4050 u84 84)⟩,⟨⟨Z550,(R Z5853 u117 117),Z550,Z550⟩,⟨(R Z1602 u127 127),Z7490,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4794 u26 26) u76 76) u90 90)⟩,⟨⟨Z782,Z6807,Z782,Z782⟩,⟨Z1833,(R Z7742 u28 28),Z1833,Z1833⟩,Z3413,(R Z5067 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5292,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1121,Z7059,Z1121,Z1121⟩,(R u62 (R u38 Z2368 38) 62),Z3786⟩,⟨⟨(R u71 Z329 71),Z5429,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1390,(R Z7273 u104 104),Z1390,Z1390⟩,Z2665,(R (R Z4266 u26 26) u90 90)⟩,⟨⟨(R u109 Z629 109),(R Z6409 u28 28),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R (R Z1656 u80 80) u128 128),Z7532,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,(R (R Z3069 u107 107) u127 127),(R Z4883 u76 76)⟩,⟨⟨Z859,Z6856,Z859,Z859⟩,⟨(R u38 Z1925 38),(R Z7798 u104 104),(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z3471,(R Z5089 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5326 u26 26) u90 90) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1158 71),(R Z7102 u104 104),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2480 u64 64),Z3860⟩,⟨⟨(R u71 Z363 71),Z5566,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1481,(R (R Z7360 u28 28) u116 116),Z1481,Z1481⟩,Z2744,Z4494⟩,⟨⟨(R Z676 u30 30),(R Z6746 u116 116),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u106 Z1746 106),(R Z7593 u28 28),(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u62 Z3191 62),(R (R Z4937 u26 26) u90 90)⟩,⟨⟨Z958,Z6888,Z958,Z958⟩,(R u7 Z1996 7),Z3547,(R Z5125 u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5350 u26 26) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1210,(R (R Z7197 u80 80) u104 104),Z1210,Z1210⟩,Z2576,Z3882⟩,⟨⟨(R Z461 u26 26),(R Z5678 u107 107),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R Z1547 u90 90),(R (R Z7439 u80 80) u104 104),(R Z1547 u90 90),(R Z1547 u90 90)⟩,(R u120 Z2858 120),(R (R Z4761 u76 76) u84 84)⟩,⟨⟨(R u7 Z720 7),Z6772,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1816 u107 107),(R Z7643 u28 28),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z3352,Z4979⟩,⟨⟨Z989,(R Z6933 u80 80),Z989,Z989⟩,Z2194,Z3619,(R Z5178 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5223,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1102 u30 30),Z7018,(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u106 Z2280 106),Z3759⟩,⟨⟨(R Z298 u102 102),(R (R Z5403 u26 26) u90 90),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1368,(R Z7243 u104 104),Z1368,Z1368⟩,Z2637,Z4074⟩,⟨⟨Z557,(R (R Z5859 u117 117) u127 127),Z557,Z557⟩,⟨Z1606,(R Z7499 u116 116),Z1606,Z1606⟩,(R u57 Z3020 57),(R (R Z4837 u76 76) u127 127)⟩,⟨⟨(R u1 Z814 1),Z6815,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1837,(R Z7751 u28 28),Z1837,Z1837⟩,Z3425,(R (R (R Z5073 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5303 u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1128,(R Z7068 u80 80),Z1128,Z1128⟩,(R u109 Z2429 109),Z3801⟩,⟨⟨(R u71 Z333 71),Z5448,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1427,(R Z7283 u104 104),Z1427,Z1427⟩,Z2674,(R (R Z4288 u26 26) u90 90)⟩,⟨⟨(R u109 Z638 109),Z6715,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u1 Z1663 1),(R (R Z7559 u104 104) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z3094 u28 28) u64 64),(R Z4906 u84 84)⟩,⟨⟨Z897,Z6863,Z897,Z897⟩,⟨(R u38 Z1936 38),(R (R Z7810 u104 104) u116 116),(R u38 Z1936 38),(R u38 Z1936 38)⟩,Z3498,(R (R Z5101 u84 84) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5333 u26 26) u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z7132 u28 28) u104 104),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R (R (R Z2506 u80 80) u104 104) u110 110) u128 128),Z3864⟩,⟨⟨(R u1 Z389 1),(R Z5586 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1490,(R Z7404 u80 80),Z1490,Z1490⟩,(R u62 Z2781 62),(R Z4602 u107 107)⟩,⟨⟨Z686,(R Z6754 u28 28),Z686,Z686⟩,⟨(R u106 Z1758 106),(R Z7603 u116 116),(R u106 Z1758 106),(R u106 Z1758 106)⟩,Z3231,(R (R (R Z4943 u26 26) u90 90) u107 107)⟩,⟨⟨(R Z967 u84 84),Z6903,(R Z967 u84 84),(R Z967 u84 84)⟩,(R u71 Z2019 71),Z3579,(R Z5132 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5357 u26 26) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u120 Z1223 120),Z7202,(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2586,(R Z3974 u76 76)⟩,⟨⟨(R u106 Z484 106),Z5693,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1557,(R (R (R Z7451 u28 28) u80 80) u116 116),Z1557,Z1557⟩,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z4772 u76 76)⟩,⟨⟨(R u71 Z742 71),(R (R Z6783 u28 28) u80 80),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1821,(R Z7688 u28 28),Z1821,Z1821⟩,Z3359,Z4997⟩,⟨⟨Z1023,(R Z6942 u80 80),Z1023,Z1023⟩,Z2209,Z3647,(R Z5185 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5194 u26 26) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1072 u117 117),Z6964,(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2248,Z3691⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 Z1274 121),Z7211,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R Z2610 u116 116) u122 122),(R Z3998 u76 76)⟩,⟨⟨(R Z540 u76 76),(R Z5800 u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1578,(R (R Z7466 u80 80) u116 116),Z1578,Z1578⟩,(R u57 Z2939 57),(R (R (R Z4784 u26 26) u76 76) u90 90)⟩,⟨⟨(R u71 Z751 71),(R (R Z6791 u80 80) u116 116),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1826,(R Z7733 u28 28),Z1826,Z1826⟩,Z3382,(R Z5041 u127 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5249 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1108,(R Z7048 u104 104),Z1108,Z1108⟩,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z3775⟩,⟨⟨(R u71 Z320 71),(R (R Z5410 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1376,(R (R Z7255 u28 28) u116 116),Z1376,Z1376⟩,Z2657,(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R Z570 u28 28),(R Z6041 u80 80),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7522 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u57 Z3031 57),(R Z4847 u76 76)⟩,⟨⟨(R u65 Z845 65),(R Z6839 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1859,(R (R (R Z7761 u28 28) u104 104) u116 116),Z1859,Z1859⟩,Z3445,(R (R (R Z5081 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5315 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),(R (R Z7077 u80 80) u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2458,Z3824⟩,⟨⟨(R u7 Z339 7),(R Z5502 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z7290 u116 116),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2682,(R (R (R Z4310 u26 26) u90 90) u127 127)⟩,⟨⟨Z653,(R Z6733 u80 80),Z653,Z653⟩,⟨(R u65 Z1698 65),Z7581,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z3120 u122 122) u128 128),(R Z4915 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z6874 u104 104),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1950 38),(R Z7828 u116 116),(R u38 Z1950 38),(R u38 Z1950 38)⟩,Z3521,(R Z5110 u84 84)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5339 u26 26) u90 90) u127 127),Z162,Z162⟩,⟨(R u71 Z1175 71),(R Z7156 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u121 Z2535 121),Z3875⟩,⟨⟨(R u65 Z415 65),(R Z5619 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1499 u125 125),(R (R Z7418 u80 80) u104 104),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u126 (R u120 Z2813 120) 126),(R (R (R Z4735 u26 26) u76 76) u90 90)⟩,⟨⟨(R (R Z704 u80 80) u110 110),Z6760,(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨Z1790,Z7615,Z1790,Z1790⟩,Z3320,(R (R Z4950 u26 26) u90 90)⟩,⟨⟨Z974,Z6913,Z974,Z974⟩,(R Z2055 u56 56),Z3610,(R (R Z5160 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5201 u26 26) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1076,(R Z6992 u28 28),Z1076,Z1076⟩,Z2252,Z3716⟩,⟨⟨(R u38 Z267 38),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u121 Z1280 121),Z7223,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2619,(R Z4030 u76 76)⟩,⟨⟨(R Z545 u107 107),(R (R Z5816 u107 107) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1584,(R (R (R Z7481 u80 80) u104 104) u116 116),Z1584,Z1584⟩,(R u121 Z2957 121),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107)⟩,⟨⟨Z777,(R Z6796 u28 28),Z777,Z777⟩,⟨Z1830,(R Z7737 u28 28),Z1830,Z1830⟩,Z3388,(R (R (R Z5057 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5280 u107 107),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1116,Z7055,Z1116,Z1116⟩,(R (R u109 (R Z2347 u105 105) 109) u125 125),Z3782⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5417 u26 26) u90 90) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1386,(R Z7267 u104 104),Z1386,Z1386⟩,(R Z2662 u116 116),Z4226⟩,⟨⟨(R Z621 u45 45),Z6143,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1643,(R (R Z7526 u28 28) u104 104),Z1643,Z1643⟩,(R u121 Z3046 121),(R (R Z4871 u76 76) u107 107)⟩,⟨⟨(R u65 Z853 65),(R Z6844 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1870 u104 104) u116 116),Z7770,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,Z3458,(R (R (R Z5086 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5322 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1146 7),Z7091,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2472,Z3854⟩,⟨⟨(R u7 Z343 7),Z5519,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1470 u30 30),(R Z7300 u80 80),(R Z1470 u30 30),(R Z1470 u30 30)⟩,Z2735,(R Z4434 u107 107)⟩,⟨⟨Z665,Z6742,Z665,Z665⟩,⟨(R u38 Z1724 38),(R Z7590 u28 28),(R u38 Z1724 38),(R u38 Z1724 38)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4920 u84 84) u127 127)⟩,⟨⟨Z926,(R Z6879 u116 116),Z926,Z926⟩,(R u7 Z1986 7),Z3531,(R Z5120 u84 84)⟩⟩,⟨⟨⟨Z180,(R (R Z5346 u26 26) u90 90),Z180,Z180⟩,⟨(R Z1205 u56 56),(R Z7189 u80 80),(R Z1205 u56 56),(R Z1205 u56 56)⟩,(R u121 Z2548 121),Z3879⟩,⟨⟨(R u65 Z427 65),(R Z5652 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u126 Z1541 126),(R Z7427 u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2848 u56 56),(R (R Z4755 u76 76) u84 84)⟩,⟨⟨(R u7 Z713 7),Z6766,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1813 u107 107),(R Z7628 u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,Z3339,Z4972⟩,⟨⟨Z982,Z6925,Z982,Z982⟩,(R (R (R u106 (R Z2185 u105 105) 106) u110 110) u122 122),Z3615,(R Z5173 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5206 u26 26) u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R (R Z6996 u28 28) u104 104),Z1088,Z1088⟩,Z2262,Z3756⟩,⟨⟨(R Z295 u102 102),(R (R (R Z5399 u26 26) u90 90) u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1363 u28 28),Z7230,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2632,Z4054⟩,⟨⟨Z551,Z5855,Z551,Z551⟩,⟨(R Z1603 u127 127),(R Z7491 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117)⟩,⟨⟨Z783,(R Z6808 u28 28),Z783,Z783⟩,⟨Z1834,(R (R Z7743 u28 28) u104 104),Z1834,Z1834⟩,Z3415,(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5299 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1124,Z7061,Z1124,Z1124⟩,Z2401,Z3787⟩,⟨⟨(R u71 Z330 71),Z5431,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1391,Z7274,Z1391,Z1391⟩,Z2668,(R (R (R Z4278 u26 26) u90 90) u107 107)⟩,⟨⟨Z631,(R Z6411 u28 28),Z631,Z631⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z7544 u116 116),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,Z3071,(R Z4887 u76 76)⟩,⟨⟨Z864,(R Z6858 u104 104),Z864,Z864⟩,⟨(R u38 Z1928 38),Z7799,(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z3472,(R Z5095 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5327 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1161 71),Z7103,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),Z3861⟩,⟨⟨(R u71 Z366 71),Z5572,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1484,(R Z7378 u104 104),Z1484,Z1484⟩,Z2772,Z4506⟩,⟨⟨(R Z677 u30 30),Z6748,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u106 Z1752 106),(R Z7594 u28 28),(R u106 Z1752 106),(R u106 Z1752 106)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z4938 u26 26) u90 90)⟩,⟨⟨Z961,Z6892,Z961,Z961⟩,(R u7 Z1997 7),Z3550,(R (R Z5126 u84 84) u127 127)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R Z5351 u26 26) u90 90) u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u120 Z1212 120),(R Z7198 u80 80),(R u120 Z1212 120),(R u120 Z1212 120)⟩,Z2581,Z3883⟩,⟨⟨(R Z462 u42 42),Z5687,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1553,(R Z7440 u80 80),Z1553,Z1553⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4763 u76 76) u84 84)⟩,⟨⟨(R u7 Z722 7),(R Z6774 u104 104),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1817 u107 107),(R (R Z7650 u28 28) u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3353,(R Z4990 u127 127)⟩,⟨⟨(R Z992 u28 28),(R Z6935 u80 80),(R Z992 u28 28),(R Z992 u28 28)⟩,Z2196,Z3620,(R (R Z5179 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5226 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1103,(R Z7020 u116 116),Z1103,Z1103⟩,(R u106 Z2282 106),Z3760⟩,⟨⟨(R u7 Z314 7),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1369,Z7244,Z1369,Z1369⟩,Z2651,Z4094⟩,⟨⟨Z559,(R (R Z5865 u117 117) u127 127),Z559,Z559⟩,⟨Z1614,(R Z7502 u28 28),Z1614,Z1614⟩,(R u57 Z3021 57),(R (R Z4840 u76 76) u107 107)⟩,⟨⟨(R u1 Z817 1),(R Z6816 u116 116),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1838,(R (R Z7752 u28 28) u116 116),Z1838,Z1838⟩,Z3428,(R (R (R Z5074 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5308 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1129,(R Z7069 u80 80),Z1129,Z1129⟩,(R u109 Z2431 109),Z3803⟩,⟨⟨Z334,(R Z5453 u127 127),Z334,Z334⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z7285 u104 104) u116 116),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2675,(R (R Z4292 u26 26) u90 90)⟩,⟨⟨(R u109 Z641 109),(R Z6716 u80 80),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u1 Z1672 1),(R Z7562 u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R Z3097 u28 28) u64 64),(R Z4908 u84 84)⟩,⟨⟨Z909,(R Z6864 u104 104),Z909,Z909⟩,⟨(R u38 Z1937 38),(R Z7813 u116 116),(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z3505,(R Z5102 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5334 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),Z7152,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2507,Z3866⟩,⟨⟨(R u1 Z392 1),Z5592,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1495 u125 125),(R Z7407 u80 80),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R u62 (R u38 Z2789 38) 62),(R Z4614 u107 107)⟩,⟨⟨Z695,Z6756,Z695,Z695⟩,⟨(R Z1761 u102 102),Z7605,(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R Z3232 u64 64),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨(R Z968 u84 84),Z6905,(R Z968 u84 84),(R Z968 u84 84)⟩,(R u71 Z2021 71),Z3589,(R Z5133 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5358 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u120 Z1224 120),Z7203,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2596,(R (R Z3978 u76 76) u84 84)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5696,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1560,(R Z7454 u80 80),Z1560,Z1560⟩,(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R u71 Z745 71),(R Z6786 u80 80),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1822,(R (R Z7695 u28 28) u116 116),Z1822,Z1822⟩,Z3372,Z5000⟩,⟨⟨Z1032,(R Z6949 u28 28),Z1032,Z1032⟩,Z2212,Z3672,(R (R Z5186 u84 84) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5195 u26 26) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1073 u117 117),(R Z6972 u28 28),(R Z1073 u117 117),(R Z1073 u117 117)⟩,Z2249,Z3692⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),(R Z7213 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2611 u122 122),(R Z4002 u76 76)⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5802 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1580,(R (R Z7469 u80 80) u104 104),Z1580,Z1580⟩,(R u57 Z2942 57),(R (R (R Z4785 u26 26) u76 76) u90 90)⟩,⟨⟨Z770,Z6793,Z770,Z770⟩,⟨Z1827,(R Z7734 u28 28),Z1827,Z1827⟩,Z3384,Z5042⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5254 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1110,Z7049,Z1110,Z1110⟩,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z3776⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5411 u26 26) u90 90) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1378,Z7258,Z1378,Z1378⟩,Z2658,(R Z4162 u84 84)⟩,⟨⟨(R Z571 u28 28),Z6073,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1633,(R Z7523 u28 28),Z1633,Z1633⟩,(R u57 Z3032 57),(R (R Z4848 u76 76) u127 127)⟩,⟨⟨(R u65 Z847 65),(R Z6840 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z7763 u28 28),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,Z3449,(R (R (R Z5082 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R Z7078 u80 80),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2459,Z3825⟩,⟨⟨(R u7 Z340 7),(R Z5508 u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1447,(R Z7293 u80 80),Z1447,Z1447⟩,Z2686,Z4322⟩,⟨⟨Z654,Z6734,Z654,Z654⟩,⟨(R u65 Z1701 65),(R Z7586 u116 116),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z3121 u116 116) u122 122),(R Z4916 u84 84)⟩,⟨⟨(R Z915 u90 90),(R Z6875 u104 104),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1977,(R Z7830 u116 116),Z1977,Z1977⟩,Z3524,(R (R Z5114 u84 84) u127 127)⟩⟩,⟨⟨⟨Z163,(R (R Z5340 u26 26) u90 90),Z163,Z163⟩,⟨Z1182,(R (R Z7165 u104 104) u116 116),Z1182,Z1182⟩,(R u121 Z2541 121),Z3876⟩,⟨⟨(R u65 Z418 65),(R Z5637 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1530 126),(R Z7419 u80 80),(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u126 Z2816 126),(R Z4739 u76 76)⟩,⟨⟨Z705,Z6761,Z705,Z705⟩,⟨Z1792,(R Z7616 u116 116),Z1792,Z1792⟩,Z3326,(R (R (R Z4951 u26 26) u90 90) u127 127)⟩,⟨⟨Z976,Z6918,Z976,Z976⟩,(R u57 Z2099 57),Z3611,(R (R Z5163 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5202 u26 26) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,(R Z6993 u28 28),Z1077,Z1077⟩,Z2259,Z3722⟩,⟨⟨Z268,(R (R (R (R Z5389 u26 26) u90 90) u107 107) u127 127),Z268,Z268⟩,⟨(R Z1282 u90 90),Z7224,(R Z1282 u90 90),(R Z1282 u90 90)⟩,Z2620,(R Z4042 u76 76)⟩,⟨⟨Z547,Z5838,Z547,Z547⟩,⟨Z1600,(R Z7483 u80 80),Z1600,Z1600⟩,(R u121 Z2962 121),(R (R (R Z4792 u26 26) u76 76) u90 90)⟩,⟨⟨Z779,Z6802,Z779,Z779⟩,⟨Z1831,(R (R Z7739 u28 28) u116 116),Z1831,Z1831⟩,Z3390,(R Z5058 u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5283 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1118,Z7057,Z1118,Z1118⟩,(R u62 (R u38 Z2362 38) 62),Z3783⟩,⟨⟨(R u71 Z327 71),Z5419,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1388,Z7268,Z1388,Z1388⟩,(R Z2663 u116 116),(R (R Z4254 u26 26) u90 90)⟩,⟨⟨(R Z623 u45 45),(R Z6151 u104 104),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨(R Z1654 u128 128),(R (R Z7529 u28 28) u116 116),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u121 Z3048 121),(R (R Z4874 u76 76) u107 107)⟩,⟨⟨(R u65 Z854 65),(R (R Z6846 u28 28) u116 116),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1871,(R Z7777 u104 104),Z1871,Z1871⟩,Z3469,(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127)⟩⟩,⟨⟨⟨Z88,(R (R (R Z5323 u26 26) u90 90) u117 117),Z88,Z88⟩,⟨(R u7 Z1148 7),(R Z7097 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2475 u64 64),Z3858⟩,⟨⟨(R u7 Z344 7),(R Z5531 u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1471 u30 30),(R Z7303 u80 80),(R Z1471 u30 30),(R Z1471 u30 30)⟩,Z2740,(R Z4478 u107 107)⟩,⟨⟨Z667,(R Z6743 u104 104),Z667,Z667⟩,⟨(R u106 Z1740 106),(R Z7591 u28 28),(R u106 Z1740 106),(R u106 Z1740 106)⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨Z938,(R Z6881 u116 116),Z938,Z938⟩,(R u7 Z1987 7),Z3534,(R Z5121 u84 84)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5347 u26 26) u90 90),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1206 u56 56),(R (R Z7192 u28 28) u80 80),(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R Z2556 u117 117),Z3880⟩,⟨⟨(R u65 Z430 65),(R Z5673 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u126 Z1542 126),(R Z7436 u80 80),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2850 u56 56),(R (R Z4756 u76 76) u84 84)⟩,⟨⟨(R u7 Z714 7),(R Z6769 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1814,(R Z7633 u28 28),Z1814,Z1814⟩,Z3341,Z4973⟩,⟨⟨Z983,Z6928,Z983,Z983⟩,(R (R u106 (R Z2186 u105 105) 106) u122 122),Z3616,(R Z5176 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5207 u26 26) u90 90) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1098 u30 30),(R (R Z6999 u28 28) u116 116),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R Z2264 u42 42),Z3757⟩,⟨⟨(R Z296 u102 102),(R (R Z5401 u26 26) u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1364 u28 28),Z7231,(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2634,(R (R Z4058 u26 26) u90 90)⟩,⟨⟨Z553,(R Z5856 u127 127),Z553,Z553⟩,⟨(R Z1604 u127 127),Z7494,(R Z1604 u127 127),(R Z1604 u127 127)⟩,Z3018,(R (R (R Z4797 u26 26) u76 76) u90 90)⟩,⟨⟨Z784,Z6811,Z784,Z784⟩,⟨Z1835,(R (R Z7746 u28 28) u116 116),Z1835,Z1835⟩,Z3417,(R (R Z5069 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5301,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1126,(R Z7063 u104 104),Z1126,Z1126⟩,Z2407,Z3789⟩,⟨⟨(R u71 Z331 71),Z5437,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1392,Z7275,Z1392,Z1392⟩,Z2669,(R (R (R Z4280 u26 26) u90 90) u107 107)⟩,⟨⟨(R u109 Z632 109),(R Z6543 u28 28),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z7547 u104 104),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,(R Z3092 u64 64),(R (R Z4888 u76 76) u127 127)⟩,⟨⟨Z877,Z6859,Z877,Z877⟩,⟨(R u38 Z1931 38),(R Z7801 u116 116),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z3475,(R Z5096 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5328 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1163 71),Z7124,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R (R (R (R Z2504 u80 80) u104 104) u110 110) u128 128),Z3862⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R Z5573 u117 117),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1485,(R Z7398 u80 80),Z1485,Z1485⟩,(R u62 Z2777 62),(R Z4510 u127 127)⟩,⟨⟨Z683,(R Z6749 u80 80),Z683,Z683⟩,⟨(R u106 Z1753 106),(R (R Z7595 u28 28) u116 116),(R u106 Z1753 106),(R u106 Z1753 106)⟩,(R u126 Z3208 126),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨(R Z964 u84 84),Z6897,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u71 Z2016 71),Z3572,(R (R Z5129 u84 84) u107 107)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z5354 u26 26) u90 90) u107 107),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u120 Z1217 120),(R Z7199 u80 80),(R u120 Z1217 120),(R u120 Z1217 120)⟩,Z2582,Z3885⟩,⟨⟨(R (R Z466 u26 26) u42 42),Z5688,(R (R Z466 u26 26) u42 42),(R (R Z466 u26 26) u42 42)⟩,⟨Z1554,(R (R Z7446 u28 28) u80 80),Z1554,Z1554⟩,(R u120 Z2908 120),(R (R Z4766 u76 76) u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z6779 u80 80),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1818,(R Z7668 u104 104),Z1818,Z1818⟩,Z3355,(R Z4993 u107 107)⟩,⟨⟨(R Z994 u28 28),(R Z6937 u80 80),(R Z994 u28 28),(R Z994 u28 28)⟩,Z2198,Z3642,(R Z5181 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5230,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1104,(R Z7038 u80 80),Z1104,Z1104⟩,Z2285,Z3762⟩,⟨⟨(R u7 Z317 7),(R (R Z5406 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1372,(R Z7250 u28 28),Z1372,Z1372⟩,Z2652,(R (R (R Z4126 u26 26) u84 84) u90 90)⟩,⟨⟨Z561,(R Z5868 u127 127),Z561,Z561⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7512 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u57 Z3022 57),(R Z4842 u76 76)⟩,⟨⟨(R u1 Z823 1),(R Z6819 u28 28),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1846,(R Z7753 u28 28),Z1846,Z1846⟩,Z3437,(R (R (R Z5075 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5309 u117 117) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1132 7),(R (R Z7072 u28 28) u80 80),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2452 u107 107) u127 127),Z3805⟩,⟨⟨(R u7 Z335 7),(R Z5474 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1442 u84 84) u90 90),Z7287,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2676,(R (R Z4294 u26 26) u90 90)⟩,⟨⟨(R u109 Z644 109),Z6724,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u65 Z1689 65),(R Z7566 u116 116),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3107,(R Z4909 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6865,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1940 38),(R Z7823 u104 104),(R u38 Z1940 38),(R u38 Z1940 38)⟩,Z3509,(R Z5103 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5335 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),(R Z7153 u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u57 Z2509 57),Z3868⟩,⟨⟨(R u1 Z395 1),Z5593,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1496 u125 125),(R (R Z7409 u80 80) u116 116),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u62 Z2790 62),Z4665⟩,⟨⟨(R (R Z700 u80 80) u110 110),Z6757,(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨Z1773,Z7608,Z1773,Z1773⟩,(R Z3233 u64 64),(R (R Z4946 u26 26) u90 90)⟩,⟨⟨Z969,Z6906,Z969,Z969⟩,(R u71 Z2022 71),Z3591,(R Z5136 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u120 Z1228 120),Z7204,(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2605,(R (R (R Z3986 u26 26) u76 76) u90 90)⟩,⟨⟨Z503,Z5700,Z503,Z503⟩,⟨Z1564,(R (R Z7459 u80 80) u116 116),Z1564,Z1564⟩,(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z4779 u76 76)⟩,⟨⟨(R u71 Z746 71),(R (R Z6788 u80 80) u104 104),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1823,Z7698,Z1823,Z1823⟩,Z3373,(R Z5001 u127 127)⟩,⟨⟨Z1044,Z6952,Z1044,Z1044⟩,Z2214,Z3675,(R (R (R Z5189 u84 84) u117 117) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20714 ok20714)
