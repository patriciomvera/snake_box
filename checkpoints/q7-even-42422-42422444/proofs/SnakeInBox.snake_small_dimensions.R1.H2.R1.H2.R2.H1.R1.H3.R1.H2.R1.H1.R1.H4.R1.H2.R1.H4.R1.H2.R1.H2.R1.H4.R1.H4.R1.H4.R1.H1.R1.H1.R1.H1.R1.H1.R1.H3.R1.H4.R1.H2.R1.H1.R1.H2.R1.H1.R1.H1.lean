import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s37227 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 819749699509993516) (lf 101166479605802) (lf 57349)) (node (lf 7046750217) (lf 123158187737140) (lf 7046750217) (lf 7046750217)) (node (lf 1695823) (lf 1130496974085505032) (lf 1695823) (lf 1695823)) (node (lf 2056419) (lf 138004682096720) (lf 2056419) (lf 2056419))) (node (node (lf 1269899) (lf 1035937872303685643) (lf 891809488611885104) (lf 1269899)) (node (lf 106114751783085) (lf 8412670160794827784246) (lf 106114751783085) (lf 106114751783085)) (node (lf 1777753) (lf 1103490770289606676) (lf 1777753) (lf 1777753)) (node (lf 3285391) (lf 90169080938504) (lf 3285391) (lf 3285391))) (node (node (lf 10537312403) (lf 864776894657544220) (lf 10537312403) (lf 10537312403)) (node (lf 864796144030826654) (lf 900825484362317888) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123709958095064) (lf 134703462531104) (lf 123709958095064) (lf 123709958095064)) (node (lf 3522869) (lf 104463000141836) (lf 3522869) (lf 3522869))) (node (node (lf 846763051944411276) (lf 954857684640153644) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 127007083520195) (lf 116555346788436) (lf 127007083520195) (lf 127007083520195)) (node (lf 7047274569) (lf 1130534359763107882) (lf 7047274569) (lf 7047274569)) (node (lf 3424613) (lf 828753600967917590) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1138823) (lf 9060401204) (lf 108864403177542) (lf 1138823)) (node (lf 95669055742090) (lf 1035944469373550644) (lf 95669055742090) (lf 95669055742090)) (node (lf 16040845519) (lf 1103503963624030216) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 828739306377019400) (lf 8121147495) (lf 8121147495))) (node (node (lf 647215) (lf 123159933149274) (lf 107764488208452) (lf 647215)) (node (lf 12282388627) (lf 123157516992566) (lf 12282388627) (lf 12282388627)) (node (lf 16711885001) (lf 1130494776001740822) (lf 16711885001) (lf 16711885001)) (node (lf 3260685) (lf 104465953783816) (lf 3260685) (lf 3260685))) (node (node (lf 819742003734659206) (lf 8043681221830785957916) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 5033730115) (lf 1035933474257289280) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 138000521789488) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 891789697402585100) (lf 3522881) (lf 3522881))) (node (node (lf 12819095703) (lf 7822320301741961707564) (lf 12819095703) (lf 12819095703)) (node (lf 48933166964745) (lf 119853881704534) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030211084363) (lf 134703463465030) (lf 61030211084363) (lf 61030211084363)) (node (lf 3342703) (lf 8560289131788860375062) (lf 3342703) (lf 3342703)))) (node (node (node (lf 4630618117) (lf 109960223064122) (lf 101166210482214) (lf 4630618117)) (node (lf 103915728511141) (lf 136354475212852) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569875) (lf 1130494775330652172) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583272) (lf 666607517010395144) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 7600842271574581133446) (lf 126453166194790) (lf 1044953873154637912) (lf 7600842271574581133446)) (node (lf 101717107859607) (lf 123158724673594) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029675210) (lf 1103509462121775126) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162395) (lf 7305793433487435923464) (lf 3162395) (lf 3162395))) (node (node (lf 1269787) (lf 8412697168098940895260) (lf 1269787) (lf 1269787)) (node (lf 55530236715075) (lf 9150620994035402981440) (lf 55530236715075) (lf 55530236715075)) (node (lf 1099005867796758692) (lf 134705745002600) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3293515) (lf 81369229426708) (lf 3293515) (lf 3293515))) (node (node (lf 12013838499) (lf 981879283881033772) (lf 12013838499) (lf 12013838499)) (node (lf 110514274869385) (lf 9150612001129799385178) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449960551) (lf 134704671473752) (lf 7449960551) (lf 7449960551)) (node (lf 3187075) (lf 891817190159335450) (lf 3187075) (lf 3187075)))) (node (node (node (lf 581639) (lf 105562176667712) (lf 999890383050244134) (lf 581639)) (node (lf 11879702699) (lf 7822284278442500816950) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406084) (lf 1130531059214909452) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056413) (lf 7305604282303086018568) (lf 2056413) (lf 2056413))) (node (node (lf 1812111379) (lf 954848888547082268) (lf 1044942872669454404) (lf 1812111379)) (node (lf 136352328261814) (lf 136347495612474) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101304989) (lf 1130512368456482842) (lf 15101304989) (lf 15101304989)) (node (lf 3195179) (lf 8560289124092278980616) (lf 3195179) (lf 3195179))) (node (node (lf 981871590588432522) (lf 981879282806980652) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111478853765) (lf 8412697192288196706376) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143526567) (lf 1130525563401519142) (lf 131407143526567) (lf 131407143526567)) (node (lf 3424599) (lf 7305793440084505690132) (lf 3424599) (lf 3424599))) (node (node (lf 1368103) (lf 1026920777309929524) (lf 1368103) (lf 1368103)) (node (lf 12175256455500754599946) (lf 138004682154094) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974947) (lf 134703462613062) (lf 974947) (lf 974947)) (node (lf 105562176487435) (lf 12751339552) (lf 105562176487435) (lf 105562176487435))))) (node (node (node (node (lf 548869) (lf 94567328825388) (lf 104465417142320) (lf 548869)) (node (lf 162734700544008) (lf 1116998268757737524) (lf 162734700544008) (lf 162734700544008)) (node (lf 7449747535) (lf 138001058430984) (lf 7449747535) (lf 7449747535)) (node (lf 1859763) (lf 1130534362850115672) (lf 1859763) (lf 1859763))) (node (node (lf 80999653353768227677749252) (lf 1117002667811340360) (lf 1044931877553176624) (lf 80999653353768227677749252)) (node (lf 12953460909) (lf 981884780365398070) (lf 12953460909) (lf 12953460909)) (node (lf 66526426865737) (lf 1103503964429336596) (lf 66526426865737) (lf 66526426865737)) (node (lf 3449251) (lf 855775197792616456) (lf 3449251) (lf 3449251))) (node (node (lf 14295474325) (lf 1026906483658801180) (lf 14295474325) (lf 14295474325)) (node (lf 21475368992) (lf 900825485704495168) (lf 21475368992) (lf 21475368992)) (node (lf 15101296856) (lf 16844980256) (lf 15101296856) (lf 15101296856)) (node (lf 3473719) (lf 104464611639308) (lf 3473719) (lf 3473719))) (node (node (lf 8117414155484147122316) (lf 1035922479140782124) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1035937878814244998) (lf 9150566961834990714964) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8121032777) (lf 1130512369932877872) (lf 8121032777) (lf 8121032777)) (node (lf 3359079) (lf 7305676347593705472022) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1204363) (lf 125353654517812) (lf 108862657658950) (lf 1204363)) (node (lf 26941055131661) (lf 15033090100) (lf 26941055131661) (lf 26941055131661)) (node (lf 184723389923344) (lf 1103512759717183496) (lf 184723389923344) (lf 184723389923344)) (node (lf 974935) (lf 8190984947447971807240) (lf 974935) (lf 974935))) (node (node (lf 1302673) (lf 1117012563684425818) (lf 909835988728627270) (lf 1302673)) (node (lf 169332575739924) (lf 1035927976967716918) (lf 169332575739924) (lf 169332575739924)) (node (lf 51133398212635) (lf 138001058545686) (lf 51133398212635) (lf 51133398212635)) (node (lf 3211535) (lf 101164197216264) (lf 3211535) (lf 3211535))) (node (node (lf 12416376969) (lf 900805694495195164) (lf 12416376969) (lf 12416376969)) (node (lf 13356277955) (lf 8412697187890150195264) (lf 13356277955) (lf 13356277955)) (node (lf 59930430971973) (lf 16845881508) (lf 59930430971973) (lf 59930430971973)) (node (lf 3342661) (lf 675621313334919188) (lf 3342661) (lf 3342661))) (node (node (lf 35736342749213) (lf 8486403088396713525292) (lf 35736342749213) (lf 35736342749213)) (node (lf 44535120437257) (lf 136354475212886) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076801067) (lf 16845832272) (lf 61030076801067) (lf 61030076801067)) (node (lf 3424627) (lf 104463939665946) (lf 3424627) (lf 3424627)))) (node (node (node (lf 11074084997) (lf 15032860679) (lf 1071957877524906022) (lf 11074084997)) (node (lf 846773498580123812) (lf 126450951569460) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 46734814781461) (lf 138001058463756) (lf 46734814781461) (lf 46734814781461)) (node (lf 136905775325369) (lf 8781316786604770230280) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5435957261) (lf 774704901304713244) (lf 107764890861636) (lf 5435957261)) (node (lf 105015642742935) (lf 1117002666804314170) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956382669815962) (lf 137999044313114) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178785) (lf 8781532959386884407304) (lf 3178785) (lf 3178785))) (node (node (lf 50031738740763) (lf 1035951070067343388) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042021381) (lf 1008922878185996360) (lf 55531042021381) (lf 55531042021381)) (node (lf 57731273252903) (lf 1130500274633703462) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244369) (lf 891802896105521172) (lf 3244369) (lf 3244369))) (node (node (lf 15235080355) (lf 123156845903916) (lf 15235080355) (lf 15235080355)) (node (lf 128107668906181) (lf 1035953273654001764) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927759) (lf 134705745215592) (lf 7449927759) (lf 7449927759)) (node (lf 3416479) (lf 891797393983979546) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1630343) (lf 1035933476472012864) (lf 104465954062378) (lf 1630343)) (node (lf 11745452199) (lf 8486367065097252634678) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834291348) (lf 1103466581033435156) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1810621) (lf 101164196823048) (lf 1810621) (lf 1810621))) (node (node (lf 10403094675) (lf 85769020932124) (lf 1044943972181082182) (lf 10403094675)) (node (lf 172627285327898) (lf 119853881704506) (lf 172627285327898) (lf 172627285327898)) (node (lf 1826911) (lf 1130525562596212762) (lf 1826911) (lf 1826911)) (node (lf 3326251) (lf 855765302456254476) (lf 3326251) (lf 3326251))) (node (node (lf 51129505521691) (lf 94565113954348) (lf 51129505521691) (lf 51129505521691)) (node (lf 15369543813) (lf 1035951073020133448) (lf 15369543813) (lf 15369543813)) (node (lf 9076870068535266394310) (lf 134702523826218) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3277145) (lf 7969885233938512265236) (lf 3277145) (lf 3277145))) (node (node (lf 6912598055) (lf 105557411708980) (lf 6912598055) (lf 6912598055)) (node (lf 14698537163) (lf 1130484879457419272) (lf 14698537163) (lf 14698537163)) (node (lf 811059) (lf 1130525565549002822) (lf 811059) (lf 811059)) (node (lf 900805696709787676) (lf 108857020432416) (lf 900805696709787676) (lf 900805696709787676))))) (node (node (node (node (lf 548883) (lf 1026915282369413164) (lf 1044931881579905072) (lf 548883)) (node (lf 58827831877675) (lf 123158724673588) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989319) (lf 891787500862357512) (lf 6375989319) (lf 6375989319)) (node (lf 958565) (lf 1130534363923857512) (lf 958565) (lf 958565))) (node (node (lf 9887652997286160605188) (lf 1035944471588290644) (lf 111063426596938) (lf 9887652997286160605188)) (node (lf 1466419) (lf 100062672371766) (lf 1466419) (lf 1466419)) (node (lf 136904298930389) (lf 1103512760522489876) (lf 136904298930389) (lf 136904298930389)) (node (lf 3178761) (lf 6494019600652427411464) (lf 3178761) (lf 3178761))) (node (node (lf 1237015) (lf 8043645193033766928412) (lf 1237015) (lf 1237015)) (node (lf 106115557171377) (lf 1008922877649125440) (lf 106115557171377) (lf 106115557171377)) (node (lf 6778806307) (lf 134705744511008) (lf 6778806307) (lf 6778806307)) (node (lf 3440955) (lf 828753600296828940) (lf 3440955) (lf 3440955))) (node (node (lf 2214846487) (lf 7822284272944942678060) (lf 2214846487) (lf 2214846487)) (node (lf 44535120453701) (lf 1117015867118256212) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712016103) (lf 1103500667773452336) (lf 16712016103) (lf 16712016103)) (node (lf 3539303) (lf 999900282413105174) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1597587) (lf 136348770959412) (lf 999917875538673752) (lf 1597587)) (node (lf 1351139264859291660) (lf 123159932780596) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 5839167571) (lf 1103464381473275916) (lf 5839167571) (lf 5839167571)) (node (lf 7986667575) (lf 666607513789169672) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433739) (lf 15033524330) (lf 1044943977549987910) (lf 1433739)) (node (lf 1396180759362289702) (lf 981890277923356730) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 12765570287955625001034) (lf 1103490770423824406) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3326223) (lf 1071957875511640072) (lf 3326223) (lf 3326223))) (node (node (lf 14563844233) (lf 8486457122796149047324) (lf 14563844233) (lf 14563844233)) (node (lf 13624729795) (lf 1026943873228505152) (lf 13624729795) (lf 13624729795)) (node (lf 13134604257418382426180) (lf 138001998184518) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3260743) (lf 855768601528057876) (lf 3260743) (lf 3260743))) (node (node (lf 1297071879269629968) (lf 8486457131592242069548) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 57730333810761) (lf 1117019159478976598) (lf 57730333810761) (lf 57730333810761)) (node (lf 13355938164705535475754) (lf 134705745166440) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3252619) (lf 855775199000576026) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 125353654517818) (lf 999903582021730342) (lf 13221601413)) (node (lf 846773498580074636) (lf 954863182198292534) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 102762974708232082422267924) (lf 1130512367516958732) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1121531563521802424) (lf 7305586267904576503816) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3288604689) (lf 7379472334386467536924) (lf 999907981678854214) (lf 3288604689)) (node (lf 9076653869361651925142) (lf 1026937269984591930) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241820701) (lf 765696606900404250) (lf 6241820701) (lf 6241820701)) (node (lf 3293473) (lf 8560181037701221892104) (lf 3293473) (lf 3293473))) (node (node (lf 87421711769747) (lf 1026906484061798428) (lf 87421711769747) (lf 87421711769747)) (node (lf 117111478853827) (lf 9150539933640156676168) (lf 117111478853827) (lf 117111478853827)) (node (lf 108203214755541699262988326) (lf 138001461329958) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3375445) (lf 747678907372978196) (lf 3375445) (lf 3375445))) (node (node (lf 125905692565667) (lf 9150620983040286703660) (lf 125905692565667) (lf 125905692565667)) (node (lf 1044953874296258756) (lf 1117019166458445926) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16040911023) (lf 1130512371275055172) (lf 16040911023) (lf 16040911023)) (node (lf 3539325) (lf 118758262374432) (lf 3539325) (lf 3539325)))) (node (node (node (lf 13490004101) (lf 954873081225707592) (lf 882806693846089776) (lf 13490004101)) (node (lf 16040452263) (lf 8043681236124437119030) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470535) (lf 134701181468692) (lf 52232641470535) (lf 52232641470535)) (node (lf 25636552798) (lf 972852292208558088) (lf 25636552798) (lf 25636552798))) (node (node (lf 12013723795) (lf 7822239228152575868956) (lf 8560289158177139441734) (lf 12013723795)) (node (lf 12684992669) (lf 15033253946) (lf 12684992669) (lf 12684992669)) (node (lf 123710025195679) (lf 16845668384) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457325) (lf 738675010679554060) (lf 3457325) (lf 3457325))) (node (node (lf 18143888187405) (lf 7822239236948668891180) (lf 18143888187405) (lf 18143888187405)) (node (lf 47833655337027) (lf 1026930673317609544) (lf 47833655337027) (lf 47833655337027)) (node (lf 9076870068535266164902) (lf 1130512369530224682) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3490139) (lf 1044916484390387732) (lf 3490139) (lf 3490139))) (node (node (lf 127005875298467) (lf 15032860724) (lf 127005875298467) (lf 127005875298467)) (node (lf 13624713357) (lf 1130488177992351752) (lf 13624713357) (lf 13624713357)) (node (lf 2056437) (lf 138002265931850) (lf 2056437) (lf 2056437)) (node (lf 123155772399644) (lf 765703207124287526) (lf 123155772399644) (lf 123155772399644))))) (node (node (node (node (lf 1138821) (lf 3892740107) (lf 12349374544) (lf 1138821)) (node (lf 90068884532267569981440010) (lf 1117002666804314164) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972619) (lf 134699301863432) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 738667313829609480) (lf 2007269) (lf 2007269))) (node (node (lf 11610988677) (lf 15033491542) (lf 127556101013608) (lf 11610988677)) (node (lf 3557187603) (lf 8486484158687564480566) (lf 3557187603) (lf 3557187603)) (node (lf 16711885013) (lf 137998775877654) (lf 16711885013) (lf 16711885013)) (node (lf 3326217) (lf 765686708812726280) (lf 3326217) (lf 3326217))) (node (node (lf 84023517546408279781031942) (lf 864776897476165660) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115624272048) (lf 9150539929242110165056) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789635) (lf 137999850700838) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 891813890684928012) (lf 3350935) (lf 3350935))) (node (node (lf 6375596055) (lf 8412580083304722071596) (lf 6375596055) (lf 6375596055)) (node (lf 48933703852103) (lf 9150621005030519259220) (lf 48933703852103) (lf 48933703852103)) (node (lf 136904835899593) (lf 1130534360165761072) (lf 136904835899593) (lf 136904835899593)) (node (lf 3457387) (lf 882787995705966614) (lf 3457387) (lf 3457387)))) (node (node (node (lf 872488965) (lf 123157517230134) (lf 104465954029606) (lf 872488965)) (node (lf 97318390292621) (lf 1117012562409111604) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698586323) (lf 137998104789004) (lf 14698586323) (lf 14698586323)) (node (lf 136356019617974) (lf 828743704423596040) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1695879) (lf 136354475368568) (lf 118759604551760) (lf 1695879)) (node (lf 101717107957927) (lf 1116998268757737530) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066955) (lf 137998776270870) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211543) (lf 104462732099592) (lf 3211543) (lf 3211543))) (node (node (lf 118757323341960) (lf 1026906483659030556) (lf 118757323341960) (lf 118757323341960)) (node (lf 15235375299) (lf 8486529200181396406336) (lf 15235375299) (lf 15235375299)) (node (lf 128108474179749) (lf 16845668432) (lf 128108474179749) (lf 128108474179749)) (node (lf 3490121) (lf 747678904554356756) (lf 3490121) (lf 3490121))) (node (node (lf 3422871587) (lf 1026915279752052780) (lf 3422871587) (lf 3422871587)) (node (lf 99135754527527676485877828) (lf 123159932911706) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315742765) (lf 134703463514182) (lf 7315742765) (lf 7315742765)) (node (lf 3449251) (lf 104465953931290) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 7114014731) (lf 891803991053746214) (lf 1105927)) (node (lf 7449485359) (lf 1026920777309962294) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 1103500665357533196) (lf 117112149942421) (lf 117112149942421)) (node (lf 958573) (lf 8559964864919107715080) (lf 958573) (lf 958573))) (node (node (lf 11879456909) (lf 9150359765465805717532) (lf 891820483728162884) (lf 11879456909)) (node (lf 12953526455) (lf 15033090106) (lf 12953526455) (lf 12953526455)) (node (lf 1810651) (lf 138001058578458) (lf 1810651) (lf 1810651)) (node (lf 3309863) (lf 1044909887320621064) (lf 3309863) (lf 3309863))) (node (node (lf 711654513434574986) (lf 1116978477548781596) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 125908377182403) (lf 1035937872303800392) (lf 125908377182403) (lf 125908377182403)) (node (lf 131407277777063) (lf 1130514568285077542) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490133) (lf 891813891221798932) (lf 3490133) (lf 3490133))) (node (node (lf 1026915284114751620) (lf 954863182198259764) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1044953874296258696) (lf 1117019159479009382) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15973810352) (lf 1130525565414785092) (lf 15973810352) (lf 15973810352)) (node (lf 3441023) (lf 891809487940616224) (lf 3441023) (lf 3441023)))) (node (node (node (lf 221195) (lf 123158725189704) (lf 1071957878195994672) (lf 221195)) (node (lf 4362477613) (lf 900819988146356278) (lf 4362477613) (lf 4362477613)) (node (lf 65427317907479) (lf 134702523645972) (lf 65427317907479) (lf 65427317907479)) (node (lf 3187075) (lf 792723703497883656) (lf 3187075) (lf 3187075))) (node (node (lf 7748434236364146507923) (lf 8412535038512355262492) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864796144030826654) (lf 126450951569466) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708908190) (lf 16443179040) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391797) (lf 7305604284502109274124) (lf 3391797) (lf 3391797))) (node (node (lf 121506572230805) (lf 8412535047308448284716) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217785703672605851654) (lf 1117002666804592712) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731273498697) (lf 1130525563669954602) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342687) (lf 101166076837910) (lf 3342687) (lf 3342687))) (node (node (lf 1035927981531652230) (lf 900825483422728244) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13557596300) (lf 137999716253704) (lf 13557596300) (lf 13557596300)) (node (lf 2056439) (lf 134705073340496) (lf 2056439) (lf 2056439)) (node (lf 85771235967004) (lf 91270471614502) (lf 85771235967004) (lf 85771235967004)))))) (node (node (node (node (node (lf 90117) (lf 94567328596012) (lf 104465014489130) (lf 90117)) (node (lf 7046832137) (lf 1026926274868150324) (lf 7046832137) (lf 7046832137)) (node (lf 5436465227) (lf 1103478674856214536) (lf 5436465227) (lf 5436465227)) (node (lf 2056403) (lf 1103503968992739416) (lf 2056403) (lf 2056403))) (node (node (lf 1400971) (lf 1035937874786959432) (lf 7969885249331675054128) (lf 1400971)) (node (lf 11879702701) (lf 8486457137089800208438) (lf 11879702701) (lf 11879702701)) (node (lf 48934106603593) (lf 1130514567077117972) (lf 48934106603593) (lf 48934106603593)) (node (lf 3318163) (lf 972867688593031176) (lf 3318163) (lf 3318163))) (node (node (lf 14295408787) (lf 900805692213379100) (lf 14295408787) (lf 14295408787)) (node (lf 105015575691422) (lf 1008916280579260480) (lf 105015575691422) (lf 105015575691422)) (node (lf 123709958095064) (lf 138001997414432) (lf 123709958095064) (lf 123709958095064)) (node (lf 3359031) (lf 891789696731185164) (lf 3359031) (lf 3359031))) (node (node (lf 990878240020267148) (lf 981879282807029804) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127007486189767) (lf 1117009263874195540) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500738633) (lf 134702523875376) (lf 66527500738633) (lf 66527500738633)) (node (lf 3457381) (lf 855775198732140566) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1204359) (lf 15033491508) (lf 12752027728) (lf 1204359)) (node (lf 94569476931722) (lf 116555346772020) (lf 94569476931722) (lf 94569476931722)) (node (lf 1071978770998051014) (lf 1130525561388253192) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147479) (lf 855760904141242376) (lf 8121147479) (lf 8121147479))) (node (node (lf 81605370723245044590002182) (lf 123159933182042) (lf 972885284000301124) (lf 81605370723245044590002182)) (node (lf 100067571941522) (lf 1117015865104990262) (lf 100067571941522) (lf 100067571941522)) (node (lf 1117015867454554312) (lf 1130496975025029142) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293453) (lf 882806691161735176) (lf 3293453) (lf 3293453))) (node (node (lf 10134659209) (lf 1008916278163341340) (lf 10134659209) (lf 10134659209)) (node (lf 5033746499) (lf 105560230510656) (lf 5033746499) (lf 5033746499)) (node (lf 59930430972003) (lf 16443179172) (lf 59930430972003) (lf 59930430972003)) (node (lf 3547567) (lf 1044912086343876620) (lf 3547567) (lf 3547567))) (node (node (lf 14966579351) (lf 900814489246040108) (lf 14966579351) (lf 14966579351)) (node (lf 57729259986953) (lf 125359358771286) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030211084331) (lf 138001998348358) (lf 61030211084331) (lf 61030211084331)) (node (lf 3482023) (lf 90170288504858) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630683653) (lf 109960491499578) (lf 972878685722574886) (lf 4630683653)) (node (lf 97318390243469) (lf 1035953265466703924) (lf 97318390243469) (lf 97318390243469)) (node (lf 981901281160872082) (lf 1103475376589717516) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1693419988264583256) (lf 7969660047360073564168) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1187857) (lf 1117019159478976523) (lf 1044957171689521246) (lf 1187857)) (node (lf 135802102669479) (lf 1026930672914726970) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 1130531059885998102) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195163) (lf 882780299124572168) (lf 3195163) (lf 3195163))) (node (node (lf 32437539397651) (lf 981870487788011548) (lf 32437539397651) (lf 32437539397651)) (node (lf 55531042021443) (lf 1116998268758081600) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 138004279885928) (lf 1892455) (lf 1892455)) (node (lf 3342667) (lf 747687708029403156) (lf 3342667) (lf 3342667))) (node (node (lf 15235063971) (lf 9150566939844758159404) (lf 15235063971) (lf 15235063971)) (node (lf 128107668906183) (lf 1035947768177016922) (lf 128107668906183) (lf 128107668906183)) (node (lf 61030076833871) (lf 138003206357080) (lf 61030076833871) (lf 61030076833871)) (node (lf 3219847) (lf 104463940059162) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1122439) (lf 123158188318784) (lf 1044926379995037734) (lf 1122439)) (node (lf 11879702695) (lf 864791189785149494) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406036) (lf 1103512759985618956) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2056381) (lf 7453178234893030866952) (lf 2056381) (lf 2056381))) (node (node (lf 1812127763) (lf 123155771719708) (lf 8560262135479863541828) (lf 1812127763)) (node (lf 32439015923739) (lf 123159932780602) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810645) (lf 1130514567479771162) (lf 1810645) (lf 1810645)) (node (lf 3244331) (lf 738671712144621580) (lf 3244331) (lf 3244331))) (node (node (lf 1286173) (lf 123156845461548) (lf 1286173) (lf 1286173)) (node (lf 125907571875973) (lf 981894677043822664) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805726941383) (lf 1130531060959739942) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473751) (lf 882786896194338836) (lf 3473751) (lf 3473751))) (node (node (lf 3691307043) (lf 1035927976698888244) (lf 3691307043) (lf 3691307043)) (node (lf 12175328513094792527882) (lf 1103458883646619656) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 974931) (lf 138001997496390) (lf 974931) (lf 974931)) (node (lf 15033491467) (lf 118760007204896) (lf 15033491467) (lf 15033491467))))) (node (node (node (node (lf 548871) (lf 981879286095626284) (lf 891809494249029680) (lf 548871)) (node (lf 162734700625928) (lf 954873077803057204) (lf 162734700625928) (lf 162734700625928)) (node (lf 5302214727) (lf 138001461084168) (lf 5302214727) (lf 5302214727)) (node (lf 1728691) (lf 1103509466953613406) (lf 1728691) (lf 1728691))) (node (node (lf 9887580933094851559428) (lf 1117002668079775816) (lf 8560262124484747264048) (lf 9887580933094851559428)) (node (lf 11879686289) (lf 123157516828726) (lf 11879686289) (lf 11879686289)) (node (lf 1549287205854937160) (lf 1130525562193559572) (lf 1549287205854937160) (lf 1549287205854937160)) (node (lf 3514795) (lf 7231871349203642138632) (lf 3514795) (lf 3514795))) (node (node (lf 14295408773) (lf 85769020981276) (lf 14295408773) (lf 14295408773)) (node (lf 106115691421881) (lf 9150485886046581620800) (lf 106115691421881) (lf 106115691421881)) (node (lf 1859683) (lf 134704670638112) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 891802895568650252) (lf 3522871) (lf 3522871))) (node (node (lf 990895282651824268) (lf 94565114003500) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 1035941177416278150) (lf 1026943874570682452) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15638257893) (lf 1130514568956166192) (lf 15638257893) (lf 15638257893)) (node (lf 3408231) (lf 7305703369191469744150) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1335435) (lf 126452897726516) (lf 972886382169751622) (lf 1335435)) (node (lf 59926672416811) (lf 126450683002932) (lf 59926672416811) (lf 59926672416811)) (node (lf 1513254010252492816) (lf 1130534357481406472) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 974903) (lf 8559919828922833928200) (lf 974903) (lf 974903))) (node (node (lf 1433745) (lf 125359359058020) (lf 108863999836230) (lf 1433745)) (node (lf 1499191) (lf 9150620988537844842550) (lf 1499191) (lf 1499191)) (node (lf 52232909905947) (lf 138001461198870) (lf 52232909905947) (lf 52232909905947)) (node (lf 3244303) (lf 972878683709308936) (lf 3244303) (lf 3244303))) (node (node (lf 14563860617) (lf 9150485866255372320796) (lf 14563860617) (lf 14563860617)) (node (lf 13624713411) (lf 8486484164185122619456) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280644) (lf 134703329083460) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162439) (lf 738675011216424980) (lf 3162439) (lf 3162439))) (node (node (lf 35736342732817) (lf 9150485875051465343020) (lf 35736342732817) (lf 35736342732817)) (node (lf 57730333745221) (lf 1035953265466703958) (lf 57730333745221) (lf 57730333745221)) (node (lf 61030076604459) (lf 134704671424600) (lf 61030076604459) (lf 61030076604459)) (node (lf 3473779) (lf 891797393312579610) (lf 3473779) (lf 3473779)))) (node (node (node (lf 13221568645) (lf 15032860683) (lf 891817190964641830) (lf 13221568645)) (node (lf 792728653582860428) (lf 1117019159478976564) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972254741) (lf 138001461116940) (lf 48933972254741) (lf 48933972254741)) (node (lf 136904835801273) (lf 738672811387830280) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214731785) (lf 6715389547731715719196) (lf 972885284402954308) (lf 2214731785)) (node (lf 135802505322647) (lf 116554004594746) (lf 135802505322647) (lf 135802505322647)) (node (lf 1810525) (lf 134701181517850) (lf 1810525) (lf 1810525)) (node (lf 3211553) (lf 891787498379329544) (lf 3211553) (lf 3211553))) (node (node (lf 50031738707987) (lf 123155772162076) (lf 50031738707987) (lf 50031738707987)) (node (lf 11953868501719538221060) (lf 8412670170690432434248) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 61029808136231) (lf 101166210785318) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260753) (lf 90169886244884) (lf 3260753) (lf 3260753))) (node (node (lf 12013887651) (lf 1117015864433901612) (lf 12013887651) (lf 12013887651)) (node (lf 119310502109321) (lf 125359358820452) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449927727) (lf 138004280098920) (lf 7449927727) (lf 7449927727)) (node (lf 3441021) (lf 12349374496) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1122313) (lf 1035933476740448320) (lf 8560181056392919564330) (lf 1122313)) (node (lf 12819226795) (lf 864791191127326774) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 1130488178797658132) (lf 52232775721031) (lf 52232775721031)) (node (lf 137455329837244) (lf 882780298318970888) (lf 137455329837244) (lf 137455329837244))) (node (node (lf 12013707411) (lf 1116978477548339228) (lf 8191327255104513048646) (lf 12013707411)) (node (lf 1414162721943142426) (lf 1117012562409111610) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6376087639) (lf 1130531060154433562) (lf 6376087639) (lf 6376087639)) (node (lf 3375405) (lf 7305577262904345001996) (lf 3375405) (lf 3375405))) (node (node (lf 15944730714125) (lf 1116987273641361452) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182341) (lf 123158724952136) (lf 125908377182341) (lf 125908377182341)) (node (lf 9076870068535266394278) (lf 138001058709546) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3359067) (lf 8560181044298291658772) (lf 3359067) (lf 3359067))) (node (node (lf 6912663591) (lf 109955995090996) (lf 6912663591) (lf 6912663591)) (node (lf 14698504387) (lf 1103464381204840456) (lf 14698504387) (lf 14698504387)) (node (lf 679987) (lf 1103509465343000646) (lf 679987) (lf 679987)) (node (lf 954848891969896476) (lf 972886377069330464) (lf 954848891969896476) (lf 954848891969896476))))) (node (node (node (node (lf 548899) (lf 94567328989228) (lf 12752191652) (lf 548899)) (node (lf 58827831894059) (lf 1026930672914726964) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731143) (lf 1103490769484300296) (lf 7449731143) (lf 7449731143)) (node (lf 958549) (lf 5460866824533992112136) (lf 958549) (lf 958549))) (node (node (lf 10537279629) (lf 1035944469373550603) (lf 12752191568) (lf 10537279629)) (node (lf 3691421747) (lf 1116992771199778870) (lf 3691421747) (lf 3691421747)) (node (lf 15101272277) (lf 1130534358286712852) (lf 15101272277) (lf 15101272277)) (node (lf 3211529) (lf 828755799051681800) (lf 3211529) (lf 3211529))) (node (node (lf 10256632915856606773254) (lf 1008911880116764700) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 869299194305118384) (lf 8412670166292385923136) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 7181492323) (lf 138004279394336) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 7305658327697637818380) (lf 3473723) (lf 3473723))) (node (node (lf 6375612447) (lf 864785692227010604) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964805) (lf 8486529211176512684116) (lf 48933166964805) (lf 48933166964805)) (node (lf 15638257865) (lf 1103503966308384816) (lf 15638257865) (lf 15638257865)) (node (lf 3359083) (lf 891817189890899990) (lf 3359083) (lf 3359083)))) (node (node (node (lf 1597603) (lf 100059450884107) (lf 1044953871812460632) (lf 1597603)) (node (lf 1351139265060642828) (lf 1026940568519524404) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 6107603027) (lf 1103466580496564236) (lf 6107603027) (lf 6107603027)) (node (lf 16712130791) (lf 738671711876186120) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695883) (lf 136354475212807) (lf 1071965575314260038) (lf 1695883)) (node (lf 1396180759362289686) (lf 123158187737146) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 12765570287955625000986) (lf 1130512368188047382) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3195157) (lf 882809989696618504) (lf 3195157) (lf 3195157))) (node (node (lf 14564139157) (lf 954848890023739420) (lf 14564139157) (lf 14564139157)) (node (lf 14161600707) (lf 1035951072483262528) (lf 14161600707) (lf 14161600707)) (node (lf 13134604257418583777348) (lf 134703731736650) (lf 13134604257418583777348) (lf 13134604257418583777348)) (node (lf 3342663) (lf 7305604288900155785236) (lf 3342663) (lf 3342663))) (node (node (lf 1297071879269613584) (lf 954857686116761644) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 48933703852041) (lf 136347495776342) (lf 48933703852041) (lf 48933703852041)) (node (lf 13355929156955920744490) (lf 138004280049768) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3375481) (lf 7305658335394219212826) (lf 3375481) (lf 3375481)))) (node (node (node (lf 11074183301) (lf 126450682773515) (lf 1044939578295517222) (lf 11074183301)) (node (lf 1433647) (lf 100061329965110) (lf 1433647) (lf 1433647)) (node (lf 102762974726246480931749908) (lf 1130514566540247052) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9187586568371679461560) (lf 675614716265152520) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 5436088337) (lf 1008900885000323100) (lf 1044943977952641094) (lf 5436088337)) (node (lf 9076626847213796245654) (lf 116555346772026) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1567303803656110108) (lf 1130496975293464602) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 3326241) (lf 909801896888844296) (lf 3326241) (lf 3326241))) (node (node (lf 120407194837147) (lf 9150611967044938924060) (lf 120407194837147) (lf 120407194837147)) (node (lf 125907571876035) (lf 981894675970048072) (lf 125907571876035) (lf 125907571876035)) (node (lf 108203214782563847118569510) (lf 1130511269750145062) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3391829) (lf 7305703368091958116372) (lf 3391829) (lf 3391829))) (node (node (lf 125905692565637) (lf 1116987273641803820) (lf 125905692565637) (lf 125905692565637)) (node (lf 972888033719779464) (lf 136354475212906) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131407076245678) (lf 134703328395332) (lf 131407076245678) (lf 131407076245678)) (node (lf 3359103) (lf 101166210138144) (lf 3359103) (lf 3359103)))) (node (node (node (lf 13490069641) (lf 109960223178824) (lf 909828291610361904) (lf 13490069641)) (node (lf 16040583343) (lf 1008916279908171830) (lf 16040583343) (lf 16040583343)) (node (lf 52232641470487) (lf 137999716352020) (lf 52232641470487) (lf 52232641470487)) (node (lf 25636487262) (lf 1044909887320227848) (lf 25636487262) (lf 25636487262))) (node (node (lf 14161207443) (lf 819740899860201500) (lf 999917870841004112) (lf 14161207443)) (node (lf 105565801250972) (lf 136354475212858) (lf 105565801250972) (lf 105565801250972)) (node (lf 123160269373646) (lf 137999849668640) (lf 123160269373646) (lf 123160269373646)) (node (lf 3522861) (lf 6125012663782550487052) (lf 3522861) (lf 3522861))) (node (node (lf 51129505521685) (lf 819749695953223724) (lf 51129505521685) (lf 51129505521685)) (node (lf 47834058006599) (lf 9150611991234194735176) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870067985174806694) (lf 1130514568553513002) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3178845) (lf 1071938082557263892) (lf 3178845) (lf 3178845))) (node (node (lf 819750800901554310) (lf 125351036928052) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14832722061) (lf 134699301470216) (lf 14832722061) (lf 14832722061)) (node (lf 2007267) (lf 1130525565817438282) (lf 2007267) (lf 2007267)) (node (lf 123155772432412) (lf 792724804888559654) (lf 123155772432412) (lf 123155772432412))))) (node (node (node (node (lf 1204357) (lf 9328607284) (lf 118759605174360) (lf 1204357)) (node (lf 96218878664867) (lf 116554004594740) (lf 96218878664867) (lf 96218878664867)) (node (lf 16040714443) (lf 137997836746760) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 6124949611188743929864) (lf 2007253) (lf 2007253))) (node (node (lf 11611119757) (lf 15033090059) (lf 130854635896942) (lf 11611119757)) (node (lf 3959873587) (lf 9150566945342316298294) (lf 3959873587) (lf 3959873587)) (node (lf 136904298930377) (lf 134701181485078) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178765) (lf 828759097586614280) (lf 3178765) (lf 3178765))) (node (node (lf 10671546515) (lf 9150449837458353291292) (lf 10671546515) (lf 10671546515)) (node (lf 106115490054320) (lf 981890277923536960) (lf 106115490054320) (lf 106115490054320)) (node (lf 15369789603) (lf 134701584252970) (lf 15369789603) (lf 15369789603)) (node (lf 3375425) (lf 101164465651724) (lf 3375425) (lf 3375425))) (node (node (lf 10671579287) (lf 8486367059599694495788) (lf 10671579287) (lf 10671579287)) (node (lf 57729796874311) (lf 1117009263874359380) (lf 57729796874311) (lf 57729796874311)) (node (lf 16712016073) (lf 16443228344) (lf 16712016073) (lf 16712016073)) (node (lf 3195245) (lf 891795194960723990) (lf 3195245) (lf 3195245)))) (node (node (node (lf 1409359877) (lf 123157517262902) (lf 882806693175001126) (lf 1409359877)) (node (lf 103915460059301) (lf 125359358771252) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916739) (lf 134701181403148) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 7231790284410349322248) (lf 2039929) (lf 2039929))) (node (node (lf 1433759) (lf 1035953265466703883) (lf 122058139484240) (lf 1433759)) (node (lf 101717107957911) (lf 954873077803057210) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066907) (lf 1103500666028621846) (lf 122610245066907) (lf 122610245066907)) (node (lf 3227927) (lf 972881982244192264) (lf 3227927) (lf 3227927))) (node (node (lf 118759605059732) (lf 1035913683047989276) (lf 118759605059732) (lf 118759605059732)) (node (lf 8338874188302428700867) (lf 1026926275271098432) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099005867797004484) (lf 134704671260760) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3162443) (lf 101165002129428) (lf 3162443) (lf 3162443))) (node (node (lf 6644097059) (lf 1035922479141011500) (lf 6644097059) (lf 6644097059)) (node (lf 99135754527523827993837576) (lf 1117015867520909402) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7315693613) (lf 138001998397510) (lf 7315693613) (lf 7315693613)) (node (lf 3473785) (lf 882806692369694746) (lf 3473785) (lf 3473785)))) (node (node (node (lf 73735) (lf 136347495383051) (lf 7969885243834116915238) (lf 73735)) (node (lf 3154468903) (lf 1035927976698921014) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237829) (lf 1103503963892465676) (lf 121510599237829) (lf 121510599237829)) (node (lf 958557) (lf 693629111553441800) (lf 958557) (lf 958557))) (node (node (lf 11879456905) (lf 819740897712701468) (lf 7969885260326791331908) (lf 11879456905)) (node (lf 136902151184567) (lf 125351037157434) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832853149) (lf 138001461231642) (lf 14832853149) (lf 14832853149)) (node (lf 3408169) (lf 1071931485487497224) (lf 3408169) (lf 3408169))) (node (node (lf 8043492070650799079562) (lf 819749693805723692) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14295834821) (lf 109958277021768) (lf 14295834821) (lf 14295834821)) (node (lf 135805324288199) (lf 137999850012710) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539285) (lf 101165002522644) (lf 3539285) (lf 3539285))) (node (node (lf 125355399856260) (lf 100061329932340) (lf 125355399856260) (lf 125355399856260)) (node (lf 1044953874296242312) (lf 137998776573974) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1949872) (lf 1103509465208782916) (lf 1949872) (lf 1949872)) (node (lf 3473791) (lf 12752191520) (lf 3473791) (lf 3473791)))) (node (node (node (lf 352267) (lf 1026930675263766600) (lf 972881984928546864) (lf 352267)) (node (lf 3288702993) (lf 9150485880549023481910) (lf 3288702993) (lf 3288702993)) (node (lf 65426780905495) (lf 138001058529300) (lf 65426780905495) (lf 65426780905495)) (node (lf 3195139) (lf 101166076723208) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 8486322014807327686684) (lf 1220629) (lf 1220629)) (node (lf 105565935550638) (lf 1117019159478976570) (lf 105565935550638) (lf 105565935550638)) (node (lf 123160269275294) (lf 16845832224) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424565) (lf 90169348980748) (lf 3424565) (lf 3424565))) (node (node (lf 103914386186381) (lf 819749697295401004) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217821735768226848774) (lf 123159530094676) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7047274597) (lf 1103509463463952426) (lf 7047274597) (lf 7047274597)) (node (lf 3514795) (lf 891802896239738902) (lf 3514795) (lf 3514795))) (node (node (lf 8486322024707295297670) (lf 954868679756480564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14765605004) (lf 1103473177297993736) (lf 14765605004) (lf 14765605004)) (node (lf 2023651) (lf 138003608223824) (lf 2023651) (lf 2023651)) (node (lf 1116978478555529244) (lf 972868789983707174) (lf 1116978478555529244) (lf 1116978478555529244)))))) (node (node (node (node (node (lf 155653) (lf 900814492534374444) (lf 1044928583045021738) (lf 155653)) (node (lf 162730942447624) (lf 1035933474257109044) (lf 162730942447624) (lf 162730942447624)) (node (lf 5436465223) (lf 1130500272620437512) (lf 5436465223) (lf 5436465223)) (node (lf 2056371) (lf 1103509466550960216) (lf 2056371) (lf 2056371))) (node (node (lf 1663115) (lf 109958276907015) (lf 8560181059691454447664) (lf 1663115)) (node (lf 12953460911) (lf 954863183674900534) (lf 12953460911) (lf 12953460911)) (node (lf 66526426882133) (lf 134700107169812) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326211) (lf 1044925282631090184) (lf 3326211) (lf 3326211))) (node (node (lf 117108525670547) (lf 981870486714007580) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581121) (lf 8412616123096857378880) (lf 1581121) (lf 1581121)) (node (lf 15101313244) (lf 138002265882656) (lf 15101313244) (lf 15101313244)) (node (lf 3408183) (lf 765702106002046988) (lf 3408183) (lf 3408183))) (node (node (lf 990895282651873428) (lf 123156845510700) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 927851487757353094) (lf 1008926177526235220) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 8121032805) (lf 138001461411888) (lf 8121032805) (lf 8121032805)) (node (lf 3506533) (lf 7305658333195195957270) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1335431) (lf 15033524276) (lf 118760007827544) (lf 1335431)) (node (lf 95668988559498) (lf 1117009263874179124) (lf 95668988559498) (lf 95668988559498)) (node (lf 1513254010252492816) (lf 1103509461182251016) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8121147447) (lf 7231754255613330292744) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187979) (lf 1026940571136852058) (lf 999906881764573252) (lf 1187979)) (node (lf 169332575739954) (lf 8486529194683838267446) (lf 169332575739954) (lf 169332575739954)) (node (lf 1794139) (lf 1130500273559961622) (lf 1794139) (lf 1794139)) (node (lf 3326221) (lf 891813890416492552) (lf 3326221) (lf 3326221))) (node (node (lf 12416376981) (lf 8412616103305648078876) (lf 12416376981) (lf 12416376981)) (node (lf 5570650179) (lf 1116998268757917760) (lf 5570650179) (lf 5570650179)) (node (lf 57731139264581) (lf 16845832356) (lf 57731139264581) (lf 57731139264581)) (node (lf 3195205) (lf 8560262104693537964044) (lf 3195205) (lf 3195205))) (node (node (lf 14966841503) (lf 1008916279237083180) (lf 14966841503) (lf 14966841503)) (node (lf 48933703852101) (lf 126458870415446) (lf 48933703852101) (lf 48933703852101)) (node (lf 59930565173323) (lf 138002266783818) (lf 59930565173323) (lf 59930565173323)) (node (lf 3359091) (lf 747682203089240090) (lf 3359091) (lf 3359091)))) (node (node (node (lf 9463472261) (lf 116557561364538) (lf 999900283486847014) (lf 9463472261)) (node (lf 103915728511117) (lf 125351439925300) (lf 103915728511117) (lf 103915728511117)) (node (lf 1744981) (lf 1130496974353940492) (lf 1744981) (lf 1744981)) (node (lf 1693419988130267224) (lf 8191020976244990836744) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 1140957193) (lf 1117019160754192486) (lf 1071984267011932264) (lf 1140957193)) (node (lf 135802102669463) (lf 1035937872303685690) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029609626) (lf 1130534358420930582) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244315) (lf 7969876220142187741192) (lf 3244315) (lf 3244315))) (node (node (lf 50029725442067) (lf 9150566931048665137180) (lf 50029725442067) (lf 50029725442067)) (node (lf 55531042054213) (lf 954873077937373256) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616135) (lf 138004682539118) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178833) (lf 792723704303190036) (lf 3178833) (lf 3178833))) (node (node (lf 11476983971) (lf 1026943871886327852) (lf 11476983971) (lf 11476983971)) (node (lf 119310502125705) (lf 9150621008329054142554) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449960527) (lf 134705074126942) (lf 7449960527) (lf 7449960527)) (node (lf 3375485) (lf 972881983452151834) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1237127) (lf 1026926277217255488) (lf 8191327237512327004198) (lf 1237127)) (node (lf 12819243183) (lf 8043645207327418089526) (lf 12819243183) (lf 12819243183)) (node (lf 9002984002601856041108) (lf 1130534357749841932) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007261) (lf 693629114774667272) (lf 2007261) (lf 2007261))) (node (node (lf 5570224147) (lf 1026906483658752028) (lf 972886377069412422) (lf 5570224147)) (node (lf 172627285393450) (lf 1026940568519524410) (lf 172627285393450) (lf 172627285393450)) (node (lf 14832803997) (lf 137999044706330) (lf 14832803997) (lf 14832803997)) (node (lf 3260715) (lf 6124985642184786214924) (lf 3260715) (lf 3260715))) (node (node (lf 18143888236565) (lf 1026915279751774252) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369674949) (lf 9150566955237920948296) (lf 15369674949) (lf 15369674949)) (node (lf 135805726941351) (lf 1130534359494672422) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490135) (lf 7453376399873705295892) (lf 3490135) (lf 3490135))) (node (node (lf 6912532515) (lf 100062672109620) (lf 6912532515) (lf 6912532515)) (node (lf 12175328519692063694858) (lf 1130480481410842632) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 974899) (lf 1103500669249847366) (lf 974899) (lf 974899)) (node (lf 774704907143184412) (lf 891820483057057824) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 155659) (lf 123156846141484) (lf 96768029753392) (lf 155659)) (node (lf 1400875) (lf 109956934729780) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1103489669972656136) (lf 6375989323) (lf 6375989323)) (node (lf 9224480056518695862450) (lf 1130531064717836382) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9887652990688889487364) (lf 116557292945492) (lf 107764891713604) (lf 9887652990688889487364)) (node (lf 12953460881) (lf 1026920777310191670) (lf 12953460881) (lf 12953460881)) (node (lf 1549304248486510664) (lf 1103509461987557396) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3547567) (lf 7305658325498614562824) (lf 3547567) (lf 3547567))) (node (node (lf 117108525670533) (lf 1116978477548388380) (lf 117108525670533) (lf 117108525670533)) (node (lf 106115691421873) (lf 954868679890862144) (lf 106115691421873) (lf 106115691421873)) (node (lf 6913040483) (lf 134705073340448) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 90169349373964) (lf 3359035) (lf 3359035))) (node (node (lf 1302559) (lf 1116987273641410604) (lf 1302559) (lf 1302559)) (node (lf 1035941177349128326) (lf 1035951073825439828) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835916005) (lf 134701986218032) (lf 136904835916005) (lf 136904835916005)) (node (lf 3424615) (lf 891813891356016662) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1597579) (lf 126450682724363) (lf 118758262374480) (lf 1597579)) (node (lf 1351106279510458380) (lf 7114244148) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 184723389874192) (lf 1103463281961631756) (lf 184723389874192) (lf 184723389874192)) (node (lf 7986798679) (lf 8781280757807751200776) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695889) (lf 126458870685798) (lf 972886383511928902) (lf 1695889)) (node (lf 30239992635415) (lf 954868679756480570) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909840411) (lf 1103489670912180246) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260687) (lf 999900281473581064) (lf 3260687) (lf 3260687))) (node (node (lf 14564139159) (lf 1008922875233206300) (lf 14564139159) (lf 14564139159)) (node (lf 14161584323) (lf 981890278997311552) (lf 14161584323) (lf 14161584323)) (node (lf 13134604257418583777378) (lf 138001863966788) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3211591) (lf 6125012668180596998164) (lf 3211591) (lf 3211591))) (node (node (lf 10625612834976808796176) (lf 1008922876306948140) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 48933166948361) (lf 125351439925334) (lf 48933166948361) (lf 48933166948361)) (node (lf 58830516477995) (lf 134705074077790) (lf 58830516477995) (lf 58830516477995)) (node (lf 3506547) (lf 765702106941571098) (lf 3506547) (lf 3506547)))) (node (node (node (lf 10000375941) (lf 15033524282) (lf 909831589474156582) (lf 10000375941)) (node (lf 846773498580123788) (lf 136347495776308) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 102762974726248130400632900) (lf 1103489670241091596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1121531563521933528) (lf 828744803935240200) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3288473609) (lf 774704901707366428) (lf 108864402489414) (lf 3288473609)) (node (lf 7010591510958326464662) (lf 981901273039798330) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869909) (lf 137999716401178) (lf 6241869909) (lf 6241869909)) (node (lf 3244321) (lf 7969885227341442498568) (lf 3244321) (lf 3244321))) (node (node (lf 85231410240267290920763402) (lf 1117015863360159772) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11953940559313576148996) (lf 8486457146985404858440) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798918) (lf 134702523793446) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3293521) (lf 828753600833699860) (lf 3293521) (lf 3293521))) (node (node (lf 15235113123) (lf 9150611975841031946284) (lf 15235113123) (lf 15235113123)) (node (lf 128106595131529) (lf 1117018066946818148) (lf 128106595131529) (lf 128106595131529)) (node (lf 13503516619794991923246) (lf 138004682752110) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3473789) (lf 108862657576992) (lf 3473789) (lf 3473789)))) (node (node (node (lf 4899086345) (lf 1116998269764829248) (lf 8560262121186212380714) (lf 4899086345)) (node (lf 16040452267) (lf 7822320307239519846454) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 134700106776596) (lf 52232775720983) (lf 52232775720983)) (node (lf 210014640652382) (lf 891787497707929608) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 14161191059) (lf 819740897981153308) (lf 8560262136579375169606) (lf 14161191059)) (node (lf 12953559213) (lf 125359358771258) (lf 12953559213) (lf 12953559213)) (node (lf 12913148743045081579550) (lf 1130534358689366042) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3391789) (lf 666609716033650700) (lf 3391789) (lf 3391789))) (node (node (lf 51129237069845) (lf 819749694074175532) (lf 51129237069845) (lf 51129237069845)) (node (lf 8412670170696942895236) (lf 1117015866312949832) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8781695141208057757862) (lf 138001461362730) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3391835) (lf 8781541973183208931348) (lf 3391835) (lf 3391835))) (node (node (lf 30239724199971) (lf 116553870164020) (lf 30239724199971) (lf 30239724199971)) (node (lf 981897982089117834) (lf 1130485978969063432) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 13651122103079349665842) (lf 1130531063107223622) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 85770967367708) (lf 1044943972181000224) (lf 85770967367708) (lf 85770967367708))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116987274648551468) (lf 107764488896580) (lf 77978150488493595035746308)) (node (lf 90068884478223274941366282) (lf 1035937872303685684) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 1130512367248523272) (lf 7449862223) (lf 7449862223)) (node (lf 958517) (lf 5682227753418909384712) (lf 958517) (lf 958517))) (node (node (lf 11611021453) (lf 119855827861590) (lf 118760007991384) (lf 11611021453)) (node (lf 3959857203) (lf 1008926175512969270) (lf 3959857203) (lf 3959857203)) (node (lf 136903762026697) (lf 1130488178931875862) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227913) (lf 855777396815904776) (lf 3227913) (lf 3227913))) (node (node (lf 10256777031044682629126) (lf 8412580074508629049372) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115624304824) (lf 8486457142587358347328) (lf 106115624304824) (lf 106115624304824)) (node (lf 6913024035) (lf 138004682096672) (lf 6913024035) (lf 6913024035)) (node (lf 3506491) (lf 7305703363693911605260) (lf 3506491) (lf 3506491))) (node (node (lf 2080595991) (lf 8043645201829859950636) (lf 2080595991) (lf 2080595991)) (node (lf 57729259987013) (lf 1026937270387376212) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016101) (lf 1130525564072607792) (lf 16712016101) (lf 16712016101)) (node (lf 3391851) (lf 972881983183716374) (lf 3391851) (lf 3391851)))) (node (node (node (lf 7158066364012550996100) (lf 900819990092513334) (lf 828755801064947750) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 1035947767908483124) (lf 97318390292645) (lf 97318390292645)) (node (lf 5704933395) (lf 1130488178260787212) (lf 5704933395) (lf 5704933395)) (node (lf 16712130743) (lf 6124985639985762959368) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302663) (lf 136354475335800) (lf 111063023091786) (lf 1302663)) (node (lf 11437512780695877238806) (lf 1035933474257109050) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12765570287955624935450) (lf 1130514567211335702) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3227925) (lf 891817188951375880) (lf 3227925) (lf 3227925))) (node (node (lf 14564139145) (lf 9150539909450900865052) (lf 14564139145) (lf 14564139145)) (node (lf 15235342531) (lf 123158188081216) (lf 15235342531) (lf 15235342531)) (node (lf 128108474425541) (lf 138002266619978) (lf 128108474425541) (lf 128108474425541)) (node (lf 3408201) (lf 693635711844433940) (lf 3408201) (lf 3408201))) (node (node (lf 1335331) (lf 9150539918246993887276) (lf 1335331) (lf 1335331)) (node (lf 57729796874249) (lf 1026943874973335642) (lf 57729796874249) (lf 57729796874249)) (node (lf 13355938164155175485482) (lf 138004682702958) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3408249) (lf 828755800259641370) (lf 3408249) (lf 3408249)))) (node (node (node (lf 13221666949) (lf 126453166161978) (lf 7305793449980110340134) (lf 13221666949)) (node (lf 3288719403) (lf 981884780365168694) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400518164) (lf 134699570298892) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1121530463204868280) (lf 7969669054559328321544) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 5436219409) (lf 8412490002516081475612) (lf 118760007204944) (lf 5436219409)) (node (lf 9076653869361651826838) (lf 1117009263874179130) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 1130500273828397082) (lf 15101305051) (lf 15101305051)) (node (lf 3227943) (lf 972852292208951304) (lf 3227943) (lf 3227943))) (node (node (lf 120407060603027) (lf 1035913683316555804) (lf 120407060603027) (lf 120407060603027)) (node (lf 14295802051) (lf 123158724788296) (lf 14295802051) (lf 14295802051)) (node (lf 128108608643271) (lf 1103490771497566246) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424597) (lf 792714903646765076) (lf 3424597) (lf 3424597))) (node (node (lf 94569074278532) (lf 100059450884148) (lf 94569074278532) (lf 94569074278532)) (node (lf 1044945627757707400) (lf 9150621013826612281444) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040927409) (lf 138001863278660) (lf 16040927409) (lf 16040927409)) (node (lf 3383707) (lf 891803990382395424) (lf 3383707) (lf 3383707)))) (node (node (node (lf 900799099506311300) (lf 109960491614280) (lf 101166881570864) (lf 900799099506311300)) (node (lf 1450033) (lf 8412616117599299239990) (lf 1450033) (lf 1450033)) (node (lf 47834326425623) (lf 1103473178103300116) (lf 47834326425623) (lf 47834326425623)) (node (lf 210014640652382) (lf 747687707224096776) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12013756563) (lf 8043600157037493141532) (lf 1044953867785797712) (lf 12013756563)) (node (lf 106115691372719) (lf 125351439925306) (lf 106115691372719) (lf 106115691372719)) (node (lf 1008928926708908190) (lf 138000118136864) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309873) (lf 828747003226963980) (lf 3309873) (lf 3309873))) (node (node (lf 51129237020685) (lf 8043600165833586163756) (lf 51129237020685) (lf 51129237020685)) (node (lf 56630687899719) (lf 1035937872572366920) (lf 56630687899719) (lf 56630687899719)) (node (lf 1908841) (lf 138000118448170) (lf 1908841) (lf 1908841)) (node (lf 3277151) (lf 891795194289324054) (lf 3277151) (lf 3277151))) (node (node (lf 1035923583015338118) (lf 7114014772) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14832672909) (lf 137997836353544) (lf 14832672909) (lf 14832672909)) (node (lf 2007251) (lf 1130534361910591562) (lf 2007251) (lf 2007251)) (node (lf 1026906486276390940) (lf 101166211170342) (lf 1026906486276390940) (lf 1026906486276390940))))) (node (node (node (node (lf 1335429) (lf 109960223064116) (lf 127555698196584) (lf 1335429)) (node (lf 783720904639398026) (lf 123159530078260) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14966972615) (lf 1103500665089097736) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 6272523563778688778248) (lf 2023543) (lf 2023543))) (node (node (lf 6346382602072256233604) (lf 126452897726550) (lf 891820490707484740) (lf 6346382602072256233604)) (node (lf 3691405347) (lf 1026943872557416502) (lf 3691405347) (lf 3691405347)) (node (lf 15101272265) (lf 137999716368406) (lf 15101272265) (lf 15101272265)) (node (lf 3195149) (lf 7231916385199915925512) (lf 3195149) (lf 3195149))) (node (node (lf 12282159251) (lf 7822320292945868685340) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 123158187917376) (lf 1597507) (lf 1597507)) (node (lf 15504007363) (lf 138000119136298) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 104463000535052) (lf 3408193) (lf 3408193))) (node (node (lf 12819095707) (lf 864785693569187884) (lf 12819095707) (lf 12819095707)) (node (lf 44535120453641) (lf 123159932780630) (lf 44535120453641) (lf 44535120453641)) (node (lf 1117020816129425608) (lf 16845881528) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3285391) (lf 8191246163922941165590) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4630585349) (lf 1035927979182309430) (lf 891813892429758502) (lf 4630585349)) (node (lf 95119232770189) (lf 126458870415412) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 137999716286476) (lf 14295916691) (lf 14295916691)) (node (lf 66528440295513) (lf 7305577260705321746440) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1695903) (lf 125353654567012) (lf 127555697705040) (lf 1695903)) (node (lf 105015777091751) (lf 109956934729786) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 1103503964563554326) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277079) (lf 999903580008464392) (lf 3277079) (lf 3277079))) (node (node (lf 118759605059720) (lf 1116978477548617756) (lf 118759605059720) (lf 118759605059720)) (node (lf 1613893) (lf 9150611986836148224064) (lf 1613893) (lf 1613893)) (node (lf 1099005867797004452) (lf 134705073913950) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3195211) (lf 104463537012756) (lf 3195211) (lf 3195211))) (node (node (lf 11208532131) (lf 1008926174841880620) (lf 11208532131) (lf 11208532131)) (node (lf 119310502125765) (lf 8486529214475047567450) (lf 119310502125765) (lf 119310502125765)) (node (lf 1639370194860933164) (lf 138002266832970) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3506553) (lf 891813891624452122) (lf 3506553) (lf 3506553)))) (node (node (node (lf 188423) (lf 136348770959418) (lf 8560181054193896308774) (lf 188423)) (node (lf 7449468971) (lf 100062672142390) (lf 7449468971) (lf 7449468971)) (node (lf 119311307415701) (lf 1130525561656688652) (lf 119311307415701) (lf 119311307415701)) (node (lf 893021) (lf 828747002958528520) (lf 893021) (lf 893021))) (node (node (lf 1204243) (lf 864776894657495068) (lf 8560181070686570725444) (lf 1204243)) (node (lf 16711622839) (lf 126450683002938) (lf 16711622839) (lf 16711622839)) (node (lf 15101305045) (lf 1130511268944838682) (lf 15101305045) (lf 15101305045)) (node (lf 3457321) (lf 8191327221019652587528) (lf 3457321) (lf 3457321))) (node (node (lf 981871590655615114) (lf 864785690750517292) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 15369576645) (lf 1117002666804428872) (lf 15369576645) (lf 15369576645)) (node (lf 128108608413863) (lf 1103500667102363686) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359063) (lf 999900282278887444) (lf 3359063) (lf 3359063))) (node (node (lf 1026915284114751620) (lf 981884780365135924) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 16845668469) (lf 1663051) (lf 1663051)) (node (lf 15973810352) (lf 1103492972668338246) (lf 15973810352) (lf 15973810352)) (node (lf 3539327) (lf 108863999754272) (lf 3539327) (lf 3539327)))) (node (node (node (lf 614411) (lf 1026930675532202056) (lf 7305793455477668479024) (lf 614411)) (node (lf 4362477585) (lf 954863182332723254) (lf 4362477585) (lf 4362477585)) (node (lf 103367511432038939215151174) (lf 138001461182484) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3219847) (lf 104464611606536) (lf 3219847) (lf 3219847))) (node (node (lf 46732801187861) (lf 819740901202378780) (lf 46732801187861) (lf 46732801187861)) (node (lf 105565935550622) (lf 136347495776314) (lf 105565935550622) (lf 105565935550622)) (node (lf 122610177917086) (lf 16845881376) (lf 122610177917086) (lf 122610177917086)) (node (lf 3473717) (lf 747674506507845644) (lf 3473717) (lf 3473717))) (node (node (lf 103914386137229) (lf 9150404810258172526636) (lf 103914386137229) (lf 103914386137229)) (node (lf 98531217821735768159698950) (lf 1026937269984608340) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755017) (lf 1130531061228175402) (lf 66527500755017) (lf 66527500755017)) (node (lf 3375461) (lf 90170020462614) (lf 3375461) (lf 3375461))) (node (node (lf 3288653833) (lf 105558888153140) (lf 3288653833) (lf 3288653833)) (node (lf 120959836651660) (lf 1130494775062216712) (lf 120959836651660) (lf 120959836651660)) (node (lf 2023635) (lf 134705744511056) (lf 2023635) (lf 2023635)) (node (lf 1116978478823964700) (lf 1044926384021766182) (lf 1116978478823964700) (lf 1116978478823964700)))))) (node (node (node (node (node (lf 286725) (lf 954857688331354156) (lf 101166882258992) (lf 286725)) (node (lf 162734700625958) (lf 105560230330420) (lf 162734700625958) (lf 162734700625958)) (node (lf 6376005711) (lf 134702523547656) (lf 6376005711) (lf 6376005711)) (node (lf 1859795) (lf 1103512765085892696) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 109960223342664) (lf 972874282441506864) (lf 1155085)) (node (lf 106114751766673) (lf 9150539923744552026166) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426882121) (lf 1103500665894404116) (lf 66526426882121) (lf 66526426882121)) (node (lf 3350935) (lf 828753600028393480) (lf 3350935) (lf 3350935))) (node (node (lf 10537312389) (lf 123155771768860) (lf 10537312389) (lf 10537312389)) (node (lf 21475369008) (lf 8486403099391829803072) (lf 21475369008) (lf 21475369008)) (node (lf 15101313240) (lf 16442327072) (lf 15101313240) (lf 15101313240)) (node (lf 3424567) (lf 101166076755980) (lf 3424567) (lf 3424567))) (node (node (lf 990895282651873420) (lf 1026915279751823404) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 8486430125394151096454) (lf 8412697198885266473044) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258185) (lf 1103490772168654896) (lf 7047258185) (lf 7047258185)) (node (lf 3539301) (lf 8191102048734865047574) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1597575) (lf 125351036878859) (lf 107763146031172) (lf 1597575)) (node (lf 1417261) (lf 119852807929908) (lf 1417261) (lf 1417261)) (node (lf 1513254010252492816) (lf 1130531058946473992) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 974951) (lf 630578719991365640) (lf 974951) (lf 974951))) (node (node (lf 1187975) (lf 119856096428122) (lf 1044942878038360132) (lf 1187975)) (node (lf 1387172460461703188) (lf 1026920777712959542) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 52233044189211) (lf 134702523662358) (lf 52233044189211) (lf 52233044189211)) (node (lf 3162383) (lf 909828288926007304) (lf 3162383) (lf 3162383))) (node (node (lf 14563860629) (lf 8486403079600620503068) (lf 14563860629) (lf 14563860629)) (node (lf 6644392003) (lf 1008926176184057920) (lf 6644392003) (lf 6644392003)) (node (lf 59930162520133) (lf 16443228324) (lf 59930162520133) (lf 59930162520133)) (node (lf 3227973) (lf 7305586274501646270484) (lf 3227973) (lf 3227973))) (node (node (lf 999903581552459926) (lf 8412616112101741101100) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 57729796874309) (lf 15033253974) (lf 57729796874309) (lf 57729796874309)) (node (lf 59930564976683) (lf 16443179088) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391859) (lf 101165404782618) (lf 3391859) (lf 3391859)))) (node (node (node (lf 10000343173) (lf 119856096297018) (lf 1044936279760633894) (lf 10000343173)) (node (lf 103915460010125) (lf 1117018059967332404) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132995624981) (lf 134702523580428) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905775456441) (lf 8559955857719852957704) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214731789) (lf 136348770959466) (lf 891820491110137924) (lf 2214731789)) (node (lf 105015642841239) (lf 109958276907066) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224362949183415074970) (lf 134700509429786) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3277083) (lf 8560172030501967134728) (lf 3277083) (lf 3277083))) (node (node (lf 50031738724379) (lf 1026943870812586012) (lf 50031738724379) (lf 50031738724379)) (node (lf 46734143692805) (lf 8043735289215570313288) (lf 46734143692805) (lf 46734143692805)) (node (lf 61029942616103) (lf 1130496976098770982) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211601) (lf 101166076821524) (lf 3211601) (lf 3211601))) (node (node (lf 12013854883) (lf 1035951071141085228) (lf 12013854883) (lf 12013854883)) (node (lf 128106595147913) (lf 1117012562409242714) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960495) (lf 138003609010270) (lf 7449960495) (lf 7449960495)) (node (lf 3391869) (lf 7305793443383040573466) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1368199) (lf 1026926277485690944) (lf 828759099868315690) (lf 1368199)) (node (lf 16040468655) (lf 1008911881861595190) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 1103464382010146836) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007229) (lf 90169080545288) (lf 2007229) (lf 2007229))) (node (node (lf 10134659219) (lf 1035913683047710748) (lf 999907975236288582) (lf 10134659219)) (node (lf 172627285393434) (lf 1035947767908483130) (lf 172627285393434) (lf 172627285393434)) (node (lf 1810589) (lf 1130522264061280282) (lf 1810589) (lf 1810589)) (node (lf 3309867) (lf 828743704692031500) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236557) (lf 1035922479140732972) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295801989) (lf 1026943873765376072) (lf 14295801989) (lf 14295801989)) (node (lf 131407143297191) (lf 1130500274902138922) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178841) (lf 891794095449096212) (lf 3178841) (lf 3178841))) (node (node (lf 3691372583) (lf 1116992771199516724) (lf 3691372583) (lf 3691372583)) (node (lf 99740291233317385788735498) (lf 1103463281693196296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811091) (lf 1103503967784779846) (lf 811091) (lf 811091)) (node (lf 85771235573788) (lf 107757508788256) (lf 85771235573788) (lf 85771235573788))))) (node (node (node (node (lf 548875) (lf 123156846174252) (lf 972874287541846064) (lf 548875)) (node (lf 58827026571307) (lf 981894675969933364) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731147) (lf 1130511267736879112) (lf 7449731147) (lf 7449731147)) (node (lf 991349) (lf 1130534363252768862) (lf 991349) (lf 991349))) (node (node (lf 9887652997286160605194) (lf 123159530496084) (lf 108864403341382) (lf 9887652997286160605194)) (node (lf 864788446912544912) (lf 1035927976699150390) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 123709622493385) (lf 1130531059751780372) (lf 123709622493385) (lf 123709622493385)) (node (lf 3383707) (lf 747672310303211528) (lf 3383707) (lf 3383707))) (node (node (lf 954848892909928580) (lf 864776896133988380) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691389105) (lf 8043735284817523802176) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 138003608223776) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 972867688861466636) (lf 3391803) (lf 3391803))) (node (node (lf 2214846491) (lf 7379562415175108132908) (lf 2214846491) (lf 2214846491)) (node (lf 1646665) (lf 123159530258516) (lf 1646665) (lf 1646665)) (node (lf 128108608659657) (lf 138000521101360) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457383) (lf 101165136740374) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1335443) (lf 136347495333899) (lf 127554355527760) (lf 1335443)) (node (lf 1351139265060642858) (lf 136347495612468) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 1728595) (lf 1130484879725854732) (lf 1728595) (lf 1728595)) (node (lf 7986798647) (lf 5534689829625983565832) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302667) (lf 126458870415371) (lf 999907981276201030) (lf 1302667)) (node (lf 1396146124410372118) (lf 105558888153146) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 50033349713947) (lf 1130511268676403222) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293455) (lf 1044936277747367944) (lf 3293455) (lf 3293455))) (node (node (lf 12416360585) (lf 8412670146501176623132) (lf 12416360585) (lf 12416360585)) (node (lf 15235326147) (lf 9150566950839874437184) (lf 15235326147) (lf 15235326147)) (node (lf 13134604255219359170628) (lf 134703463301190) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3227975) (lf 828747003763834900) (lf 3227975) (lf 3227975))) (node (node (lf 1297054836638056464) (lf 8412670155297269645356) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 57729259970569) (lf 1117018059967332438) (lf 57729259970569) (lf 57729259970569)) (node (lf 13355938164705535475786) (lf 138003608961118) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3539315) (lf 828753601236353050) (lf 3539315) (lf 3539315)))) (node (node (node (lf 11074117765) (lf 125351036928011) (lf 972881984257458214) (lf 11074117765)) (node (lf 846771849111306380) (lf 900819985864540214) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726248130400632852) (lf 1103490769752735756) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1121531563521933496) (lf 7231799291609604079624) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 5435957257) (lf 7084324429206577840156) (lf 972886383914582086) (lf 5435957257)) (node (lf 9076653869361651925158) (lf 123159530078266) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869853) (lf 1130494776270176282) (lf 6241869853) (lf 6241869853)) (node (lf 3277089) (lf 8191246156226359771144) (lf 3277089) (lf 3277089))) (node (node (lf 85232590831888008332066826) (lf 8486529180390187106332) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13490495683) (lf 954873079279550536) (lf 13490495683) (lf 13490495683)) (node (lf 108203214782563847118798886) (lf 138001058676774) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3342673) (lf 7305658332095684329492) (lf 3342673) (lf 3342673))) (node (node (lf 8338730055520019054755) (lf 1035922479409578028) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 128107668906121) (lf 126458870448230) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911055) (lf 1103490773510832196) (lf 16040911055) (lf 16040911055)) (node (lf 3506557) (lf 11006509088) (lf 3506557) (lf 3506557)))) (node (node (node (lf 9740205138888510980100) (lf 1116998270033264704) (lf 104465954111536) (lf 9740205138888510980100)) (node (lf 12819226791) (lf 900819986804178998) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 137998641659924) (lf 48934106488855) (lf 48934106488855)) (node (lf 25636552814) (lf 74772159660040) (lf 25636552814) (lf 25636552814))) (node (node (lf 10403111059) (lf 7379517370382741323804) (lf 8781623065464292442182) (lf 10403111059)) (node (lf 12953559197) (lf 126458870415418) (lf 12953559197) (lf 12953559197)) (node (lf 123710025195727) (lf 16443015200) (lf 123710025195727) (lf 123710025195727)) (node (lf 3440941) (lf 7305586270103599759372) (lf 3440941) (lf 3440941))) (node (node (lf 51129237069837) (lf 7379517379178834346028) (lf 51129237069837) (lf 51129237069837)) (node (lf 1630279) (lf 8486529204579442917448) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 1130511270018580522) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3440987) (lf 972858889278717972) (lf 3440987) (lf 3440987))) (node (node (lf 88859811120685952352403462) (lf 119852807700532) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832722117) (lf 1103466580228128776) (lf 14832722117) (lf 14832722117)) (node (lf 2023669) (lf 1130534361642156102) (lf 2023669) (lf 2023669)) (node (lf 981870489734168604) (lf 127550328799264) (lf 981870489734168604) (lf 981870489734168604))))) (node (node (node (node (lf 1106053) (lf 1116987274916986924) (lf 108864000524358) (lf 1106053)) (node (lf 90068884532267570048622602) (lf 109958276907060) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13893198023) (lf 1130514566271811592) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 630578716770140168) (lf 2040053) (lf 2040053))) (node (node (lf 10537246853) (lf 119856096297046) (lf 122058542874718) (lf 10537246853)) (node (lf 3557187619) (lf 8412697182392592056374) (lf 3557187619) (lf 3557187619)) (node (lf 14564368585) (lf 134700240994326) (lf 14564368585) (lf 14564368585)) (node (lf 3260681) (lf 7231889363602151653384) (lf 3260681) (lf 3260681))) (node (node (lf 10256777044239291965446) (lf 8486367050803601473564) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 106115624304816) (lf 954868681233039424) (lf 106115624304816) (lf 106115624304816)) (node (lf 15504023779) (lf 134701315817510) (lf 15504023779) (lf 15504023779)) (node (lf 3522875) (lf 104465953816588) (lf 3522875) (lf 3522875))) (node (node (lf 6375596059) (lf 1008911881190506540) (lf 6375596059) (lf 6375596059)) (node (lf 40136939708425) (lf 9150611997831264501844) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241481) (lf 1130531061630828592) (lf 15638241481) (lf 15638241481)) (node (lf 3441003) (lf 999903580947988502) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1089541) (lf 100064618528822) (lf 828759099599880230) (lf 1089541)) (node (lf 103915728511147) (lf 119853881704500) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107619411) (lf 134699569905676) (lf 6107619411) (lf 6107619411)) (node (lf 16577781943) (lf 6493920521460625080328) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433735) (lf 136354475212811) (lf 1071967774337515594) (lf 1433735)) (node (lf 1396180759362191382) (lf 105560230330426) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 122610379350171) (lf 134700241387542) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162391) (lf 909831587460890632) (lf 3162391) (lf 3162391))) (node (node (lf 101165137297544) (lf 123155771998236) (lf 101165137297544) (lf 101165137297544)) (node (lf 14161633475) (lf 1117015865776078912) (lf 14161633475) (lf 14161633475)) (node (lf 125909316706469) (lf 16443015248) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457353) (lf 90169885851668) (lf 3457353) (lf 3457353))) (node (node (lf 2886000675) (lf 123156845740076) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745161) (lf 1035951074228093018) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742821) (lf 138001864179780) (lf 7315742821) (lf 7315742821)) (node (lf 3424633) (lf 7305703371390492999706) (lf 3424633) (lf 3424633)))) (node (node (node (lf 13221798021) (lf 9060565050) (lf 882796791798988838) (lf 13221798021)) (node (lf 3288719399) (lf 123157516599350) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530437) (lf 137998105182220) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056411) (lf 8191029983444245594120) (lf 2056411) (lf 2056411))) (node (node (lf 9731940489) (lf 774704904928591900) (lf 999917877283504216) (lf 9731940489)) (node (lf 9076653868811560468630) (lf 119852807929914) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14832853205) (lf 134702523695130) (lf 14832853205) (lf 14832853205)) (node (lf 3260711) (lf 999873890375827464) (lf 3260711) (lf 3260711))) (node (node (lf 120407194820755) (lf 9150620974244193681436) (lf 120407194820755) (lf 120407194820755)) (node (lf 15369543875) (lf 1026930672914841672) (lf 15369543875) (lf 15369543875)) (node (lf 131407277777095) (lf 1130512369261789222) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473749) (lf 882806691967041556) (lf 3473749) (lf 3473749))) (node (node (lf 125355869642914) (lf 900819985864507444) (lf 125355869642914) (lf 125355869642914)) (node (lf 8560262138234951729288) (lf 1117018059967381604) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1949928) (lf 1103500669115629636) (lf 1949928) (lf 1949928)) (node (lf 3408255) (lf 91264834125856) (lf 3408255) (lf 3408255)))) (node (node (node (lf 106507) (lf 981894679258415176) (lf 1044936280431722544) (lf 106507)) (node (lf 4362477615) (lf 8486403093894271664182) (lf 4362477615) (lf 4362477615)) (node (lf 52232641372183) (lf 1130496974890811412) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162371) (lf 765702105733611528) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 1008906382558543900) (lf 8560289168072744091736) (lf 14161240211)) (node (lf 106115691372703) (lf 1117018059967332410) (lf 106115691372703) (lf 106115691372703)) (node (lf 123160269373598) (lf 138000520839200) (lf 123160269373598) (lf 123160269373598)) (node (lf 3375413) (lf 855768600991186956) (lf 3375413) (lf 3375413))) (node (node (lf 86322065875085) (lf 1008906383632285740) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 9150620998433449492552) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755045) (lf 1103500667370799146) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 747687708163620886) (lf 3318163) (lf 3318163))) (node (node (lf 1035927981061849222) (lf 136347495383092) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14765605060) (lf 134701181370376) (lf 14765605060) (lf 14765605060)) (node (lf 2007219) (lf 134704670638160) (lf 2007219) (lf 2007219)) (node (lf 1035913685262712860) (lf 891803996690890790) (lf 1035913685262712860) (lf 1035913685262712860))))) (node (node (node (node (lf 1597573) (lf 109960491499572) (lf 130854233079918) (lf 1597573)) (node (lf 783720904639398026) (lf 1026937269984591924) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16040714439) (lf 1130522262853320712) (lf 16040714439) (lf 16040714439)) (node (lf 991351) (lf 6493884492663606050824) (lf 991351) (lf 991351))) (node (node (lf 647199) (lf 126450683002891) (lf 909834889216999492) (lf 647199)) (node (lf 12282388643) (lf 1035951071812173878) (lf 12282388643) (lf 12282388643)) (node (lf 16711950553) (lf 1103473178237517846) (lf 16711950553) (lf 16711950553)) (node (lf 3244301) (lf 792708306576998408) (lf 3244301) (lf 3244301))) (node (node (lf 12282224791) (lf 900805693153017884) (lf 12282224791) (lf 12282224791)) (node (lf 4765294659) (lf 1026926274868330560) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 134701986906160) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 882782498147827724) (lf 3440961) (lf 3440961))) (node (node (lf 14966579355) (lf 9150449846254446313516) (lf 14966579355) (lf 14966579355)) (node (lf 57730333745223) (lf 1035947767908483158) (lf 57730333745223) (lf 57730333745223)) (node (lf 61030211084387) (lf 134703329247300) (lf 61030211084387) (lf 61030211084387)) (node (lf 3309935) (lf 1044917583902015510) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1409392645) (lf 1116992772475125814) (lf 909828290939273254) (lf 1409392645)) (node (lf 103915460059277) (lf 15033253940) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569923) (lf 1103473177566429196) (lf 14698569923) (lf 14698569923)) (node (lf 13872496543863466164312) (lf 7453151213295266594824) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1695919) (lf 1117018061242564708) (lf 999917876880851032) (lf 1695919)) (node (lf 105015777091735) (lf 981894675969933370) (lf 105015777091735) (lf 105015777091735)) (node (lf 120410684874907) (lf 1130525562327777302) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326231) (lf 1071961174046523400) (lf 3326231) (lf 3326231))) (node (node (lf 118759605043336) (lf 1008926173768138780) (lf 118759605043336) (lf 118759605043336)) (node (lf 46734143692867) (lf 1035933474525855808) (lf 46734143692867) (lf 46734143692867)) (node (lf 1099004218327990436) (lf 138003608797278) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3260747) (lf 891794094777696276) (lf 3260747) (lf 3260747))) (node (node (lf 11476967587) (lf 8412697176895033917484) (lf 11476967587) (lf 11476967587)) (node (lf 128106595147973) (lf 1026940568922259546) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 16845881424) (lf 1957999) (lf 1957999)) (node (lf 3539321) (lf 101165405175834) (lf 3539321) (lf 3539321)))) (node (node (node (lf 319495) (lf 900825487650652224) (lf 972868784883367974) (lf 319495)) (node (lf 7449468967) (lf 1116992771199549494) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 1103509461450686476) (lf 121510330671253) (lf 121510330671253)) (node (lf 208914994790492) (lf 7231817306008113594376) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1543675923) (lf 900805692213329948) (lf 972885277557784644) (lf 1543675923)) (node (lf 16711688377) (lf 7114244154) (lf 16711688377) (lf 16711688377)) (node (lf 1843421) (lf 1103490770692259866) (lf 1843421) (lf 1843421)) (node (lf 3162411) (lf 8560262102494514708488) (lf 3162411) (lf 3162411))) (node (node (lf 981870491076804746) (lf 900814488306352172) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 125908377215173) (lf 1008926176720928840) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407143526599) (lf 1103503965637296166) (lf 131407143526599) (lf 131407143526599)) (node (lf 3408215) (lf 104463537405972) (lf 3408215) (lf 3408215))) (node (node (lf 125355869642884) (lf 123157516566580) (lf 125355869642884) (lf 125355869642884)) (node (lf 58829979639883) (lf 16845881461) (lf 58829979639883) (lf 58829979639883)) (node (lf 1900720) (lf 1130514570432561222) (lf 1900720) (lf 1900720)) (node (lf 85770966892555) (lf 12348686368) (lf 85770966892555) (lf 85770966892555)))) (node (node (node (lf 1155211) (lf 1035937874518523976) (lf 882802289357127728) (lf 1155211)) (node (lf 11215908654132681342992) (lf 1008922876978036790) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 103367511405016791359471638) (lf 1103489670777962516) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3227907) (lf 891802895300214792) (lf 3227907) (lf 3227907))) (node (node (lf 10182981046450943836164) (lf 9150404801462079504412) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 105565935485086) (lf 7822320312737077985344) (lf 105565935485086) (lf 105565935485086)) (node (lf 123710025212121) (lf 134703328296992) (lf 123710025212121) (lf 123710025212121)) (node (lf 3506485) (lf 101164465258508) (lf 3506485) (lf 3506485))) (node (node (lf 121506572181645) (lf 900814488306401324) (lf 121506572181645) (lf 121506572181645)) (node (lf 113812943986883) (lf 1035944469373567060) (lf 113812943986883) (lf 113812943986883)) (node (lf 8121032807) (lf 1103512761998884906) (lf 8121032807) (lf 8121032807)) (node (lf 3391845) (lf 972867689532555286) (lf 3391845) (lf 3391845))) (node (node (lf 7046832167) (lf 981890277923356724) (lf 7046832167) (lf 7046832167)) (node (lf 14765555852) (lf 1103475376321282056) (lf 14765555852) (lf 14765555852)) (node (lf 2023603) (lf 138004279394384) (lf 2023603) (lf 2023603)) (node (lf 94567328546860) (lf 792727003911815210) (lf 94567328546860) (lf 94567328546860)))))))
set_option maxRecDepth 524288 in
private def p37227 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6b436486790d4e028c8f191baa3e31b1c34482430cc60c0c17f8c6585b20c6a363c6c7015e47c2363cc650d12485c68a80c704ca01dc90c8d810d8e47c405a81a5034206747078cc519da059c071805d23c647b490180a304b635940f982ab243b044c900d2010d6d47c6344921704ca47c2363c689242e099436391f1a3e20bfa363cc650d12345401791f919da059c90c8d810cc6093c0de8d6504b6017c01980c723da01dc32b80bd034a06841f68e0f198a37d48f180e3095a1b1a90dc7c30d8548663449217046a351290bc663242b0934128808304d64842909c251242306fc112472b8f821caa907c40500c248360cb873f8146468435346c7829e028c361867d8f861aa2005c14f0d861b1c33e86810d521cfc051800b07c11a263448db4a3af198c8eb520b85fe03041828401035a028c904d1e70d91481e32b91ff810205728fec30304ca0c6a8fbc6050bf2019403382d323a51a268fb86891b320c3c17f91fb81520a3a344d1ef1b021a246a2822918ca013c03f91f71a2a47ec61591ff02c602748fe91dea3ff016c06891ed04aa01ec8ff81a51c1e478c902c0a324071a9c900c6790d9206ba8ffc30323fb0af40fe8d64a3f7013c03f86630cc2035c0ea809d005e04bc0c291f9833a47028fbc0ab016247bc6c0868904ca36646a2822918ca013c04e826f1aca02ec02781d5005e47048fb81fd025e30aa8fbc6630cc206128fac6b70f821a42359c6cb0f861aca344c68903ae35128f9c7d50f4947c61878db4a3df020c8f751c781ba038c8e35143810a450a3cac7c90f291b6636c80a30d061aba8f4c65723d147be135822083af075c00e81dea3db063432b818f032233b466291eb810247a28ddc4fd1c1d1a2634491d3237547a60778160a3cf1f0435351e5809a02728f1c657082210348f0cdef22ba37d28e9c0b5016e0c0a8ddc68923be478413782651aca36640fe8c2b23a646ec03a51e18d120bec18181a5033a47846158db5061e36640fe8d65239235128f0cdb51a2a33b43318661026a04bc2818c93030a059446951df815202ac18151db80ce476613791c9837a07ca5f0c06323b11a2634485f90be22f8416e864e97c31a245f0864b1b692056033826f037a07d2344c5d70b2e175c8ed89d317c226ac40a8c2b0b162744289862723921e3434487d90cdd47262ba91c90a9947762748504902b20548e991d98cc647628edc57517c2120470851d980ea04d405491d78156036c8eac31b05fd474e30085f10092012c29f51d1809601d28e4c39d1c01384630f866f1c13443431f4be18bf217c47048be1237647243268e1113560ec470051c997c216548e489d2a39f01a41948388a39b007c8e5c03303a947262ba8be1237638244d5858b13a2189c289866f0fb21a243c6854d073238028e3d1c119d946ee2cb91baa38b19bc347c7d30d1e470e3e2865ea37718042f8835d0a752f868dd8be0a383195c8dfc08102c12f868de8e090c0217e46628be11c2215ac32b91bf08da11bc7078def034a107427e51bf8afe26ea5f0cbe10aea444630f9110a37b0af46da51bb857e36d217ec5750bad0bee17e80bb05f546e613985d3236f02f417f470b8c360d6c27184608d1b1a3438551b585ce1c3434786f7054945f68be870c8393071c0e4860ca2d70bbc273916aa36712648d8c61705be1942345c68b0f7946be17791ad8c3619aa8d5c09307fd46a630f8670a2eb45d438651a78f6a46963e486f8a3471edc344871f060d468633c919f8e8a109a8cec62d06ea11f28cdc6352333185c16e8650a32f06948c482fea32b18d430b82db0ca145ce30b9172a327070c01a51918d1e1c6a8c7c62b0ce1463638d87038faa1c0a8c5c4e50cd5462605f84faa30f12848b851858b36175a8c1c4db0cd5460608481848df71bec18486890e3d45fe3e9917d8faa1bda8bdc2a7228f197c8a386faa2f3183c321517789b219aa3d4c7a90bd91d563dc87548ed71f543b551758faa1eca8b9c5910c9945c630b859b0c991d763ea875ca2df1ee437d516d851a0a14060516b8126061a891c6010be6448a8b4c2ef0cd50876135821ca2cf09a410f516589c60d941fb51638c3214ea8b0c62b0561457e3098483086211328aec085082e0cc41f6515ba2b63b541cd8ecca2b7454c76c839f1d95456605480ad09e9455e20e81a309e94556176866aa2a70ec41cc8ed0a2a301a41c2514f801200140008405073211bc1bb8115229b1cc48a5c79d0d7915562aa855b0c19452632f8781228f1ee43e541c38382070c306514580d2105c1c2514388320fb28a0c0690c9a18cc1c6513f8bae177c133913d8842030289dc4df07f544e62018428a26f137c1ff46558936195289ac6170ca944ce03180db00e944c603183cd00e944be212912d8e561f043a244f7982e12b461144f389ee02f4279512b8cbe0c1c3e387c90e3944a6273912785e219aa892c6030bea448e177912189ce19aa88fc7d50f8944761368220a237183c320852d22331ed43bfc7c90efd445e30185f5222b137c33551138c1e187c2b785730aea16fc888c641221f19bc886c7b322171f543e9510981ee056a883c6070bfa15bc2b4827103e5441630786250c85440e21d843d0069440614d82e4a1ff10dc25850fd963a121c58150fb9516121c53950f983d6081a31fc60f0c7d) (ReplayFast.packedGroup 6 0x46420d4c6630cc203ec0c281a911d24a1448541a99992034433080fb10ae336416c82ab0be2180c61792df08c62c5c0d48cdb057a0afc6678c950272017c9408063008a035c35b80750f820e3c672874508592c5e58b8a06a5bf215c66c813517e207f496ecccf057a336a58bc0fd162d494e03f80d90486494a96dd2ad0e3d4b660e2826904494b5e66781fd19a94b5613181f2a5a71904968c65f0f6a1f243e352cf8dfa4b363d186dca38f028c8e3806ea597006c02292c58316057a960c46d174d47663318125062927d616f83148d171a2c3ac49e584c6472242bc9e510ae19844fa850915e127d66ce8af113ea185424f849d05c22bf456385892581215e4f289f510ae4764962819d25930c0c963c26525754b0632b8ae905be4b0457e52c58cc619842f8860318d6061448580fd15a6118c2498af0a3b3232466c8ccd11924b0c66a91d9199e07f40978bf0a5870c3c17d52c1a57a46d63d987d50fa646a42758ade93cb46d494289e4a57f1bdc152c61505494af630f8640a57709cc2ed52b98102195c0b0815d0cc61984017801b01d20754121818aa56f1f5c3b6c7c90ed946d614d92b70c2a46d295bd2b9231e4adc3eb52b98cae28dc2758a2ca56f1f24387928ea56b189432082b103fe0c1a959d2270dc54ac62df85d8a55f0b6416852ad8f721eda357c6af01454aae66d91e919554aa68f48cd88ea71f243a952a78c2a0a5415352a587da36f2951c2251ad94a861878cd8a3230b9c386c30723221c3294fc29505494a766de840f1b994a660409298a537067418152998446088401780bb23814a5e2bb911aa3d3066c8f452918102195c94852938102195c01c803b189631f4948c0e902ee057a947c29b05cd4a363ea87d32351475e307829505ce1c343ea87b30c81475666985ab19c5077e0ef9288932702a48eb41df83be09d433182731326475227bc4f717e148fe13a85de932709cc0ef91ef04ea198c05e818d033a06840d285d3243a0c6c91f856705f60aac4c98da31b5e104413b827d195233644cac47701c604624c9c657132a264c2758daea45f095412b8d46a37b108427c4d7180ba35e46b8922f033246f2936c411081a49b2630c1a1057e0c0a61ac0d72499232607491f883bf09d494685db04e6198c330928f251602f40ce85d311920614083812f04ea176c61a8273251602f42e98c611a32358c2c581de98c309cc94580bd0ba602d415e855903e606f46a14c3584062ff45fc81bd03a923262df8c351192233446c8615052a187c337917f054930d605e80a9015e30d409791e518c24a440b38cf317ea15641018d12a523333c5f88559040633aa630cc4117ca15641018c60a3cb02a405791e4986b198432b8c2f013a007c02883ed07ed30be9489293185e059461a529382e2059c635529198de33240b58c38a51b198c33092890b7e09cc946812f251e4a2c0ce8185252216fc32b9293138626344b59295828e4a1630a9284a527183c0ff9110a523232446c81ff0c2a4442947c2df05ba0bea946d28904e64a2c1398661017a06840d285d303fa07fc5f68c23184e155c60a850508ee26da915d22b0ba54a2e18182d905fd4a2613a85daa50f34140c88cb4a50b0a548da525da4ba32540c78c98a507063467a818f0322334c8f48ca2a503044c07180df18d549fe02f86ad0dae028c2e481eea4fb0854051867d0dc149ee32b8d7322ba35c293cc1b70a9607ba93bc7b10da949d61148d1ca4e71b34938c7b10d2949be32b8c1722ba3052936cd5922ba355a08cc05d0146488c08c526b81aa028a934c7d50e19499e19583fea4cb02f418152638cae45746f1526181a203345fa525f8c2a0a948d38640a4bb06440ca8cc8a4b71f0c34e52598cae333c671854b22ba338288fc5ed0cbe447c3d246df8d4e1b7c051814904311a3e3478670a4af378c9288dfaa4ab14b48f9c5ed23e61df2929c04f0139494620e923aa49f1a9c3e0869aa49b01fc022809ca497198c330924982460612923c40f0826377a343c73301461a1c35852458d56028a921c7b10e5d490602f80611aad48fe33186050bf20b4c18d82faa47b0c8c23b837ca477195c27e5239805e089291bc26b044948d632b840f0826362c8ae8d88a46716ac19184ad07cd47a604091e8a46345746f4522f81ba038c8fc8cd2a45b038c340522b88021bd2914d22301451a0634080a2a44f1ec435d522588ee32a2911c6bb0f621aaa340c6810d591bd605186af04fe1a0e34186f4a443487c67481991929487e0ca8197197d487603c807b19a548662e08966a3e31f0435b51ed8b2615a28f3c05d2409471e8f38690a37b11dc08c4d6584de019c15e81f29a5b198c05491d4992734b45fc83971a611b1e18281ac8d130c3c15e82fa8cf319e46a246818d021af408946798d8e1a2411e82431b02366403d82550cf206340d281a1033a383c6628ced1a2a478c02e80d1014646f46498d649b6b0c1415582fa992703440fe8c2b1b6a324c90146798cf2058c9038ced0d8e1a241218d99237a35940fe8c2b1b6a324e0978d1502ca324a8dec06704de06f48de81f2a377065408946799a2a1b1c34482431b3247b406891f104de359402f8679055636d415f8cc5238e487233cd1f104de359402f80bf0d8e1a241218d9901a247b411e8d8104aa01ec32b82fb060a)) (q (ReplayFast.packedGroup 6 0x324e3ce86cf035d31be0658697192631ba6a9d2e119a9324e35686630cc21a740c380cb031a02ec057805b0cae00f4649915d07e2026c6e88dd5044210146b7825b0145324e05d8d3503fa324a637c6630cc21a740c381850176016c035806f03fa31bc69a8c93a5be362a637c04d017a02bc32b915d07da0fc4649809b2395226e33186610d3a061c0b180cb031a016c32b8ccf00f2038c32186b70d761f043d886910d8a053c44d8d5922ba0fc46ab8d5b1aa60e7401e806e913712b4363cd61034a354234ec19d24123544984819f017a02ec95c93210d8e478c34e46c78cc201ec03e927b08ee141444d469da57206746b6819d25264c4499091c9261206740c680bd017602d4057805b0cae1a740af802f006203741f681130d7a1e743568731014609740fa8dbd1b9a150c2b3923d1b751a7603586c7261e0674363932302c6063402d80a30d4e31bc3e0869d0d9208a40d78cf6a64709546c246c782c64c84984814102ba067c0ce818d017a02ec02d86610d8e4c4463780a304ba084c6e685d30ace14146dd92c588ee2b62637d1c92612063402d86a70d561f043d886c90d76044c06f81af18724a4463746c782c64ae40a0815d031a016c04380c50d3a089c10780a30d4e1f0436486c7037a4b140ea469d818a4c848e49309033a063405e80b500b6022437c869f0d3a0e3c3d887c30d761aa408b80a308ee09746dd8dcd0ace0e2a990c19f033a371a707c0bd0176102c2078de91c1e4c7e2b385d2a3934724904819d1aa149b632b926ca3c71054203841123c64c762e985671bc54726155819d239234a298dc0bd015e016c03586571a6a45741f68d31063a0cac23b8c9306ed472605d80b523914c662b38d30a62f0e5c1bc53138a8607d2982c0bd017615642e95209833a47a4655806b260a4824987c0cb24c233da904d305241205040ae819f031a02f405d805b03fa33dc69093010f3a4c4a986c41523c54c160a0815d033a08049828d29261a372a689d30f1a254c56682915d1a054c4e36786bd031a02bc02d8657022603740af8163035d4c16182930499e333d45ee8cf0a623032c0678d08a61f175468a5305a41205040ae819f033a063405e80bb015e016c32b8cfd1a52032c5ee8d6d26021e7435e86cf022606b406e9304a41305040ae819f033a063402d8cfd1b8e07f410081e7019636146948dcb17ba35b403d930d060a17546e68415014648240d8530d97ba35b405e80bb015e198432b92df0baa37342d58dbd24cf499c1f6530b83fa3612984d1e9033a32aa983c657081a104465a915d19654c160b1815ea6071034203841124c636f2363c18d015202ec331824f19e21b1c147530184b606dc03d86ad0dae028c0f785430b86174c8f18e0ea423099494d467d802a028c33e867a9a4334846b3808324214bfe15f92c2a5fb099c2e94bdd837e2f7297dc3ed1b151c9e3d88726a5f3075c0ed92f7837e0932399c7190e654bd603f82390441493e92780a2a5df013c11e81bf03a94bb635480a2a5d3099c2eb52818cae4a04089808101ba057a95cc08325b1359606c828e9ac7058c0b3925318912f76041823504452796144824c8f6f06f46b246f980b60314044806f0dbb49c434f464381c6044a2f8c06713c914ee0ce826505fd057603586050bf2215c0d491e917ba4b9c36e8d630a760b5c0ce92b902ba08046a4453b90ae06a45ee92ed25d201ac97382d90dba358c96281db0be2180429d861f0c1e47a404081e100ce4aec2c486f90c86120409c80e9006a0d4c5639285142d1be63da87b70f921ee437c871f060e4bd295dd2bd040e4b343dd4d63840607f46b182bd1b951b760d48bdd258a215c97681db23d218142fc857502ba02d405d819d05ae162c0fa415d83522f7442b806b25ce47a430285f92572057416b92bb251505769778bdd10ae06a433180810cae057433091c101d2062c11e80dd00d64b9c16c92e90c1e4af43da87c90df24bd43dd87a30dba0aac02d81e1057a081c066827719fa4af43d987d50fa6183c9558d6d222246a40c8811300f6105491452f5956e4a7c50352bd8c1e4af2979c5cf0bad2f765ee81a923d23274977808110ae0aac02d806b0cc618142fc92e925ce33c430f80cb03224bcc16b81e125b2093c124929104ea04e463984810076037c32181130f761adc3d187c10dba1a44103858900dd4bce331819d251609ac1328248a5df06a442b806b25de4b9c69482bd033a4a2c68c826503fa3482978d1c101d2062a977c1a910ae4b140ea92eda3d218142fc802f037a47e416b52c58102198c33086570036014c02792c4a5d70c1c50352e98352215c03592e925ce0b7452652e990ae06a403592e705ba4a1457e52e7a3d218142fc813711920b42957c7d723231f243874ce780b6032c0c881ad022631ae91386cc835306a46358ce7255e2fc2673c85719ce33540fe9190a55f04bc66c51d98cc2195c96e4ce799ce4a8467388570c0a17e49578ce70352476463552e58e9e1c643524ce799ce06a4635813319b1339e6738cdaa5830ca41c24ce799ce198413282ff0342069464a8ce90a064b02351c6e70eee1a8a971c40908554b8666692df81b2090c14752dd8a1213ca8c8d2dd19b106a60d48cd50cc6198407d818519b2215c16c9191185e494c666519191d224644858b17852a) (q (ReplayFast.packedGroup 6 0x31de67a816518ed4c4e02d8114a61f162c0ed53098b864ae434e930782ba47568ea8ceca5f716ac1f352e18d561ec4397831d0066016c1cb931306f137fe15581f29987004c20984051c01004e0098411080a37ec0d28dbe802748d42e1869d0026336c3448cd8802702f405d85d30a86170c982818d0026372c6ff81a1034a0e7466192e11c19004e00992fb19f944be897837aa5f748d42e1868919f54a9644d8d0e80270e8c05e80bb0ba6150c02d92a509d206946798dbf0026478e89783788027002400991e2a54b48d42e192a51b8e4b063448daea54b0e8c05e80bb0ba6150c0c6805b254a068496092e181c649b2952c0bd015e195c6df842b0e921ec43978379063a0c8c95252c1a46a170c34e81a725471a24654527fa4e21d22936c05b08ee04548a6837aa4cf45746f9525988ee046291ad2350bb5491e9238def081637d2679ccf31b8d48d691a85c2a47b1a9c0515235a60a177a372d3231ad9170e2e181a10dca3542918c3b50855365e2068df09a27365c2ab8d888dcb1b942e181a103fa344a916c5d51b95344e6c285d50402372a372c5c303421b94678cdcd04be3542372c5c3034237342e181a11a261b946e34ccda46237ca64ec225037e34fa372c5c303421b9464e8d51017607f46904c9d8dca1a7464e92d68dcb1054988869d031a02f4057805b0cae1b940ae8ccd243a334c8ea80a30b5645741f686ab24b2338418e832b0f6233743979316999b1a745ee8ccc8dcb327467884152622063402d80790146327435387c10d36170c0d08079017602bc6b6822125ea089c3728c4a993b4c4464e52098a964c5a64ec5c30cae068420a818d00b601e405186a90f861cf464e915d0d4e1f043a28dbf1b76472e1ce8424993b01e420a8dbd095a0f962d583e48b87170c05d80af2396328c11281bf1939472e2e18ca1239633140fe8201194a175466151cb8b86328412d8d13197e4c1c34e8c9500f2063402d91cb196a12b42d58c990196028c35487c30e7a0f928e5c69d192a01e40c680bd015e016c32b915d07da32cc18e832b0a9632bc1cb83790e5e1ec435580a301963262689c5c3034a33ce0d18caa8daf02ec05781b5036e089465146958cae103c20993148b87170c67e85c31136343c36b869498930a248f746d78d3a332403c818d00b607f41008cfb19ee33c436b92c29137069467e46d785564c4412d8d13082a48b2362c7c90f4e17b234accf30b871b1434a85c30dae226c15592c31a9d226e36286950b861a7466780cb031a016c32186b70f821b240d846d78d2a069436285c3017a02ec2ed85d30bbe358433085570b26356c2828d5708ee0e745aa45c3834a032c34e818d017a02bc02d86570b861b5c44d86cd0d9e1ec43ce867f0d761ab462481fd03ce078c66a8d9500f2038c0518015081a0c7497d4c498196063402d8003000a04540fe81e71b2a028c23b8407081a498c6c5489b819606340d846d78b860aac0d292c31b5e349434e8cd900f2032c0c6805b17ba358c6b5920304b6028c203840d0822498c6d245c38d3a07f436b8cd519b20c3c2e146d7831a07f4065805b00f2038c3218ce70d7a058c0b3879d0b861ab436b889b061e31249298d248d2b1b1434e86951aa207f466d8d8501c6339c0b18d5382ce312c9298d289a870a2418b46958d8a1a546a84c6f817a02ec2c885d2829b038c03c8d4302991a5634e80cb031a02f405d80b500b6198c3308cdb239601e4071920902c6061c6a981ad062e1b3436792f50f621e746b6867f0d2a1aec356874b04b604540518c6f00de00541c78373063a0e146dd4c6f807a36dc1f88dbf227236f2362c3050d8a0aac17d8c6f1aa648268e491cb23c600e46258d2924a64c2a8f1c69d19b6038c03c8111034e032c05e80b5015e016c330865700de1a443e08677002a0c741f684f31b7a142419083231b6e36ec1de8384a39702ec05781b5036e4a8a8e4cdbf071e02f405a839d075236ec9608db69aa7198c330869d030e0aac17d8111034e13a40fe91c91b09350e36187c30d9606ba637c3050d8a0aac17d8d508d8b0c14065869d031a016c36285c3199e01e432186b70d7a1f043ce869b0d5a1b1c0518d190d3a333c03c8305019602a405d82771a92494c1478c41044e1b9601c91ca8d8f49b436345c38d3a02f405786610cae31bc0fe85c319aa05746668bdd040233ac2ea8ced24ce47522e1c18d03fa032c02d80790c861af43ce86ad0dae226c02d818d0c861af43ce86b70f821a6c63785c3019602a405d805b04020a3c11391e31aa6097c37285d51afa2f746a151e380f202ec05781b5000e089462291cb82ce02226a9c079031a1b5c05e80bb03de150c2e9927f0dcb36045ee8d448b87016c0c686430d7a1e7437286d70d5a01e406580bd015202ec0db825b014607bc2a1828f0ba6089c10a93010b8606946e64c6f8196063405480bb00b6354c03c86430d7a1e7435686d70dca07f4100889b25ea0a3c96f82271a3a350c0db825b0baa085405181ef0b86351244dc18d017a02ec69081b704b6028c0f792350a86174c6cc46c5860a1a743318661030e226c6a980790cc6198434e818700b606346a9864303fa1aec3d886c501c6058c637814f095a47246ca81a51b09472605d92df1a7e06946944d538d3a02ec0fe8d5298df058c065818d18de) (ReplayFast.packedGroup 6 0x52c0a480070ba603042a1809501b2024c2ef858b0b2607646598d31157e34e2659d27b1aea328c208839d24d9320e256889b0296051c00382171b7a09cc18182ff05560c146738d049137226c6e3827318c331846d7489b80ca226c0a68273000e0bfc63084ad0d3a021420d80c1051a34b244dc4ad1136320c1298273070a36fa641c4ad0d3a021432b841b0cc20fb419583ff00ca001c06085d301b2024c2ef8593157e36fc6308d2c957f051c1ce8385042624a234ecdbd04e61a7244dc065000e198432b889b010a106c2e183ed1ada0cac1398c6107fe030406c8d2c913735cc6de826b0d3b31846d245c3810609b411280330cae106c1f6438580f20866067839d241d004e11281bf1a69001e98885c30d3a02f405d86570026001c670915d263e4c22003c00700261a742e192b9243a063405e80bb00b6195c1c281a503461a5444d8219157e457464186c30f861aa494e80a29907053c0718caa8433226c1c281a50026195c10c8c8322ba4a72641cdef248e102493142198432226c05d80bd0b86004c1c281a50d2a001c91a869d257248740c6805b0cae028c35386a90f821f0c348873d1b9a330c8ae8dbd23924bec004806e843308641c2489b817602f42e18385263e2afa1c2c5c325720e1444d80bb017a004c34a867904ba48d462ec6891ad50e1644d85c3246a004c62e80070d3a4ae490e818d00b6028c64186890cf23374659865722ba1a742e192b9243a063402d80a30d521f0c39e86a70f821a44003838525f636921c2c0bd016a016c18e8009070a0e3c0374cdd8026368a659c5c3195f4ae46b54c838d521f0c39e921d0cae314e6b68dcd1b7645741f28dbc9137170c0098c5d0d3a4ae490e818d017a02ec02d889b195e1d3c0d087190d2a1ac635880a2842f32fc2568cb4800f004c2e180bd0176195c10b81a50d2a001c55f915d263e4a7255fc1a5002636ea34acc8b04ba36ec98f8dcc800f1a742e192b9243a063402d80a3042e001c35387c10d9206940c681af19f908660d28cb2800f001c64182190d2a345210cc01302c648d40b382190812103c9318c5324a634d210ccae708063802003c217034a170c95c8c832642085c0d28c83002648d434e85c3257248740c6805b0cae028c35386a90f821f0c34886e11966330c8ae8147034a373455f869d0b864ae490e805b0432001c8e4806e9987058c681816718a2494c6984cb38b86322e95c8d6c9907058c00992350b8602f405d85d3263e340c0b38c5124a64c6210bc0130d3a170c95c921d031a016c0a18c5d1916069c657867904ba028c35386ab0f821ec436486bb042e320c65f8db51a1d320e10b85c32572004c0a1869d1916069c657867904ba317490e818d0cae12b4641915d1a0a479c65a4c8380261a742e192b9243a063468191e71965085e34e85c3257248740098c5d031a016c0a18c8b034e32bc33c825d01461aa43e186e10cae058c0a38c83042e37a2641c14702c61a742e192b9243a48d40098c5d031a016c0a18c8b034e32bc33c825d01461aac3d886bb0e5e1aa43e186e10cae12b4661915d1a0a32d40b281671906314c92991e5044e34fa661c145031a32cc2759312995f48d42e1869d034e1a2400980bd01764c7c6d14c8b802606840a64c5d817a02ec32b8c5d261a37a4707926698bb4c7c6f484071bc5085e687915d02ca059c6f98c8b18ba16ac8f28227042d2b9e32b91e09137004c2e180bd01764c1498f8ded2462378a0a6c6571b76371c8ae84ad1b79050e93d84ad1af1004e34e85c3257248740c6805b0026330c0a18ced19a6337412e80a28287004c2e192b90cae050c0a68ae9113606946b68dcd26362afe2d58dbc9137195c0a1814d15d248cc661801306de1a742e192b9243a063402d86010bf2069c98a8679014617049518ae7262e15a42c980e3157e0e7465c414d828648cc0c68d45195e069444d814d195532be9198cc300261a742e192b9243a063402d81a70cf232bc051825d1ade038c6514caf995e35169198cc3002605146a281a51ade354a0a1c1432466330c009869d0b864ae490e818d00b64b8495180a3264a4c5632b81a7262a19e2951d233246a1a742e192b9243a063435487c30d86053c07192a319554b860a192331986004c34e85c3257248740c6805b02964b840518d6f264b0694990cd6d04ba37326b7c5c325721a740c680bd015e016c32b81a70cf209746518d7908ee12b49898d730d7a0fb43ce831d06561cc41bb83971add4b860c686a70f821b2465781af113532be35587b10d761a9c3e086c9246648d42e1869d031a016c0d3868919f632bc6dac1ad1b6a190a657d2331986170c05e80bb016a02bc32b8cbf095a32d41f692e1065632ba919ccc300261a742e192b9243a063402d8111034233cc6b68dcd04ba028c35487c30e7a4c6c9198dbca6371a742e192b9243a330c0c6805b002637346b6825d014602f405d80b5015e195c1f692e1065636da0a1c14702864c5e6a281a50026351433c81a10b864ae432b8d53262b09746518d7908ee171c5d04d539a8a068491a85c30d12330c34e92b9243a063402d80a30d561ec435d8ca9262611dc6d74d4582c648d46a98cfc9a7f1a742e192b9243a085c6a28d3f0b564c6a66eccc30026170c34e80bd017602d4057865726120fb4970832b19b9)))) (q (q (ReplayFast.packedGroup 6 0x1cf46f983e09beb001c13385d51bea372c6b683b504b63802666c657080e100c6664e0180b61cfa6fac083044237be14580c087cb3744009807900b6195c05980bf0802371c6dd819722ba107c6de8cf11a06028c35386a90f821f0c34d873d07c200246f783e51ad937be0a582211bde312a6f9c65722ba004c03c86610022053c0b18d2924a60fea6f7c2270119374603c805b06de10141ce8dd11a6a33c49068dc69ba30e74202807900b6371c6a881971ba233c439f4dd1880a004c03c841b1b7a0c8c6c08d310a9248b26c0c72d1aaf1f0c39e83e098c3016c6304d5382960fea009d3110025344e05192230229330e13985d30bbe15d42ab8d13023307f46ab40138026195c003811909f93186037800906ed2afe1388abe98bb05040c7925d19fa31061648302957f10142e98543225d1b7e32b85c7810a0fb208cc0130842176c00380bf0026107466180130842176c00380bf023236fc17f830f1b51046600984210bb6004c20c85c7023236f43448da482332afc2e380130842340c08c825d073a107420080bf017201e402d85ab188207d40da91a10dbd31061ce8ac70c0217e48f64abf880201e400984211a06046412e805b029236022e3c0130232106405f80070b8e2afc6de82ff061e369255fc013084217e420e86010ae6340c05f80070b562be42a58abe8b8f004c2108d030232097420c8401017e01e4003805b0292028c35587b10e5e1b5463081b70a9634c40f785c71b79046600984210232176a343c25904be352208cc119257231746b64119802610846818419080202fc0598079000e016c6208dd10232052c6a3825f1aa64a0c34341198232063c61c4dd18cc2311604383fa988335cc6de822105120bfa08cc0130842340c20c8401188a310412f81189a6b18042fc8d3499bb09c46e84c518832001c6288cdc9bdb0ea42124de9810a195c1f6832b004e098c06080d9226d3766138931e98a318042fc82670ba649446284dd584c64c7498f85d508560ed46f64dd18ba615642ef4d3584ce174c628c5d50add30f6003923a8233020c03c805b0146004c003826117ba052c1108225044e06d408c92510d4e1f0434d80790d3a314208cc07900b6028c35487c30cf61a9c3e0869b00f2016c69a8c3d064600e408c80889aa7152c6988d749a5b195c0038385884213f20a2c1451a59052e13092f48027052c0098dc7070a34b66b092c10bb50e160098145828a001c1328d2d05fd05160fe8d948233051400a4013a622052c2ed814b261a01e40cb811900260e14681825d00b6028c35387c10e8a098c6a98dbf1b9b1a246d44db580b6360605186a70f821d148e54385870a360406680cf1b7e09946c74d818296004c1c280850cae02fc1f6832b063a094c986819700f2016c05186ab0f621cbc6c082650bb536060a58d0300b605346a892091b6d0e16988814b0bb6052c9868079032e0464681825d00b6028c35587b10daa1a9c3e087450cae004c8ae83851aa7195c8ae80072396330e6dd82ff061e368a1c2c3851bc531860038abf9aa2354c17f45c785560c0a1c2c25d000e016c6ad8dbf036e152c18182ab03dd050e55f83ec8233052c986819700f2001c68183852572050c6b6826f06060bfc66182ab05920c146518cf501c611dc6738119028e171c56f4385870a318413582611adf4c2c6a84c61870a052c6818013000e330c6308cf104b2097c17f8d491aa70c3c6a74c61810a08940df8221044e4c340cb807900b6028c35387c10d363182681c6791b990e160a58d811a8e097c0a183851ae9330e06680c5019e35d46c792f518ad31862ed92f5187a1a7601c808c802712b40098dbd04de099434e4013829612b46fa80131ae60974986819700f2016c63080a301963412630c4ad032e001c02d86ab0f621aec6de830305fe0aac6308cc31ab1004e2568012993b098c2ed4c6183fa36941878d8a8297195c0a58c61010a457420d83ed1bd20c741958dd9072e37ec64e8405019e174c2a18427225a34e2630c14b18c2327613382711a7d31860a58dfb18c232746bc8d031a8b063c6874d3f9b2a07f46b04d038ba6150c0a58df3000e371c1818d031a7e34c6201805b064634c269fcde9263e155c6b082011c1934e602d8d31873a0de264ec14b01063272630c14b1bf602cc20f8de91b8e32746bc8d3118c2487a698c00705fe0e740a58df3019e01e402d8d1504aa3654696c30f1b5d3456201873e9a070aac6f98403019e01e402d872f0e621ec43ce86ab0d7a028c12d8d6119870b2432182168297052c138826704a602fc05884ad0cae1a748ae83ed0656330c66ecd5b03fa363a661c19700f2016c0678407070a028c6e886a70752468234ecc831b15052e0a580070cc2195c34e85d3198602148ae83ed0066009c00f832b01820ffc04a80d90a0a177c2c5859303b234c4560839d072e3752661c69d0ba6052c25680070cc236f417f8cb3113614144264cb38bbe362c2ac8c8383fa356244dd16d061e47da34ec14b095a198420f841b1bbe1a7410b84770a0a2b6210cc66107f5004e04180128297051c0a5889b0432320c1398dc6990732fc0038dc706060bfc155830519ce343a55fc0270181086603c8abf04a609cc6df821902992afe64180850cae106c33083ed06560ffc00f80270066170c8ae84ad1136) (q (ReplayFast.packedGroup 6 0x44a662cad7261532be65785da996b016c35386ab0f821ec43a286bb239632e47068dfa995f106c66e4ae795ce3312652cd8b1ace16ac6cc4c8b80264b5a62ec0cb019a33da56bc01302ba001c02d865715ae336c9558d0301020584949803118ba01ec12e85ab1b7a45741f68dbb080210649888dbf1b8e0e740cc91c698bb04641308d6c9787198c33086571785314e009930698a3328c6738cf495cf16ac6514ad78026001c33186610cae099c9888cdb1b7e02049038161004603a457380132556336c949805b0802106c210841f1b7a371c6dd832315ad30f63308ca8978702049038161004603a4573cae701812e8603f83fa95cf03640c54ad7873a11dc03783770e5f1cac34841198026001c32b8cdb1ada020491c81608027004c06680cf1b1e046400980cb19f505166a88d030cae18042fc85731b76152c5e141198026033c6df401395ae046400980070cae05146f1915d1be2103492b4145828a04642008cdd0026102c2088df118a237ea08cc1450232176a34ad15d0ae50466573811900260514003827306061cbc12a8ba1055601e46ad82c919ba32e434a8c3d01c6065492c4ba183fa0462397c119002635d404192d90e5d2b9e0098dbe95af05142ed472f83fa356a08cc013028a363a009c013080a10242018ccd1a5a2b9a009c1450bb6004c0a280070e5e09cc181811919ba0af465a4119828a2b5c08c8cc295af362420f8dd919851cbe009814518ba337420f8dba8233107c08c4013828a176c397839d028a004c32b85bf15ae09cc2e985df0b26162c2c8857516c22d94308911095af05143978cdd18b91cbe0a285db0e5e02fc003842115ae365c620921e95af106c210872f257202fc1ce81450026001c02d865718a60c0c15582c9191632bc12a8ca51742084c56b4ca59b2a11dc6524c8b86de35e46b98ca3064635c423b86bf0e660dda629c39d028a01e402d8c5319161cbe0a2872f0bb51a1e67886870cf11cbe0a284210e5e065c69f472f828a1cbc1068caf1a0b48bc12d8d48995f01e46da472f817e3174059814500f20f9411281bf0e5e32bc12b8d18995f02fc0a28d208e5f02fc059800705fe0c141f28221044e106c02d80a30d561ec43978caf2456150c0fe8d311ab132be05f8d2098bb05146b7468981460c8c3444c53a6461cfa1f2cd6703fa351a0a2c00707ca098c0a2840118a632bc98e930d1a06103c62e4caf98a61004205841118bb195c6fd8df11bd213e2629c4010cae10142048403199a2b9c27c8dd91bd2377a34ac41f1bc505160a283e51b9a1a5261ec4211bf51a560a28dbe8d13355c354414587ca098c0038c5d0d2a0f940a28c530d1230f46d74c538d2a32bc1f2800704c60bfc0a280130cc2195c27485051c02226c14488a70422202a34ac07900b605141f282631a0a1a5405186a90f861cf435387c10e8a4ae4009865718a605146ea83e49a0b05146828c3d1b8d34161ce83e52572004c03c805b0c8532a603f808507f5190e2748d450e7d05161f282632572001c6c083030d12317415582c9028a32d433c807900b635ac12e80a30d561ec435d8643195132d620f8da2828b36041f2800704c60c0c16482ff060a317434492b9002601e402d8cb50cf236a40a28419195e097405186a70d521f043e186c90e7a37d40d88d049beb0c8c97d4caf87ca1a246574da9873a004c03c805b09d236a412e80a30d561ec439792250cae37d265acd8107ca1a242108daf1b020f94003826306060b2421086610a0a317495c801300f2016c32b8da9196a028c70082131771380632b8ae2996b106c6c083e5000e098c18182c918ba016c35587b10d76380465a80e31c1b11dc08a4e018d521f0c39e801300f238326d4c6610a0a195c6518477173936066d48d811b2e10746dd4d819b520f9495c8d812642004c03c805b0cae028c35487c30e7a314a6d4c3e5000e38040ca8da9195538061f292b91b024c84009807900b6028c70086a90f861cf46e384191b7a383619183e09c030e746c083e5002601e4003805b01461aac3d8872f1a0638046d4cda91b39380632b8cab08ee37d65d085c106f536a603382c125aa00bc0904d97832e371a6a2c6610a0a35126c0c3e504c6019c2e781f5037a34a26a2c65715c62ee41098d6c87cb001c1f28d45080236046d48d3524a2365a6d4c679261a104c92b4d818802101491d8ccc9a8b35141f28265000e0bfc00986610cae48ec28288a31135358e307911099f7001c13282ff061e33ea6a2c3e5000e099417f830f1a8a063c67d4d459a8a0f9433c8265000e0bfc1878d631a9d35f633086570a0a2ee42e08bb69ac7001c1f2826505fe0c3c182807900b6097c05186a70f8233ec69286c91ac606b26a2c00707ca099417f830f1b520f942108d45083e099400382ff061e35f46d14d45832e35126bec3e504ca001c17f830f1a9e0f9420d80b304ca001c17f830f00f236d412d8d7d1b4a0c8c6c08d309afb15242ea8289044235f26c0c01300f236021f2c3e51b7d365e20086571a6a45746cb8dfa87cb0f946fa8401187937d66a883e5000e195c27e801300f2107421084191b76340c6de854b064636046984df38e5a37463e1873c8d87020c13080c087cb004c03c805b0cae37441f28ccd1b8e35446dd819700d245746de8df519e2028c35487c30d86) (ReplayFast.packedGroup 6 0x371c25683e095af06f40ed47d3823a03e23e2c0a9015a13f22d6c0130b5a001c60580db00ce198410c85d7008a2b5c03a46898f861aa410780a28b5b16b400982630842134c2e985d50a8636f46788dbf07da36ec3448dca8ee71c3c68480c918711c3e06980c718ad1a261cd80610646478a2d6c013257248746cb8dbd1ada371c2568c3d1b8e103495c84d307da36ec6a280610d11134e20f8dd88027004c66d409181064472009c0131b7a176c6a8809109a5169e13685d2829b018c0248074812310846c28cfd01a2063c6a8825700be001c605806300f236fc0a686a70f821a6c91d80bb0152174c2ef8bf917ba312c01b804902ce0244628927489a733f40c780791b0a034402f82571b8e103405186ad0f3a1dd435387c10ee612b42df8bdf0cc2195c2828bc315c613b4314866f0fa61f5c3ea87c90f8a1c3c3d384d305ca0a5451844d38b4e16b4171865f0bda05a421884d2895312bc254911e98a3020c331921304412fe60228bdd8b2601d25d0c0d5080e028a5cfc12905ad2556201926a829b100c05180d501a633da0a2d2492499004e66d8013028a05342fc8007181602f405480b50cc2180410c804515120fdc2b5832907820e1a0a6c0071816198432b814d173e36720a6c14d12a9226e0e780348c87011405480b50cc2226a0a6cdbd1b7e100c00985d51b9605141b780790cc204440d18cf307da05346a98d5100be001c605818d015202d4321838f074e47446db4b9f826a4b7257cc49d0a1125560d38012828b004c05e8d351b7a340c0a285ab1ada2f7469441458bf2354405e8d351a0636ec2a58007181618042b986630cc2051457c814712aa3674097818495af0f341fb4a89878e01d2009c0130d77052c10c43e5800e2fe20a4d24f0119004e30085f900260f9456b8d971b7a35446b68d0324a216ac2b98dbb028a152c0a48af887cb336c6cb925107c9004e32b801315ae35b45448dbd1a0616ac35d84fd06de05345e146bb883a1aea544cd6d00262b5c0038c0b1b7a340c2d58145095a371c6ce813523b1226e1fb83c100e9004e66d8013151201a420f82670cc21a1c06d889a951318142fc82d70cae34d41f28dbd1aa236ec6e38cab08ee12b454481eb0b9e2e7a44dcba10181004e009889b15ad30f668185ab1787198432b850517712b5e8ea81a891371a1c44d81291b49226e2fc80130c0235b434386bb24a215cc6a88dbb1a06152c2d5814515f2051c92589548d7736f433085051b8e195c2568d030b562ee2343c0071815004e133806502ba001c3438bf119ca332406d80d3002630f406046878d0e34d4928836f029a1984928850504ce019400386571816036c45180c08d0f05741f680128b8b14142568e0087db36fc0698cfc841f001c5fa80d3183505766b6825b1aa1004e90e8012823312b46d740138802107c92080a30d4e1f043a285d51b7e36ec6e5839b0855001e0038119041e057413782ff06060c1415582c900260fb492e85c508322f0a1f6c013195e0572009c11902ba001c1378303057a0bfc331831b07da04640ae800704de0c0c16482ab05fe0c1495c8bc300261714210867887db046462e815d8232001c32b815d010a322c0b0803107da02fc20c82ff06060c1415585c482bb04640038657191602040b0802f246e322c8f481190d0e19e4009c20f0026057494185ab250d1a1e08c80070cae09cc17f8303060a0aac1c285c58cae0204003816101ba481c0b191e9041e171467381991a1d171664c8193197d0f962108d34841f083c98883e5195e0464107931107ca001c137830305920aac17f83052572021432b85c5240e05846528bc302c6037420d8c5104ba19e22e2c00702324c442e283e5841e0214003865715ae322c0b0803107da02fc200841b0d0e1aea107d31102320f94003826f06060b2415e92b91906083c0038119060601ac973420f8232001c17f801302ba314c66982550426083c66a8cb311360a244014cb3992a1984210841f19d214149628ce0990704641f2800704de0c0c15e82ff0cc6320c18d8ca58cae0204003816101ba00bc9038163023209bc18182c905560bfc18292b900ce016c5e18c51015a100403d920b0146333464c4c8382320f9462ec0070b8b09bc18182bd002633621f2c1190c0a17e41f285c523d2317429dc53b24220c3c16945c58196004c66443e58232001c32b86050bf20f9412982ff06060c1415585c5010247a4903816105a6058c01780dd061e08946828c508b8b0464003825305fe004c6678257254233521f2c3e50232004c0ae8c830b8a19e2641c3e50802046456b82730ba6330c2058cb287cb004c0ae8ad70232322c35d826b04e6329433c83e50b56320a35dc6570102001c0b080dd005e481c0b191e90232016c17f8303044a0c141558c5100f6028c35386ab0f821ec436486bb035a044c64c4c8b99162b5e08c8013000e18142fc826505fe0c0c18792a905a50466009800700b6195c56b8cdb255602048f4816118ba00bc01880dd198a36f48ae83ed1b7602fc200841b0832046411293211b8e01ec0cc8cb50145331600992ab19b6195c040800702c20374011802f15ae31740ae807d198a354495c8d6d0dca16ac681827119e233d40cc8dc70842337267ac05b199a028a678c401081637646dd4ccd80b61aac3d886bb1bfe))) (q (ReplayFast.packedGroup 6 0x1e023a0c7c90e811bb63e486ec8cff1ec433f46b58f621ad239dc7c1247919de3e086768e471f0439d47218e461c8238bc7230e2d1c0639187008de71c8c37947718ef61dc23b2c77b0ec91d663bd87588e731dec39c47938f461e623c7c7a30f1d1cde3d187368f071e8c3c146858faa1a123c4c7d50f251de63ea87888e331c643d047778e321de23a7c7190e9d1ca638c87288eeb1ddc3cf47738f3a1dd23b4c79d0ed11b3e3ce86ce8b7b1f0c2de467b8f8619ea392c7c30e49197e3e8865e8e871f3c32f47418f8e197a39ec7cd0cbd1c3e3e5865e8bdb1ebc2f646f18f5a17b2373c7ab0bd91a163d285ec8b7b1e6c2de40158d0a005233fc67f002919ee33d80148cef19dc00a46e581c601748dd46e380ce4b52370c615253d1b5e0419166843b020c10e453d8c3214f20f9c06703e507ee03381fa83ef019c0fb41f580ce07d20fcc06703f108960418224843f020c10f422181060882111c0830445193630b864c88c7186c23144c38cae130a262c6570989131e32b84c68983195c260438780d20e1a090c0650241027603f809c8a8318642a0453f8c3214fa234c61b08d1119630d846488c3186c23044678c36119a03ac06300e9193e30b864e8ca7185c32946518c2e194236ac0812211056e040815a82b302040ac415f8102057a264c65709910e260348388871701a41c5400b87ba002a363c00724dd1b0631991728d7b0cc48a246bb809244ca356c00718551aae0038c228d53001c60f46a7800e306a344c007182d19e60038c148c87001c60745c5800e301229dc00718010f9e0038bfc871b001c5fa437f800e2fb21a7c00717d10cee0038be4864f001c5f84325800e309a10cc22703a9085e11881a98dfa060e3d186f083030bb41244161830619a40c0414b9742101c35387c1028b1d14214411980d20e32005c0130c0a17e400591e90a75002e009800b05f631240058119028a004c96182650606057402281a523a6477c03a82170cf235f430085f90ad62a242b9414582c206a400982650016051208cc1610352004c132800b0606069496186630cc2195c0c3814b0232250c61781310a062ee208cc0130606069408c414b800e13dc0a542178026099418180bd0cc234d41e083f682c3004c00592c319b2002c330801302c24b0c1328303034a0bec6b585050512195c7008211137905860098265028b0c0c0d292c30231002e00982650c0a17e400582d303420bfc6248161001619841fd80db002617e430282d323ee198c33081450026068413280db00fe030402286050c02180c1218075039e047401a837f069e0cea109c7190e8505860ae800b8d76004c132830f05fe02a405a80af25fe198430286010c06002c10c804525be01d409781cf01f200d41a783f680170aac005801304ca0c3c17f81a501524bfc92e86ab00fa001c5fe8c231802103412d81b7051e089c10a86890dc1052e0038bf50352198c3308657030e2f940b3894280171aec00540a38f821b02005c01304ca0c3c17f81a5015e4bfc92e866102c2002c051825b0426333c2e28d608147004c132830f05fe02f43308d4704be19e469a832507f5002e0098265061e0bfc97f925d015e05840a581a5017a01f410b85ab0cf234d4192877301463324952812f01c610342568c2f00150c960098265061e190c17f40a3817a497435586630cc2061c387812f25021af43ce86ad26021b1c05142178cc6198432b8cd31af212b409a812f0a06061463b893e82c3001c5fe8c0104b616ac3548c2a8297004c132830f05fe069405e80a925fe4974355827500fa195c6508c9519322f6c36b8cbf042e103414782270d76328c0a5825b165a085457486e30dce0b8c18387b10eee1c7436a87410f9207bc1f387a70c4e0c9419385ec829701f46518ae704b6174c65c854301a61b640f74013829605740098bdf00c6052c8f4866102c202a403a821925221cf409d416180262f7c031814b23d2020433186610cae481c0b080e9031604ec06b8bc28297052c0098141000e2afc95c86e52556302c6de8cfd1b0a01740c8812f00fa034463e80df026a370c4aa819f1b8e30e46044955802605049558cfd029636146de819100ba4ae43728955240d30e62068e0e957f052c00991e90282001c35592ab181636f46a88cfd1b0a0644097807d01a2095c63e80df026a370c55f9207033e371c9818c0988da344a55fccfd1aa2095c0c886ab12ab058c6df80d100fa480c4aa43ed81be044a0a5c14b002636f46ce81412556001c6058bdf00ce036c0978c7d01be01d41c78cfd0322017495c8d6d1b7e0fb42018c0910ae4b542d5802f1a06470426980bd033e36ec6e38477157d302602e82ab02261ade8d086b682bb001c604414b802636f40038c0b0102198c330865702ba052c1308225005e057c0c5812f1b3905760038c0b17be018c06d8075071e01f467e8141255606448f486ab02ba36fc1f68d1497f3100c2124bdf808e020433186610cae4b2a5e1c0750e7b0f2c1fb46ab80ba017c65046a980fa017c00382671836083c20180a30d561ec436a86a903de06d40db822518011aa613380070a86174c2ea841f184e152460a40138026336a2d6c0d30e7d004e6de8013257248742d685db19e233f40c78d8501a24ae437284d31b76018405186a90f861cf41918cdd0842) (q (ReplayFast.packedGroup 6 0x22e2774c85d1f4a47dc3fe8147115202c4057808500fe0204263843923b20c0c77451f789ce47da905c44f24130a9c903c7010eb5480e21c84c6a3ef0bbc03f8081030d47b600c802b03a93e9694288309de702bc014812099a301fc0408fa51e5a05c47794bf1810602041758cd117e1479e67b824ea3c71e4c38951e1849e3cf600c802b03b5354e6a985b093cb01fc04189e49def01fc0408ee91ded3c0631291e09dd33ba479e816b1e013ea68c887049def3bdc7d44f318e023cc28f0c2b322f21a343df51d98052006408751d7852a45ea36ec0290032186c087469d807201bc36e869ca3ab1e343ec51d38e8611328e8c6690635472e267865e9e631efc3204ef79e6205c477b4ee982ca059c77451c984d207140fa51c7a3ea044a8ddc26322cd46862f085e708f945ce0e581cd0c19459e0de81f4a2b701f4206873aa2a7080c8235145833a05628a0c6270cdd44f620f838aa2674a343d95131a2321902897c50f0a611cbe3978376856f4adc25942af855e179415b512d8072022a88ec5ab07c52f6e0218bdaa223020c13580c0a21309bc0f94d1380ba344a85bc53903b5383e02b80349c1b0a1c176809504993806209854506f137fe05f80ad03ea007403a4dfb833603bc0904db7882e36da6fac1912452045a6f8c19d04d60be26f7d16f0e3d37b6882910d0ce137a6273809b0315378e13283029bbf442c3364dd989ba14226eac1eb20713736286852c9b8f11ac2274dbf8a1a49526a2c49f09c2140a461c6350b2a193a416c82d1a8922be3039162905b20b4461849f115d36f621c870a9b7710e42304db786620e1a6dac77b0f2d36be1538da98bd214c26d2c617224d35166a288ae9b4718043354d9985261c041524d459a8a14223a1c7590e85351626f88ae9177135c21c8462905b35143da92bd105a161445d4d2d8b6e34b26c4c60f0e8120b66c4882c9b2f10e42334d958b2e458a6c7c09b07fd227e21c889386ca119a416c82d115d220614982b2905b20b426f8d730902227c440848911260d94234489f9ae6120426f882d06ba11a444f46eb8f121baa6c5c7b51ae536266a287b4913f224c242889e9a7f0d9429f485381d20562416c0fb105a214c69f8d858e2245bc9534d81890a35d42274d45a322351269fc07900f634fa6bec51b006935e62df85d69aeb1d643b7c7bd22f11d563b78755089d35ce30f91789ae31ed48bc4d6f821a119a6b6c51b0a3200d26b3c4390981351603c807b1a8935861418dee9ab74b6c1844d59892614026abc10908c5354e3c9873c9aa304cc0c24d49a5a218fa6a3c2890bb535164298d3f905a34e614a82ea9a6b12548b84d31837e087a696c07d00f616ca694d2d122f116ce28785b29a4309ac94d4d198036075268ac4d9098d343e19483bd22a134263c786e69a0b171c19591369a07014c0ed4cfd807e01740638cfb07da47c434d4cfb82e2022267bc61903b533d6270818a99e700f41cb83790e5f1cbc0374cf1833603bc0ac46d589761b52674c49d0a0d339e06d8ce5809644c2351c25b036e1a8a66ec15923fe03dc2604cdb80920f3c03a4cd9894a13d266ac03101d603b408c855f8abe158c3064335866a0ccc3064ccd89be0fda664c24502fa30d2662c6a10115330e2048405216e42a42ab83bf070d32fe203873a997301940d080c0989705c46254cb5862219aa659c03907523252657c3b3195701bc652c69919471d3c2154ca18072059c0454c9984ce0a3a64ac2d500dd322e1229114990709143354c7d834a30e263bc31f06ed31ae178824e98bb039c0904c578a860e1a629c03122a1312e0d7808b1893496c3654c3d883a046261cc273227930ae20e838a984f1ad434f4c238652307e20e915098371a7c0454c17852a0b9260ac74f0859303e2718462981700cc0ed4c09854a30168d2871d060d30062ab811897fb02ac05482fe97eb091c3354bf1a4d2470a5f6c32922a12fa615582e097cb49fc2164bdf8c2e19aa5eec46d035e31ac08a4bdb889603fa5e1c1a509e92e86194811895cf00940ea4abf89c619aa544c31f06f1255619483bf06d9250e13983008fab452429847d186ba448c8b147cf8a720db23e6c7650de11f2e071818f0d3e1a8491386cf022606b4155830505f11f261d9842c8f8f0ac434685ec8f870ca41b647c18112324c35046a381121a8c10a47b98cbe1c84184432f865e0cb430647b18e061bda16ac69324b6022a166c2cd0bfe0b520a5c0d50295065e0cb91e6829301dc0a447af8c4a475a3d6c0cf1bd91eae203842a8f53018493c46f980ee1be23d3c61722811e962ba915a87db06441f647a380c62f723d0c06915111e7e0c893128f3b101469c469d80ee1a7227bc00709ed1e6e02981d48f330ecc8a946558c2e1952037c05b00dd14be308852e8a631844298408d80ee023210ac07b0429053e03c814e86f301841bc408980ee02221f1c07d07c50dde030837686fb01841be437b80c20dea0f7c05f03dd045602e8114822f017408b411380ba044a1f0c07d07c1022e03b808a811f01dc04742a78c2a0a9a154c61505511146309845088ab184c22a44538c26114a227c613089d190630786408c8b183c322444d8c261132299c6110a6514ae308852a8a5b1844296478d8f721ea23c0c7b90f191d863dc87608e0f1ee4383477b8f72) (ReplayFast.packedGroup 6 0x43de05c927521ed15c68d282a88adb15c42fd856ca14f429c1d783972161429e84e83a3214d4b0685592b7872e42823e7c027002e1f3a955c45d09454aa629c923c9f5701dc01c808b0d3e1a6c913873b03ce044a613c171184d3be677c8fab02d63c0a77cc17102ca3be2952c3f519054a8e2718892a543187c336529f848a0a3a933c06300d2499a27ac43909e94a761c7926d906e128a6f9cdf307c1493619183e0a33702d401191be9dc349743da48019002191270ace151c2e05ac72d4e1582e2059470a4c278116309c07f4ebd80c601dc03e8e2107e23a9a41bc8371d7a3b84325926d09320e3c0348063004e005c8cd924d1d49466e1c78063004e005c1ce839123354a4e8788ea4a52301a40318e47073638f272cc06900ca018c72c839b1ca14a3603480631ce60e6c736524b915a20e49255287851e177a770c83724da49e4770526da4da3af2941c5bb0a654a06218919ca4f70bb4144831aa49b0e741d4859506da42728cdd24d1d4538ee0348e3b073a0ea47b04e3b80d2018c71e83911c7543c61ce83a92139419631a82db0c9d3b8603480631dc243c41da8ece9dc30e741cd8ee09d7b49e475e4f9d8862113275ecebd00ce018c00b80251dba41941009031247643da75ed19b00d2018c85f8ebc98130a4c6044ebd9f3a20dc03480631d7a0e641d99267a4f23b3a926c59506d933ce18f8cf29f3b01a40318f9d217f166c1ec4fa180d2019c7fb4f9d906e21e47c8c06900ce018c1cc83b31d193e1e0338ff89caf21e42418898906f49e441b489d9dc60a92430c2ef24dd20de93390f324ce20dc4308f9100d2019c032889d1f0e3e741d082dd1cae3af641a86c12499395e03280671f0e21842cd82011f4120e641c81eb11592276034883708de439a430c06900ca018c76e8e5708de3b3a41bcf91016e02d441b82df05ba0c0475e4837a4ce3e4485f886105b620dc0f586c1113921860328f91016e02d443082dd06023e5a430c8611f2242fc16e8837104207f41568c08a17f02dc05a806705be0b74828c30120a13e4603192791d5a499c93c806500d2019c85f90af1f2241141d0846f10e645c43198635113a07ac41b5279817249d605a84faa4df195c8bb4ebd80c63af2933d267016a02e427d864b2175499e93382dd1072498c4115267816a02e427d92670c9e18cc44c926d06ea22b2936c4a110f149ae45683751131499e03490aea4c70a4c8c787d724bb46941525259a31e495e18387210fb94956178809b04a137a61788de8a4a3481c953524f80ce018c8178ff904023a02926c1eb10fd492e03480670b020dd482e524980d2019c923c5170add49060349016a47b005c01281da8f9b18b43e6919ca47716540ed51e78cce479a630c6970e620e7463052398c0e182c0e7523789b6062a91ac31f07260dda919c41f070d31061378c40a46302b405585d2897712ec8df46af80ba06643574339867218320f7c25b03dd03ce0798120a45f035c03a427b80c2152c03e85ab036e09ec73bc2150dd21c642e6427b84f639dc2e6522d8f121bda915c7b50efe14aa3b8c7710965125624a870a9b5f0d146d784510bce17ac2988ee3054d36be3ab875b0f061c046d752298bd20a9a912c3452447143c295521d8bc6179490551f789c214122c7c5170b1d46be178809b04990d4e1a9836300693ed624988ba9e77185490e4f2fa06a40fc2d590489dd327940c4484d80fe02040b0418983121fcc4264ee78a720fe22c7c58f22c5362e26c84c497e3051c7da48b18c66193a451c02b03e520ee05980af010a02042fe84fb0991203e24f86508313062441d87f389be32a20c4cca9031247dc26f84cb0fe61364451814711620a6c2dc8bf08de31bc4405c7590899202627291ae900f139c1fd47ff8e82362a3f2c35d22c51b763a087b50c89062636e8189100e203c3f2807f0052006404087ff021e03f4401cf3b1e5e059c77341898dba01fc0408fa51016138c0c480b1015e02040a383031f7120063da91a5254d06263f282ef03111b7616f8ee90dba200c4f28801101e32a414d86251012138c40348098fca488c2428808a4471ffc07e920f854e483638087bf22f1203e40d880ea3b3123c2304ff18a5a3b8e3c186fc90071b7440189e585da27923f3c293054d1b7690786dd0fce206c426484580fe020427281898212062240dc2ef00fe020490647e7909a1f9c77191d9108a3fc440d500589aa19aa40dd115003200ac67b881b01fa31c27f8c30b1ded3b8e26e8ca89cef1dd435747f99e6e059c77146dd8dba1fe4015822700320754058802b03e6029400c80831fe248947ff81fd03fe39dc9119004a44b020c1879002a447165c03a47f98dba089c015801903b202c405783030106400a36ec6dd23ee0844911830f0ff23bdc27191d8a4471b74334921f816202bc1818316a43b451c37052138c3219aa36ed1f7241e1b72908c7b518d3469437046dd8dba0c2c1888227003200ac0ea807f0106400c784822920112fc61088bf0914f143c29646dd810a0064041802b010219ac2fa86dd19ee131c9098c692422229a909c019005633dc04187f92423084468d4c6980fe02040a38c3318d205c4663520f816202bc0428303002548362708186a40710cc2274fa5810a020426b92029dd321747d291f70ffa051c4548ee909aa))))) (q (q (q (ReplayFast.packedGroup 6 0x390c7094e3f87223a3a712ce270722389271ece9d07223a7a411c257104538ee03280631c9e0e447294e3187364b52709c0631c76390244ac4e9017202d40328063004e008c32b837f0dbe470423b84f71129208e12d8e9088bf139c23343b990460ea41dc845f00d242ac0998f66904701a40dd83b9213a117c0998f608e6b145c8b143b9873a06ec03492c108be06ec1cb839d02663d8a0ddc82308be04cc0dd434f8e420c1a0ddc1bb00c60d3c1dc8e3d0822208c1c78ebd00ce019470983a31ee23ca47a881990e6a3bb41fa8e2f03fa3d52717c0b7014e32d4641828e8e6b018c1a7838f1d7a00e40628e2f1eaa1cd465a80671ea202dc0538059051e17541138f7304be052239ac0671ea2019479480b500b2008c27384d902b63d0439a8f349c5f019c0fe8f509c27018c72041bb9c7a0e741cd83b90822018c72381bb00ca38bc0cc80591c62034c214874522b61cec71f807707e2384a71ec3b900d239347b3806900c638f41da8f6b1cae01947938199080e033c02c8e5502893d2e3a784289caf019c0348f4f04ae097c7a985d51ed93956034807700fa3bac1f88f649c9b208c721c13308bd1a2e34586448e6b032c39a48a18e020aa2411c45f00d2018c411845d1c723d641ce8f5a9047018c1c788231142483475448a18772208c45084e9073a1414031806525c23932411c0692156018c03488231d4922861dc806909be13641f7919b1caa390c85488a11f79395603184d923360fbc26f8ea71cba228625688a09c87005c22f845b09ce008c1ce810f1eb538d631191788e6b038c71a445f9e960ee42748069004a390c283873525ba392422f90e507523eac86d445f871e01a40328e57075a0ecc86c8f9b08be11b4446473589d2141c1c780630e6a395c1d0839908d60e4c446845f1d851cd696d80251caa0e5c1ce873521bd3d2e1dc84e91e963e4482f8fa10a0239527d0d05f09d211ac7d0505f80d2018c27480651d9a39442368fa18a0222627c8c0691f423e4482f83b3210307f4840505f80d23e440fe90829f43019c1d0839d20be07f48434f6f8c823da68d382a69e973d2c721c0691c863dbc7b483b31ecd3dbe1d0839d1edd390e03480631c8638f27a5c3b909d2009485385011f423d2c96e8e5508d622627a5cf4b07420e748164f4b80d23d2a980c39d21714bee1d990aaa5b701a403192cb0f4a4b6c1cc8ed8a5cf4b9c86d83b721b94b9e1d683af21d9429e1c7806925ce3af497d90a6a5ff0e5c1d183a121c54bee97a839d072e0e8486f52f59bc20ea46e752e7a4d619aa965c3a12595395603280631caa4b8623b8898a5bb01a403280631d9a39442368898a5b701a403187a51dbd4b2e1ce83a321e94b1677185329f4309043cd4e4583fa3e821dcce4524060ee2955d1332579480e26f85089cc3056473050a780d2018c60e8c130726303275ec027002e186c30c836c9c8b429c72280631d7a416e0998eac9d7b39141dc90a720b602dc053806700c613fc901813302ba3a1c6038e690cd63af412d82571d263a8474d8237061a0a3a75ec39100c63a8c75e80d300ca393493ac191080a01640a2c73b028949ae05c806700c6009c36f800b80161a22901ce45214e018c965505ba14e416c72250f7899a480a853ce45214e0ea419e90f6a14f0ee4722838f00d204cc24990a7104642ac906c3a3217a1f3c80c4823871e01a41ce8822a14f43c48504fe7a41a4a9a39bcfe5073a3f9a1dcc3b924d61cdc41b8e45071e4aac72283b90e6e429c0319275253b3a8c1c88ea8a4eb1cdc0998e44a14f20dc1c7806924ea04cc95590a6a4eb0e3c013801724ea1174948c58b06d949d61ce90f780d204cc960473787723914948839d07460e8493a873721ed4a4605c80b500c64a4427d8edca4eb0e5c27ac39d21bd0ee641b88b500d2018c1dc84f5111e122494e92419d9a436c1d490e489eb490472284f5077201a409990f12581490672284f520b701a403181331d4913d61dc80b9016a01a494890eb09c613d423043b9906e22d4722806900c600941dc905b08ba0d944558583252243b47d58ecca0b720dc45a806900c60094447848920b60e3c034806302663a94411c3b521621f3c92043b9906e22d41c783b9111e122425192748e6f009439ad2c520590ee641b88b5067a0d94455858325220ee439a8737234a1eec31f88230bca0a9a948c837252222d296cc7b5234a1f9a948c4871131416e7668e491f574b147a54f9180d2019c82d8f9120b13d2e81583b32051392672483b3076a43b2724d0e5076e43a2722ce4500d2018c71e8f67076a3dac7ac83b31ed2192c7d588b5075238ec7a58365113239244554f4b80d2018c71e83b51ed638ec1c78f4a9f57391403480631c7a3d9c1da8f6b07663da471d838f09263d2e3e78f489c93188c31f87b50f661dfc3ae91a10a5d3916722839d07463dc47228397073a3d8c9548f4a9c6f0c141794e3582ce3eaa0ddc06300ce38d412f82571c92175471b41b9837606e434252798d0a1eca721ce4307323902722c06300ca0e3c09c8e450926390471d92910f9e38ca722c06324f23912006c7312486452c922800d02294b5e37e92cd04114b561ca8ec2a5a3143c2db852c8f7b145c29e47398e721ef2965c1331d514b1629c8d02a1ef0e8487b5275817202d403484fb21d5) (ReplayFast.packedGroup 6 0xe8c00382192112090c6134219871e0e5c1ce8cdf000e4aa471781fd20fd078e1cb839d07461fdc0f18f1f25523c8a0f1c3a3073a0e5c03381e320c64aa482b41e382e201dc065803b00b2005c01281e30d72496c10c808883c70644065803b01be0fb43cf81e703c60dc41b9867c8fef0e8c1ce88210fee40ba410c39d1e191fde1ce8f870c960e3c1cb839d19be001c0fe900d0cd60c4461387ed844e2fa239bc397073a0e8c03487371fde4aa47e7445b8376005473087eb0fda0e8c1ce8397071e01a43fb87371fde116c3e78fce8fef00541d1839d0fd606ec06f838f0fee116c1fa88210fbe49b2410c03b0d72496c39c8f230f9e3c323fbc01507460e741cb87eb1cc20e3c870864b09c6128a3f6c4df09260e3c1cb839d19be0e8c0038c1b1c9a39143fb90e10fda48f481347f7871e0e5c1ce8cdf0746001c05b8027002e0db43f68fef0fee05c479192df249d1fde0c880cb007602dc0d7924f0d964b7c92d87391e451fb605b80a70cd6162c14782f1104220ac07e87ed06ea1fda415c88d06ea2242410c82106ea20aa726ccdf000e32d4722d08920fe1f3c8064cdf9d7a374a60dc49307460e741cb838f00ce07f48318f870f9e415a3f7d2ad25791fae0dd80fb00ca018c09c467f8d5219aa0f6c03f00ee037c0c88739018e1a7c34d92270cfe1cec0f681128fbf066423b8114877706640894015802a06ec03483bb1fba1f7c7ec87eb00d2340403186791c5e0fd43f747eb80d200ec78180c50fd6306c3f5806900ca3dd406f80671faa00ec1c786b501fe08047e684451fda1f3c3f7cfe507523fa23f5c069016a008c0b181591df11f7e00a83bb00ce01a40fe8fd487770054034806700ca337c1dd87df03223e140fe8f8a8fbf005403480670fbe420482c47df802a06ec065803b071e01a4033806507520ed40d786cd0d6a39143f581fd1f0a41543ef905c8fd701a4032907d210a3e2c3efc7cf01be111407f43bb877639823b7c4e10cd50eee3b781bb01f602dc05383bb061e1f7a1ddc38f0376005466f87eb07520ed41dd876f1cd6037c72683050fdd39ae03480630cf2019465891209c9b032c01d8069032206b436690c721a61ad481080ff088a1f3a3f5c76f037601a485587eb0fdf03ec05b80a70fbf37a4147476f99be0eec00a81bb01f601a40328063026e04e4735876f1f921f7c3f5c30f21991f7e01d806500d23e6c06580b7016a029c814828f0486089c79080890f9643323b7c4810fbe00540dd80cb00b20ea41da87f10926127c3b787eb0fda1fec0c984070862188c0d7863f0d9a1b243da87b3244e1cec3a9875d089a11fc26683ed0fde079c7264e6b804602d40ac4cdf837602d4034802302c6059466f81591f913936034806700c619e426c8d550cd5337e0dd80b502c6008c00a83a919be056c0b883bb00d2018c33c8e4d189e45da72ac4d907f539361dd80151c9a02d4011815b09b201a4031867907e24bd43354e4d816a008c0ad84d900d2018c33c838f07ee3af43354cdf82ca01a4031867900ce337c77c8fb31f7a3f1c1fa8e2f03fa3eda1ddc015037601a40318679014e005c33386690776141472a816302ca393477c809d048e3ef47178e449cab00541dd86690a121414274876f05de0bc405b80a71ca939368cd8e51097a44ea3b7c4810926127c3f587ed0ff610c43b2c62308fa1d943b743bb9cc239340dd80fb00d20eec0b08ef90fe10eee3348667002a01a403186790776391465a8e469c9b005403480671ca239347898e6b03fa3c52746c0b7016a0be2735c0690cd2199c0318679016e029c65a828f04823c2a730c1bb01f6395e0328063026d39360dd81711ca2393400a803b0322032c05b80a70f821fc411382ef1cab0a3c5738e449c9b06ec03480651f1a39347774e51816a008c0bd81589c9b02dc0348065004a05c43f882f1043e20347c482291c992fa65f48cfc9c9b19a4333806900c619e45738c2720151f3621887cc9c8f02dc053929e9c8b3914034900a95cf005c5734c27816e029c65a828e802b018c03480651ca206ec00a8e6d0322037c08a92270d9a3b2c06981af02c6034c031806900ca39440c880df022a489c36680b50046309c0d7473982e21ce2709c0a7002e08f404e4c1180f606dc33d4943807e1ce6063808a802b005490181bb00c601a475280150926018c0348ecb1cda034c0328e510322304c33c84df0e72175c2ef8cb51286489c3668e13035d250e031806900ca394405a805907da0aac4a18eb48e73018c0348c130cf20e3c6088739247a39fa709c0b500d2018c0118163184f05947304c1180c601a43e78e7e8e73162c26f80b9016e0ffc71784798ba6176a1ddc017004a2fd40ea43b9807e031c6134341a2c607a6303846683730d9439a401580c601a475280651ca20ee4766838f004e005c00a864b0c92126416e8e4106da4924925401580c601a476581bb00ca39441dc8e6d24ce101c239847901a6064406f80671d1a304445a83bb067a010c1d38e410c7e1ecc0dc87e300b20054455858b115a20e415581e90d0100561a084290e9e00521ddc5890c7e1ce41dd43b988da121c41b88b483770ee40dd806900c6384c94e8ea49c2706ec1dc8e129c8701a40318e6b1cde0e447364e4180d2018c7208ec11d960e9c7684e419c623b1c1c88ed89c27)) (q (ReplayFast.packedGroup 6 0x39063da92bc9beb01746fa481d802a207271fc61f223538f61a28cce9c7704ec1e581369c6303f422a9207055138be03a81369c5b128c09d4e2b81d2043a714c2e10275389e957866e9c4b113c70fc5eb054d387613685da9c370b846d5427b84aa09ea6f6c62b1bd91f0606387c09c33068c0904bdd83262f720f6c57703d931860678c609c2f032c0d74cd5883e335223fc62308fd1fde03f87f69c134bfc9734d8f8b6e489267dc0c9011533b601f8cfa9967032465947ab81a61eaa3d4c25d0f511be601c86f899c713748ec47cf88061f3a27cc19f09f133860cf868286e303641b84739807e1ce2669c4e71b1d333e2db912e9883068462043ed80ba0fb23d0c0db0f41170e03c865700fa338c8ae8ce100f6334c95c8ccf0b8633b430085f91c11225632b815f006247fc05e85c7033a004a05cc0b500c601a433c86570172225427e86aa81ef067c07b4e15808a48ba36ac19f0da9384e03c807b1a7138262a58573105937c620e8d0e99bf03ec1544c9d837a07ca62ec6230c7d312e2bd85bb1b99311613181f898731dfc36d4c27805e006c0ed4c1b83f209c464e4c11837a07da5f4c6090add2f0e30582d295cf47d4037494398ba04fa448c421178507be0db81ee9057014c087447f890a10c423f482189ba118a3d2c6370a2e15a225dc4bb0f491e6625d8ed90f323b7a25dd2cb1c9103de07b84ba8fef018c06b8c388fe310e426147ed833e214a0a4c0c9081205223f5c60d065e1f8e28f80348fc3187c704866c8f9f0c841f047378aae48ca36bc1c50dad1b4690086e489f3106425e84f888b71384893437d9622121459b437384c607d21b8c2390433014404e41ed8c421434915864083cf223c242889883c749e4320402789ce062a00ac027002a078c19e83971c75078e0328063004e00540f18e4f1ca6018c01380651cb24aa472541e380ca0e741d181e31f3e4aa47be41e380ca38ec1cb839d1f3106ee2718466835b1334219844c80b319b48869178804f06ec03181e300b2021c01384df09b2466c2738e150fe1009e0138c4500b339840f181ad004e0864033806300b2386c1c783f500c6019c75e80b7016a3a24335830b05fd01660dd80151cc21fac0f181ad004e07b41c7806306e2124c02c928d0f9e399a02cc38f035a0dc40dd80151cc2078c01381ed09be0fec10c8ebd00c601640f3807d00f2398c728866a83cf034c93a4059802a06ec73081e3035a009c0f6805906e61afc0f383ec86e7005406984051e950dc600a889908ee00540dd8e6103c606b401381ed073620dc95588b484ff06bc7a586d283db019c031805904fe3a3c737803f00ee037c0c880c703da1ce213fc219071e3af40318e6f1c4e0fd413f8e2f1d3d09fe0c880631da6102c03e80671d1e037c02c80d104ae0df434082ab1d7206c41828e8c804f0e3c0d6802701721b7c75e81e31cc206ec06f801500ce018c02c83ef07e2116c368873706e63a3c737819102e2031c4a181ed8d3e496c913827f022a02841b881ec86e706ec01f838f035a3af40f187eb1cc203241b9928d0322312a1b9c03f196a02dc05a80a700c6008c325866b051e089c178808d05c2056434f82ab244e33f41b9473783c60054033806300b2389c70b8e1b080a0e6c06981911c5617540a2825f1c591b4665a80b7014e018c03d80771c3a19ac11b828e88b706b41f8838f0fd6078c00a806308b601dc713839b1c561f8c24987cf1c31116e0d681e300c6116c737928d00c64aa4733445b835a0fc40f181bb01be005405a806700c60164011819108b6389c70d8e1f080a034c12b831106fa11dc0d78e2902c63854341c4bd02b5116e0c881bb082700fc0638c4a86e71b9472d431183220344689423b83aa14fa10ec6170945086605b80b52516004a0d6c1e3002a018c0d6821900ee01e47128e511cca0e4472f4219835a00540f1821900c60c4471e82571c8603440c881bb01be016413f821d1d8608ec18f8043182108ee0318e991d0208ec57341ad802a078c10c8063062238f412b8e611c8603440c881bb01be016410e8ec3063e010c1b9841306fa09fc0d68c1102c605c474c8e251c263a02209c06300f601e43f08e991cca0b64690831686e702dc05a8063060a0bfc75c427f8d720dcc976421d802a078c10c8063062238f412b8e4301a206440dd80df00460e4410e83051d66104c0d7816302ca451472f421d84ae03440c8806300b200940d886d106fa1a0c03d827f1d2e3acc113821c8827064406f806300b21b341be922700f601e41f68e971cbe0aac6f8437d8d9a1b24913873b06e70dcc08a431183c61fac73080150376390c720864b06fa49ac03186670cd20c447238c270fda38921bec01500c6078c0dd8e611c82175439b84130432390c0c8926b01be0df47618c0d01a619ac22d84df0fc5116e12f80b7016a018c02c868105563acc187830086fb005403181e3037639843f58e410baa1cdc20982190a96192c718926b04ea037c1c8831f183219ac22d84770fbe45341be445b802a0e440f187eb00c63b5c27f81e308b622d239bcedb07223b2222dd2bd0f764b34105421980ce018c71f8e8a83c700541d1839d072e06ec3f58e6100ce116c39b81e30432418c82b92a91f0d08661c78397073a337c0fe8219000e38bc806421983fa0e3c1cb839d19be) (q (ReplayFast.packedGroup 6 0x1b4a9c3c50f0b6e4e1a733c61f1ccd4e2644e8ccea6e31dec8b782a9054a03ec2f4937108cd229e2db88a6a70f161488d5385852618ac3c653838dda1c729c0c5bb0b6e274a9bfd2e50849446606a84269ae318946b849b38b7616dc4d948a78c7e4464453537d8f2a0f742d9537b8c6616443275207a40e114a3b5c76b0ded0ade314843709d60adc3385379812e009a0a1c08502854dde2cd932ea6eb05040c250838c66420a9b9c4e717bd4dc619e8530a2ff45fc82b536f82121264231536d8b82266a9b5c50f0b614da682b8ee3114d30e644e88a6841730e410553679bde0a9a9b2c1eb0a9d4d8e1ad932c866f106c19b85c6a6c345bc82b535f866a04627c5c6111f154d768b1805703a9443e8879178a6b70f7419e83f68ed71dac259532f89424cba1a9c35322c54d6616e8652a6734ce426353578c4e2d629aac02f0066110a9a9c27924b14d463eb866ca69f09c40f9534d867a4b6a9a5c57f0b122d329a4c51b03a9391627380971c894d1e2668bbaa68b09e41835343948228442448a1ca68329fc2448a72a67f385409b50ef96da2f4c5d48bd106ea1704877533b87d20fda897d33f225e4cea99fcb7b1722121c5a4533da2a215b299dcb6d09062ea211dc033003e146411d5339883213ea36ec60f0db94cde30a917aa66b188c3128a8aa66703fc35981aea6631264997c2df22694cb62728109092e11a2995c10903153d5621785eb1ea93e8631184871f414ca62fe84570c99495e92b866ea64f13ac95053258ade15ac991c41f22a13d567aa8466a643070c0ea531f8c4a3e8298ed2bd22361ed42f4925ca637179444e5319809a027298bc0fb09024c563cc8644a6273b8c6e6531192a216ec46b530d8aea451e8a385d6a33318d424c9198a61718dc28f860ca613013406c809ca60f13ac5d453059776133c4a64f6189c6025c7b0530391c6133c518520f8526483a694c60f1a514bfe27192fd8212119a6a4c60f1a914bd661a83fea5d3493c5da4d5989c63562957d16f0ef60a9c9578530a5cf0cf494552e1a23218fa96ec0fb0fcd1ffe30787fea5b7145c2c59162a5b3021c89b52d58d7a15b2965c487174545f68be8ccea58316dc2dc88d4933316dc4cc52af867a03ec23352a9883617723f5c6370fd54a7e30a8d98a53b2e2c62589ac970b2e14267892ca52f468c320528d8b7e0bf2944c5bf25114a2e2db91312445363e2dd874090170d146c7880b0f0949d633483fea357134493a514989ce46aa88fd14924451496292911ea4f313345dc5275899a24fa936c77b0e3d49ae02b836ca4cf1704313866c9ae30a4c3628d70a49f13ac5d1524b899a28c291ec59b226926662dc8998a45f456c7cd522b8b8e489620d85d6a41b137c28052098b36128489a5201a41211528fac3750afa121c8fa4ed3890610c476944478c26111a8fad1790f761e3c2a644478b5e1e5c3c9916f0f1a1cf422382a6a3b314343109296a3af0a4c3178684a3a716dc2dc89649ccb144c2e08e649afb150429e83691af9469e2ba85dea33716fc82f517d9dc60aa28bac5851715456e97485dea28f4bf42ef514588623b4c3f348c385ba230a897c48509122d52893c61323a5448631a9080a1cb187c1498ee122f1436e2dd90a781fa0aa426890898c26451a843c49f0a0142162c18d8ea1071644840c2dd0c9d41fe24d9170a0fb121454650638b7e176a82fc2750bb941662c985d6a0af0a4c15243398862113a19bc33706712286450865ea0ab16542eb45f18b163eac2b685dd0f4a17c2817c64f0b22166c5b75027817e02b47f750218a2617042d74d999b32197a805c41b01813fbe1478e8a9fdb3a342b94fe981fa3b6a7f2c01510693f662db865e9fab1e143c387010eb2387a1bec37d16393b6e90e8eda9f9312145144fc78b8228127dbd1190c893ece25190429f57145c2c5853c9c3f387c2294fa18c2a34a23a1c74308a93e7e1e8804b07b13e6e20d85d29f3316dc3a04f91890a24da7c6c01510f13e2e28785b71f1345242964f8785263b827c2c79922f13dd608280349ee7469c3224f71817a0c027b6c23d07fd35be27183671add3dae1768bde9ed3183c3088a469ecf121c5d34f65802a222242fc01510bd3d8e00a88869ec30d9c1ff4f5581f60a9a7a9c35d19a53d462428ba28b6716dc2d94f4f81f637a27a5c33d19a53d06315866e83c7144c31081e29e6b45f460b4f298c2a475a793c4df0a093c8e95e9175182d3c863ac87849e3f469c95e4f13883609b478941cd839a06fc29e4f1585da0a2416c83129e27089401985c68fdf1fbc3ec4f0d8fce45fc3374f0386ba163a777c33d22c53bb60cd80ef02b53b6e8bc8e258f6a46943a98e249da7481c2274ec99dc2191275ec48514593a7e3da86408ad3163428b85689d3b13ac5d34e9981fa0aa239ac58d0e693a5e3a184529cd3192c73445698c6615a23ccc5710f6912ee25d87989b0310c46c04e918b6e2cc2747c01f03b53a362f7866a9d17106c2ed4943928604f269ccd391cd745f43704e67a26645e2732c3750a99398e2ca853c8b6b144c2e085b49cc30d148af4e5f8b36177a6c0c0fd0c46360272dc701054d39662428e509ca74b648824e51852603f47b491049c9f356c8824e4d86d2392e0e9853e9c93165c1ae83d49c8f183c3098a249c8b0da41ff4e438e82) (ReplayFast.packedGroup 6 0x10e421d843d04f614fa221d307177509ee1c493ed04f62ff41fb85c70bb602fc147427b809e07540de92ef09e6385411d8137059e048405d80bd031a4b7c2e3906f213640e48349097211e424420a827a8477110c17040978df60a92049c09309c2025c0bdc4810a11025e04984e1013608b496d8619047614fc2a086010a32146c3b7817b02fa025c50344aba3221b1425582e6940f14148a183f68477026c02781d5006608ea3e6c6151c8d12fe31493ae812f181c27084c309d2025c2ba86090c0e01fc3e68f65006a03e408e8a93097d1f362ba92aa8e3f0b3c221c12d05ad08ee04984e1013608b496d8e150c32013c0ea802f0a3607048b1857504761f3402781d5005e110c38f47cd89c21dbc0ae86a91f8e0b8238fc04f03aa198c0e185050c3a13a425f423b809e15d40ea84e10a0a13a438f86570476070a38fc61d097f12fc5038b0b14122d0c55c8b4116322c9430a82950a261f3225fd2ab0dda19c43eb87d90fba46943b08721097e1b849e944bf95c22bec9408ac8847712e41fb414b84de07d2080c177027d024e8978fef013608b496d86190202013c0ea851b22c6024c11d83e9029609d42ea828f04ca36dc2518b0309461c7c183414b809e07540de81c11c2a40949fa85fd097e052a581d0d5219e432c1c88b028297128c7c6814b116e176a38fc71f255a35cc87748b784e6174a459d2bd274e1efa0a5c57500fe425486b82e105ae047c06085db04a616fc86a8fe31f8a41ec70888b3116e063c0a553f589b6195c9fb5025837a128c8cb90248477136c1fb4101845a3e347f7823b00fe186429f86070a36025c9fa83e9006a181c26d81550986182427d81a3020203e29fac4db0cae4fd4263415182a206127f7c23b013608b40498fee8ddb1bb44da496993121b844b448818c5622027f7c4e707ee171c05f8feea7e303644be53ed866e0fda9e9d34512d54a1e9a28def0dc108ee04d822d04754096827907b03fa3aea766c3951d993f1e2fc8d51025a47e48e082d70176459a70cd0570f6222020a9c1530985281e32280590f6a281c8d286e11f8d226e2bf89a88ddb2b545cd8a250be3084479a422d813608b42c58fab00a207540499287006602fc2e891510be10b0e2fe9324857718dc9f5860c845b0b0c113822d0bbe456c6b24263807601ba116c2c3044e014470a807f0c3214d429c822d01b20a3c27383f106ca0d5c05b80bb017e09841318265001619ac0bd817d057614149e982e1026e13f470c84411a290aee0288e1500fe128c897909505c204e415d811d113508b61f886ed0bb616fc27085390a6a15d40288e1500fe18649f6817b0a0a1424274842109021f8411685d3016e02ec138835727e108b627082c3044e14242408505084213a49f385bf067a01fc0438619041a088c1368025005e00cc1b28093018213c422191730c3a19b43eb8753045a4fe2376c365204908b63eb86ed04f208b29fdca1d0dc22b3a812d0252372176a9fccb19035a2cba812c4a30a7244bc812497da462176a1a7c9f704222932161c09b058603641478267069e175a402c58927f10d3e70a809b00a20b0c06c83f1051e098c0058261017e02ec05b835709ce09d403f86190aea14d429c866b02f6201428293d309d20d3c4cf925912f94f4e9f581cf27a600d2402c9cb069f4af46b187bf069e2012161c2c30bbd4fe62c089d085870fc416153f789864fd60bd866aa7d70a7c9f553b980ce02dc9dc53eda7ce19aa161c2c30bb54db60d1813c931326242e0898a900b4db44ce42c3813620149f685390a6a014470a807f0c32139c69f835705864f9c335817b0a0a10842e980bb04e24fc69e98035039e0a7c17093a8a7a74f4c27e42c389ce38549f880bf017a108417f80130cd605ec0be84c527ea00bc251912f08864fdc0fc81c9058642529fbc4a3039e0a7c170813ea7eb20140288e1500fe00d4251813f27e74fbc17053f180a2139c4028e1500fe174c1388273002619ac0be84a3027204fc17082bb11364fbe08e8138a7db026c70ece1d0441078e30781e2a7d70a8401a53e984e207d29f3d1b90025443e30f910e80b3187c02c53e5966a170459953dda7ba04fa535ca6b0b8229a27e3cab70b822ad2503cfc7140d4f8e0a98184a0ef3abc83b81fd208d4f862729103006a041423153df89d21fba9eec2e127b7047c09c53d98136201a9ebcb371622122458153d585460cba9e9c441098d4f4638387d8a79f13845ef53cd81d603b430653cb894219329e4c61f15254f1e2c686330add4a86272818a9d374a8481b82011d354f1627383fc9e6b3cd437053c3852a0a4c52b53c18afe22b29dfc86d277b15fc434517fa2fe3d029ddc1eb22c13c7e78f86e0a773019405a82ff05994a860ff82031d0d43e696790f88fdf1fbc95053b789c214229cfd39f22754ed62748ce8a7672bfc2438b0ca7630d1488f52c5a58a0a92402c01510094ebe3138bb0a75b02ac0548300a757143c2d741438836050a9d4ce7b1fea07f480353a784f20d3a9d2c43308622c6a9d1d2e5085141fe31a907ea74312741ed4a938c5218ac549539f883234129cec78b0a994e6e24d8508a363127c8d853999746121c9b18b66a72f2f349cacf5117154c6e98d852c8fc714743f1539386b60fda9c8c4eb136d4e3e1aa8466a71b17ac259538b8e9e)))) (q (q (ReplayFast.packedGroup 6 0x4dae202846f24693f9e205832306ed3a7e0c98e169aaf0c7c1c98ae788960d2a3f8c4d70fe1154e0f58552916b188c7f343ed81960fb401d8ae6915b0054439489989ca355a43cc4d90985218e07e87e6907311bc7fd48379e824f448b0480d80ce019430485fb05a5079e0f388b5002a21e42cd912103ce22d400a88790b364f2c40681e7116a226441b80b7016a01a403380650c660c0441c904b08ee3e0a406c1e7116a00549bb887883cf4dac45693c103ce218c40682750c424a5a406c80d0bb522ae14d82b0901b4dac9e0936683cf4dac9e093671a8e4dac456801510f2079c2cb88ab0a1a18849e0880d0b76446a0f3d36b115a18849e081e71d3d223e14485de83db0a242ec41e7802a21e40f393931155079e44c801510f24dac456863b111e07b41ad81e6911f005443c806900c60f520f6c753002a21e419e81ed0cba3e741ad888ea72701a40318e48a6d701a4031801526d621e42c28e4911554dbe3da87531f394dae0348067002a21e42c9856d26cf16fc6b1535d8c6e341430482d6a6a3145c0348067278d07a60f4853ea68349c4037458f86be163a0f3c1e711694c1e8b98224a5fb026c9e252f189be4e6a977c5b727554ad6272936ea44716dc9b551ab89c64e4a5c2d1ab1709452e2db92228fef06943fb4ced818e33b26ddc4d71b753da630a8f68901f18d416e880e9987183c95a468180ba1a02630c4031985065e03c8196801b0174006479f875200f4037472f98c20e748a5879f002200143974d8f8092464a3a1c6111b1d0a1e309874285030a1c14080c0a5ab03f495352a989262082916d367061144ce89986449d9b0944127828104490ff603f808507f938267048ec51d9a3b7a90cc295012d47ee2e885dc961314641ac9162960f2c1c2e08b08a3f318242fd82d0a0db486c34944bf8c3e12fa2b2c5650c1933d61778cf4a04f13a42814f8d834a0bfa682c6370add029e9a08aa28127024c05384e520f52c063f5824c919310e421e91be8cff146c0e8853c88a3073411240a7814e0bc404984511f56162c0e8867f049a17743f5c5d104491dbe251813c8ddb0bc490944518126139c1ff80a701260bc433f824d08a214e49ec85dd2552169a33fc4e701260ffc053809308a2139c17886190cfe23243b7467f8d76139c17884a3225e19fa228c4e705e2186422388c90cd5111e12782510a7e0a0c28d8224835b28740d68a308477093c12882830449029e11d80a709024eda161c211045d09ee9d9848509122c0211dc4e7012641ec89780a789ce08ec04986190586111c96d8fab0b16145c19e80570fe60d941ab913b0bae177c81385bf014e341436f85051a3207547c684e9097212f40de93250fd6058430e80fb00b21bb49a891a50ea609ec2288431145d111e16184e70476024c89b913b06ca0f7428284e91cce41b425f8447234719c49d387dc888f111c58c4c999932177a19dc2110dc248b42d841df8b8a077c19d5181852a0b9a877c75b21971c04370509786b210ec233508b86ca4b6a339c4e90ce50b0e16184e7012641ee1b283fea0db26344b589d113a640ce31385c11e4b19bc6d1cc690fad0b0e161898993962bcc52085f117a5111e5a18a0916822ae42dc82950c4e144c2e0844692d348c42ee489b810a368a161c98909ce024c16183fb1f564b6c1b481d5037a4b54402c5bf221d0b0e1618805047635cc3df8721221e4d149f242c38476262416180930946226c4b489968827064c209489ba1163c9411490330f3641b2402c8051135262616185750bb616fc70849698c8a1ed48d2910f116626244b486e1243141a62739212814f029c05b828e858708ec273809320d24b6c7d5836903aa00941615069a0d208ec64c85d6a0d341a413a857523461912834c23b09ce024c42f906905870fec7d592db06d207540de802b0b163e3435d8d1906ae145c6db86190dbe0b0c3f5907b05c2128c82182011d5541ee3f582e109464302834c23b1932175c11d85750b1641a2130c261044141a69f28d62a04b19ac97881869fdf13ec2624db7817e36da7f1c57f16d13f1e05d91fa993348c464c4db7815a0a3a0efd1ef03be08a429d4cfb808233ea11dc2ef012618646db84e70cd608ec1449217062d1e6e0df822284770bbc0c3818b04761e6a7c6c60903824d72723c19d237d34660178d189b6f0bbc049861909ce19ac300853f119302e40c3818b010208ec07488c900aa004c6d1c32b00692c0e5608489159d2a4e45b827324c9224e0f58b8c8df7037c08a417f85120942049c0930c320bbc0bf84e50cd6460430184e502ee224a0bfc09302fe139c37d4a5f84d608921a7c34f12d51bee1778e150c320f94335417f81260bbc70a861902fe13843b7815d0df604cc2844a078b5608520bfc09305de385430c8a0702fe19ac0ae8133225e1aa2503c09309ce1bee02782ef0c3219ac37d809b03a91bee1778185047700cc0178657237e47e405e822d8dbe004a049c093021208ec04984e5045a124c234427b854a1b841498a5e8477024c116827b0df608ec30592fe8df7139430c8da30a7d08ee04d804f012608b40ea802f037a1bec50384e51c2a05dc8df846708d206740cd85fd047604da503c09304f613948c046fb89ca10e497e427b8126139411692db0c32198c0be82f108ce11a42fe86070c16) (q (ReplayFast.packedGroup 6 0x15d425482f9040a21340fa88c3118a160444588c10a623ce403f8019010600ac0ea824d05e251ba460c4a905f2081446188c50b023924445484d85f215d4890885d04ea2134437c86f106222fe60286e08a6301fc040812f02c21ff4298854919a23b940b2816b1df9213646382f913ca217440b821105b20064041802b03aa400236dd2cf0dc1081625482f90aea145c682884d04ea0784a3e8831040a1b6c8d286e110b9213645f863700fe020c2ba8fab23da279412682f1210202c405782ff00fe2174418886f0ffa0a549428e2302ce025a17cc4a90aea213417c88bf814a0064781807485f33ba405980b1015e008405282f91146491c31982e11d412136059930c907f469482b45319df23baa254c8c1109a3a2445f857b118a184441f80b3016202bc01080a5010a02042ba88a30ada16fc463862b0b6e143c181885d1d2a3d0414d812f0fae42448478fb90efe12a46f9853097d317fc5f44e95816202bc03f80810606058477b87fc9d13029400c857500ea1284a3885d69077021404085fd10761354263484d918215d44268635014a006403a84a126b1213600c8083005615d4463884d1d1221bc4f282d910ba076440b821120013a2605880af060a0bfa426c8c7117e01fc041885d109a21bc79e8e890496205c13c82111ffd3a2643780b1014a01fc0158275051e08ec74482f10ff93a2642e88c70b6e184403f88311e124a140b7912a909b0204041885d003222fc03f802b13ca076440b85bb10620a542ef827504220b0c7d68f050dde45bc15380fb02d621343fe48c19182520c05880af0aea3a24462906505fe51e2744c8c1290651cc2ba85490af602c4057802b117e419417f81f51d112306a4194731d6e152474a88c09d7f0b7c3274e95816202bc1818e949d6f02c401581fb015e0c0c7444e95816202cc04185d31d6e3a542d58ebe9d6f021475b5483816202bca3c94830c6e0c0aa41d479016202bc2ba8303210251d26f9c32308160e546f98378a903059c0d7547f88ba0db2a3ec63328f715d48405479803200ac0ed8e7ca8ef02cc05784fca8eb1fcc45c5473803200ac0ed8e7ea8e302cc05886c10ba54b5e96b82a6a8df19a41ae859707fe1504a36d2530bbd51ae2c294698f324af2151c03300620a8aa33c4e306ca07a29b4c5b726d1396e8a5928b0f0e179472d54658b06188c9705463920e13445675461806210fca05cd1528161302970d2e12295517e32e931b8b0a4c6aa2ec3e909de1302725c65715d10dae1b58e4aa8b7146c0e88d3ea8b3252c2678bb8a89b1864a265457873a34ba90fc667243d51561ce8de4a4bb1dfc92e85e90a5d514e33283fe9b1b033c0668d8ca8a3185c30d912ea89f101421354398c4a50ae798905695972b2c24086650a1228a2605c05718160db2565cacb01fa1994a1594390912247c57c8b7aa85703eca1586650902142430c861717462ea498d85bb1bd226daa26c24303ad512e2f482a4959750aca2586170c362e0c78f8acaa897186c50d54498d1a1e42a23c31705c1511630c804903b606fc0eb86671c2a1aec1265235880a122c91a872b0ecd510e33383c70f42385412651f3a3e614aaa20cb4901fa248aa1fc9eb11be051c507543d819e1e7aa1cc617287150ee07e892aa23f16dc88f5439945e185c30d8b8301fa24f2a1bc489171550d602587c2a867186430d87c2a86302f489f542f8c32251aa16c0fd149550ae24086172852509c5d454298902199430c85850a122e8aa13c6650a11355e0218d5696f7186c49b8a2901fa2dea6f3c46f08da379aa12c63705ad0bae14a821105d54d963179364a8474fe462285d88ef31de437b533789a24cda8c5c61b05e2462a814d3cd0069404668a87ed09813a0674083a120513ff6271836508c13a167428ffd03fa4042681c1bd1a054c7630f85bb2639508630d865709ae19aa999c0df03224ccaa0ec22d0656004a842d08509124b827d3c05508c13bd6a0e8fa71de9507e07480ed098550760b88ef4a643423c2a49038a00f09b41124f3f8c5e22ae0f588aa8e1b1c348804f39a03a401c0ff8ff49e5b138c2344eff8c2613443a04cc79dfe331c0b88c329dff05ac0b28c369dd73cb47754ee59dfe3b92799c01f00e93cb679f81671e653bfe79681671e713bd677f81651de93e9e0b58fa69893012499041b3818e05c439c8c490365228e45180c0a837038c08a51ad89ba46b2a0cc2ef030d505e8b9821e9dc3121c31185891dc218fa651cca30da5505644a8326a82711bc2455411807201ba079c4dd092604fc281813908c60b640d180f2a81f0f74260540d89ba5022a05c19f02b150262498508a7ab00cc01893d48e531ca435254078092458c0ed540581a606baa01cc270241500647b81eb129109a628b858d0a7907160e2826903e54ffe20b833102314ff61cc8424856b017402f82b4a7f309c40fc531ba63a178498d53f781fa134476d4d718c2a35c20eec05703b94fd60f881d48d1710c4242868b089d4fb631085c10cd947568ea8670a7cb138c1ff4d099a1215329e9c78f0fb54f1e2df8d46a78b0b6418c53c1899e1d029dbc50f0f0614b26a1c2ed1a854ece24d864ca6df12149b78d729c3318ac70c53af895a3eba9d5c54b0a8e42c2836c03b01c20594065814f20da01ba37dc19908da1bea9c9c4112469) (ReplayFast.packedGroup 6 0x225e5f58bff18322f9c0c8807b01a610243d4c0df0d011b6602f8d771bca37dc65d807b0f52101406981910db121de097813307a5219e2ea82430472027c61480451c2a510c1e78e071a4604bc1bd479f84b6097c6bf46f9a8aa37da34ec04d021d05465fc85ab0e8e37441f1409f85060a2404f80cb018a33bc96f8c36813f054404f838f0d3a090c6958d3710de515a34ec38f0cca1a7469b839d07f61af4697469d871e199443383fe813f0a0c1448227013e34dc96f869d18a9027e0a880230c36089c3cf8897013e33fc62686f902c605c44158c7e813f199411383fb013e1a7461b409f8c32015c0ed81bd004a186c11a88770046089c621882b0d3a30b401d806f0d321d3c3d58427117a316c04f8c33228612948364c438c32186c33286670c2e0a241138163030e1be46218c3f117a1d2493b820118be311c2ea895505c2318c62782ab0f5122f63d5842718b610040cf80ee912f186c6778d2b18761be40b1817118e21f2602a810e8f3f05441218d2b07e205441218d2b00a2008c30d8d330d8601bc01d8c710136043a361c4031949054601e8151048634dc1d4806f0d32090c60a8d3682a30cf4a29411b98ce33b461840ef8c32199c1458d610d8601fc8f040238c32185c1448c2701de008c07380e902360b8409982ab1a76326c6658cef0dca1afc3a78d3701961f2208dc619184e348a011c0ef0c32309c638803b004617dc2fa811b01f20a2430b80ef00d604dc17082ab033e06340a880dd0cca186c45e850509460e3c3cf806f238e32da3cfc0ef071e225a011c619184e03bc01180291ac222f42008031003634dc638803b195e100430c861b06da34ac1d48ca50f3d32be1c78caa96f70e5c6f048bd819e032c683415182a218646138d3a9147185c70d415181de0a240a8487d819e32ba0a8c06b09021864613861727e6348a077c619184e006c0118029005e0a2c1418289117a01d407785d50f42164c1e781f502a235842008d230c32309c06e861705c204bc09482ab06f637dc6f28cbb1c0e3574685854b04be034c0c8882d0d010dee1bd8c9b08de34ba1bdcacb18e1054630c8c270bde17dc30b85f50236348c170812f10fa0b5a077c28b117a0a2430c8c27004600a430b82830bae03bc2e780c10236054466882e11a45054600d80750bae046c1bd802f0cca17bc2fb86670ace1b8c66b94271be60b4409788a302a2301473a8cbb190e380c23b8b7a9ceb376c711c46f08d632f26f9c02f0dc6008c0148c7d057a36ac6ed8ca71b4211dc6d64ddb8c2e50a45d44cd7823617bc2fb85f5026a04c4168887d833a03e21bdc18d0a860e3c06e8dfd10fa330415581130d7e1ccc66885671bd610141bd837908de0c7c70283cb1bb533462f785f70bea5094169819d025e03e2077c28905060a2c45e85d7004600a401785ef0bee07d4077887d023a0b5c1698cc118fa04bc09a8e0b191a3814635c46d159503be141802f03ea175c30c8c27006203bc68b854917ca34ba602ccb11bca32046f38aca81df175c01880ef17cb107c08c40ef917a186461380ef162f04d469140ef8c32309c6978283005e07d445e8617284e34ec5e480ef193611bc58b40ef8246047409480ef1bd2335c67c8d4d18f20594a004b178b0a2ec2460c48516ad22f630c8c2717ed229630b82e1180d225e30c8c27112e033c5f2806e9147008c01485f70bea44fc0d1819f01f1225e01d8c70910747248dd824e90fb185c1708db090ef00cc00f91e690df0144a1948678cca186430d805707f62176195836c90ab344c006885180220dda426d01d1fea080473d47559d3641da258c4330eaa12c2421c0f502b112ce74284b310863a142598e78908707fc73a483d94224a9c56048298c524d5a40fc2dd0599204606d87f5809601d23f4c49f09e507761b6803303b90be600e803306d9008624f864c8033008400c87f50b12210c01085890fea006441e88110fd20be440f47e9852a1b8437b926910261fa40a382e6902718ec17c809290230be444147f58afe008200cc0210b0a0062298c4e115f1020e2db85bb1025006600c80830056076c45e853113ca2044428818904220b64800453190ce214441480190056076c41e807f01064a1c408853104961fd413a8147162d210e4218f0310a920f641e84d90fe602ba41ec021107a229417c858910ed20f62c280208fd33c0c3f4483b88621214227483181fa4cda40bc48f0a111fe61af88af19c51bbe271836507f914c603f808318d50be6042807f06ba0fe2010c02128e902be05980af010a02047f74021804202cc01682f9023113fe03f8029003202040c3810e85f30084059808500fe1b0468783f8840b0a549164021840a008417c416b8ff23caa058cefb1f4605ac79b4021804218d4a3d40218a6202bc10180210166021401580810aea1bbc27494770162205c88386c1098e13fc27d4817907a496443540b18aea150c2bd858128ee20ec05980b1015e13ec2e993b320aa21f2377c0850102362c2988021015e02cc05280b111460804377808106023ec47798531016202bc1808201004202cc05288a3010a41347c1904b095a11dc44b46ef816202bc82845318aea419477444b38402080c7f942f990ba231c102820310de279440b85b905861bbc8b782f8895310dc25942f98dc220c2102c0b10056))) (q (ReplayFast.packedGroup 6 0x16dc9d84d0d8ab24fe2683c35d0a8115de2bb862124bd340e8d487d723221db49c682e698cf10646334be382b2057c0cf84c0881f103c5f14d01866a454267fc4d11c6133f61ff84d90b8e0fe20e6c5950399336616c831497b73a7c93988968d6750143598bda915722aca2493648b6316c48f182e499af0bb4a104cd181d2056a665c3350711331e27880ee997f00cc1114c8199020aa2657c02f0036076264fc77f234a48a42964c9b852a497a648c4e317bd194e25086350ca532261b381ba99033b8c2974c7587fe0fec633c32b0b8d2486268892098c7021403382712015317e334831498b717f430582d098b30bbc18a4c5585120c4a197c067065d313e21c861f1176119c240833d25c1313626880fd24a21152621c35b1e591ad61af84650c0e365207fc6b501fd30fe2df81ec85670acc236918e986f08448804c339e06024a618c1a509f530b64a684d1172130a69a38b90982b45a41474bffa4a6139c8b492de951303445444bfb85de0c5a5f7c0d3197d2f8e190911c97bb0fe48ae84d907fd2c5e05581f2865f06f419744b7871e1af20fac4b702b507260e481f4951309649224a07880a06441cc846f140e003c42a4a078732281a2aec3c70aba37fc1c54a07832211bc00648bd880a0e44544437b86520dea452c4bd09f9228e0569150913321e42e345658ac2159239fc1930e7d225e065806e91070974503400d801a0dda43bc3c50d79219e34c874f0f55214e037800906f1200e1c88c768343068409047c188060c841f1473f880e1cfa3d4c06301b60302197c32f1c1d1e863a287aa8f3f33643e746d9883e175a368c25d1ced1a8e1e087f489eb36148c0437b877e1cda11cd3451bde0a9211ac4631132214a0f7c1ef09ea3b120f7c391072e3b520a9cef51005046e58c891b01fa2822077c4db02a5027e27383f6806f400c12a90088047027c0118bf30046185c144803705c233e201bc03700c6008c2f785f7023604d40948c6d1a16325c11a8acb08de11b416b8d011a1a0694077411b804633e2077c41d01dd045e1bd8d3a806f008c0978cf88047027c01186170c360a2c144803705560b844528117008e048c03a810f194e0e3c0b181911b4e034ca028c150da5045e1448617006e0aac1708c79044e045c6238ced0d421b3c0b886191b4e046c6538d23280a0634a01411b82e200fc0c887c0822f0a2430b803705560b843cf4037813e089c11c811717d600dc5f38cfd023500de11c8289013e045c4528beb183200dc011866703de220c0f886a300a633da351c0370cce4ae412741ef8322034c30d869d02ee058c3688bee822f00dc08b8b1703dd13fe02583fe8583141425141178092045a11cc1ef013e04ac10541ef8cca142411c81ef006e36aca288071022e348a0f7c1ef027908e601b809f0c32185c14482e1058208e409c8d0317ed08e60978617051200dc17082c1044e08d444b82431a7508d609782890c2e0b8416086650c2e186c284912f00e2045c1bd84d30469045e30c8ad6806f027c2f785f70c2e0a24113803717f6045c6ae8d4d05c204bc09482d718ea327c5658cfd08de11b461f8d551abe38543fb8235878e175a08bc1351a9900de04f8037022e07bc105c12d180d07be0328289013e229408f80ef0802185c30d8227183a509c897838f1832034c2158c070e8e049492d8be719da046e5f1824317ed045e01b8123025231e401b8289024604aca138129013e0a0c332866704ea089c69192df046a062c6238d69018e05c4676803f0d4650bc34f927703de15ec10592d0806f089c11c84ff006e045c09a8ca719fa04c409a8c78822f04d4623403789fe00dc11c80230512089c36c87a110ee045c6278cb119fa320208bc0d302921d243a3922724b6046c0c8846f022d1e8630d812f008e043c0b18c47194e36846d38191229e1f0236cc5ef0bee228c44b812f05a513fe01b8239013e17bc2fb8289044e22945f58c1317c60b4c0c880c719fa2f9c0998c1d08de045c35f874f1832052620293fc806f08e402f809f0cca17bc2fb86670c2e186c1458289044e01a436c82e105ae00dc5f58be3032201dc0638cfd17ce13fc0998509183205242ea8c2904be10240a24149983a175c6128c7d0f52308201bc5f70bde0a2430b82390db20b8416b812f026a089c44b86650cce062c30b861b0a1221dc01b8c3118ce05c4565892d090a253201bc0d300be089c0c888bd185a219c2ea87a1192200dc12f814890cf199428480690516089c2eb8c8d083e00640778c7d033a219a45ec0690c320a2c1138cfd159630ec2368f3d029a316c1e381a5227d225e62c8cbb19fa321a43bcc55190a33f465b486790ce037c67e8cc717ba316a433cc8d19121ea62368dda8db3027c33285ef0bee0a2c144822705a622946238ca719fa31e4023807507820ffa11cc2430db208e469185f70bde185c14482e105ae0a2c04f824300d201fc5fb8c9b1c2a0f140978d3b18e2175c565846d18fa34f211cc6d90bee090c11c809f0cca17bc30b82890bae348c17082d70f522fdc6978e15026a1fdc57c8e751a751ea66128d7b198237f46f5812f00f6096c0c880d3080a1ea464646d9848608e404f85d510ce1e7c36c8bf68f3f090c69146d999ce1b6402294428db31e7c30c85f30bde185c2b9859d10ee225c1e7837b0db1) (q (ReplayFast.packedGroup 6 0x1fec49a843111d6243414a86150bb616fc68491f58a2625628f5c6690cce198c5fa824107fe14e42ef51e79f56162c12085de8ffb19a457c47fb85e21fec3fe89529e1b34042b947fd85e223ac48682950ffa256274ac50d0af614ba3fec66918724e242ba833d1e1a177a3fdc6690cce198c1b287fb17ea0ffa3fdc2f106ca1fec3fe86691a7e181c74a47d385421f4a74ac4670a7e042c74a51e3892e310a6fecdfd0611478610682e89f534a3c7d48f3ea23f184488f4c758cd231d28eac6251edd471e49184cf16bd46862bf858914294676310857f0c81464e334850899870a6c15386f70e02469438187bf0e3a330a17fd2c705fd4636018801f021d1dae0a3876b254d453e31d82e09a0701a41ec885e93ab051c2678d0291db275447680fd14a144ce02b853912a9447607c87e2a20f0a5461c49139622134448950818b46085283bcb8b0b6e2e3a836c3451899356e6ad8d729d233a4459a4f0d848a0ffa644cad110c624222d3c5a704950ee606f83b896c7105436848a782ca0c223d7c0fd1e1914ae2ff85f70c0a182c98340f181e2068223ec2910902124c24b86bd22a210746b388a7053e18242ff8389038e4c942ba852b0f5e4cd41b786450f661d7423e90771ccd1ebe99a860f174e2e7456c8a8b145219143d787b52266384425584a70b3e1b72295c4970d7a0e248a8841d114e0a7c30485ff038e4c946b381c10aea12642498bbb17a62ea45208aa3086e1854318852b1f562f32295c2910c1616dc28786e70f0614ac19e906d0375229e4538493092e126403491510166424435e9151083a359c05982910c160dbc03491650376322419e93eb1ed22d8c5e98ba9086e4f242218bcd0a1e47525b1c48116c6187c8bc87b30eba2e9c23ec43709d611f25b1c48116c62e8c99a908116a92d8e7b484810c4610dc71a87b50f661b143ae84eb2341229e24b91510d7a10746b39323093212048838b5316ca188c5b1916516c2175c2ba88a6a20f01a424b91510166424435e841d1ace0e249918499092612045ce8bbb1ace182c5dc8ddf176a519419e81baa123040c0858034a0ef359c24c849709261204305916520da06ec19e907716bd42062c192e0a0ef2ed42218b9d28ca2ee2836c4e308ba0fda782c18f1e0941460c7906c940f034c503414981a60522258c4cd09610fae1f59460858716e4161504d8b0a3c7a825c1fd22a5402e205924c88cb125c2324ef58be63bd2329c2dd0ca5200e2028802a013138c9c741dfa42e077a801c4d528b93ffe062941083030a240c04ff3893a509a7f7c46b2725359e26b8d668337066c8f54d8f80c6363a378c6130de13b361768ecc987316dc61c4fb98c4647d2630c40118c13ec608492a09f5b16e461c4fa38c2a4e120bfc2ed02fd3e0e26f8af89eeb136c9f14f3989b24cea79bc29f26153cae194833308cd3c8635e83fa9e13014c8c94f05818e520277ec195283507d699e838682f3067c074817903e93bee25e91429df309b46984bc38bfa2f0a0f7cef903de0e841cc83931d853be69208ef9075a0e947654ef9a1b20ecc7604ef7a52642aa77ac5fb0c1218046654ef3821a04143f1426f84de07e251fcf211f391d463a88a3e892b12542fe8d349dd71664774c35d22c617ec9e54ee586ca2c248b186070a36117c6b78f748aa716042a94ebd8b0e18c41ba850d03d6154274ac1031ad9390e2ca90649bbf162c2eb4cd98b220b7c4584c5d837e401a526c28925f205fa524c6330ad2491c3de82711939291624b8dbc946f0bbca104a2d85de3362232c10b06c211920e7c1f1039d154e31883750aa5288e07d9374942f1af41fb48e98c1e390a3b1c50d26c91d467938751149a1d8c4748ebd144523a63b184811bb11d8e3a88a4d0ec6175c2ba8c5d0f66442c27491a88ec71d4452684e90b7e137c284848100b11d7e1ee8ccc8ea313a451692030922126c5118a170ebe16442eb85bf0ec623a43a88e6122be4d3452248e98c52377a3b1ca2d0ebe18a490185910bbe09d42eb85bf0922288c27484cd09a219b451b88e90fba195c9e782ef0e424baa3afca2d2406124451184310936285c24084e9149218b41ba919d0ebe1d8c3bf87530f1e3a5482a85d7148a15d428683451cc219742954e959492126c50b85bf1dca3a545224ee58a1a15e42a64eb78b0207ac82e4e958b2a4154210914698bb31745164c5585da3152744c58d20c93a161b68051227539e62968ee3254d26762db85bb133939de803824a9b2b0d746ca4e7589c61182718c07b24f9386e02a947e9353346441542a385460cd24b7ce310dee1c0c4af8e1b12de0a4c4d4849f134926a636093bb135138c64af8e1b25ba25ba70dc80f1349383e16882d304de0722703c2fb212937f68c682b09be718946f7c60f25a5361614d86c48f031e049b2472980820d2c394808a8e7b185439e865f0f061c046c24deb8b761dfc8d28d85a89614b26bfd2111ae535ee8b68bfa901b09cc6bf81a51b0a20346bd87c5097a3952406c1a5084213ec6bf8deb05de062c40685d50a1204cc18d480d80d2019c0d2827308420c0c16c880d1a0a22da6f5c2731f191cbe202872e9bb706440d74d85a8320bfa6bfc4db09c222426bdc1a504e631f404082ff2832206c26d91bc86a71824150829f06a535de286862d0bd9357614a92c49a67) (ReplayFast.packedGroup 6 0x65e0688196923b051c267891c9ec741344eb491da38649a494740b7816e247426884cf168d3d568b98222903b0a9461c86fd0aea1e4c40e81ec9e1b0a342ed4f0985da2afa779c57f16dd1e2610892228efb1df43c492228b6708442d94ee5852a3eb274ac33d1eaa35c272bca4f21ca27aa71ac6070c163c326eac19d0309365e27294089afb3b8c74a4b0f94222d7ca2090f6802b00545874d7b802a49f221fc015087d35b600a911c9ac300547844d49802a4242681c0151de5337600a8ee486a700541a947e3802a1f8a63ec0151af50aee00a82ba96ef00546b64ad7802a50c2140c0150501226e00a889a924300549f048b5802a4faa456c0151af9227e00a9110911300546b04887802a31f2439c01522d9210600a913e818300540604035802a00d2378c015220514a6286852d21961e1a293c4d11245149666e84c48a47188c218829b0a4e149429185290de1149e31184311a9218fc3da87531b0a149c7ce4835860e083413a91ae903b16fc97746f385de4dca2bbc50d0526475c95f44b3893e14220f3d12f01e7120490140b9813a007c8a140b7899a248205ad2d10de61e1a034c4d7113d019ea1d8b5080cb0d5473a401580d2005416f801500ca079a031c31f0695009614a8576802f0bbc18d4015816a3d9400b80b5016e00544398e350f6a46940128e5701f620749538840804b38d43da91a5002a01a416c881d20ae20d200bc0b5115a02d431181e709ba01a430d80b900ce018c44380f305b203ec00a881d002e20d41498f6f0aea32d42594017802e00940ea806905da02e400b802519ee19aa032c49f00c9221e249806490ff0bbc88a406580ca018c09e487b89d243fa42fc4d71b2d126e071849a8cab10141bb449b894a053a034c069016b3e0c0f34069816a01a440e82dd1eca005432a849b002a18dc924887b1ec61614a2f8f8a8cab02d4034881d05ba3d9400a85750caa162c43d945f1f16221a32ac81d002a3d9424dc87f233a1ed48d286e1108101a600a885f106a1954444806900ce018c45a84b304ea2074604849a916b005441a881d0526005c01281db20ae4d4437b887f10731c0c9dd4069802a005c0128873247602d4325801500d2019c032859110fe07ac7fb88391eed223656b8f9690e30a4c8ea486d8a1a320242fc0b500d2018c17084a1217d19568a780b48a4b149489340b583ce018c03280b5093a04f205ace5701f602d47b2801500ca018c40e813d090221cc45a8840816f02dc2448487111902de439848510e102d69dc80b7016a195442f830110da164400a80671baa21fa436c85f1fc921a6319865090bf166c32ac655016e02d4180806900ce005484c864f0c664c8443f449b90be21b44348593093601a40318017004a39240ed449b8936019c031884c90db126c034806716ee21b480b8ff50a96407a436c017004a217c868854310da18ec9df849b16ee01a403390c496ef16fc5bb8d6310d92dde2a193bd10db217c436849b0b36195632a81e690cb2b5c7ca449b90ca079c170885f00c6166c24d8d0290cb2ddc43287b4902f137440b48658efe217c0f3849d10be01a40318d0307a6165c2c9833d10ca3a544344b7790be018c0f3907f10da4af46b985750902340a295c52b17aa161c5bb452b8b0215ec5b9426b84d614aa962c575111d1fae3f5859ca1130a6c14a89de86830d9427183409d2f422415385eb1d2d4ae62df917ea49b14342c3924ca543139423446b5892e1ad2949c51b037a14f26dacdb525dd484627383fe82d7011c03a40b1816205aa839c93f162f13ac49b4b018b5641ca058c0b102e2059477848a3a42228c242ac6650a011e96333831a8de71bcc161455d8f7a0db21b9c3290782228a007c049037a0dcc03a80ab015a459c007855d17da49da007c049037a0dcc03a80ab22ce003c35d81db03aa38548f38b00801f01241b980750156459c0de8b170f4a01241b980750156459c0de930e801b2154007800ca4bf051c15b50d18b2e076a046c403084a4b940464b0fa206119a56bcad708ee11b48674ad7a1a211bc86b437395ae497c0de9277037a0dca56bc59715ad10de21b8b0ea4fb195c306843f888210fc01a52778092076c28b9406a23b181c88e437386e64fa42ee47a5837a1e940ed527386563bea92fc1bd00920d740ed52598092076a56bc04915ad494641587c90a7d49363c1852ea483013c0ed4215836e096c10a40f9888203e291bc46d1df948b60ce8842a45329cc54f8375151548462758a28957f186c55f510da20a44347a04b17962e01d2814c063008e40a2862d0c52756411a8fac4210bb547ce8f98160a29b453477e51f3a46e066a877c07b04aa49127c9c4df0bbe0fec06c82189aef11ac2368f9284330fec10c83f69a134e044e685b917ad1fee370871b8af64c4a316c2f1127a23ac486871b12ae18b449590590b7e18a4792462d85e218b44a987fb0a1e25623fdc2f10c5a254c3fd8935127a23ac4868d0921de3982684c2f10c5a254c3fd8935068a24f421888eb121a0a5430a865d1a1218a48f94d0985e218b42c389528e370bc43168953127a1fec49a843111d6243414a8615219635da316c2f111d60bb448d893d0ff624d4218890d052a18548f389570c5a342413a91f50d0a1c6c1834d0985e251bc49591e712ae160449e83750c5a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47c16685670c6e0b4414f82a1062a199c33191f9145a0e048c687c920520f521c0c57500e22d1c16c80190bbe21cc08f83150cd2223c5168e3b25ea04da1a8c07105b20e0405482f7023e0c5417e82cd18b647e433186690ace1194085846700ea0d42233c497173d119609b813b08ce125c3fa43d7a5e600642ba88730bbd0e0600c838100e10e0e00c83818aea175c2ef85cf10e50d462ba85d70b9e177c146835105ee223c00c84e307020ffc8f2868710110e06271861b0c6e015422c8355283a22d465a8565059d0d8621c84d720210d4600c857510e647ec06040b981723e4a164c2ed149901c628e838100e206943fe905880e30e0428e8383092e00642ba905900e207c426982c9057a0f441a88d49027501c628e8383070241642e885cf092e00642ba836100e20f646828be90fc601cc08e810310ba03021b0c51d07060e041b0819d0fe245748d541df8016077a1c0c51d0706125c00c857505fa173c1b0811f07023e7c1e8935d06a250740f8856113a90d8628e838305fa173c2e88497003215d4060807306b60f6a038c49700e20d841eb43818702134ca12860b08ca22d26acce9d177134a61ad83d0973f186c00c857507a23e7c1a882ba93ab186c37882ba8ffb173c5cf4383870607c44ea84e90a3a0bf42df85cf09a62e7c6ac85750ffa127428483d107b20fd400785df04763f1a1c1c9d51a5206942ba851d07062e7a694c5750a3a0e0c4ea84e90032175c2df8b9f034650941508be9070222d40388d291ab3238c02c4d29893a14c49d087c902712e7e27d84fd093a1dda5a3c5cf05f9275628e8ce911c62752507cb9f059d238e8ba85851ea1147617e85bf1a52147430582fd11c62d1c73a892986524c8a28ec2fd0b7e283c471861b0c6e006449484e909e6016432b843909ae120428e860c92530bf42e785bf141e238c31b8929168e34a6240910e968f238c00c8575168e34140f8836789c60d9c231846106aa35221b3c4e308760d9c3784b478032138c28e49298c364c8c680843b06521984494846086cf35241b384688a3b147c28e4a7b89ca181c68184629253186c35e91511a02359c00f8f2b000e004c5f0892920b51476303851d1a92118a507d40d11c7238c4eac80505f924a62c490be923b3e5402c49038492490412648e38b12161415a48df899a2b8a460c0231f8d21760ce8d6c90af474c3a8456d9f4e118a1c1c5cf070615b241ec4d111c5207627591a88ed7133c3b5477789aa1422383c4cf24bd1b462688d808beb1344266894082ab123c6de40f982aa03e22d1c2f70181148e21880fd24150ade268894685673d040f3d289060d065e92a93d919a6015c42e4067816e29ec0f3819716da24ac5648b7300ce0acc7b28b648567133c0a382b716b9019e495829b0c222d442688a1900ce0acc4d585bb22f50ace1598b6509aa0bb432b866b0bea286414d88630dee49a49478141098e0f7440e8b7885670a6c308862b028e10cc94787110f1a143c5bc4197816e065c5b64215899a10cc90392a683cf02dc5b680f3016e29ec50c819705f62b2414d81e70926370c8c991ac83cf24ac5b98b51106216dc5bc4197816e286453d909123ed05ee813868e816f05ec0cb8f63016e079c240821505662b045b385231eee22ec37b87068a47432c3078147123a16dc2dd88571e122692159c17b1ec602dc07981e6842b05ec4928903209a237a0f3cd730f6a1ecc8c881e71cae4a3c7bb8147141d079e6f684e91ab2248a05bc1e71ec618940cb817b1ae61ed43d991910e060acc2d1829b1bda443c158928f2202050405b8b67042a148c293c5271691148e0db841509d218943078d290e8616dc368850d1b0a10bc43c42159ae61ed48c88d5b251d02de6b987b523224404947814702820a6c3d987030c4a0ac40f08ded221e1054780819909d2183c41e80b709aa131426186bd085e17f43038d85222614342878b74816f189430780b7168e34a43a185230b6e085427687770dd120f68d28b4b10c6284a2d1c17b032e3d8c1598d730f6a469455d886313d50ace6b987b51206443c2df8d472322234488082111251065e0bd81970b4623047278ac10902189449182b309d227543388b5f0fae22ec8d2870781f620f2159c29b0c4a3e5c94787110e2e1c1c3ee82b316a93e5e0a081470fe22d7a727cd7315821ed43d991911eee4a3c4918d5b828e2d7a460c0f31cce13a46ac45a38b4643ec07985a39cce13a46ac8a72832f079c0cb42b591822d2a0d5c4e92419065e0bd8d5b0c4a3e5c8bc87b50f661efc8c887530e061c84733910f082a2b0414d928f22023c0415a82b100f2065407181b704b606ac2d18e4f032e0c1c0b28169062220ec5a445a38c4a45e43da860f12262bfc69487430a4642049598efc835735cc3df87211cce443c20a87b5169624945828eff1c9e0c1c2d1822b035638c26adce6709d23c9c5394c59802e31646f181a51e4d283e6bf8a0e82f705ec6ad90c4a197413450750c582f62b0280fc5b7276d05ee2708f6302f6407a7b1ca751ec6293a85fcb5f09d62d526adcb67209a28420cbc29b220a37b48868d5b1e021ed43df841523221c8488082e7060e09540cb509189d2498a80fcf951bd93f9604d84e7030d3e5e7338f9589d23c9a7bbd10b24d2463c274928f02821fc27b2c4d72811) (ReplayFast.packedGroup 6 0xef4471899c86031b8482b8a58848725e418084812406090a180c9a9017e25e40aa85750386223c3fe8d070bbe4b7c03881550aea070c44780bf03f202f4180838f0c7601c4170910f1cce3f6c78b90392126034c03b805f04be1cfa4d4d30d12f3070c78187fd83863e0c4d488e30aea443c2df905f11c6187c8bc87bf0e4225e41838e910ff926a69628154933b01c47034979860e244a0aac15512f2070c2ba8d07038f39149a48d9482ab25e40e1853102aa071a4bcc57502aa0a844bc499995063bfc47d497982aa070c2ba85df228e175c20d8979038d0d4e027835292f3341c1ae925307f1248e8728a0082ab055449193630385249e30c91689247248c0e1853102a90c0e05580a9015a0c0c63e492383863c0c82c85bf11c6443a46acb9f14fd1ffe3ff89790b6e25ea3ffc5b90b762a9a3fec8e30ffd1ea64ce89991675014e02980348c7b4b049884467936626bc2dc8b9482ab070c7818467038616140aa863d090244143da91a520ae23942688a1f091e28ea31ec5750f5e480c15bc2b71715055603888f909a2133c31e8a9d02aa2a5a233c1c30f52215c23387fd0c4a161446a89230902483c7f480fb23c626ba491d2031389119e2dc85bb08ce4394240920317951ff6038858512f11ea60e1860f0aea1c3c8b787ff0902480c3d787a90b0a415c51d47a98f5218f23d7c35b235636f43fe47a980e216144f090a711f118f603885851501119e0388585154d070e0e184671499070e31e81c30f5e1ea49a547af838646823d4c57f0b121ea40e1892701e64fda3d4c58903863f8a31ec63b012629320e1c575149a06e40e145eba52607522b2c61f0cdd0a1e0a080872831070e03882870386162457f8a6d1416159414985eb1811070e2ba80710386122424285d714de4ae450645eb83fe0e0e37b870322c1070e526857507064b6c19e863b01260d442c485270c3e35cc0e187b50bd646941528a1087070a1c31d8019149a024c7d580710aea26a468c82e10bae173c2e885df1f8e1ea40908136850f01c42c492c5050e29b45a789a107061596536905714150e0e37b9269186e2aea143c589149a18ec04980710aea175c2df8287090218f4901892314221ebc53942878aea293496d85d70b9e16fc2c4833d0c76024c14384df070615945a3428780e2149c14390e526de2832143c60f050e2d325cfc4d111ed2d3652e8751189a23f2143cb4d0b720a1a5a6cb9f12d90a1e1438b4d173f256c62688ca969b084489385e71aa50a1e4768286968f0d5c2e38f92961f121c2448b7c816f18ec05b4a4d80e228b631d8589016d283e099831493ab0d942a04969935a13344de492d86ae458a48ec04f00a6062a457c517248e0ca4992483d907a2872456c36522c521762858eee908310fc2604809a04213a4a0747fda2ba0f423b7c30b0cd51aa626a85648acf3524954456589e214121a8c6190bae177c1a8922f051244ec9f38c8a86a3177c14485d70c324b6c7d585cf23ce0d5c88a8351045901c603885750bae480c2df84811239090e12184850afe2e922b0c133025e0f6a121c57f1719070e6ba844c80e3070c12180708a3b2c742428b1087ab3e444964353813a494c4b442439b2a17ec30086070aea0d746838f0300320d4c30c83d507b60f440078a0f18922f7412185dd083e22da1eacd950a3215d46838f03003214741ea81351c9214de5f285d68a3b365428d85191e060d7408e812b006a1156724804f27fe0fe21eac60907a90f5e1b288af1ff90f562fd83d4870333f491283f8858b15041ab88ac838715d42b2851d0c7601c4049846707ae0da429b8565225e35cc3da875306ae0cf4251861900321aa41c0811d058a00d40e181d1085e1624293844d0ac22d3a1c0c63b00e2024c1c0846707ae14dc22a84a30271159629b801900e20f5c1ab83690c76119c2518381012615d4456811d08aa04e403a80db12d1115631d912f1ae61ed43a991cf067a128c2ba80fb025e12ec29384550afe2d322b0c7ff0b72268229bc01900e20f5c1ab8369116a0e0431d84670946024c2ba85610a6e159408e92510a3a18ec251813e8acb006445a85610aea147409e45618c3200642ba853d115a181c30085fb023a383a28ec6bb0bbd0f5616983d505a10f5e1c080710aea458c77a85190bf6182430086070c76119c89784a30c3e186400c83d716ee0474707851d027201d406b80ad19f9147607d812f1c123e1450843d7870201c42ba91631dea181c2a0863b08ce44bc251809300a601247048d730f6a1d4c09c811f07ae13cc79c84fa87af18ec89783d709b233c42614467803215d41a0cb0906ca0d048b184658a3635221ebcb0f16910f56949814a870318dc31d807125b60d9489784a31f5615d428b8357264a003c354861900ae00640f88035279a4fba1a8c6610dbe0bfc2ef83fb04863f1a150c5d7245e3e4a038c07101723e0c03881c78b0a071a146c2ef2655072662d81c8838f15fc5e440b98b0a1624779407180e215d405c82f707ad02e62ba8071111e0b6400c85df145a0a340e383150cd2175c2828421108213c405c8c74838f18dc03882d90aea0d442ef828d050a28b431d801905422d1c060811f062a47e416882cd0cc6199c0e38381231a40a43b74381823e18ec71642a180e20d445a382d9003215d42ef887305fa)) (q (ReplayFast.packedGroup 6 0x264687190df076a3b124bccffb1d0607f480749739d0640b41ce902a92e301541b641dd8a72077215ac97103fa0ad24b8d067160241e24aec3ad074242724adc9790629156e2ad8d00929736d49684923819606c233cc6a70c860e4433c490f975e13ac5e048cf9dee233c95b8ea891ef23dc75483991d4923de1d092fa9163163445848dd89a213344a248cfa1e20e4475148cb817e4992453c6111a651fe67398e691ce11b4632b84db24250056a3386ef06ca138c84b83ff009e0054a2d809d015a171c8b243d78a261704933846b0a99090e3bf879522964d6c97741d59292133c5db41878fc60aea0aad181114e4a9a085c155021607540c388fd0ea203cc9fb940d1509061e31d81d506d60754270815502161d4450582f101363c9c89b818724e64f620eac1551542042e1eb8243021607540aa86d10cba023c30f86410f6a1ecc8858f2709d21fbc93385bf1bbe2662368c61f011e05540ea83d711d216e43fc88cb12e2256c36889728ff305540ea83d7011e19043da8753234a090c085863b05c20d442cb858b0ff2233c4ed88f325aa294a467c59709be18642428f9d067a44dc70a815d0cd62fd412285db1a1a4ea23fcca7d150629b428985c11f710f5e0858abb048707a40aa89e103aa090c6bf8a5883d3023c30f8c4883ab5034085c7f903d2055431d810b07ae23540ea80a687af12041b283d71b7621ee47b84cf1529042e0aa808f0c8a1ed48d2887a82071bbca338d3f0206042c5bb487b93be1b8452b486b8dc229523fcc1e90cba055454e931b13bd0f5e9b190fa83d307a443581550c7629fc4ef8a8b0da20acc47b41e982aa21ac0f4848121f6165c1eb41e982aa21ac377836509c6023c36e85b913be25dca2d81e901f64c520f4c7f903d121ae0aa808f153a16dc99a8dee90432e3c268894a82ab0554410485da0ae1d42410c75110171894047942a88a7179c22947f983a60052362c531013644dc6f4920327b20cac70d46b59c2a3a1a2d5c5130b824d922b0cb8b099a2ed228ecbb5099e251a1b5c53101250ad67538eb10b563a4a159c09303ab3654086851b1c8a2fa40ea42ad9c2a339c128427b9f9228720f1cb0f056905563128155011e19043df87210f66442c15941558a3a055413d8625011e19043da91a503c60ab42b085b906d63bfc82b88dc8ac32574467886313210ab6a06815483c7189432087b5234a18ec17081e306d60ab42b089fc855b189432081e306d61ed424286b5055a134446e8c6912011ad624e859721810dae3da91a520ae27ea0f1c6250c821ed48d287f906d6078c243905713f90dae8d2905713f1078e4f484932182162c35a842f0c0e078c1b5886b28b61bc235ac4931ff916969ff83d2886f4e9421b451d8a3a09ec04786250c821ed48d285a5140624544318b128b4b1894624451d82aa09ec047851d0c4a19043da876d09ba124c35a80fb1f6a2084234842f067a4a2c58f8a03160a2ca44d78487263e35c42d2887b24191ad631286410f6a46943078c750fce16dc94588dd0e820cf42678dbb13fd147604791e30c4a19043da91a501f631d44f48bdc82ab055413d808f21fa14743628913055b189431f87b30eba1eec3c787b50ea61ad44fe89f913f60ab48af46b58c4a1ad2362c51d011e189487e863f0f761e3c36289fd13f20d9496d8b9f14091b16047862521fa1ad67c3863e8a3b023c31290fd0c7e1ed44918a01011e43f4271880b1661055613d8625011e183c42e859702aa147431f87b5122620fc4fe89fb13d21b122b0c863121d05562cb835f0d6a163c0aa85611822411c0f58b3290bb09ec312808f10ba147431f87b51247244c598860f1f31217604784970e161ebc217859313d2078c599427b92462aec13d46c58ea610c47ce885d0d890ab619e82ad25b6281255dc531157509ee04789230a622d346cb827a969b189431f87b50efe46945a649239246326c55dc63b0125248e64d808f0c4a248c28e863f0f662c4458e84311e062ccc2898abb1401326e491808f0c4a147431f87b50c1e2c4458e8b310862143c6c28ab29247248c9b190fc991724dc2678b9c98eb1f9c50147f98b2e1fe2624c5b70a1e446a5f7c1d10a7d27a614989e897bb19043da860f0a1e4a2c362833d17b92fa67a9809297bb10bc6714b9f8a2607ac1ba8550821b165c6834105821a04145bb4b4f83fa41ba5a6d2d120ae280a4f4c29b13d10ab62188625055914ae0699332855b144c0f183750aa20ab423f433387120ccc23040b9817214aa5a3c0d525c51cbe065872e82ab165c0aa4b3b833a47fa496c4e109650fae26c83ea816702b405942c78a3224b2078c2c701e12c3621d9008808b198c3308045008e062a455c62f11550546201815095ff161464d4a498b1a292256bc19317dd08d64648234957718548eb4a4d8dde3372059c0b315ad282e0478aa7263a25ea405c6450f6a46943bf850f1d2a452a2f1d0850bc6202a4d7c915099e2ca24d4c969135249e410888de93532e3c1088ace886f10dc586499d834a378a4bcc13d03860682471cb8d09a225223fec0fd1075090e83e8a80838704fc073813c811f023c0e18575092e1eba0aac35f0a81023e0e1824302aa334c7a9809b00e215d444782fb02c6089c1c7863b05c236746cd90931e2e116c064808f0d4a1d3c2138405211e) (q (ReplayFast.packedGroup 6 0x1b82758c6bd239e0fda74ec55722793a5620187ac9d270e44a274851a3e21cac23b841110a21f7a748c03d00de50f40658fd69aef128499f488d9aee2232747ceb507323ae2117c279045d3a3617d868694db006c5364c9999324152741c6350ca139961c490ac9c633cc41544c7d80e2358a1afc5930add096e0db825b1c6104161af810522c50b1633f803503a60b125f7c01d03a602647664b778a362fba4dccf27054235b400f8369199a26e48a147fd89a21ff23b0c43109a21f5c3ec87530ec2113c940942c9373392463e85d5116e0c6204fd3ff239e027a22ac5970c323c0c1ae810d1b2a0b1c68c86070c0217ec5bb8d8f08a922d64dc85b9175915b62898d5280af18dc96d858b1f5622bc02b93f488cb18a493393d31cc90d6621c8dbb0ada0d6445a84649ceb139c8124e5586ae0da445a4e3391360fea4d8d1372612177a0dec1bd136137ae07d92a89bab3f542994dc992b203f45cd4dc1973203f44ab4dbf986a16926bac9b501fa23626adc4d90a49234e4d684d111a50b36730924d0ead072631a861703920b32143cf451c6607f47a142338dfa1bdc0c1926904660a1c8c04d51897e19c2277c4ef07d21492690c2ef05ee0c5263ec4d509de1412571c2ef15c5316624c9194941f051c56440f9823a03e24fcc6111b7d13fe70a84ff00e926c69f491bb0bb5255605d80bd0ba52486012810a882f27e404f428d826637a2121d24b1439009604780248313019449040efa3fa0c52012c0ef004a1d0c1778abf224a004c084828d07e206ea077c74305de139c01281091baa4b22012c743004a026c27394190512350c69091ae804b1d0c89193670e8606248928243034a03bc17784e7017a0094571852120b2105c4d89108882f0bbc27387a315c62552121c74305de139c3d18243031202f40128ae30a422fec20b8a0f0baa31642b786e3006608b46e4866a98b3075c273915d002635043354a0f8e86139c3d1852120b2255437189b18066171c1b683f692ab15ac4aa85728f4717e474644178e860bbc4308f751316283c6e041898e86090c012852103120c0c96482ef15c64494273863b062a2fec63e85cf0bae41643d180b71362255420b86e3005e00cc8df836d1aa207ba20bc4171fd925568ae8955013d105e2fc8013082e15ca4d8c3e91caa34546fd84a302ee04e2012c243004a14844d885bb1ae9009630f863f0f6a1dfc9688751263a00924d8c61f226226c2571c10726f1262e13d904d1ab5090e3a192031e4e120457182430c8a1ed43bf91a51bd64b44370898a95c7026c6a1880d1a8d090e3a192030902187c31f87b50efe3c9c40d84e705de1d4462c8243229635442df833d033e176c5718ccc9ce700cc7474a23a54e288c8c04e718b762c3a734c7b5234a399e9e182a49caf03f48394e4f8b3a177a3a1c743021526ce2df8e4e8e871614708874291af1c8c8cf47438e86235c2908e571cce38ec6ba88e891af1d0c46b92bd0f6a46943d98e571cce26cc77f89771eee26b24d9c52110ae1ffc4318f771365399e95e87b523224c743a88c3713bd395e4c2931d13e1235e95e87b50efe235a3a1d2bd0f6a1dfc72785bf1c92235c95e87b52322184429087431cae4f040a3928f0ffd395e826875112c230dc4ee4743a57a1ed430f8e57099e1d0c47485b71315395e9c38ae891af4b443a8931d11ad393e7ca87ee9c931aa43f984df1e1a176c10c83e910e538ee4de84cf11a538d62df93de95c7106443947638f6a1efc8d291910e42055228fcae310be2b3a21dc57b0ec5073e28f81ce80cb10ec0324e2da532505a627c4d7189d1cfe069873e82a30c840a8452389a2148a2bbc6150aed2ffea268bfe9c4b12240e14025931600944e74e11a78e358a2f0c5e11bdd327e7719282936314cc6e68a3d257a1ed498e8c9f089626c2707d38b0f5513160408085098938263e285068da30bc4368484191362102046c0c90119119630c860d08ca118a703cf6716d535266a4885e9be702fc8db445f85de3192082c607020a117a55dc43909ae2aea146c4e505190a7e9e69250839f0a7c0e746d78c6e1b5c11080911eaa02fc71a4de3a3ea13ea55dc2351575370e1e48508838703f490e8e250c7d04fe1e683c9027e070c3e44db59ee6218a6c0ca29090e28426bfc4d5098535d64e485b713891df65e68f8b17a508be1179383268901a63be92d0802b01a400a4d73828e3ea26b8cb9b09a225623eac6110fa9338e6718bd69adb4fc404e45e18bc22c3a2d2c5a507ed356e567848515b134ce1ad93e483f702fc0fd4d07a27a175a682c483126933f69b6894299c72bdc10889cc99bb02fc7b84c9b8cae460a63acdf3153931265b3943717992fa695891c497bb38445a848dd91ba2e242678934973f195c8024b4da1aa3aec1ce90ce961f18447c44abba672130a4c8c661283a0ffa15ac2b51e5d0ede0c78191064e47a41bf43b1957626441db83ab07623b0a4f4cb0f13d20e5c1d490cc961f4324759839d218d2c0620884071d952aee4c88abb075a0e9476c4abb9d8e0ecc8704a6d80620db24c8c99114da0e9c1d48ede94db3b541d790f49417146c29f49e99d6a0e4475c48f791ee27a24ccc9991d0d205640a91bb062515162a285470a9242ca2a2d03d0a8a41224fcc6bd119d27a685693011d55266681e839d2081) (ReplayFast.packedGroup 6 0x106e29c866107fd0ace30c82f1013637a47f280e922521b4473a8e47017a26420f6c1ed04db165415941ed83da08ae14491ae83db114413681ec817302e457d42179bd203ec95386f7234a49a438e8835182d02e6525821704ea3cd410680b9235e27441088bd8842f085c45f8b40840b0bc417240b9842e2d04525861512ae05543ee841b254e081437b91a524d21c745e88c1723020c1c0b4865f045602e44e8441b81f637045d88d5117a213ac7da8bc485cb3f940a09284817302e417241978c263a5a05cc217237202e20afc4e10dda1b1205cc2e50172106c0cb8b9914962bec4ab85bf097e1bdc95380fb176244f42498fb525522f14217843d099e051c0af91811f823f1438a846b0ee112fe8859269230205040a38bc50ce61fc220dc8171732065e05c895705ca16fc52580fd0ae21f5c25f866e81730dac20d85310172186c01181968173116c05c8dca883714c42ce42e58bb62bec10b8b4104ea0c1c38e91a523220b94316895709c2288c52542e595f6008c10b8b4104ea0c1c38e91a505ca2f148c881472302292a172c65708b6292c95380fb1f6a370210bcafb14960b9410b82ed08362f14321c65709b2484a20dc41b252a255a297c093020b165c082441b97a20dac10bca4b17aa2f64297841b07ba0b9414485b70a1e085c555829b27120cf497e85df1b8215d473c441b97aa2f64172841b0f2e4f1c977441ba2de106c525452f85ca0a245e888171c9d114e3ac8452895f095439f42e59496106c37b926913a22f641728afa8837085c82b8aaa842f2bec10b8a4b05b20bbc18d8275051227440d48bd8842f255c20d8a4b17b2085c78a89d0842f2bec2dc82111e7634e4370816f042d106e17b84af17b2255c57d852f13a2084420d85db061e0c346b48d6b0cd613645e291ff17e1106e91888b70836086426f8bd08a5f0bdc46282f512ae2bec7068d470182221c20d852f250a292a297c141028e362c5e244af97b22bec1068a4b095e47bc60b87110e26351c8b787930b7e4a9c91180fb1b8200545ea44af85b231541308e1c85cb0a5410882e4891b1384177817f123a0b220dbcb4d036e3a3a22bc55904e2459a207c8ff01fa2a1a193c0fd1ba90c964468864842711ac10942e3807621f2109c3931fde1cc43b4848c83e7115c1b641b787660e8486640b7894a13ca016cd7512d5002e00f8031005a00cc32b80070ad202dc0f983e700be0b8c009868900160bec8ef88cb14be391c03e85c5060a14ec41183e5036e39cc8e68227042609cc4438cb90d564884930840d0de9084e113853b0d5a176444185390dd2190c109840e85c7195c00f80310066457444d867883e71b8c0f982710bb502de00f856902ba007c2b480b725861a1a05bd1a7016e007c2b48657006200cc2978067064a16440fb83e70d2a1b5c53a8a7914ee16dc2e086270d5a31bc80391c10a760c9c17189f9129612bc53846d7803e15a401981f707ce07ac5b78b7526d2285234aca4f03d62b122b4ce1500ea02b48ef89908a5f195c2978b65012624ac50785688a5f17e42ca864d064a04d432740b78cae007c31d80b7011e024c2b4943f011e14ba2b9c08f1e3d15a644a8601282a33ac0ec80750b1648c2297d2bd1e3e1ed441f8a4e867718ac15893d1231d0b0e8e682158a2e16343199325193a02fc13891510ad107a639a8df1149107868d28e9880af015c50641d38b720cea02bcabd00ae20a4792805716b217045ad405780ae2d5c16181e916b906e6038931c80af162c50681e10c6e145c30c887500ae268c29e867f22c6074c19e81b91caa2d146bd8b53157a085407d80fd1bd2247a02bc1e1044e015a0f0ca6f03c217442c592db0a5e19fc50681f3115e18cc4058b5c8a5f29bc0f0862b16b616fc4d18abd1c4e30da0f4c1e916b507860f08b5716b6143c2db856b0a5e2d722b5c08f1c7d14be841852e83c314bc31b85170b1615ac0f085dd20aa09d45ae808f257514be6ef8b5712422d74161c6330b2200845aa41a9858606a4370450b8c22185450944e592e63a041d983991cfd0f5624c86c082ab1c84380871702a90eee81c8b4f1d410d560e981d100690cde06f83ba85770f544a642019d4240e410090988523080c0fe905c83e302c447f893d1256255c1ba81eb1fed07662cb81d90a7e339c2ed41d98d76176a0e7c0d3085506ee030807d081649120c4c74f1d25020e75389210c6e020a07cc61f25cd020e30d80830cae10e451b8fa51ade042c07c81cf057503e60418fa5146e042c21c8d6f0c121f8c68180f881070624303850b010629ec68181bb067a12047db852e81071fcc42282f101063b320e7c35525fd062619b8d6f09ca14846548921039e062414881f10ae6164c00993d917c207641f2429189ca32a419b8d6f0a4224840e781890902186c30682bb05222c3407d86450f6a1dfc8d282a725a21d422b9c66325fe0fc47d841f1864a04d46d941cf8c3600cc79b81f1039e171c8ae85cf0ae5073e00993d923de073a19bc4e50c361484301860b1ec232a449086f103e20cdc8d586d6866f0cdc34a46d79ec2139465486f10c06186c9ec86d7039f075c0e74ecda6362092753c071124139767538ead095a39722f0c0710bc13b16286857b161d3aee04788e89d6b48cc2eb46eb84220b0c37592229d67221c2ed4d7d9afa)))) (q (q (ReplayFast.packedGroup 6 0x4e8c14042b793320adc81e42f782563e0215bc0d71e220ab68208fd305021a943a78405018610a2140c73902623d32130c16302ce3ebc0748682849b33847d742439ffe3a1a0f6d293269d071e20280cf084a1d24921927110a502be6478c8d0cd502460e3809103da02bc121821104f21c32110c5bf1e8107b611081ec84871d44110c091015e071c121841b0441090e05792870123071c04880af13e20a4c11c8ab2838f071c0578a5704864a1c4ef4243838e0244533422181222cd20e3c1c7044244820e3c0af038e01c4579824304222f4a0e3c0af044e09341308093038e0432110c24d044208b42ba826184c202440578bd311662cd2130c0af04c22bcc108824284c30244057861f257a4e1c3df93a71661090e04880af0cba08bc59b422d8b2e024a110c5750b221654057809104422acc5778aed04570d546254221812202bc1108a0116621b8414a86fd1f5a1e0c6258bce844302bc13c88bf268a28f451d926d189507b6500809183da093417780af044e02441108c9b03ae0b64691409181220094115824d03da02bc31d865705de41a45768a9d045a16fc0478bcb186e49a482c87b318921912116c0af15da02442b287d71796464461b422b8122023c126912503da088404892bd0f6a1ecc8d28795221608ac3a882f7147908ae32e931b0dc22bb2110c24d03da195c2658926812302441108a408123132c12681ed0cae249c0488bcd044309340f686570de50246265824d05de07b432b8bdf015e2bcc04885751dca2f4a048c4cb049a0bbc0f6865717be326c057822715e62f4c10880910bb209841104091815e089c5798bd304220244110c1d71a3507b612181ed185208ac0478c2883db02bc113822103ae093417784cb17be07b43cd89a91c8a14ec35d845f0ad10886057824d05de089c265828118522f7c4d48d1d197e47bc11080bf04590a06121808f04573c7c1c641ed8b321f42057c2b7015e30a4156824d07fa07b41db8560815f093411582ad07fa132c05782d901360bbc690831305020fa49ec4313a42a0c4a115c3fd056e0ab421e8025154618ac5e98af3045615d42288141251e1c5c3ee8c3f0cdd08ae12683fd0a4e0adc156802515464404106822a8a4f1c443bd92d088a309341fe82ad05de3f9221ec2ad049a0ff40f682b7179a2a7404782b7055a09341fe81ed179a37a407d887114750ff64b48657049a0adc4e582ad0996258ca2f892713890ade1fe82ad0c2e093417782b687fb0ab412684cb1ed6026c1fe80130512315472f8e8b05b6002c36f43fd8512485a1dbc65d0a510ab615683b707fa0ab41db8451087a149c95e87b50efe4b4459a4529a636090a293c2ad076e114432e8527263627c2293c2ad076e093421e84bf85e24af43da87bf23221c847f284bf060d114612682b3087a2f345768451147512fe13a814123c246ba228c24d05664e547a78800887b023c1fec24d05e229041728af2876f0ab44e5824d076e25dc63e8071257a1ed44e4877f0b82271c61992d113890ede155810a85cf495462e91ae855b185c12684cb055a0adc6d2865705ce0e3646f8ace85cf09342658da50cae090c102824c856f093464d8968855b093417882b70b7e0ab44b18f250c5226da15bc24d05e20adc82a89c4856f0ab412682f1132e0b9c13a85d90b220ada173c8bf12c50ade4b182950cba15d43fd8c39139d0ab612682f11309093615683b7056e1d0c61682e70b7e235412689131042170447185910bb209d4183871d234a415c41e42e7876e0adc410850f055a23547a087d70fb2464441e946305263e8c173814107190ede1db824d89960ff46169463170a195c5ef824d1ed6234c15688d51042106e61b93610e210ff641e857328c50ede15683b7021630b21dbc913107a165491f82ad181223521c6cb850996197421785e7098e20841ee85af0f2e45bc156905711a90bde265865d10124fb2156cb8505ee0adc32b84cb055a2f7c616945f10790bde5c286570996484c156c83d055a15d4038912118590ab615688e328c60a5432e8529056e51bc46182f718590d569d38786855b0ab448982ed049a518c1aa82b71d1230b41bfc0711e3d0d56a31829511a606e461690650aea3eb441042ad90420d542658b85055a234c41e9463052a02bc1bf82b7117e30e413a85871cbe149a1bfc6370cce145c39a82691caa39340e88d7a86ab20f4a318295185a517c03882b71e060bde8978ec8855b089c71b424d85de20f2107c4832501077e68a9239087d06365c18ae1189a28ba0a1c6011c9a0acc0a182c70a7a458c1ae946d0cc6063403a881101563144126418d8cae48ac00981df0f6e05720a1c6610286063429c8f6c831b198c300853f06ba0ab41f241438c02198c0a1853f0492339c1f241438cc214e41ff82b3031a02540a186870c020dfa0a1c6610a720fdc0a192530bb5069e1db838c8287195c1398142831b198429c8657017a063401885c707ed0636330853907fa1804159866306aa106c929818d062e0bdc21e418d8a7202f405480bb0cc20ff430083f707ba0cc4228818d19720dfc343418d912a494c25f818d0c02069c17d82ab041e0dfe6ca8e14841f22542e180070d8e505429d85c50d560dfc580820f04aa265225fc65709e5114605480bb0cc2480c2828cdb1f1a1a1a21ecd950015) (q (ReplayFast.packedGroup 6 0x62409e420388da307c8224189831200040b541cb80020e941d9903b1d0e015403a41bf80c6410c82081bf076607060918e86837f018c0c481bf207a072c08486bd0381072e6118dbb22ad070681f90451ace2d7c77693ae837f018c82190410732062402b846b08de41147c081a3157613ca0c4c063208641040c4835b2076070481e83d304aa06fa0e0c3c71d0e50f434c874f1d2a40fc9ff8557209210243d641bf80c60d6c81d8189071e410c8208445038240f41e38e87287a06fc34b41c186b640ec1c78063208641042229234837f1da4245418980c634a4031835b1b76138c8ae83f680c7125c820845d207603d422281311d0e00f4a1e86930e4a018c1a5903d06421af481f40f5875204c474340d980ea3a1a029c0530d25030e20280a3819203d203bc5550711014e3928062800301dc78880d71d0e036481b8053208a3f4c82082b7014640d4000823d2751028e02d807b095d000600080ab014501de02990451fa6064c8208407056e030c212874b0d9e06bc0c48f4d1fa601dc054816302ce06fa0c4d04100a641147e98407056e030c01f817101eb4dfc04540a38396087a03bc0530002182c43c807702c60004054884280ef01dc7e9408d8ee61d2c2154089a6fe33ea03bc053208a064c06181af00a6411482082b71c1d014e00082b701863f4c1018053207602247438e910d2e1b3c0d787c5011a3c447e980a31f5e05947a6800101d6014c81d808903120adc7438e910d221c8c03b9041094a1f3c81f83310d3a11f46dd40a380a640ec15b80891d0e3a44348872300ee000482080a901ea056c6708228811b014c81d82b701123a1c74886910e4601dc7e98001208202a40b382ad1f5e40fc07a815b094a1f3a044c07700a63f4c00080a901ae3c44044816702e23ebc7a680f502b6011c08781311b750226029903b2082035c788807700023f4c1018cfb0d36028c81c80f1245a1f147c0849b1f5d01de8a4805380023f4c10190410186014c74380db01ae012c81b8f1100ee07048218df1207a0184202826b050204c47a68161007e0234044869b0e7640e412c880d20910a067e980531d0e012c06b8f110382410c1358001018602a4055903901e248b47c08faf0f960a02135c16302ce05c47d78f4d08ba38aa0e0c0531d0e035c78880011fa602a40e0816302ce210c7d741c180a63a1c0008fd304064104a0286d30e9e09ac0e083290627052481e426ba0823f4c0008203280a1b2c92d80531d0e035c78880c30115080e0c8903901e23e020e0c0d71e2200042ff860b014a35346a7803f1fea3d340758d8e80a73f4c82080ad015201ac1898f81032207048218203207a0ca48a883bf00a61a5c34c86cf0e9e385c135903f055a0fc478842ad82e20ab2135d04108060d52101c46f0e5d0706000806b1fa637c481e820301b240dc02d83131f0206448208405018601440e0927121de40d41359038838301ac00093a900a6070485b4313800203c481c4229894a0c4a046c0010bfe182c0558d4d044e08a404643138f9e40fa046ce2d2069014e74382b71ffe0234788400180a6000405690390f8a1ddc61842ad84c23d3212ac46f03bb048c7c041bf99a23eba029c1dd037e3c4402982ad207907760df8f1100a6077481e42039e2207767439041080a0dca0dfc053056e030c06b80d91d0e40dc0c4903b00a206fc9d4806f040600ec8238f4d0792117404a81dc837f4104029903d080a0adc0618ca48313035c743903d056e030c01e806f0d321d3c8208405056e0c4a043c1890d31014e00080ad1a9a353c02980871e22035c046c0d90ea9021e0008df1056e4104061808d206e036c74381bf25c6412404393ff04872fe481f4087810e00046a68d4f0abe090c1fc41bf837e1d22121c4b9226e4562046c0011a9e3534056805304ea02341e28754811b30ac68085630bb9014e1e1855b185500068228001207a014c7888fd300ee018482082b70e7e02341c68e8701b640dc12a903518ba3fd20dfc2b7037d0236824808d206e036c1c68e86837f49c47ff408d80ee018482082b704b21cfc7e94053a08a410420382b7018610ac7e980d71d0e410415b80c3011a000a000c00100a63c44046c0d701b240dc12c8255209240d404a8ef92751014e8229041080e0adc029869f0d4a49c43a7808d206e036c1214053a08a00041a6903f066202941c68e8701b640dc7e98255206a457439c84d91fea3d34a0f81bf00a50e36820840706e70adc0618ca5056e3ffa1a6d041080e0adc1aa87490e8e49c43938dd124b60d3481b80d901b6090c788434da082096412a903920920d34788838d20760dec82583731d0d0e363e78cfb094a12b40b18b3b1f5d0d3606b8e8722a6412415b90410aea0dec81d803d06421f04034834c86ab0adc820831381861092000d041208a101c0008f1101ae036481b808d1d0e3f4c82082b70186000e02d87490e8a49c456b800300dd023615b9119208100067e980772082411420382b701560c4c56b805b00023a1c06d903706aa40fc046822704523fd4698903486ab016c74380730d790c4e15b90410186467a15bd041015a0e3c15b9043074a0e6481d8bed20790ade82080ad056e0c4c82383a706a90c4e15b838f1d3a0adc056904906260d56687903a8627410420480c307523a1c06b8f111fa6) (ReplayFast.packedGroup 6 0x3f4c0a78f1080130134821832900123a1c1e081231f02080c82081cb00ad002682080091e2200e402ac04d20860ecc7ff86990e9e1a5c36780c5008210942038403208a40fc67080f11f5d002602690430082000498c83f1208240fc20180551d0e033c1d981070e921d1c9388dd100de3fd40049253047a0f8c3aa837b0569015602a8001078201d201cc329009a410c00080dd01ce03a47c08faf00ba01e40ca80391e22410407a8203022a1afc3a781070fea3a1a083d041009a410c06783b301b103d61f8903f0806353c1c783c1077e3a1c82380cf01b21d1439d825301ea3a6a01cc0e91f5e0ca408383c1077e3a1c82390410072059c7e9410781ce3e040748faf032a037402690430406045491386cd01e10136002816b009a041c26f8f20809b001426f816b009a123c22e8a16809b001426f816b009a0fdc03bc49d0d7901360bc8041009a05ac19483bd0f92473c03b855c82f30014000804109be4c640bbcd4d1a9e2fd20b5c001000a01040988e871a9e40f4083904113321014067808d2076071c21285430e9249c40dd8fff1e223fd498c84df0a72091c5ef859c820f1274002404180823c44002817d1a9a353c88a40f78d463a1a06cc3f1048501060028163008240ec07b8e871fa6410406c84e10a1247dc6f88998807300e41da808881ef3f4c8208005008240ec07b81312086058c2838107207a0e6420281dd0322376c23780e30d91041e1e08c228083010407bc0c71fa5010602090430262058c7438cb3208101060b58f81008207047d783ad1ffe1a5c36780f19e0a3f4a020c16b1f02058c078903d0726010404481c081e33f4c040816b1f02039c02081631a9a353c04586a10d9e06bc0c99045207210746fd80f10596041c9af833501ee061a0b5c04102c633140b186cf1bb63f4a0adc27b14810286590857b163d02267ff80c505a9018e073869c800b022481d80a120864104031838f1fa600141e08123207a3e0423784050322038c3a2814881c71cac8f8837700220452002d0411fa6034c0719045011240ec0508063071e3a1c002814f1e223ffc06c813d0d32068c3a782610485053e069800100fe4c641f8903f080610943a4874724e2374444b80091fea0f8c11e821f1e5d001674390411fa60284031838f02c6036478880050279036606980d8800b058c74380e3208a0284821904100c60e3c0bb8faf031e501436686cb0da649c490d874f112e00140a784a522ae0c4a071d04100c6038c0b1815b1f02048c7438fd3071e383c74f415b81c6058c82080a12086018c1c7819908da05ac743815b23e204547e9800517b505ae07181632082022481d8063071e0f0481e816b1fa5038e0718fd282b70e3c0678407233d038e82080a1011240ec03180e31f020e3c09e83c1207a21443d040e3a082018c1c781231d0e1eac001c19301a61d243a5800324e21b3c7ff89231e2209dc07140898142410c8208063071e05e482284071fa602247c081231d0e0236a1e86990e9e1eb2044c19301a6101c236808d09da12940448faf0d6e48da044c0e90112056c0ce90388113058c0bb80891e210236069808c82f33f4c19e80a100c605e47c081a302460f4c20e84fa82f341040698063071e05e43a4842c82f34104050904324864dac81e841d186240e2071d03724a63fd2050d04100c60e3c09881271fa63a1c7c080e3207a0ef41e1903b208e50f43488723039e41140bc80a11f5d073ea1e86990e9e101c3d64179883a13e40cf879f207d0286a1e86910032064402d80d3000201e40508ad70e7641142048228814350f434c874f0142073a071cfd3024e3e040c881311d0e016c82080d300c60e3c202872f08ee411407183c9208e00640bc8faf00f206ec34f8267206e084c6508f1084cf00045448229a092087e4439038842704c4743805b1fa6049c7c081912082034c031872f08ee411407183c902f23ebc03c8405071e06ec92282531a9e03d20ddd04706de3a1c6a7924324e23ffc0378f1100121d54426879d0a8a099c5ff4179a08e3a1c031838f09f2067c81f817924e23ffc7888755109a05dc9294179803200043a481bb04a6030421092e32091038e0938f811fa641040988e870e5e11dc822840501a6352c81d803d287a0c7c67986910d2647c40718faf02f213e41fb40e38e5e11d423d805b00f2038c372867b053a14543e341f58e0a0ac20dfd14d100505ae06988510d92376a07acbff1099036601c8c9480c73f4c03181311d0e036481d904101ea40ec820943d0d321d3c065944f207a1af412140eb85260e0c3f34063a086018c89780d920760004075904102d613cc2528e87287a1a4439187cf207e10649b684fa81d7411431d904301b240ec00082130d8240f41c4838b0ca2007c05e863500ea250a06cc00100aa03ac81e81bf208607d4822846b01b107d60df8063208644bc075903d20820e6402b82551d0633f20dfc0631fa6049c7c081311d0e032c25180eb207a41044cc84050e5e11dc82281bf12e20cac3f4903f094a235c80541bf894606262ca9055084222c48a340d980ae0e8406c40eb80aa018c6a68d4f0f8606243e491cf0a2e4f34319912f1f6501de07680eb065235346a780768313018c02a87c309ce0acc7fa8329000235346a791330fea1d5460a80bf04ce07d2031c063037e))) (q (ReplayFast.packedGroup 6 0x6c41559043207a0c146878cdd207100e601d80551e224104001903f00721ad201dc0012082034c001903f081a00147a6838f007640f4020903b00860c8401c84251d0e1d241e2872715ce410a020c03b207a015478880012082064c001903f00fa0f04743805b01e900ee1c780551e22000482080d3000640fc191804d20760104821846b0caa490c01d404d800640fc19180012082034c2068039084a3a1c3a4801124861952020c38f00aa3c4482080d307960f240dd803b8e920362008c04d0001002609590428003000c81f800108064102000d0390012410c0028f4d208200041718e86800301547888009208641040699045000a3d34008803b207a000481d80771aad000600490432082000482280551e2201fc44390490022034c01d903d000640fc1918053208e0f34020405380a63802020c0550081014e921806a8077000403f888720920694001903f083a014c060889f04a6099481a9037168e1d340a887752076173419483c118ad0046821838f074a0e6481d8c23207900268228009002200ec02a80411331014e00180010fee069444f8f2e80833854788403ba08a4104004903d000a3d340208e870076032c03786990e9e000c81f840b084d0106020801100021fd2020c003207e002481e840b0646014c02087472082034c5fc40419ba2000c81f80b707c1004602080110082014e0018ccc80830e3c001903f001240f4191840b000a3d3400083cb07924104743904701a600ec03780190d221cac1bc821f0a89004681d8009207a41040698011079e3a1c01fc0872879004681d8003207e4104069903d208e00447d7819f1d261d243a392431ba222f43e78545094a46f2008d04101a600147a68e9302ca063c0698c930e950026001903f1be240ec82080d300120e3c1e28e870d8650f2004c41d22a200146f8800307f22c3402084a307ee13648ab8d7680073f4c004904503264104004808502c641047e98009208a101c008903d01a600fc04486bd084a0f140018e868013004481e8fd3007e00147a686bd00120e3c1e28faf1d0e41442528052810b3f4c069808d035d00260cf800880233f4c0618faf031e01e404580a32082004481d80850002031412980c1034a40e2062c391080a01842d640c38146022c0cf88a481174104008903b072210147e980d3208a02340c981af084a058c3a480032486022c74340a3a082004481d8391080a3f4c06980051e9a10641f49045011a064c0d7842502c605943a28faf10a23bb47c0408d802240ec01f86cd24e250f4743808d10ee40f2046c01120761b34938943d1d0e490c822808b809a200a044c01120760e3c1c886bd2079018e1c884050fbe11dc35f873318ed00460028f4d07e20044788403f9fea018c788803f07e605da01fc0631e220fc481d8001011202740b1803f1fa502260278ff4807f00147a69043007e3ebc070818f0d66410201fc03f208a12f40cf808902c647fa044d0412086018c78883f1207600147a6844b008602247c0852b1fa5022601f9045097a066a03bc72700d71d240a4403fa082410c0358fd30326034c0d786d30e9e00fc3d5406b80c63c448209043080e00147a6816307e240ec1d2806b084a1d2491386fb19e23e02035d04101a63f4a031c0051e9a00460088fd280ab00147a6801182e20042029c41d0662171a01fc399096e40f2008d041019200147a6803f00a6410c02a903b074a112c67d87290d3e004407f4055a08203240028f4d007e018c02a84b7000203dc0028f4d007e022202ac053208641040028f4d007e40f41cc80c280a7014c82080c9000a3d3401f8055207a0f1435e8063a07e100c9d1808a80ab41040028f4d007e101402a903b0722028a02ac05300020f2c3fa4053800a3d3401f8e87011241047438cb3207603244cc83b5096e0ca48238c61274644b2026c46b08ee0bdc8214041800201043518041065241040028f4d1d0e00ec067804d22a210040299047076a32aa029d04100820ca402686bd207e473c74380cf22721d1c92d80531e2201449484053800a3d3439c8fd2809b410474380cf000a3d3401d8001071e0efc1de806f208e1a5c34c80190d9e1d3c026842b080210245d080c10ba24122026c507000a3d340d1819f1f023f4c7d781651bb50106901903b20820104743803900ee40fa020c3c50d7a333201cd43d24fe3a52004c41d114900160028041009a00247c080e7208237640918e8700aa014a004d04100d63a1c0318039207a002481d8d4d1a9e02342048cd5209101ae0318005009a0024018802f007240f4283806b078e30f493b8ff480d700e481e8005009a141c20e8c5280c70444020800500c63a1c023940d021d018e026806b0279014e34e8f108073002481d804d2086010400283930072111426e846101da014c7c0846f28261d9c39591f110a23f9c77e9045049a40fa029c03900120134222903b20860e4c7e981231d0e00f4065805300dd00e602080391e2203140318f80818b010400284df009a410c004903b072611bc02b904107ee06fc7d780e919c233a201cc00525b200268208009207a01348218405073203143a4874524e200e481f83f11e223ffc74381231f023f4c237819101c50316004903d009a410c0a48fd28073013482183990082490c9388fe708d609548228e871ffe) (q (ReplayFast.packedGroup 6 0x3c607b80e915e6038c57692db067a1114048811081c7038c52b89f10b0a50e2074c0f701fe038c07480f115d903de07f80e315de508c56c80e314ae07ac4f880f700da128499782fb24c63864236904e81ff038c4f8806d0b36164c07b8aee81cf03f401c40e380da038c0448af281c727c403880e315da4c7408380ff1309038e07180e7012200e496d833d02234dbc56c40e380e2039c0488111130a038c474411180e22bbc310864101ff1ed44f880e7012200e407f81e1120d03fe3a991a51bd2334c07d833d1c3d039e4f8806d01ce2bcc07f8799020f01c495e40ff80da03ec24b8c4300d9039e31a8d3481c716e4578406d81ce2bcc0718b03158203fc577857d0c4218fc3d9875d0f761e3c96687b50ea6024401c884910962b6441d8375041e457c23f833f068e037c0cc806d01be212442583370d7219ec4f882971d9101b61ba81eb0aa60824103855104b2105403685150cf903fe07180e715e62c0c01c80ff25b6024c19e890719fe27c2073c0ff0b2a039c57788c301d1039e56085810a8603fc2ca80e300722b048908ad91a0e120c1ba90ed216204d4768942305220b744f88a5721f2415a071c9f101c62bcc5608589020e039c57786210c7e1ed48d28111055203ec00a80fe8223038c04980fe81cf422c07f40e381fe165458488c301ce038a083c0ff020e2bcc461810715e603fc07680e2820f044456040ff958203fc57981070223121c56c410795da03fc5798ac10b0619143da81070ae227c2087c2d924f5041e5608aed01fe2bcc2c189f1020e241c07e80fb15b2043c19e851f099e3e842db8af0821f2b0457680ff15e6160c56c86230c7e1ed43bf914b15e1041e98a80fb1bd24c744c240ff95da03c48418ac115da2bbc07f919901e103fe2bc80390122229c57840f795e615fca1c8a5681c72bbc07189f081eb508c75b40f193e2248457980f10aea15ec2c38aef158218cc9e540f194ae4da457840ed8b1a03a636092db14920ef419480e7842a1ef2071ca570c5e07ac9e1883f03e903761a2924c81b307148ed8248819f055432f40c381fa065a04ec5c10b564f4c7a040998b723aea046c3850bb5013e9018f270fe6137c30c804f0b2a4bc482a81890bbe0b1c8ad84210c9245442e9924704d21cd404687b70572036468c941d065d013e1b58f2709be18640278fab01322e7c3358601028614fc63380c281333c9c0278fab09be026406180cf27e2106404e801f0b8e04349018369054215d461a866318561204274861905e626e4724876f0b7e1f8405c89e901b9032620789e68133013c7d580cf27e2198c08692031e4e120427487f309be18648aa8245013208fc70a83510bb615d42df84210ba6255444384fd04e2032419e836507e214d40ef86d51086183430e87e1017218b40c680e701c619d450c87611449039e57e84651591038e6268bdd08ca2e6a064c53f0c1217ec38f82e10191033e0278fab1e4e1fcc26f83fb273e106435480cf1112169c2ed40cf809e043489b92031e4e4e7c7d584df07f610648a385750d520cac77d8c2b09d21fcc07385db12fa16fc6318887019e0c649e281330fde07c2027cf270fe6137c071804f07f644dc9cf84190a721aa42ef80d901cf21cc179404f81c6137c123804e81c73c9c26f8619173e19ac9cf8143009f494c02785de81c3084411740dd95922de44d58a190a26074a06cc24101a7050c90940cf8c320e141798b9e819724ac5648a19252a2d92064c2fb0775013e29c858b07fe013c6b640c5893e480a061c3fb27e20862060c4d10385028e047928a811b145c8b18d0f1491022e82f8306811318d48c3407789d62ca2029c0fd128d011e89a859b00ea006c02381a1027500e601c8b8b00a6230c03b40398112014c01c807681132d242c380911f162e3a026c05300ee01344d682db24f5021e3d886e0810b0b1c10a407794fe024403b8a1d20ee4a7a03bc077009a26b402985950cfe1cd4319808527961b8c457408594fe014c2c885d90b7e45fc50e407f9e4a0a5479a9285117e17042e48097031e09f412d4077971a29fc50e806f8526415c41c86f680d7051c947405b8b16223a02ac5130b820022026c04d1622024402a8b8b0b76016c5c885e10049016e02a804d1622089c50e805b14fe41942c88acf171a1b84771929c80b701545c5805b1692161c50e9369171d016e50e8055171616ec0268b110122166c832929f14fd0156029804d1622089c02a804d1622014c7218a7f0b2a224ca1182df00010156721803b8c663eac01d82c280a72e440298071257a1ed48d293fa80a72e4453f880b143901365678279117e2872020c27924ad00ee8b885991f564b6c28b8363077a17ac2b740398b3641945888a1d1cbe2b3c13a88be80230efc8e740098b72084414d85b0800b02e49909098800300047e94003884222da000c0551e2200ec000805b0d690006000904101a6000c81f840d032601f40a280551e2200e481d803b000241040698003207e10340c980411f02013400289292092096412e9037206a0dc40b1827e800b410481e800513320e640044005800640fc19192712486410406980051e9a195400882631d0d013682080d3000640fc3a49138808300147a680df007240ec000904101a6000c81f840d032610a43a4874b244e1b3c08986fb0fbe) (ReplayFast.packedGroup 6 0x146429b41bb9316028e0e180a3090206ea0e1c0a301f6023ca348d8083771c2c3018dbd06b6019427191ab157e1ebc69985c70b2616946648e8a81471204051808f0376478c703816b223e0cf479641bb8376028c240808f18863cb400a8e07067a447c0b541bb89020d9495040a381e6028c0488481011e06ec6458623090e03dc8e38c4301f63dbc14a80e2837702442658481011e195c7d288bb1b7603ec19e81bb1c0e03dc43890fb1cb605ac1ac861d1c6106ee6de80908147024424080a3021222ea0b5d2cb002d028e0519363012103e695380e2814703e404884cb0902381c08484690c3e0cf4051809106ca4e6207cc0f90902322c24391c7011e1fbca2c80910b8206ea07cc0910902023c07c94591916187c2438641217e1eec3d9878f221605ac0ddc7af0b26075207cc1bb0122132c04782b3013607149cc83ff01f22e9a0ddc08f1c8206ec0e180e3012246440e28b9d174e129c17580f6838b121c9b190be8387024426584811916121c85f835b03831ebc69985931b7d06fe04781bf012238ec32287b5234a46440e088a303724ba466f80148383516443d8c3701c506fe04781bb0dba16e46ac41bba72226f20d8c1bb067a06c20ddc49514e6138c30d849908d211842fe86030c161b043288ccb025e07ba0d8c4990d822a7c6be80e2835b1b8407141a18ea2023c9684029805e00a41b38a6c8337143473841978a1a415c2bd8ff0832b0b6c0ae418d89a2062607e81878552320422986fe81c316e407041018b6e3aea042ceeb11860212013c4e7030a009c70a81011bf635da020c62b0081060668681ec82f30cb40f941778dde0d020b5c62707ad05962628840814b0294181414f809e005a053c017009e29ca00bcac31426029c0a7816514ea05ac58282ef05b6005c0eb8d2526e5005e144801682d7053c9438217134d05960a780a702ca0aac3eb91a5060105968c784e91a8a2d9a0a7c0a702ca053c53a4165901e2d9a0a7c14f160a24940aa87dd014e463c2748b67093e140c36084d516de35cc5b0414f814e0b7c05386e10dee442c0a7816514ea1c0c9bd8f3f16dd059631a82db03ae40bc0a8d3c72281053e05386e10dee49a414a814f232a120462c89251696148c02b414f94ea44041068181134e106c5b840a796e60dfc033408b81361232043ceeb010a021c54f80a7028a2ccc07180f718d21c743eb82210115021e053814501ee038c683808701c6053c914858105f6434a0a7ca7316d2021e0438f3e814f051407b85750b2a162c17080a716ee07dc000814928722a7c3108e690c81029e2cb858b0b2a0cf429a8539183600040538149954607ac05c40a79a7e00e415980e32802313407e80a719864f5a0a2c289111e162c6a18a930bb504f629c83f502fd0456244803882230244712803881ef03d402dca410076020c07b8111004a016c51d411181ea290401d808300e2384207bc0f5148200ec04182890222177c2cb80f6822303d4520803b0222050c07bc0f7147504465088a3d01ea290401d808305da2afc01c9343022228ec90984d9146210cc514837511461d92088c115147903d6041803b05da03d45088111147a223c2ca8a3b022a46cc2fc8c908223336404140f58076020c1448e5e810704f4520810b011e04443a880f5147a20940418145211628ec6c085b70c36191436e87b526061dfc32b83eb0872452c79b833d1a91051631b8a41142200ec412809100724d0c453864514761ed430c851725b63eac3a98e4d067a39540e88d7b0359020e508803b0566360451d80830122178c01c413d81ea28f4360849901ea28f40888a110ea2024401c9083010a28ec2c388a6810b16440428faa822303d451e81110c66461a088c751022228ec2db850f0ad62902088c0f51e0628f207ac0f50afe29042ba85810af628447748a3a81eb03d4520810b01ea290495e87bf0e42280407fc1e718f903d60888595147603d407f8a112332045601c834501220b345144111a24203d64ef80ff01ea03fc5088595147628a475e87910d1a3cfc07140f5942228a41ba89df0a86341c07a40ff8b36150c32989df284607ac17d905280d316ec762403b8ea203fc5208069147a038c08a81110c2200ec51d411592c6084407f8a410b2218cc32785b905b608bc500411180d228f407f8a410d82044424c80388223038c84489df0ea201a451e8963042203fc5208a29086218c401d8a3b0a1e1e34388910080d3150c07f8a410ea2258c0888a110b0201a42ca80e3042204545848eb514520dd483581cd044504563a8851312c616e404880390c2617046a940698ea228ec03480e282231d4407f8a41022228ec2bd8f8b092a0242088c82508a901a64b182110af6170403440ff81fe18ec08a8111147604ee11687d10125044608880f6822b258c31d8115022228f4412810b00e223a4048852f23b228ea08ac5b90ea104460888a3b0227187c9c387508223044496d40ff811e258c3a880e3042203fc30f80912606044c51d8c4f0c820d849be87b48227258c07f8091260610e404787510b72044400a8ffd06c212041ee86450f6a1e5481092db147904464b1863b0ea2023c2dc835d06ca02449a186dc81ff02643a840f7947a47642db875081e336ec98b885e81d30b1c16240e380da03dc0748af301c62bb4078858f0071))))) (q (q (q (ReplayFast.packedGroup 6 0xac30c82fb000a3c0c28b802b01960b840a1826b0401050e170909900020a2c0ff906e800b0bec6ce80050c720a8c00080b905f6001484c8be50a8e426a09ec13d009e186493784f2827b00ac8f58fab016702cc8a340d3835a03da015c0d3009e032c01581070f6a46940e74103a5be0fe2069c04f01ee013c07185950b1602e4027903317a500ae2ca80cb0056162c0278c1105c2000408581488057162c069813d1416055c6738597027a00cc2c583890b2a034c081804f028a055c065851b005e00ac1598143049e19a41fd925102fe0fa40db417fa7ba22220a1c597027a00cc2c583890b2a034c081804f028a282c0ab85d50506146c017802b0566050c30c8237242645dc1f7822109e618e4211888924a24f6a0abc251049619a410d85db1f360fea09ec0d3027a49d4223413d8b2a034c0818597009e44bc0a2858b0122032c2ba853506ae0da48e7823b027a19a40ec817f19520fec01a81b707d210fc444815720360b843e980fb09ca015c5b6868b007106de89791432062139485f417f81a604f42ed40d38b2e162c069853f1dea040c06985971c2a1654027817f09b2128c0f790bf225e13cc818417f96ee165c70a81430b2a162c02781b7028a44bc0bf41b78c32320a0bfc97927d2176a069c5971c2a0acc2ca858b0196013c1b283f507e2034c12285db028a473c89789551bc60bfc29290d7036e42fa069c3f501a5051608184a2827b175473b40cb8512176c44782910196383404a8f131dce05fa065c14513ca032c0f68f1481970a242ed85bf028a223c2cb826d1c860a441768619015a107c0a18bef0cd601d409e82d9119e31f4065429d9c2a05fa148c2ed0c850a0614e8281053e02e408387b5234a0a44515429f8502203c5d24281951e0a5c5908a2b05022e9449080b915ba085c49d81550fba127c0d5918e850326ec515829716420a0413c8ba5101e3024547428194560a045d589bb017216ec98d4297974a031414b429d85022eaa104c6db04110a5e51580b905022eac01281070f6a4694148c6e115b90a060278ba484ff0a4c01c8523129109ee01c827b1632013c589827f13f509ee13d880f162a298403789fa84f709ec4fd8b190072013c589827fa09a2ab213dc03904e3127c360426f8af63e2a135c14d0fea14fa134c6bb10221502133c1071b121ed2130c619053d09769318e1908e615da03cc0792409096e03c831084ab01e4357425380f21a02126c0791be9092603c8d12848f01e433d424380f219da120c0790d6108fe03c92ec847b01e437a4231a14214e480c422f9d663c9a116ccdd186108a69bd86170b2a193c44788610bfa17ec7318d1909b2502c1f49146844b126402342238b761cf2110d30726aa089210fc86301fa3b4a10ac2a90cba1c6a109d05710d5083e3df919c82df05bc118420d83ce4962103cbc903d62a720fdd0c30a9242ba0fac57b1b99021614482e71a8d01f69a28b0a80f301e403e80850f6a1e548c881fb1a5a07d20fdc8271c26213a042c085009e1ed48c88e1301ed07d63a88e1310b101f604792bc80f70bcc55f407980f201ec03e885905d21c448b786e10ea101f603e81f500f201ec174881883eb01f40fd8e1303ea213c696879722de038c4079057106507d603e8e13010b013c071407d83f601f403d87130f2634b42da882d040e07d4042884e840f209c101c04f01ed07ee417885b03eb39ac70941f38a5e02420f8cea7263a03da0f6c2f50b4503e607c80f683cf4bdc12841dd82ba264c03a41d187da33020e7c1ad0105073663c8c7b0cd5011e16f80468397327c82b41c786da014412841c58976473c1d841b181222c3a06ec7371a8d011e0e291350b2a037402381cb232a074454e40dd8ca217f40ee8047039a44d42cd81cb01ba15d4434919524f606c46258977038e26920d8c7850f0e1d6438087e714e606c45458e610071071e14981eb038e000496b81cf12b907768ca913503ba166c2ca81ed002e21a40f341ed8396143419e80dd226a15d464041e7a39e23da0efc2ef13e907766738ce523be0c620eac4830671073e1c4838b006607ea0e5d1350b2a072a0e6c4cb08c202420e5c04710d2465454f8047038a037489a857510d2072c3f386fd0f064b445e741cb808e21a45e441c581ea011e8ca850719fa12cc8ca804681bb037443481cb039e28840e691350aea166c2ca8a1514860d140e288e709a2457c3ab8783250649ec4b341cf8396037443481c5018a039e0738948839b037407d8869039a073c5bf41cd90d2037451580fd038a24ea0e5c65101f6073206ec65101f617f460780dd03950746434919503d600041378c450631011e26a8c5f1c12011a06ec0c501ea03f406e81c5126d071e0f580011822406a0e2d195038d037607a80fd01ba10c489a91950b2a07140e3c2ef13ea256c18d80db008d07162bb894681bb03ec4349135232a166c2ca81c713b6278c4eb89e1039e27640e2843109060d14268844d01ba1d5a0e3c0fb0ca217f460781c6839f19440e6c5fd181d071e0e381cba40600e20e3d1350b2a166c328861d0bf221a48ca80fd0c2a1bcc47d88f3038623bc218850d01ba1b9c14a88ec838b19442fc91950de6236a0e1c9e101fa23e20ddc887062d03ce02781d6814703cc05181bb272a18ec897848106ba3c0c6ca859707a2) (ReplayFast.packedGroup 6 0x34ec1e48bf71a6e34f468f8d1b1a5e34ac6c68199080e43bc9218802801b008c2ed85df0cca185c30d84810a020464897838f0b2604fc6918d3d1a3e01a40cc846d1836472415e84d3006e34dc20380d5001a34ba09fc4810232186c33285010c2e008c2ef912f0b26056c30c93970aea176c7398be507a6379c19e8281159621b208cc023023204fc6c680d51805046633284810a02008c2ed85df0c32185c30d8cb71bf205446428acb08d644bc6f08593083e04647398d3682a304946d3413f8cca120428080230bbe04fc610815117d6066c3a586cf036e073c0e18be6839f185c30d8acb089611ac606912f077e304a0e1c023024a1e9209fc1c30046177c1d98017039e066c3a4874b24e21b3ca1e8fff04c604fc0f48c6d024a325a0f4c193124504fe30c861b1b3e348c623813f0136075a0e7c0230bbe0ecc00b85930cca120428081cf1b5a008c6c982d9183607460fe8d5e839f185c30d837c8387185c18281c3197a36b417082bf1b89070e18286650902140401185df0aea020c0cd87490e9649c436781b70766005c2c983b30c3600e404886190c2e50f413182a9030e1c045e6820f179106de30d803901062fac603812517e62f9c0c980fd2809066e2038428831f070c54041518c36215401c414f890a2b2a034c06917ee07f468b40698046347a033d4571a6d008e033802300d218640eb8bf700ce053c058c6bd0cca02c4790414f8c32053c01181d71a5d053e03380170c320e7401181d71a6d01a606d8068816321bc1fb406da34a03e2033c6190046075c69180670c32008c0eb814e80cf01b430c802303ae019c03fcd23057a349a036c02300da230430c81d700ce0a3c6b28ff30bde17dc33386170c362ff4167871f05ae047409291f302b234ec05882ba80db01b42ba86650c3217bc2fb86170c36099401181d700ce1c7c57c80911a76028c3be406d80fe0e3c332866702a20aac0388db100da04d4099812d184a34440e880ae82a33fcc30d861f0c3224849ca91790f6a469407b90571539053e1878d2680ff3fcc30b8023131101b6051808f1c0901a633284fe80cf185c170861903ae348a00bc067018a005a02bc491240500f645f919b1e49005e033801705ba00f45b4937b00cd005e02b8067002e29cc07a86151b320f54048401780da07a400b405796d200f601e805700da09bc00b403d807a01a403f87d702a101fe3a891a503d900f6313805700ce021c00b850b0af600f403f87510b6e471203fc067010e053c00b403d80ce021c00b8069044e150c2e085c9160e22143a88ac70af6189c14a8d7d117e4a1403f8f35012e09f40c7820921de00f49a0414f9f163c94563406980ce021c02b801700d2257c02b8017029e01a4313819b25123c944bf419b917e25fa072c6270aee07ac149917f1c32302412e8dfd0b961724072825a829f01b400b814f12be015c034414f829e019c1128067010e019c0238057002e075c2bd819b134225bc0db864b1a4a3d1c07e86f311a106de03382df2039053e02b898f00da01a400b406d810e019a02bc06d00ae275c033880f1421015e02b806d13d5015e03380870cb6005c02b80a78a1a0a6c31381eb0af63cfc19d87050e1236143c784710aa101b632e806700da021c0cb801680db019c0368a4f101e2b02036c067010e005c14a865d113a07d2033c06700da053c0db892080db019c06981cf002e01b4033808f014e189432087b5234a024c0488a1125ba0052036c06700da073c30781fb020e1ed43a08b6b0b7226920fdc067011e029c3128def0c821ed48d281fb0b7221720fdd05712bd01b60e78017000a01b407b41ed8dc22b1a0e7c0670c1e248408392ad039e1c3c0f4c5b716d5073e0e7806683b3503413d41cfa8be28420dbc1070f66442c793805709d2188c338406d80ce041c3da91a50dc201b2069c10701871ed403ed1a501a501ee26880c280cf019c0db80171592286430a807d135601ec5b281cf1616085c4958b7902aa133c7ec41cf80fa043c4d541c78512319203ecac9036e286403d8b65002e16ec79d84cd099e2d445b68d971255019e0db806680f728640e389ab039e005c2dd807b15921b848d2871d1e7607640488a3700f907660e389ab039e2b2437091a50e3a019c03d807d05de222c8928cc7200621cc63241cf812601ee0db892b038e26ac32b8017039e436c03d8b50839f24ac0e389ab002e16ec86d8b510872135c9b8879715922db472485bf0f122de20e3cac91432071c13a8289117e2c2a0e3c1b71592286414a8b79002e177c2ba8c38836f013c5b64181810e2df2088c0f70222251a0bfcc8911d903b649080ec82af075c80e4153891203020a4c0df04b5051693581c68287023c42b87ff0c7a36d423340ed812231d2059c90b0b722332043c8c301da165404386330165021e0a1859501da021c32681e91931050e16f80ed009e08a427940ed828a011c0a48e430b2a37ec9988087265e0b7c32785fb1cc634648b185f9058e1bcc3e48143050a2ffc11480ed0712508c240804f0002054c83981fb052e239c13f88fa829305142ca9331010e4cbc16f864f0bf6398c68c91630bf21bcc3e4814304d204da0a2c5952242050c0438db70b2a03b48a341438b2a177a043c04f1186021a002c02b0cfe00140c086e30bb9001606582e10216)) (q (ReplayFast.packedGroup 6 0x1732039c059164d01a602c8b2700b203dc49f8bbb0216041c3b180e280cf00ac0bb401980b200643a18a9680b301a402c807300ce041c06687b5234a06b203fc04f15c901a6066806900e6019c02c804f00fe041c3da91a503721b8457240d5938206e45df40cd8ea201cc03380f70c3e013c9c38a3280ff26fc826898280e701cc07b8073044a4ddc00b8047090201fa058c08715c901fe49f803901c6021c8368bb480e7203c02c406780ce01a6087805880cf270c4a28a3915d6019c0278bc10b761b8437e86f7030649a45e3821105d605bc79d406794724c145758bc70b723cea02cc06900ce0164039807f17822eec02c8945171203f454d8293015e0a9c37e901f178d02be7c1808d8b0e005a03fc07300d2019c3a18941170e17d407e8edb0902480c5da407380d201cc3a1940d176901ce034806700b22a6c5e0807317820a245e391a726d101ce02c8a9b00e6415c37e878300fe205c00b407f8b0e4b445e3407380b2270c54d93050b764a7a034c06900b2013c5dd406980ce013c04794391529019e02c8a390e86018e1018a3280b3011c24f822501224ddc00b80f5127e2a5401c821f173900fe0438a96806f165c0868f0306ba0b1c1a9838080330aac3a1801916620aac00c8743122a2c7c5018e5903b1008e38c87750482095402f82ae8033008c13a801920c6358a011c625252e00662ba85d70b7e15d4312800fa47e495a001c07f000600dc01f8129026a04bc0078023078e0f34602801900e632ec6fb8dd71c06037c0314019806e000c09a812f0252003c01f8023078e301433285030032185c7118ba88047019c0078003006e199c0978135025219940578e05198231ac705400f800600dc33380690c32075c0248cf7025e008c0f3812901ae3cf4007803f0bde17dc44382d700b101a601f8003004601a41e785de80d300fc001806700d20f1c6a0406980d203ec01b80030252045a033c57500cd01ce0018135011901a601b8003025e31c201fc03f288a000a01fc0031c2a000c01b812f026a005c00c86650cce185c30d818b18e233bc61d8d3b02e234145654019807e16fc27480190fdd01660018073006e04a409a80230cce185c714921f0375006602c803f006e000c01186670c2e00640388073110e511a02cc069007e13a42df801700b2121c5654069806e000c332861b00d2005c09a812f190e142408a4069806e0334034803f0006008c3338617025201cc058801900e2221c18b8e28816338d401f406980060f3c033403f806e000c01f8069026a02c2046c12f190d01a603480030cca199c07d818b1c2a00dc0018135071e01a407d8163007e008c04681231b22342c7018df701aa064c2038ca3035d01a601b8003026a00dc0668069007e16fc04680b1221e048e30d844b007102c6066861b0c32185c64380f728d64e5a046c61b016200e4046814f18fd03360978002811b000c011808c8163000c0118dd7011b0f342ef4069807e186c01b80030cca186400b8115011a380c0348dd7007203dc0258a6d06da1f240198c8702ca395a046c135000501a630d81150c3237dc1d38039068a044201fc0370006199409a8502806f008c01b803f0bbe000c1e68d9f079e36ac1e38da11b4e008c6c186650cce186c67c87a50072112c0e68123194e281c2378277163900fe01f8db100d23a746d040699b4e005c03483911b3d01a600186650c32186c025836d065638541fd403f806e185c00b861b007e36841cf8068807f00dc30b80170c3600fc6cf83ab00d3128c6d5403f8006186430d9434806f000c01186650bbe509c1e780371b42155c6158504806f008c2ef8003284e0f3c00b8da70cca186430d83911b3e012c1b6850506560fec3fb8d9a801b0e9400b40038046176c01b803f0be617bc034835f001a000c046800d004601a42f785f70cce185c6f1831703460b5c1708d9a811b3fcc01b407f8046176a034c0370046177c2ed859308ae01fc60d40678046177a01fc0230c32177c2ed813f09a639cc0344037816200dc00b803f07420ecc6f0403f806e005c01185df0bb630641cc83a518260dec6064037806e02c46098017007e30341c88c18807f186430d803718162fda01bc0b1002e00dc01f83a916f500fe0a88016806f00dc6f2861b0c2e128c30d8619002e00fc6ee832b24d6019a01fc00d1bc2008c6c380cd0c32186c1ee840322723a143a3831d1ba20f846dc84a5034a023201bc6190c36005c1ce8037007e3a1469b86191ce500fe30c861b065649ac69b40378c36005c1ce821d1bed003601b800d0046177c0ad819b1b1a049465b8cbb07860f24658803f195904960cd80230bbe056c1c78125079204b46cf8dad1b4e33e4433943c824b008c0cd8d8d02b60e3c0068df71b56380c2038125190e10ac93f8262833700dc0068beb041630720adc00d0046176c2ef86650c2e186c74e815b058230720adc0170cca185c30d82c10df105466e78dd3073a303208cc5570b3900de00680230bb6177c2ba8037100a185c30c8baf145e2ecc8838ae0806f008c2ef85db0c3200dc739813f08ae046461081d11b25046623b8118827f107c60041198046361c60981fd1aa900de01185db006e01a42698d3d08ee34ba01bc0230bb6177c01b855900d100de01185df0c2e18642ce805d001a176c03491c909a6) (q (ReplayFast.packedGroup 6 0x27f495e87b5234a1b8455740b1809e2c72052c04d002d027619e886c8007000c952409980062e7a04bc00327a90226001912880ff000c79b4079800632d2039c00322a901b6001911480cb000c335404d809a0d6c27183f71a66291424b846100ca171c3018abf048a3a2a031c10700da1ed2026c35b265a125c27181c0807f13640044005802e0064027803f022a023c30f863f0f6a469431d80051cce00ea01fc019007e18ec049804d09c6005498c907a809b042c00c804d0b1648c4786404d80060064584863b007e024c4ea91ed1a32013430386010bf6358400a404d915a006201fc0190c76001200cc0190215009e0018860804b000c43f4019807e009c30f80a30032005c02691790f663ddc1498063004a2b6a031cee1002d01360128a8d14b20a547704027804a078c01f8027009a28b40a18d630b7e3924076403f809a006400b806300e6045401f4073809a009403180270032078c03990e5031d01ce26f8009004a3c9c27487c504320f742588e531501018ea06806280d7051c27a4063804a2a74974816b1bd9013600184e715c60bbc01381d70cd615a41f2403f804a2a744a38e510099009e00b8027007e018c012860f128e162495e87b50f661db48858ba319ae002428e92e927824c9c87f85a11795018e0128589022100fe04d8ae30591009e013881b0512350c052822e804f000c04782ed003200940139117173e002401f92bd10e21ed48d2919100d603ec954817e807f0064012808f1e3e2962013c08f004a23e44a88293257a1ed43d9910b0006464430f82ed0c1e2e7c48480091ac6463c88085a90955006600b802513c2162495e87b5232238444b289f3186e1d42004c009004e00fc00c892d164d01564678016804f01540048087008e0064177806305be49ec0eb80270de604c41f240638032002402a80630de601a616d804705de06540228be10629018e01f8009101e2c9a02ac05500124ddc0348063007e27fc01f8a650012006425091870d8217f459592b5086e15da034c0890011018e01f800926ee2ca201fc069007e018a034c069001200fc4ee880f007e03da034c06900e600fc3a8406980d200fc51a406980121b049bd8069051a0062034c03f00d22582039c57b013901a6004803f00324d4c2748d45114500fe01f801902c601648bf8c0924c638640688193082a096402e8078807f002401f8069101e44848cc857501223e2c5dc40698032295410b928712e900fe0048087007d01661498096807f00fc4df801905e20b945724055810e002201fc00904f222fc0584009807e0024085800900aa01a40dc89ef0012015403481f100b2041c3da877f00e2452c19e87950ebe16ca034c05900aa002400c809900d2013c1368a4d012101a602a805900d2084400480711e4628ca034c05900aa16e4004801904ce01fc42381f315c9015600c805500e601a41598ae480d3006402a8009020e1ed48d2806900e6015400c82b3146501ce02c8009020e1ed43bf807125a1015600489bd009e01544df405980b2002408387bf0e4200fc596934513810166001801900b2392c22d80e280b3016400c8009020e1ed48d280699e9e4a9a02cc00900e200fc00c84bf13fd00fe004803f004a041c3da877f00e24b443a8904d15d1015608387b50efe01c429092d101aa068201fc03f0276006201fcae5146615cc004c8a900322bac0048bc1009e024c159810518662f1c4e18b89012202e42dc82110b82184c2b6400995d600640048b2f00d20162004caeb007e2a6c14d801909ce44945e385b70a1e02144e18c3700aa002438880b90b7e1dec82c801714724abc71e8b88807f000c00c84e7007e0bbc33580691386026c1449217278901a65e38aeb0be228e201fcaeb165e006401f80599386085c51c403f94722bac9438b2e803301a4027801901ea2f04407803f093e1b045de862f03d628cc14986151282016403980d701d613746fe817302f503d6034801901ea28e4407849f13ba1b0451a857b013a1d4208bc003022d03d607a8123240601a2091c019128a01cc0348481092612745c4801701fa36ba07ac069101e127c360812300d2203c03981970ff6295202cc073003201a402c89ff165e203c24f8a65009e1b0459481971655035e5198941152e2e1c5de80fd03d603aa039c01900b2035c5978ab100e601640348019165e203c532849f0cb21b0459580a71635035e07a801900d2035c00c85b7178d03d60438069093e203c32c80f513de277451986c1146a029c51340f580d2127c40780f50d82048e54c81ab24c5045e8c9911481eb01a4407811701ea250407288f4822f29540728ae481eb01a424f81550c4e1f740d58670819b0d1400b4019822e006407a8123020e03343b181070f6a078456640cd819a03d430f894115fe2412091c1070f6a1d4c07a811700b2244413d87fd16350066034804f003103d603480f500d21d0c08387b32216137c8ee91a8822f503403440f5809e28ca06bc04f17810336027806880e7021c594406981ee01a40438bb500d201cc31a91992242461c0488575002e00e41a28189127d01ce034861504261bdc380870300e6197c43d80910526458424c81eb0d822eda039c213234a1c7437b8703221601cc2db8a950526463c7a0888122c20c2418384150332097c068802301ca) (ReplayFast.packedGroup 6 0x171c2e283e70d12095c02f83df24c2069c11e407199ae002403182ed0512032c6a185db0bbe09cc448859d0b9e138c032929b0016485c36f8e1509ed018e01382890bb6021403880bd1d1610846ad8f270512176c06580050bbe15d480f85bf00c602e43ed862702d619d2038c0630512176c45b8d4280c7164c447403b81c6081407b4027804e503403140278166009c01d8162804f018c01380090cae057c052875100e203fc08580b30cba03c40b881550eb61f74076862903aa19c49da8016816701c40788613016605bc32f80ff02161d440aa80a48167051c05980a500e203fc9438750828f009c004865702be018a013c063004e051c0278162828f1d4407884cd004e051a0bbc04f0009051e03880ff01e2184c059865f0e0244ac13a804f000a088c15285750bca2fa2013c0a5004e042c03880ff042e1d42013c0f1028e04543a84005800a009a064c005019105d60028988805b001401640b9800a02e20b9c005069d05c60028dc882df00146b8416d800a2bca0b5c0050885059600288dc82c70014684415b800a18b208dc0050235054e0029304829f001445c4143800a2ea209fc005145d044e0028ab8822300144a6410d800a2362085c00512b1041e0028a08820b00144fb4101800a289207fc005168503c60028b9a81db00145d940d3800a26d2061c00513950306002899e816700144e940a5800a2bf2051c0051319024e0028ad4811f001448d4083800a2432040c00512d501fe00288ea80ef001449a4071800a2f4c00280710ea22bf403b800901162564035940d1b9101de32b815b00e3018ca06800515fa1d4401d8d09004e01c403180770012135437086fd0f0625644638b9b1ae21aa427788730bbe15d41938dcd068a02e42c9801680ef00143a8803b15fa1b843808d0900e2256430a91ca80e300145e980050ea2274c01d8d0915fa231c27086e1250a08cc0a0827517f645ac1174063800a2f4a01dc005009e2f4a01bc579002d00d621c80088033385435d820c802b24e407e8b7c800b006401a8005006e053c00c801501f6018a01bc037000b01c400c80cb000a044c8918d94806f01dc00c80710196041c3da91a5029e024403f8037002e1b84307803b0e8101fe31d813a80ef053c07b4071829e020c0a780e306fe042a01dc08f0166054c4c085b915a500d6136863b0126204c01d810d0fca0b1c68c851b1c8a00d201dc2b30033023c076801900e2242478f88e48033029403b80ed018200640eb807f0102002405187f109d2195c08387b5234a023c08285bf018600ec0368e4905e5030e2718439098e0aa4078817502da0fc477840a380ee030400c81070f6a4694047807111d2215c370813e8103041c267808f00e223a408888b480ff030400c81070f6a03b403b80a5028201fca068009099e1db405180710c1e06fc9e084a9096a2eb42d0810480ff03b41f580a50872030400c80ed00ee18ec06188950102159c03f859d0541030e06080d30031030602680a580ee03b404780a30186029431e84670182215a052c1070f6a46940518071011e029407f80c10dc2242207fc0710f6a46943708ad08187028c03b80ed02020244047814311d102964728eff143d01de0388077179601c403b80a5172a03b44a8808f257a1ed48d28af525aa1d42052c0ed00ee02940388951011e1d440a9940d172901de04780771c22042a03bc0c300ee023c07f89b30bb503fe3f9824522763c9c20c939f09e2222203bc1c701860264004808f257a1ecc88587b50eda03b4038816301fe24544d78147014201dc254416380e21db43078909099e4f0456d84eb21fe168499340c3811e030c95e415b85da136403240ed81da053e0478f2709d24aaa076c0ed01a6021408540ed829e034c04780ed10ae50e43ff414f81a6013400c413f95ea16e44c34113806e0012080cf83003101c6089945f022604040388921020e1ed48d286e115bd01c60a78017022601c42db8fa080e3044c49081070f6a15c449081070f6a1d4c0a780171cc2056c08991a500e203ec3708ad3027e217a0adc1131242041c3da91a50dc2248403881070f6a00243bf92d1236905461788064829f24847c180d2827f0cf492e40ff820e1efc39080fe825b130400441258fe20022088c7b322162072045c0cb0115009e5e68111004e04b2088c953148e04fc5cb80fd09a20494088813fa81a2f32088ca4712a62bdc5cb80fd02220024219890f0ed504465e68027167a02641768d08804f291c0138af7175e243c3148da30ce1009e57b8baf179a18a40138953148e05543ee867109d204fc6bf8141022104fe0138953148e05543ee866f052a3da421784390bda2e5c418859f17ad044608a84f51bd62e5a013cbcd004e044459e412d967a022c59e89cd004a2bdc5eb8ce3148e075c0d48d1d04ea47bc5fd41259e522bda088ca4715ee4a1c4e6865702be254c08887dd175e048e3148f950ce1045607e84f4822305545234105811e1fba039c4df00e503d622c897081af429484f84ad1f7503560f783d3002d02c6123872c814302c406b80d501422c7c7c58b2281ab035407a908314c503d64fe80d701622c7c82b87010c223f6459140d781622c7c06a80eb002e161c06b40eb89964e6c026809081af27f40588b1f155e0a5461c8b2281ab2c940588b1f1d4e)))) (q (q (ReplayFast.packedGroup 6 0x11c0058be10101028e00286f30b36028a05cc087143d02be0578004816b023494140af818a03da052ce3902ee3d62051c0050bf23afa04ad37b00090206002830d17be232c4ce808101da1b7c27b4093844a0012047c15302aa3b2a042c08502da056c0c18ec0810b021476380171da1022e874817b1db102160b7817721b9020e0fc81f7017600bc0904081833a03ba03cc1eb033501ce2c8800480db00142c8838a80cf066c9318a9e80c71b04002405b8b36001201dd0e721e605c476b402b800a19343198084804f021c0024009928e35f44a44005804e00140338008804f02d4002c03b000a009c0a1870701c5009e013803b0221001601d80f70076038c013803b00b600140158629028500ae30880790282460438b802b0cbd00eea068008804f009c01d8072804f009c01d8063019100ee03680270076038c2f880c280f718a433884e909d6049203cc0090c220494274802b0d1d018e004940d00c501b66cb800880c7068401380f70be2038a027c0f5021d009605d91888013013c0128008809f03dc012cf83009e01b4031802503ae004c26f807b18e601e42ef85db240616742ac8135050d01ee0999202804b0094040807b0f9a022a012c02500da018c09d81d681030094036806301e6024203dc06d00c6009410181d6804b01ec01280f680f70094004c09100120252012c027009e01b40098f471a4a00940318081000a04140b9808f200209d48f78318804b013c0368063000a004c15486fd0f06009c8be92d1067a15d401289b080ef184c21886290d0901b603680f700da038c004806d01223cea036c0a50f9a0024036810100f6034c049820500b601da03dc06d02020294943809280db0294036807301023c9c274813f0c52468a036c04f000a01b403d86fd0f06333c013407b8dc20294027800500da002403d808301464e9c15287871b51020e027800502be009c076850f099a1f5203dc06d001201ec04140a5820e044c14a806d014a013c0029389004d02963e680090122197c38081130dc2041a036c0a5020e002408980af023601b2057c0a5015e3d2c06040af814a041c19e87cd0012044c37086fd0e021e4c32f8091199a013c1ee80050b66009a052c0af014a024c0808295040a08e406940a5815e3d2c05780b5000a033429880090122029205ac04f02e902be05780b5015e013c0028f83019902d607b81110012429a057c0b50072034c080805b009e0014057822280ef033c03b40b58f9a01cc02d808b80123cec02d800901162282047c0b5251a1baa004c009000a00ae2db80268013009c2dc808f00120acc61980a3206602e2004c04f0072013c01385b9011e030c0a1813d0056053c08880e301d21c1c08a803f021600220d0c0630185043e5f1810e81af035c0b78e5c833f1fe4737817f1cd901fe03f8e5d02ee42bc7de84ad2151066e2758280831f063c0b581831d51063e0c78eae805b00b47ab4199811a1cf20c2c1451d4903868508ea902f642aa064c081020a0384083408b810603f4049407f833242d2036c05b1e5100b671c817b1eb1004e7c180128037090c34d4013818a013c002808d2406006c03680c500c6013c0eb801300fe0c3480940138902004c062940d00c600b4027800500b604d416c830b0192022c811816f1cf9022e2dd81cb0a66040451f813e80ff03ec18283191f9601fc70a81b31e0d01fe09b8c412751006e00d8013112a17e4a0680fb2362018c617807f0059006e2fc804f003638548d8806303ae0f9203fc027010617c403f401b8cc22be2009c0fb09c20bbc0c2808b19ea47dc0098bfb00da067c02791c1195e0f943fb85da802713841778185033e206c4398421083200948e080130bae006c1878ccd1b8607720ccd0bb095a3efa0cbc03501ea118a0cac163011a2a920c7c177217900260a0800883170e3c1bb40178722005a0c1c39b002d05fe1cc801682f70e5c00b4177873a005a0b8c3a1002d05be1d4801682db0ed400b416b8746005a0b4c3ad002d05961cf801682c7160400b415b874e005a0aac395002d054e1d78016828f0e4c00b41458766005a091c375002d046625291be8013130c004410f898e0022086c4c90011042e220800881ff136c00440f589ae0022078c4d5001103b632b800881370cb407a4099882e005a039c2031ed2023c03987410fae03dc091813e80e7132c02d80730cae03dc04d939f0a0901ce113807300b5023e01385b704060012039c0890101016e039940d00b501ce02d8177004e059402d850f011e1344049807304f604049428169243101ce0498657060a01cc72480ed0b7e074c080408f8132020c0ad810d01c2023c72485bf03a601fa076c0d300e609ea02dc0ed02a602440138439254603ec32e908b02da0d8405c83dd20421e5c8b792a700b503b6002809102da016c02680170b0e441c01340e78ef20aa206cc0e701ed032e5028b39156a441c59f40b39fba192c7f540a581ee025679d80e2810b071400b407181ee13d407140638512279403180731a86485c04a822e80c7018c00c8289019601c4052808480e301c403182ed0512032c0a280331206176c3f585de814b01c403184a280330bb40658019053902162ed85df02320352038c10f19ae0bb403891ad004e018c6a1800b00120bb41448305044e485c46580d91c2a) (q (ReplayFast.packedGroup 6 0x45c70a810f003a054c1688c5b1bfe18140b180ab017600943fa8075003e0fe490888431131007609a814702da003408b8e15000204ac3fa8075003a043c0a582d31786007c1fc9211245a2262017c01b18561af4758809f007e33c406b4001801a045c04a802f001a020c0958165024e04540168031004e000401d804901fe00ca01dc0a50035000604a802f001a020c0008dfb024e04ac08a802d0062009c05b803b02c201247ae8079009d00ee02a83f100fd00e603f810c80630e241c58031017a0482017c02f09ce00e40ae8027006705440eb803280730034016802f022e009c70a8092805f0034016802e806703d4809402f804e00bc0488095007200ec02780330202010c00980a701ca24c2019c00d090203dc14980690065013e048800d090202840ca80f700a600ca01dc039012a00bc07d803b0093000402480a101ee03f4a00404b93c603f447d404983d6036201dc1f903ee02ac00e8e2e8073045c0064033953a45145d1402f822a003601c800c802f0534024802f03b5003601d801700c604c4067801b021e0034672801123be00ca006c17f001a033c0878131213a01b4465908c8077018c0278130802f018c01380390262017c2ed8e9d003642b401d801721463394025802f03b6406a02fc1310072006c01d80db102201d4851801f002e3992027c01b0077013c01d8011030a42b2027c04f001a0514751404fa14605bc755403b82fe05dc7554033a11e05fc84a402f80c602b401780db015611e2017c063015a00cc1c3802f004e013a017c157004e02b40198063070e02a4017803b02b2046407f8235009f0be406a403ba40602a403180ad09f600bc0908033070e04e407d80d500760be4084812501c603dc0358b16800b15d40b8814502ee001201dc03b009e3b3c0bf8edc809f05140bb90ea8057004c49840298052023c04540299d8643840b590d88013006c05c8133240602e400d813300c602e40b4801b018204bc099802b0222046c35380271836025c033817300be042400d81330052026c19e80f701c6013c3f6800907e23f8478e81671f8505ce092814100e1019e0b4833d01ee030400d80b9025e04cc0158575023602dc033886d040e493c8304169803602e40998168812f025c4b840a3a31a028c4b84169818202e400d811b025e03d486480f521aa05a475c40c182e6045c02d80c082e702e4097801a8167042c09f4005816600120b8c19f0009032e89080048017002c06540eb81d600120b6c00b1be505960058e8c82c70724002415f80161ea20adc92d0009055e8cc800482ab41fc0024021804200120a9c81f0009053e0058db6828f002c5fe4143801629aa09fd187000904f699480048277461400241358016465a098d1350009046e16e8004822f12840024115893e0012089c64d000904463238004821f18d4002410b8c660012083c00b1665041600589168207002c59f4101801609ea07ac00b05f503ce0058b3081df002c50240ed80162ada074c00b123103860058b3881bb002c53440d38c960012067c65100090326005899a818b002c48040c380162ad2060c3db07b20ca400286d90f4d02fe7fc8c45201902e6002801b05ba002c17d8f5e810f00140438a810b6e2a12053c013125d028600988f080bf002c116405780160282021c01311c1006e00292090036010c855401b8016001402b86bd00be029c00090190932006c05f80ad029a3aa4890913303fa040c83a405f8016006c66e90928087001480c801b015a0534754805709320dbc0c7817b01c208c4605401b800a021c00280a70002017c80c80570932302c73981d72142454411390ab00aa0c7c09581311c2a01247c78f5b1e363f7c0ed80df008633b40da801a814f001480c937b0379024e908804b14da0be444d880680af001436090b90126029c02b8ea8814f0014049913500da0e240568f32812742ac002800b2172059485e81711d52051c850865119ca18d49d6909280af05a48e790a0807348f4002402d8932001200cc4e3239e0cca00ac00500ae03da009c0390032004c4ec8013002a00b430880471442029c4f6404784e20012016c0050172004e00a8013000a498c27580f109d2421a009c0050032021c1388a81150615ec0098005010e2a0432e87fb14a10066002880f0071005600a80050122133c076849f022d005600a81810009005601c8a1b002a29f494f85b717010056407800480273e2c542400b800a0b7c0028087000a03149bb80950186002c06081631791002e00280c326ee025400580af008e1204049801900260cf48e78a6d202e1f247a380150246253c67f8b928027001400c93770016011c016813100263d1a016c0c920290066002809326ee002c0eb8c27181639cc00c882b01ba004c01640c3800a4ddc04a8093011a030406180cf03ae302c176801905123a8c40a907103fa0002067c00526ee023406080c3012a024c80a91cf14da0be480b901902ee39ec408804b1c2a474471940c3800a4ddc023833d019a030c06481311c2a04ac7e58f471e0e0ee47bc40c99cf605bc80c40c3800a4ddc0eb8e730032037402a40c1911e055a029c0cd030d004e00980af0126014c01c4015815e024c00a40a38a6a0982040c6270c520a02034c0cd2401002e00282ef0146139c379806903be2b8c18d800505be) (ReplayFast.packedGroup 5 0x9c00a8ba30502143401b80251155005ea0680f5002e00b400c807b00fa1f5a00cc4e3281a05046fd8071064a03ec795846908c604f446483bf017a454200bc0b709d218a433887d7234a03e407d801e801b00348bf4015805a018a003c00700e635e2003c007000600545219263002e13a45e481150a05005e931819b01e22f2200ac0170006001c00a85b70206001c00b80150b6e00343a840158c2218ac00185bf0032003400a91c322561a3c3dc870304ea096406884150326176401185751f16173200ac4cb01ea005417881510f461a1c022813f0ad1005600a802b09a2239a00cc227000616fc077829320ae1bf437b8783221649a417e8c390a5a030c288918f16c6440200bc5bf0006001c00b80ef0192415c37e8783020e04ec05a80cd281a040200bc0030b7e00344b393450e3a1dfc3a892d102760232006c0030526415c93186f700b2302420a8703032609640689161004607fc61c85cc800f000c0038009954a011c54e4007800616fc00280dd14b6278c45f82750bb215d48838aa8800b011c031802d021604fc048808d1f162a82001cd7900b6009c2e080251af2004400180050aea150c0a18aa70ea2001c0068a84800f1d4455384e3000e00d40cb846101f60272003caa7000e0024115897a80132a448c588fd0e0e2972001cd7900b6150c2e080251af200440018027000a00640048aa70ea200360668016801315d45408087014214340ad81b0800735e4004805b0b8200946bc8011001a009c553875100060cf400bcd7d14b900360028027002d00260088d79001a00942e085c90b9604fc00280290036007470a802f024600247e88f7f1e1e031c126402f9e923f347bd8f0b01be031c0c882528013150c2a5812302fe02fc0048fcf02923df2014ce7f02462a42009c0131265009603785c10ea1007e016819680030a34000401d8252000200dc12f0001004608d8000801b0444000400581a60002001c00101aa034c04280288003003408a80950002003408b801d0196007c0018011005d000e006801f0002047c08b801d02ba01540128005016e106401f8de307f6000c0a74005801a007c09381170036000400e80a500aa047408f8004804b000400f811f09f600340938117003600740528055023a0016013800507e201440bc8024800b000400681170196006c002803102ee3ab42098e20806342bc2098f18804b00e4678811909ce04b200fc00d022e0074016801f00aa02641c4918d026d007e000800d022e0074065815d005a043c09b80a309ce01940be8001001a045c00e80cb021e00b40ae81370146201c19580271c350076000800d0256))) (q (ReplayFast.packedGroup 4 0x2cc066808d031a03a488380c48003002c085813f002a007400580af02020334046800102be35740769369000b004400240018016042c03980010225002e00e801f00060074010808d001500862988106803f00540018101020a134400f8f83020d007e00a8101019a000c0578105011a062200ec00301c201cc00180e1021600840794003804e02bc00f80030c4e00740088f2514b1007e00180af052607ac41b401d803e000c05786271e4a15ec00e80150022294200fc011002a02bc011801f004a189c0018f2511d9009631380af003e14340128029007a0a54370805700ee1bda014c57b14a600a409f80eb0bf2088c044896c8053000c313857b0a1a0334091925d273900960018627015e15ec02d80cd24ba1f5c3374023815e08542bd85710a1a21b400b82a906860d2437b86ff0eb21f5c3c58627000619b42a68025004610c46e340258c2a0a6421a868480471f5c3c580030cda15342a7841100c20794058818a803f02bc001857b0aee10ec00f844901cd007e92e878b0875007600181eb1e8220dc3ec85e90f01006e08a9202803318ac931829322fe415c6048e1900b213a40c9841504b21bdc8b780d100ba006411f870f0b7a167c3428077086a092200cc015099614140484017811a014a00ac011009a005ca0680e31516) (q (ReplayFast.packedGroup 3 0x2bc00880271792003454f4001804e0002002c027000a00440578009000e45fa002c00b0002001400680ae801700440578007001645fc004400b8022002c0578001011a003400a815b002500560018f8b1551004e00a80908013000c004400b802a02bc00086150016029c009801111f2001c02080188027004400a800b014e02bc07e84d10006004c00d8a9d10c61bfc3ac844f08622e8a009c48100c6480c5e4400b8002002c00d80150122000c01580af0022005c006804a8017018c08a8015015e024400580130b6e0662005c001015e00540668091011a06247c58011001a23f2000c015015e040400e800b0002) (ReplayFast.packedGroup 0 0x200140598003004e0014004808100b60554003800e8013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37227 : (runProg 6 (evenMask 217) (s37227,get4 s37227 0) p37227).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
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
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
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
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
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
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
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
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h18 h20 h28 h30 h31 h48 h63 h64 h76 h80 h84 h90 h93 h102 h104 h107 h117 h120 h127 h128
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s37227 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4196,(R (R Z7502 u18 18) u28 28),(R u1 Z3 1)⟩,⟨(R u20 Z980 20),(R (R Z5345 u48 48) u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1977,Z5984,Z1977,Z1977⟩,⟨(R u121 Z2958 121),(R Z6688 u104 104),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4495,(R Z7713 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1210,Z5467,Z1210,Z1210⟩,⟨Z2242,Z6142,Z2242,Z2242⟩,⟨Z3324,(R (R Z6801 u18 18) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z467 76),(R Z4966 u93 93),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1604 u127 127),(R Z5589 u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6322 u80 80),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3570,(R (R Z6937 u31 31) u80 80),Z3570,Z3570⟩⟩,⟨⟨(R Z699 u80 80),(R Z5225 u93 93),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1794,(R (R Z5757 u107 107) u117 117),Z1794,Z1794⟩,⟨(R u20 Z2676 20),Z6492,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3778,(R Z7217 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4278 u90 90) u107 107),(R (R Z7532 u18 18) u31 31),(R u65 Z24 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5377 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),Z6018,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),(R Z6721 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4622 u48 48),(R (R Z7743 u28 28) u104 104),(R u7 Z316 7)⟩,⟨(R u121 Z1277 121),(R (R Z5490 u48 48) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2288 76),Z6184,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3376,(R (R Z6839 u28 28) u31 31),Z3376,Z3376⟩⟩,⟨⟨(R Z545 u107 107),Z4994,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u1 Z1666 1),(R Z5620 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R Z6360 u18 18),Z2560,Z2560⟩,⟨Z3619,(R Z7017 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z748 71),Z5248,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1827,(R (R Z5792 u107 107) u117 117),Z1827,Z1827⟩,⟨Z2722,(R Z6542 u28 28),Z2722,Z2722⟩,⟨Z3825,Z7290,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4374 u93 93),(R (R Z7592 u28 28) u104 104),(R u1 Z42 1)⟩,⟨Z1113,(R (R Z5401 u48 48) u90 90),Z1113,Z1113⟩,⟨(R u121 Z2128 121),Z6052,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z6743 u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4696 u117 117),(R Z7764 u28 28),(R u71 Z333 71)⟩,⟨Z1375,(R (R Z5525 u48 48) u93 93),Z1375,Z1375⟩,⟨Z2342,Z6226,Z2342,Z2342⟩,⟨Z3441,Z6856,Z3441,Z3441⟩⟩,⟨⟨Z599,Z5030,Z599,Z599⟩,⟨Z1715,Z5645,Z1715,Z1715⟩,⟨(R Z2612 u118 118),(R Z6394 u18 18),(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3668,(R (R Z7077 u80 80) u104 104),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z845 65),(R Z5288 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1848,Z5826,Z1848,Z1848⟩,⟨(R u63 Z2836 63),(R Z6586 u31 31),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3866,(R Z7363 u31 31),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4434 u107 107),(R Z7624 u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1158 71),Z5433,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2183,Z6096,Z2183,Z2183⟩,⟨(R u126 Z3198 126),Z6772,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4942 u90 90),(R Z7810 u104 104),(R u1 Z392 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5557 u93 93) u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u126 Z2390 126),Z6268,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3519,Z6881,Z3519,Z3519⟩⟩,⟨⟨(R Z651 u93 93),(R Z5200 u90 90),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1753,Z5681,Z1753,Z1753⟩,⟨Z2652,Z6440,Z2652,Z2652⟩,⟨Z3719,Z7145,Z3719,Z3719⟩⟩,⟨⟨Z917,(R Z5321 u90 90),Z917,Z917⟩,⟨(R Z1893 u38 38),Z5950,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2939 57),(R Z6634 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3923,(R (R (R Z7456 u31 31) u80 80) u104 104),Z3923,Z3923⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4220 u107 107),(R (R Z7513 u18 18) u31 31),(R u1 Z7 1)⟩,⟨(R (R u20 (R Z994 u18 18) 20) u28 28),(R Z5350 u90 90),(R (R u20 (R Z994 u18 18) 20) u28 28),(R (R u20 (R Z994 u18 18) 20) u28 28)⟩,⟨(R u7 Z1987 7),(R Z5992 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2962 121),Z6700,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z268,Z4506,(R Z7725 u104 104),Z268⟩,⟨(R u120 Z1223 120),(R Z5473 u107 107),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2256,Z6158,Z2256,Z2256⟩,⟨Z3333,(R Z6809 u31 31),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z479 76),(R Z4973 u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R Z5594 u117 117),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R Z6332 u80 80) u104 104),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3577,(R (R Z6950 u18 18) u31 31),Z3577,Z3577⟩⟩,⟨⟨Z703,(R Z5230 u93 93),Z703,Z703⟩,⟨(R Z1815 u107 107),Z5766,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u20 Z2686 20),Z6508,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3784,Z7231,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4292 u90 90),(R (R Z7547 u18 18) u104 104),(R u65 Z28 65)⟩,⟨Z1079,(R (R (R Z5383 u48 48) u90 90) u107 107),Z1079,Z1079⟩,⟨(R (R (R Z2054 u38 38) u48 48) u56 56),Z6026,(R (R (R Z2054 u38 38) u48 48) u56 56),(R (R (R Z2054 u38 38) u48 48) u56 56)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6728,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4644,(R Z7748 u28 28),(R u71 Z320 71)⟩,⟨(R (R (R Z1314 u18 18) u28 28) u30 30),(R Z5499 u117 117),(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R (R Z1314 u18 18) u28 28) u30 30)⟩,⟨Z2304,(R Z6196 u28 28),Z2304,Z2304⟩,⟨Z3384,(R (R Z6843 u28 28) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u76 Z580 76),(R Z4998 u117 117),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u65 Z1689 65),Z5626,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2572,(R (R Z6368 u18 18) u31 31),Z2572,Z2572⟩,⟨Z3641,(R Z7048 u104 104),Z3641,Z3641⟩⟩,⟨⟨Z761,Z5253,Z761,Z761⟩,⟨Z1831,(R (R Z5800 u48 48) u107 107),Z1831,Z1831⟩,⟨Z2732,(R (R Z6552 u28 28) u104 104),Z2732,Z2732⟩,⟨Z3837,(R (R Z7298 u31 31) u80 80),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4393 u48 48) u93 93),(R Z7596 u28 28),(R u65 Z64 65)⟩,⟨(R Z1124 u118 118),(R (R Z5408 u90 90) u117 117),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2145,(R Z6064 u28 28),Z2145,Z2145⟩,⟨Z3107,Z6747,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z338 7),(R Z4921 u90 90),(R (R Z7771 u31 31) u104 104),(R u7 Z338 7)⟩,⟨Z1384,(R Z5530 u93 93),Z1384,Z1384⟩,⟨Z2347,(R Z6236 u80 80),Z2347,Z2347⟩,⟨Z3469,Z6862,Z3469,Z3469⟩⟩,⟨⟨Z615,(R Z5037 u48 48),Z615,Z615⟩,⟨Z1732,(R Z5665 u48 48),Z1732,Z1732⟩,⟨Z2623,Z6408,Z2623,Z2623⟩,⟨Z3691,(R Z7088 u18 18),Z3691,Z3691⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5294 u48 48) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1858,(R Z5838 u48 48),Z1858,Z1858⟩,⟨(R u63 Z2842 63),(R Z6594 u31 31),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3875,(R Z7378 u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4450,(R (R Z7643 u28 28) u31 31),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1167 71),Z5438,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2188,Z6106,Z2188,Z2188⟩,⟨(R u126 Z3209 126),(R (R Z6783 u28 28) u80 80),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4948 u90 90) u117 117),(R Z7825 u104 104),(R u65 Z418 65)⟩,⟨(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R Z5562 u93 93) u117 117),(R (R (R Z1471 u30 30) u31 31) u61 61),(R (R (R Z1471 u30 30) u31 31) u61 61)⟩,⟨Z2401,Z6284,Z2401,Z2401⟩,⟨Z3525,(R Z6892 u31 31),Z3525,Z3525⟩⟩,⟨⟨Z656,(R (R Z5204 u90 90) u117 117),Z656,Z656⟩,⟨(R u102 Z1757 102),(R Z5688 u48 48),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2660,(R Z6454 u28 28),Z2660,Z2660⟩,⟨Z3729,Z7154,Z3729,Z3729⟩⟩,⟨⟨(R u20 Z924 20),(R (R Z5327 u90 90) u93 93),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u102 Z1899 102),Z5960,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u57 Z2946 57),Z6644,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4076,(R (R Z7469 u80 80) u104 104),Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4232,(R Z7520 u18 18),(R u1 Z16 1)⟩,⟨Z1032,(R (R Z5356 u48 48) u90 90),Z1032,Z1032⟩,⟨(R u7 Z1995 7),Z6001,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6712,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R Z273 u38 38),Z4570,(R (R Z7735 u28 28) u31 31),(R Z273 u38 38)⟩,⟨Z1235,(R (R Z5477 u107 107) u117 117),Z1235,Z1235⟩,⟨Z2280,Z6166,Z2280,Z2280⟩,⟨Z3351,Z6818,Z3351,Z3351⟩⟩,⟨⟨Z493,Z4983,Z493,Z493⟩,⟨Z1643,(R Z5610 u48 48),Z1643,Z1643⟩,⟨(R u57 Z2516 57),(R Z6342 u80 80),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3593,(R Z6961 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z710 7),Z5237,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1819,(R Z5772 u48 48),Z1819,Z1819⟩,⟨(R u120 Z2697 120),Z6518,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3792,(R Z7254 u28 28),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4308 u90 90),(R Z7561 u18 18),(R u65 Z32 65)⟩,⟨(R (R Z1101 u18 18) u30 30),(R (R Z5390 u48 48) u90 90),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨(R u57 Z2086 57),Z6034,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3034 57),(R Z6733 u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4660 u48 48) u117 117),(R Z7752 u28 28),(R u71 Z325 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5513 u93 93),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R Z2316 u61 61),Z6206,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3390,(R Z6847 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R u76 Z587 76),Z5016,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u65 Z1698 65),(R Z5632 u48 48),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2585 u18 18),(R Z6376 u18 18),(R Z2585 u18 18),(R Z2585 u18 18)⟩,⟨Z3647,(R Z7059 u31 31),Z3647,Z3647⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z5272,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨Z1835,(R Z5809 u107 107),Z1835,Z1835⟩,⟨(R Z2741 u61 61),(R Z6562 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3854,(R Z7323 u31 31),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4400 u93 93),(R Z7602 u31 31),(R u65 Z68 65)⟩,⟨(R Z1128 u118 118),(R Z5421 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2160,Z6076,Z2160,Z2160⟩,⟨(R Z3120 u128 128),Z6757,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u7 Z342 7),Z4925,(R Z7779 u31 31),(R u7 Z342 7)⟩,⟨Z1390,(R Z5545 u93 93),Z1390,Z1390⟩,⟨(R u62 Z2367 62),Z6245,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3473,Z6867,Z3473,Z3473⟩⟩,⟨⟨Z626,(R Z5043 u117 117),Z626,Z626⟩,⟨Z1740,Z5670,Z1740,Z1740⟩,⟨Z2637,(R Z6416 u31 31),Z2637,Z2637⟩,⟨Z3707,(R Z7102 u104 104),Z3707,Z3707⟩⟩,⟨⟨Z897,Z5305,Z897,Z897⟩,⟨(R Z1865 u104 104),(R Z5845 u48 48),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u120 Z2858 120),Z6604,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3879,(R (R Z7407 u18 18) u80 80),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4474,(R Z7689 u28 28),(R u76 Z182 76)⟩,⟨(R u71 Z1174 71),Z5446,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2200,(R Z6114 u18 18),Z2200,Z2200⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z6789 u80 80),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4956,Z7830,(R u65 Z427 65)⟩,⟨(R u126 Z1546 126),(R (R (R Z5568 u48 48) u93 93) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2431,(R (R Z6296 u18 18) u80 80),Z2431,Z2431⟩,⟨Z3531,(R Z6918 u18 18),Z3531,Z3531⟩⟩,⟨⟨Z663,Z5212,Z663,Z663⟩,⟨Z1767,(R Z5694 u117 117),Z1767,Z1767⟩,⟨Z2664,Z6468,Z2664,Z2664⟩,⟨Z3739,(R Z7165 u104 104),Z3739,Z3739⟩⟩,⟨⟨Z958,(R (R (R Z5333 u48 48) u90 90) u93 93),Z958,Z958⟩,⟨(R u102 Z1957 102),Z5968,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2950 121),(R Z6656 u104 104),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4094 u48 48),(R Z7489 u18 18),(R Z4094 u48 48),(R Z4094 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4259 u90 90) u93 93),(R (R (R Z7526 u18 18) u28 28) u104 104),(R u65 Z20 65)⟩,⟨Z1049,(R Z5361 u90 90),Z1049,Z1049⟩,⟨(R u71 Z2018 71),(R Z6010 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6717 u18 18),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4594 u48 48) u107 107),(R (R Z7739 u28 28) u31 31),(R u102 Z292 102)⟩,⟨(R u57 Z1245 57),Z5483,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u76 Z2284 76),(R Z6176 u80 80),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3359,(R Z6824 u104 104),Z3359,Z3359⟩⟩,⟨⟨Z519,(R Z4987 u117 117),Z519,Z519⟩,⟨(R (R Z1657 u80 80) u128 128),Z5615,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R u121 Z2541 121),(R Z6352 u18 18),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,(R Z6994 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z723 7),Z5241,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1823,Z5781,Z1823,Z1823⟩,⟨Z2706,Z6532,Z2706,Z2706⟩,⟨Z3806,(R Z7267 u104 104),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4342 u48 48),(R (R Z7588 u28 28) u31 31),(R u1 Z36 1)⟩,⟨Z1105,(R Z5395 u90 90),Z1105,Z1105⟩,⟨(R u121 Z2115 121),(R Z6044 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6738 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4668 u48 48),(R (R Z7759 u28 28) u104 104),(R u71 Z329 71)⟩,⟨Z1369,(R Z5519 u93 93),Z1369,Z1369⟩,⟨Z2332,(R Z6216 u104 104),Z2332,Z2332⟩,⟨Z3424,(R (R Z6851 u31 31) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5023 u107 107),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u65 Z1704 65),Z5638,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2602,(R (R Z6384 u18 18) u104 104),Z2602,Z2602⟩,⟨Z3658,(R Z7069 u80 80),Z3658,Z3658⟩⟩,⟨⟨(R u1 Z825 1),(R Z5279 u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1839,(R (R Z5819 u48 48) u117 117),Z1839,Z1839⟩,⟨(R u62 Z2781 62),(R Z6574 u31 31),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3861,(R (R Z7353 u28 28) u31 31),Z3861,Z3861⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4407 u93 93) u117 117),(R Z7613 u104 104),Z88⟩,⟨(R u7 Z1139 7),(R Z5425 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,Z6086,Z2171,Z2171⟩,⟨(R u62 Z3188 62),Z6762,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨(R u71 Z363 71),Z4935,(R Z7798 u104 104),(R u71 Z363 71)⟩,⟨(R u76 Z1426 76),(R (R (R Z5552 u48 48) u93 93) u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6256 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3505,(R Z6876 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R Z646 u93 93),(R Z5052 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1746,(R Z5675 u107 107),Z1746,Z1746⟩,⟨Z2646,Z6428,Z2646,Z2646⟩,⟨Z3713,(R Z7130 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R Z913 u84 84),(R Z5317 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1869 u104 104),(R Z5864 u117 117),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z6620,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨Z3883,(R Z7437 u80 80),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4486 u48 48),(R Z7696 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u20 Z1193 20),(R Z5450 u117 117),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2208,(R Z6130 u28 28),Z2208,Z2208⟩,⟨Z3318,(R Z6795 u18 18),Z3318,Z3318⟩⟩,⟨⟨Z436,Z4960,Z436,Z436⟩,⟨(R Z1600 u93 93),(R (R Z5577 u93 93) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2451 u127 127),(R (R Z6310 u28 28) u80 80),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3564,Z6925,Z3564,Z3564⟩⟩,⟨⟨Z685,Z5216,Z685,Z685⟩,⟨Z1788,(R Z5703 u117 117),Z1788,Z1788⟩,⟨Z2669,Z6484,Z2669,Z2669⟩,⟨Z3757,(R (R Z7205 u18 18) u28 28),Z3757,Z3757⟩⟩,⟨⟨(R Z968 u84 84),(R Z5340 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z5976 u18 18),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u121 Z2954 121),(R Z6678 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4108 u117 117),(R (R Z7496 u18 18) u104 104),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4200 u93 93),(R (R Z7503 u18 18) u31 31),(R u1 Z4 1)⟩,⟨(R u20 Z989 20),(R Z5346 u90 90),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u7 Z1981 7),Z5986,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2959 121),Z6690,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4496,Z7714,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u120 Z1212 120),Z5468,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2244,Z6148,Z2244,Z2244⟩,⟨Z3326,(R Z6802 u18 18),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z470 76),(R Z4967 u93 93),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5591 u48 48),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6324 u80 80),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3572,(R Z6939 u80 80),Z3572,Z3572⟩⟩,⟨⟨(R Z700 u80 80),(R Z5227 u93 93),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1797,(R Z5759 u107 107),Z1797,Z1797⟩,⟨Z2680,(R Z6494 u28 28),Z2680,Z2680⟩,⟨Z3780,(R Z7218 u31 31),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4286 u48 48) u90 90),(R (R (R Z7534 u18 18) u31 31) u104 104),(R u65 Z25 65)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5378 u90 90) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R Z2024 u104 104),Z6020,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3021 57),(R Z6722 u31 31),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4624 u48 48),(R Z7744 u28 28),(R u7 Z317 7)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5492 u48 48),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2289 u107 107),Z6188,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3378,(R Z6840 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u76 Z574 76),(R Z4995 u48 48),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u1 Z1672 1),(R (R Z5621 u107 107) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2561,(R (R Z6362 u18 18) u28 28),Z2561,Z2561⟩,⟨Z3620,(R Z7029 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z749 71),(R Z5249 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1828,(R (R Z5796 u48 48) u107 107),Z1828,Z1828⟩,⟨Z2723,(R Z6544 u28 28),Z2723,Z2723⟩,⟨Z3830,(R (R Z7293 u18 18) u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4376 u93 93),(R Z7593 u28 28),(R u1 Z44 1)⟩,⟨Z1114,(R Z5403 u90 90),Z1114,Z1114⟩,⟨(R Z2131 u107 107),Z6054,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6744,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z334,Z4703,(R Z7766 u28 28),Z334⟩,⟨Z1376,(R Z5526 u93 93),Z1376,Z1376⟩,⟨Z2344,Z6228,Z2344,Z2344⟩,⟨Z3443,(R Z6858 u104 104),Z3443,Z3443⟩⟩,⟨⟨Z605,(R Z5032 u117 117),Z605,Z605⟩,⟨Z1720,(R Z5648 u117 117),Z1720,Z1720⟩,⟨Z2613,(R Z6396 u18 18),Z2613,Z2613⟩,⟨Z3670,(R Z7082 u18 18),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z847 65),Z5290,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1852,(R Z5828 u117 117),Z1852,Z1852⟩,⟨Z2837,(R Z6588 u31 31),Z2837,Z2837⟩,⟨Z3868,(R (R Z7365 u31 31) u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4442 u48 48),(R Z7625 u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1161 71),(R Z5434 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2185,Z6098,Z2185,Z2185⟩,⟨(R u126 Z3199 126),Z6773,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4945 u48 48) u90 90),Z7813,(R u1 Z398 1)⟩,⟨Z1464,(R (R Z5559 u48 48) u93 93),Z1464,Z1464⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6272,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3521,(R Z6887 u18 18),Z3521,Z3521⟩⟩,⟨⟨Z652,(R (R Z5201 u48 48) u90 90),Z652,Z652⟩,⟨Z1754,(R Z5683 u117 117),Z1754,Z1754⟩,⟨Z2656,Z6444,Z2656,Z2656⟩,⟨Z3721,(R Z7147 u104 104),Z3721,Z3721⟩⟩,⟨⟨(R u20 Z919 20),(R Z5322 u90 90),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R Z1894 u38 38),Z5954,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2940 57),(R Z6636 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z3947 u48 48),(R (R Z7457 u31 31) u80 80),(R Z3947 u48 48),(R Z3947 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4224,(R Z7515 u18 18),(R u1 Z11 1)⟩,⟨(R (R u20 (R Z996 u18 18) 20) u28 28),(R Z5353 u90 90),(R (R u20 (R Z996 u18 18) 20) u28 28),(R (R u20 (R Z996 u18 18) 20) u28 28)⟩,⟨(R u7 Z1990 7),(R Z5996 u31 31),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2963 121),Z6702,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z269 u38 38),Z4508,Z7728,(R Z269 u38 38)⟩,⟨(R u120 Z1224 120),(R (R Z5474 u48 48) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2264 u12 12) u48 48),Z6160,(R (R Z2264 u12 12) u48 48),(R (R Z2264 u12 12) u48 48)⟩,⟨Z3337,Z6810,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4975 u93 93) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1633,Z5596,Z1633,Z1633⟩,⟨Z2507,(R Z6334 u80 80),Z2507,Z2507⟩,⟨Z3579,(R Z6952 u18 18),Z3579,Z3579⟩⟩,⟨⟨(R Z704 u80 80),(R (R Z5231 u93 93) u117 117),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R Z1816 u107 107),(R Z5768 u48 48),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 Z2693 120),Z6512,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3786,Z7241,Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4294 u90 90),(R Z7548 u18 18),(R u65 Z29 65)⟩,⟨Z1080,(R (R Z5385 u90 90) u107 107),Z1080,Z1080⟩,⟨(R (R Z2055 u48 48) u56 56),Z6028,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6729,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4650 u48 48),(R (R Z7749 u28 28) u104 104),(R u71 Z321 71)⟩,⟨Z1341,Z5501,Z1341,Z1341⟩,⟨Z2308,(R Z6200 u31 31),Z2308,Z2308⟩,⟨Z3385,(R Z6844 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u76 Z581 76),Z5000,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u65 Z1692 65),Z5627,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2581,(R Z6370 u18 18),Z2581,Z2581⟩,⟨Z3642,(R Z7054 u18 18),Z3642,Z3642⟩⟩,⟨⟨Z772,Z5256,Z772,Z772⟩,⟨Z1832,(R Z5802 u107 107),Z1832,Z1832⟩,⟨Z2735,(R Z6554 u28 28),Z2735,Z2735⟩,⟨Z3839,(R Z7300 u80 80),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4395 u48 48) u93 93),(R Z7598 u31 31),(R u65 Z65 65)⟩,⟨(R Z1125 u118 118),(R Z5410 u90 90),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2151,(R Z6068 u31 31),Z2151,Z2151⟩,⟨Z3117,(R Z6750 u18 18),Z3117,Z3117⟩⟩,⟨⟨(R u7 Z339 7),Z4922,(R Z7772 u31 31),(R u7 Z339 7)⟩,⟨Z1386,(R (R Z5542 u93 93) u107 107),Z1386,Z1386⟩,⟨Z2348,(R Z6238 u18 18),Z2348,Z2348⟩,⟨Z3470,(R Z6864 u104 104),Z3470,Z3470⟩⟩,⟨⟨Z618,(R (R Z5038 u48 48) u117 117),Z618,Z618⟩,⟨(R Z1734 u38 38),Z5666,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2632,(R Z6409 u28 28),Z2632,Z2632⟩,⟨Z3692,(R (R Z7090 u18 18) u104 104),Z3692,Z3692⟩⟩,⟨⟨(R u65 Z854 65),(R Z5296 u48 48),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1859,(R (R Z5839 u48 48) u117 117),Z1859,Z1859⟩,⟨(R u63 Z2843 63),(R Z6596 u31 31),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3876,(R (R (R Z7401 u18 18) u28 28) u80 80),Z3876,Z3876⟩⟩⟩,⟨⟨⟨Z141,Z4452,Z7671,Z141⟩,⟨(R u71 Z1169 71),(R Z5439 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,Z6108,Z2194,Z2194⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),(R Z6785 u80 80),(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4950 u90 90),Z7827,(R u65 Z421 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5564 u93 93),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u63 Z2413 63),Z6288,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3527,Z6894,Z3527,Z3527⟩⟩,⟨⟨Z657,(R Z5206 u90 90),Z657,Z657⟩,⟨Z1758,(R (R Z5689 u48 48) u117 117),Z1758,Z1758⟩,⟨Z2661,(R Z6456 u28 28),Z2661,Z2661⟩,⟨Z3733,Z7156,Z3733,Z3733⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z5328 u90 90) u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u102 Z1902 102),Z5962,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u57 Z2947 57),Z6646,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4082,(R Z7470 u80 80),Z4082,Z4082⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4240 u117 117),(R (R (R Z7522 u18 18) u28 28) u31 31),(R u1 Z17 1)⟩,⟨Z1038,(R Z5357 u90 90),Z1038,Z1038⟩,⟨(R u7 Z1996 7),Z6002,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6713,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u102 Z288 102),Z4571,(R (R (R Z7736 u28 28) u31 31) u104 104),(R u102 Z288 102)⟩,⟨(R u57 Z1239 57),(R Z5479 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2281 76),Z6168,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3352,(R Z6819 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z514 u12 12),(R Z4984 u48 48),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1654 u128 128),Z5611,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u57 Z2518 57),(R Z6344 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,Z6964,Z3594,Z3594⟩⟩,⟨⟨(R u7 Z714 7),(R Z5238 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1820,Z5774,Z1820,Z1820⟩,⟨(R u120 Z2698 120),Z6522,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3801,(R Z7258 u31 31),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4315 u93 93),(R Z7562 u18 18),(R u65 Z33 65)⟩,⟨(R (R Z1102 u18 18) u30 30),(R Z5391 u90 90),(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨(R u57 Z2089 57),Z6038,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3046 121),(R Z6734 u18 18),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4665 u48 48),(R Z7753 u28 28),(R u71 Z326 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5514 u48 48) u93 93),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨(R Z2318 u61 61),Z6208,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3413,(R Z6848 u31 31),Z3413,Z3413⟩⟩,⟨⟨(R u76 Z588 76),(R Z5017 u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1700 65),(R Z5633 u48 48),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2586 u18 18),(R Z6378 u18 18),(R Z2586 u18 18),(R Z2586 u18 18)⟩,⟨Z3651,Z7061,Z3651,Z3651⟩⟩,⟨⟨(R (R Z784 u12 12) u48 48),(R Z5273 u117 117),(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,⟨Z1836,(R (R Z5812 u107 107) u117 117),Z1836,Z1836⟩,⟨(R Z2744 u61 61),(R Z6564 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3858,Z7325,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4403 u93 93),(R Z7603 u31 31),(R u65 Z69 65)⟩,⟨Z1129,(R (R Z5422 u93 93) u107 107),Z1129,Z1129⟩,⟨Z2161,Z6080,Z2161,Z2161⟩,⟨Z3121,(R Z6759 u104 104),Z3121,Z3121⟩⟩,⟨⟨(R u7 Z343 7),(R Z4930 u48 48),(R Z7780 u31 31),(R u7 Z343 7)⟩,⟨Z1391,(R (R Z5547 u93 93) u117 117),Z1391,Z1391⟩,⟨(R (R Z2370 u38 38) u48 48),Z6248,(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨Z3475,(R Z6869 u104 104),Z3475,Z3475⟩⟩,⟨⟨Z629,Z5045,Z629,Z629⟩,⟨Z1741,(R Z5672 u107 107),Z1741,Z1741⟩,⟨Z2638,Z6420,Z2638,Z2638⟩,⟨Z3708,Z7121,Z3708,Z3708⟩⟩,⟨⟨Z909,(R Z5308 u117 117),Z909,Z909⟩,⟨(R Z1866 u104 104),(R (R Z5848 u48 48) u117 117),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6610 u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨Z3880,(R (R Z7413 u28 28) u80 80),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4478 u107 107),(R Z7691 u28 28),(R u76 Z185 76)⟩,⟨(R u71 Z1175 71),(R Z5447 u48 48),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2202,(R Z6116 u18 18),Z2202,Z2202⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R Z6791 u80 80),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4957 u107 107),(R Z7843 u104 104),(R u65 Z428 65)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5570 u48 48) u93 93),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6300 u80 80),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3534,Z6919,Z3534,Z3534⟩⟩,⟨⟨Z665,(R Z5213 u107 107),Z665,Z665⟩,⟨Z1770,Z5696,Z1770,Z1770⟩,⟨Z2665,Z6472,Z2665,Z2665⟩,⟨Z3742,(R Z7166 u104 104),Z3742,Z3742⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5334 u90 90) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u102 Z1959 102),(R Z5970 u80 80),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2951 121),Z6664,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R Z4096 u48 48),(R Z7490 u18 18),(R Z4096 u48 48),(R Z4096 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4260 u90 90) u93 93),(R (R Z7527 u18 18) u28 28),(R u65 Z21 65)⟩,⟨Z1050,(R (R Z5373 u90 90) u107 107),Z1050,Z1050⟩,⟨(R u71 Z2019 71),(R Z6012 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6718,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u102 Z293 102),(R (R Z4595 u48 48) u107 107),(R (R Z7740 u28 28) u31 31),(R u102 Z293 102)⟩,⟨(R u57 Z1248 57),Z5486,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2285,(R Z6178 u18 18),Z2285,Z2285⟩,⟨Z3372,(R Z6829 u28 28),Z3372,Z3372⟩⟩,⟨⟨(R u76 Z520 76),Z4989,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5617 u107 107),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u121 Z2542 121),(R Z6354 u18 18),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3614,(R (R Z6996 u28 28) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z742 71),Z5242,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1824,(R Z5784 u117 117),Z1824,Z1824⟩,⟨(R u120 Z2709 120),(R (R Z6534 u28 28) u31 31),(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3811,(R Z7273 u104 104),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4344 u48 48),(R Z7589 u28 28),(R u1 Z37 1)⟩,⟨Z1107,(R (R Z5397 u48 48) u90 90),Z1107,Z1107⟩,⟨(R u121 Z2117 121),(R Z6046 u18 18),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z6740,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z330 71),Z4675,(R (R Z7760 u28 28) u104 104),(R u71 Z330 71)⟩,⟨Z1370,(R Z5522 u93 93),Z1370,Z1370⟩,⟨Z2334,Z6218,Z2334,Z2334⟩,⟨Z3425,(R Z6852 u31 31),Z3425,Z3425⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5024 u107 107),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1706,(R Z5639 u117 117),Z1706,Z1706⟩,⟨(R Z2607 u118 118),(R Z6386 u18 18),(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3661,(R (R Z7072 u28 28) u80 80),Z3661,Z3661⟩⟩,⟨⟨(R u1 Z827 1),(R Z5280 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1842,(R Z5821 u48 48),Z1842,Z1842⟩,⟨(R u62 Z2790 62),(R Z6576 u31 31),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3862,(R Z7354 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4415 u93 93),Z7614,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5426 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2173,Z6090,Z2173,Z2173⟩,⟨(R u62 Z3189 62),(R Z6764 u80 80),(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4937 u90 90),Z7799,(R u71 Z366 71)⟩,⟨Z1427,(R (R Z5553 u93 93) u107 107),Z1427,Z1427⟩,⟨(R u126 Z2384 126),(R Z6260 u31 31),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3509,(R Z6877 u104 104),Z3509,Z3509⟩⟩,⟨⟨Z647,(R Z5193 u90 90),Z647,Z647⟩,⟨(R u102 Z1749 102),(R (R Z5676 u107 107) u117 117),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2647,(R Z6432 u104 104),Z2647,Z2647⟩,⟨Z3715,(R (R Z7132 u28 28) u104 104),Z3715,Z3715⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5318 u90 90) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1870 u104 104),Z5886,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z6622,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨Z3884,(R (R (R Z7444 u28 28) u31 31) u80 80),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4490,(R Z7701 u31 31),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z1194 20),Z5452,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2209,(R Z6132 u28 28),Z2209,Z2209⟩,⟨Z3319,(R (R Z6796 u18 18) u28 28),Z3319,Z3319⟩⟩,⟨⟨Z440,Z4961,Z440,Z440⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5579 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z6312 u28 28) u80 80),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3566,(R (R Z6932 u18 18) u80 80),Z3566,Z3566⟩⟩,⟨⟨Z686,(R Z5218 u117 117),Z686,Z686⟩,⟨Z1790,(R (R Z5754 u48 48) u107 107),Z1790,Z1790⟩,⟨(R u20 Z2670 20),Z6486,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3763,(R Z7208 u18 18),Z3763,Z3763⟩⟩,⟨⟨Z969,(R Z5342 u90 90),Z969,Z969⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z5978,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u121 Z2955 121),(R Z6680 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4114,(R Z7497 u18 18),Z4114,Z4114⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4206,(R Z7510 u18 18),(R u1 Z5 1)⟩,⟨(R (R u20 (R Z991 u18 18) 20) u28 28),(R Z5347 u90 90),(R (R u20 (R Z991 u18 18) 20) u28 28),(R (R u20 (R Z991 u18 18) 20) u28 28)⟩,⟨(R u7 Z1984 7),Z5988,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2960 121),Z6694,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4497 u117 117),Z7716,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u120 Z1217 120),(R Z5469 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2245,(R Z6150 u104 104),Z2245,Z2245⟩,⟨Z3327,(R Z6804 u18 18),Z3327,Z3327⟩⟩,⟨⟨Z473,(R Z4971 u93 93),Z473,Z473⟩,⟨Z1606,Z5592,Z1606,Z1606⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R Z6328 u80 80),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3574,(R Z6947 u18 18),Z3574,Z3574⟩⟩,⟨⟨(R Z701 u80 80),(R (R Z5228 u48 48) u93 93),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1813 u107 107),(R Z5761 u48 48),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u20 Z2681 20),(R Z6500 u31 31),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3782,Z7220,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4288 u48 48) u90 90),(R (R Z7535 u18 18) u31 31),(R u65 Z26 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5380 u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R (R Z2052 u38 38) u48 48),Z6022,(R (R Z2052 u38 38) u48 48),(R (R Z2052 u38 38) u48 48)⟩,⟨(R u57 Z3022 57),Z6723,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4628,(R Z7745 u28 28),(R u71 Z318 71)⟩,⟨(R (R (R Z1310 u18 18) u28 28) u30 30),Z5494,(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z1310 u18 18) u28 28) u30 30)⟩,⟨Z2295,Z6192,Z2295,Z2295⟩,⟨Z3380,(R Z6841 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u76 Z575 76),Z4996,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u1 Z1677 1),(R Z5623 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2563,(R (R Z6364 u18 18) u28 28),Z2563,Z2563⟩,⟨Z3633,Z7032,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z751 71),(R Z5251 u48 48),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1829,(R (R Z5797 u48 48) u107 107),Z1829,Z1829⟩,⟨Z2725,(R Z6548 u28 28),Z2725,Z2725⟩,⟨Z3833,(R Z7294 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4384 u93 93),(R Z7594 u28 28),(R u65 Z62 65)⟩,⟨Z1116,(R (R Z5404 u90 90) u117 117),Z1116,Z1116⟩,⟨Z2136,Z6056,Z2136,Z2136⟩,⟨(R (R Z3097 u28 28) u64 64),Z6745,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4704,(R Z7768 u28 28),(R u7 Z335 7)⟩,⟨Z1377,(R Z5527 u93 93),Z1377,Z1377⟩,⟨Z2345,Z6232,Z2345,Z2345⟩,⟨Z3445,Z6859,Z3445,Z3445⟩⟩,⟨⟨Z606,Z5034,Z606,Z606⟩,⟨Z1726,(R Z5663 u107 107),Z1726,Z1726⟩,⟨Z2619,(R Z6400 u18 18),Z2619,Z2619⟩,⟨Z3689,(R Z7084 u18 18),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z849 65),(R Z5292 u48 48),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1853,Z5830,Z1853,Z1853⟩,⟨(R u63 Z2839 63),(R Z6590 u31 31),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3873,(R Z7366 u31 31),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4446,Z7627,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1163 71),Z5435,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2186,Z6100,Z2186,Z2186⟩,⟨(R u126 Z3205 126),(R Z6774 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4946 u90 90),(R Z7823 u104 104),(R u1 Z402 1)⟩,⟨(R (R (R Z1469 u30 30) u31 31) u61 61),(R Z5560 u93 93),(R (R (R Z1469 u30 30) u31 31) u61 61),(R (R (R Z1469 u30 30) u31 31) u61 61)⟩,⟨(R u126 Z2393 126),(R Z6276 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3522,Z6888,Z3522,Z3522⟩⟩,⟨⟨Z653,(R Z5202 u90 90),Z653,Z653⟩,⟨(R u102 Z1755 102),Z5685,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2657,Z6448,Z2657,Z2657⟩,⟨Z3722,Z7152,Z3722,Z3722⟩⟩,⟨⟨(R u20 Z921 20),(R (R Z5323 u90 90) u117 117),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R Z1895 u38 38),Z5956,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u57 Z2941 57),Z6638,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4056,(R Z7461 u80 80),Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4226 u48 48),(R (R Z7517 u18 18) u104 104),(R u1 Z12 1)⟩,⟨Z1023,(R (R Z5354 u90 90) u107 107),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z5998,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2964 121),Z6704,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R Z270 u38 38),(R Z4554 u107 107),(R (R Z7733 u28 28) u31 31),(R Z270 u38 38)⟩,⟨(R u120 Z1228 120),(R Z5475 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R (R Z2267 u12 12) u48 48),Z6162,(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3339,Z6811,Z3339,Z3339⟩⟩,⟨⟨Z484,(R Z4977 u93 93),Z484,Z484⟩,⟨Z1634,(R Z5608 u107 107),Z1634,Z1634⟩,⟨(R u57 Z2509 57),(R Z6338 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,(R (R Z6954 u18 18) u104 104),Z3589,Z3589⟩⟩,⟨⟨Z705,(R Z5233 u93 93),Z705,Z705⟩,⟨(R Z1817 u107 107),(R Z5769 u48 48),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2694,(R Z6514 u104 104),Z2694,Z2694⟩,⟨Z3787,(R Z7250 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4295 u90 90),(R (R Z7557 u18 18) u104 104),(R u65 Z30 65)⟩,⟨(R (R Z1097 u18 18) u30 30),(R (R (R Z5386 u90 90) u107 107) u117 117),(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨(R (R (R Z2056 u38 38) u48 48) u56 56),Z6030,(R (R (R Z2056 u38 38) u48 48) u56 56),(R (R (R Z2056 u38 38) u48 48) u56 56)⟩,⟨(R u57 Z3032 57),Z6730,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4654 u48 48),(R Z7750 u28 28),(R u71 Z322 71)⟩,⟨Z1355,(R Z5511 u93 93),Z1355,Z1355⟩,⟨Z2310,Z6202,Z2310,Z2310⟩,⟨Z3386,(R Z6845 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z582 76),(R Z5014 u48 48),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u65 Z1694 65),(R Z5628 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2582 u18 18),(R Z6372 u18 18),(R Z2582 u18 18),(R Z2582 u18 18)⟩,⟨Z3644,Z7055,Z3644,Z3644⟩⟩,⟨⟨(R Z779 u12 12),(R Z5270 u48 48),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1833,(R (R Z5803 u107 107) u117 117),Z1833,Z1833⟩,⟨Z2738,(R Z6558 u28 28),Z2738,Z2738⟩,⟨Z3840,(R Z7308 u18 18),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4396 u48 48) u93 93),(R Z7599 u31 31),(R u65 Z66 65)⟩,⟨(R Z1126 u118 118),(R (R Z5413 u90 90) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2157,Z6070,Z2157,Z2157⟩,⟨(R Z3118 u128 128),(R Z6754 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4923 u93 93),(R (R Z7777 u31 31) u104 104),(R u7 Z340 7)⟩,⟨Z1388,(R Z5543 u93 93),Z1388,Z1388⟩,⟨(R u62 Z2354 62),(R Z6240 u18 18),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3471,Z6865,Z3471,Z3471⟩⟩,⟨⟨Z620,(R Z5040 u48 48),Z620,Z620⟩,⟨(R Z1735 u38 38),Z5667,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2634,(R Z6410 u28 28),Z2634,Z2634⟩,⟨Z3694,(R Z7097 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R u65 Z856 65),Z5301,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1860,(R Z5841 u48 48),Z1860,Z1860⟩,⟨(R Z2848 u56 56),(R Z6600 u31 31),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3877,(R (R Z7404 u18 18) u80 80),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4462,Z7683,(R u20 Z160 20)⟩,⟨(R u71 Z1171 71),Z5444,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,(R Z6110 u80 80),Z2196,Z2196⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6786 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4952 u93 93),Z7828,(R u65 Z422 65)⟩,⟨(R u126 Z1541 126),(R (R Z5566 u48 48) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2423 u48 48),Z6292,(R Z2423 u48 48),(R Z2423 u48 48)⟩,⟨Z3528,(R Z6896 u104 104),Z3528,Z3528⟩⟩,⟨⟨Z659,(R Z5208 u93 93),Z659,Z659⟩,⟨Z1762,(R Z5691 u48 48),Z1762,Z1762⟩,⟨Z2662,(R Z6460 u31 31),Z2662,Z2662⟩,⟨Z3735,Z7157,Z3735,Z3735⟩⟩,⟨⟨Z928,(R (R Z5330 u90 90) u93 93),Z928,Z928⟩,⟨(R Z1923 u117 117),Z5964,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6648,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R Z4086 u107 107),(R Z7472 u80 80),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4246,(R (R Z7523 u18 18) u28 28),(R u1 Z18 1)⟩,⟨Z1046,(R Z5358 u90 90),Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z6004,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6715,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u102 Z289 102),(R Z4590 u107 107),(R (R Z7737 u28 28) u31 31),(R u102 Z289 102)⟩,⟨(R u57 Z1242 57),(R Z5481 u48 48),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2282,Z6172,Z2282,Z2282⟩,⟨Z3353,(R Z6820 u31 31),Z3353,Z3353⟩⟩,⟨⟨(R Z515 u12 12),Z4985,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5612,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u57 Z2522 57),(R Z6348 u80 80),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3595,Z6985,Z3595,Z3595⟩⟩,⟨⟨(R u7 Z716 7),Z5239,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1821,(R Z5775 u117 117),Z1821,Z1821⟩,⟨(R u120 Z2703 120),Z6524,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3803,(R Z7261 u31 31),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4322,(R Z7568 u28 28),(R u65 Z34 65)⟩,⟨Z1103,(R Z5392 u90 90),Z1103,Z1103⟩,⟨(R u57 Z2093 57),Z6040,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z3048 121),Z6735,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4666 u48 48),(R (R Z7754 u28 28) u104 104),(R u71 Z327 71)⟩,⟨(R Z1365 u28 28),(R Z5516 u93 93),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2319 u61 61),Z6212,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3415,(R Z6849 u31 31),Z3415,Z3415⟩⟩,⟨⟨(R u76 Z592 76),Z5019,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1701 65),(R (R Z5634 u48 48) u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2589,(R Z6380 u18 18),Z2589,Z2589⟩,⟨Z3653,(R Z7063 u104 104),Z3653,Z3653⟩⟩,⟨⟨Z811,Z5275,Z811,Z811⟩,⟨Z1837,(R Z5817 u48 48),Z1837,Z1837⟩,⟨(R Z2745 u61 61),(R Z6568 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3859,(R Z7333 u28 28),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4404 u93 93),Z7605,(R u65 Z70 65)⟩,⟨(R u7 Z1132 7),(R Z5423 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2162,(R Z6082 u104 104),Z2162,Z2162⟩,⟨(R Z3123 u128 128),Z6760,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4931,(R (R Z7787 u31 31) u104 104),(R u7 Z344 7)⟩,⟨Z1392,(R Z5549 u93 93),Z1392,Z1392⟩,⟨(R u126 Z2377 126),Z6252,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3501,(R Z6874 u104 104),Z3501,Z3501⟩⟩,⟨⟨Z632,(R Z5047 u117 117),Z632,Z632⟩,⟨(R u102 Z1743 102),(R (R Z5673 u48 48) u107 107),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2642,Z6422,Z2642,Z2642⟩,⟨Z3710,(R Z7123 u104 104),Z3710,Z3710⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5313 u90 90) u93 93),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1867 u104 104),Z5855,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u120 Z2911 120),(R Z6612 u104 104),(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨Z3881,(R Z7416 u80 80),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4480 u107 107),(R (R Z7692 u28 28) u104 104),(R Z190 u84 84)⟩,⟨Z1182,Z5448,Z1182,Z1182⟩,⟨Z2204,Z6118,Z2204,Z2204⟩,⟨(R u63 (R (R Z3237 u31 31) u61 61) 63),(R Z6793 u18 18),(R u63 (R (R Z3237 u31 31) u61 61) 63),(R u63 (R (R Z3237 u31 31) u61 61) 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4958,(R Z7844 u104 104),(R u65 Z430 65)⟩,⟨Z1584,(R (R Z5573 u93 93) u117 117),Z1584,Z1584⟩,⟨(R Z2449 u107 107),(R Z6304 u80 80),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3550,(R Z6922 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z670,Z5214,Z670,Z670⟩,⟨Z1773,(R Z5698 u117 117),Z1773,Z1773⟩,⟨Z2666,(R Z6476 u104 104),Z2666,Z2666⟩,⟨Z3754,(R Z7195 u80 80),Z3754,Z3754⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z5336 u90 90) u93 93) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u102 Z1968 102),(R Z5972 u80 80),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u121 Z2952 121),Z6672,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨Z4100,(R (R Z7491 u18 18) u28 28),Z4100,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4266 u90 90),(R (R Z7529 u18 18) u28 28),(R u65 Z22 65)⟩,⟨(R Z1070 u93 93),(R (R Z5375 u48 48) u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u71 Z2021 71),Z6014,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,Z6719,Z3018,Z3018⟩⟩,⟨⟨Z294,(R Z4602 u107 107),(R Z7741 u28 28),Z294⟩,⟨(R u57 Z1250 57),(R Z5488 u48 48),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u76 Z2286 76),(R Z6180 u18 18),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3373,Z6831,Z3373,Z3373⟩⟩,⟨⟨(R u76 Z522 76),Z4992,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1659,(R (R Z5618 u48 48) u107 107),Z1659,Z1659⟩,⟨(R u121 Z2547 121),(R Z6356 u18 18),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,(R (R Z7004 u31 31) u104 104),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z745 71),(R Z5243 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1825,(R (R Z5789 u48 48) u107 107),Z1825,Z1825⟩,⟨(R Z2716 u84 84),(R (R Z6536 u28 28) u31 31),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3823,Z7275,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4352,(R Z7590 u28 28),(R u1 Z39 1)⟩,⟨Z1108,(R (R Z5398 u48 48) u90 90),Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R Z6048 u18 18),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3079,Z6741,Z3079,Z3079⟩⟩,⟨⟨(R u71 Z331 71),(R Z4680 u117 117),(R (R Z7761 u28 28) u104 104),(R u71 Z331 71)⟩,⟨Z1372,(R (R Z5523 u93 93) u107 107),Z1372,Z1372⟩,⟨Z2336,Z6222,Z2336,Z2336⟩,⟨Z3427,(R Z6853 u31 31),Z3427,Z3427⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5027 u107 107),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1712,Z5641,Z1712,Z1712⟩,⟨(R Z2608 u118 118),(R Z6390 u18 18),(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3663,(R (R Z7073 u31 31) u80 80),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z840 65),(R Z5285 u48 48),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1846,Z5823,Z1846,Z1846⟩,⟨(R (R Z2795 u38 38) u56 56),(R Z6580 u31 31),(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3863,(R Z7355 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4416 u93 93),Z7616,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R (R Z5427 u93 93) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2177,Z6092,Z2177,Z2177⟩,⟨(R u62 Z3191 62),(R Z6769 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z387,(R Z4939 u90 90),Z7801,Z387⟩,⟨(R u76 Z1430 76),(R (R Z5554 u93 93) u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u126 Z2386 126),Z6264,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3512,Z6878,Z3512,Z3512⟩⟩,⟨⟨(R Z649 u93 93),(R Z5195 u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u102 Z1750 102),(R Z5678 u107 107),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2649,Z6434,Z2649,Z2649⟩,⟨Z3716,(R Z7134 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R Z915 u90 90),(R Z5319 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1871,(R Z5898 u18 18),Z1871,Z1871⟩,⟨(R (R u120 (R Z2929 u104 104) 120) u128 128),Z6630,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨Z3886,(R (R Z7446 u28 28) u80 80),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4492,Z7705,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z1199 20),(R Z5464 u107 107),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2210,(R Z6136 u31 31),Z2210,Z2210⟩,⟨Z3320,(R (R Z6797 u18 18) u31 31),Z3320,Z3320⟩⟩,⟨⟨Z459,(R Z4962 u117 117),Z459,Z459⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5582 u93 93) u117 117),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z6316 u31 31) u80 80),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3568,(R Z6933 u80 80),Z3568,Z3568⟩⟩,⟨⟨Z695,Z5220,Z695,Z695⟩,⟨Z1791,(R Z5755 u107 107),Z1791,Z1791⟩,⟨Z2674,Z6488,Z2674,Z2674⟩,⟨Z3775,(R (R Z7210 u18 18) u104 104),Z3775,Z3775⟩⟩,⟨⟨(R u20 Z976 20),(R (R Z5343 u90 90) u107 107),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R (R u102 Z1975 102) u118 118),Z5980,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u121 Z2956 121),(R Z6682 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4116,(R Z7499 u18 18),Z4116,Z4116⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4216,(R (R Z7512 u18 18) u28 28),(R u1 Z6 1)⟩,⟨(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R Z5348 u90 90) u117 117),(R (R u20 (R Z992 u18 18) 20) u28 28),(R (R u20 (R Z992 u18 18) 20) u28 28)⟩,⟨(R u7 Z1986 7),(R Z5990 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2961 121),Z6698,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z247,(R Z4498 u117 117),(R Z7723 u104 104),Z247⟩,⟨Z1222,Z5471,Z1222,Z1222⟩,⟨Z2250,Z6154,Z2250,Z2250⟩,⟨Z3328,(R Z6808 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4972 u48 48) u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5593,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R Z6330 u80 80) u104 104),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3575,(R (R Z6949 u18 18) u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z702 u80 80),(R Z5229 u93 93),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1814,Z5762,Z1814,Z1814⟩,⟨(R u20 Z2682 20),Z6506,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3783,Z7224,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4291 u90 90),(R (R Z7541 u18 18) u104 104),(R u65 Z27 65)⟩,⟨Z1076,(R (R Z5382 u90 90) u107 107),Z1076,Z1076⟩,⟨(R (R Z2053 u38 38) u56 56),Z6024,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6726 u104 104),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4636 u117 117),(R Z7746 u28 28),(R u71 Z319 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5495 u117 117),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2299,(R Z6194 u28 28),Z2299,Z2299⟩,⟨Z3382,(R Z6842 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z576 76),Z4997,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u1 Z1678 1),(R Z5625 u48 48),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2566,(R (R Z6366 u18 18) u31 31),Z2566,Z2566⟩,⟨Z3635,Z7046,Z3635,Z3635⟩⟩,⟨⟨(R Z754 u80 80),Z5252,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1830,(R (R (R Z5798 u48 48) u107 107) u117 117),Z1830,Z1830⟩,⟨Z2729,(R (R Z6550 u28 28) u104 104),Z2729,Z2729⟩,⟨Z3835,(R (R Z7297 u28 28) u80 80),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4392 u93 93),(R Z7595 u28 28),(R u65 Z63 65)⟩,⟨Z1119,(R Z5406 u90 90),Z1119,Z1119⟩,⟨Z2143,(R Z6062 u28 28),Z2143,Z2143⟩,⟨Z3106,Z6746,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z336 7),(R Z4716 u117 117),(R Z7769 u31 31),(R u7 Z336 7)⟩,⟨Z1379,(R (R Z5528 u93 93) u117 117),Z1379,Z1379⟩,⟨Z2346,(R Z6234 u80 80),Z2346,Z2346⟩,⟨Z3446,Z6861,Z3446,Z3446⟩⟩,⟨⟨Z609,(R Z5036 u48 48),Z609,Z609⟩,⟨Z1727,Z5664,Z1727,Z1727⟩,⟨Z2620,Z6404,Z2620,Z2620⟩,⟨Z3690,(R (R Z7085 u18 18) u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u65 Z851 65),(R Z5293 u48 48),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1854,(R Z5833 u117 117),Z1854,Z1854⟩,⟨(R u63 Z2840 63),(R Z6592 u31 31),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3874,Z7370,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4448,(R Z7633 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5436 u48 48),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2187,Z6102,Z2187,Z2187⟩,⟨(R u126 Z3206 126),(R (R Z6779 u18 18) u80 80),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4947 u90 90),(R Z7824 u104 104),(R u65 Z415 65)⟩,⟨(R (R (R Z1470 u30 30) u31 31) u61 61),(R Z5561 u93 93),(R (R (R Z1470 u30 30) u31 31) u61 61),(R (R (R Z1470 u30 30) u31 31) u61 61)⟩,⟨(R u126 (R u102 Z2394 102) 126),Z6280,(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨Z3524,(R Z6891 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z654,(R Z5203 u90 90),Z654,Z654⟩,⟨(R u102 Z1756 102),(R Z5687 u48 48),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2658,Z6452,Z2658,Z2658⟩,⟨Z3725,(R Z7153 u104 104),Z3725,Z3725⟩⟩,⟨⟨(R u20 Z922 20),(R Z5325 u90 90),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1897,Z5958,Z1897,Z1897⟩,⟨(R u57 Z2945 57),Z6642,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4068 u93 93),(R (R Z7463 u80 80) u104 104),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4228 u48 48),(R Z7518 u18 18),(R u1 Z14 1)⟩,⟨Z1027,(R Z5355 u90 90),Z1027,Z1027⟩,⟨(R u7 Z1993 7),Z6000,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6708,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R Z271 u38 38),(R Z4562 u48 48),(R (R Z7734 u28 28) u31 31),(R Z271 u38 38)⟩,⟨(R Z1229 u84 84),(R Z5476 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2279,Z6164,Z2279,Z2279⟩,⟨Z3341,(R Z6813 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R Z491 u90 90),(R Z4982 u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1637,Z5609,Z1637,Z1637⟩,⟨(R u57 Z2512 57),(R Z6340 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,(R Z6955 u18 18),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z707 7),Z5235,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1818,(R (R Z5770 u48 48) u117 117),Z1818,Z1818⟩,⟨Z2695,(R Z6516 u104 104),Z2695,Z2695⟩,⟨Z3789,(R (R Z7252 u28 28) u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4307 u90 90),(R (R Z7559 u18 18) u104 104),(R u65 Z31 65)⟩,⟨(R (R Z1098 u18 18) u30 30),(R (R Z5388 u90 90) u107 107),(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨Z2083,Z6032,Z2083,Z2083⟩,⟨(R u57 Z3033 57),Z6731,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4655 u48 48),(R Z7751 u28 28),(R u71 Z324 71)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z5512 u93 93) u107 107),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2313,Z6204,Z2313,Z2313⟩,⟨Z3388,(R Z6846 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u76 Z586 76),Z5015,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u65 Z1695 65),Z5630,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2584 u18 18),(R Z6374 u18 18),(R Z2584 u18 18),(R Z2584 u18 18)⟩,⟨Z3645,(R Z7058 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z5271,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,⟨Z1834,(R Z5805 u107 107),Z1834,Z1834⟩,⟨(R Z2740 u61 61),(R Z6560 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3841,(R Z7322 u28 28),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4399 u93 93),(R Z7601 u31 31),(R u65 Z67 65)⟩,⟨(R Z1127 u118 118),(R Z5419 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2159,Z6074,Z2159,Z2159⟩,⟨(R Z3119 u128 128),Z6756,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u7 Z341 7),Z4924,(R Z7778 u31 31),(R u7 Z341 7)⟩,⟨Z1389,(R (R Z5544 u48 48) u93 93),Z1389,Z1389⟩,⟨(R u62 Z2358 62),Z6244,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3472,Z6866,Z3472,Z3472⟩⟩,⟨⟨Z621,Z5042,Z621,Z621⟩,⟨(R u102 Z1739 102),(R Z5668 u117 117),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2635,(R Z6412 u28 28),Z2635,Z2635⟩,⟨Z3696,Z7100,Z3696,Z3696⟩⟩,⟨⟨Z859,(R Z5303 u117 117),Z859,Z859⟩,⟨Z1864,(R (R Z5843 u48 48) u117 117),Z1864,Z1864⟩,⟨(R u120 Z2857 120),Z6602,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z3878,(R (R (R Z7406 u18 18) u80 80) u104 104),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4464,(R (R Z7688 u28 28) u31 31),(R Z163 u12 12)⟩,⟨(R u71 Z1172 71),(R Z5445 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,(R Z6112 u80 80),Z2198,Z2198⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z6788 u80 80) u104 104),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),Z4954,Z7829,(R u65 Z424 65)⟩,⟨(R u126 Z1542 126),(R (R Z5567 u48 48) u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2429,(R (R Z6294 u18 18) u80 80),Z2429,Z2429⟩,⟨Z3530,Z6910,Z3530,Z3530⟩⟩,⟨⟨Z661,Z5210,Z661,Z661⟩,⟨Z1765,Z5693,Z1765,Z1765⟩,⟨Z2663,Z6464,Z2663,Z2663⟩,⟨Z3737,(R Z7163 u104 104),Z3737,Z3737⟩⟩,⟨⟨Z943,(R (R Z5332 u90 90) u93 93),Z943,Z943⟩,⟨(R u102 Z1955 102),Z5966,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u121 Z2949 121),Z6652,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z4090,(R (R Z7481 u80 80) u104 104),Z4090,Z4090⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4248,(R (R Z7524 u18 18) u28 28),(R u65 Z19 65)⟩,⟨Z1047,(R (R Z5359 u90 90) u117 117),Z1047,Z1047⟩,⟨(R u71 Z2016 71),Z6008,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6716 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u102 Z291 102),(R Z4592 u107 107),(R (R Z7738 u28 28) u31 31),(R u102 Z291 102)⟩,⟨(R u57 Z1244 57),Z5482,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u76 Z2283 76),(R Z6174 u80 80),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3355,Z6821,Z3355,Z3355⟩⟩,⟨⟨(R Z518 u12 12),Z4986,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5613 u117 117),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R u121 Z2535 121),(R Z6350 u18 18),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3596,(R (R Z6992 u28 28) u31 31),Z3596,Z3596⟩⟩,⟨⟨(R u7 Z720 7),(R Z5240 u48 48),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1822,Z5777,Z1822,Z1822⟩,⟨(R u120 Z2704 120),Z6528,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3805,(R Z7262 u31 31),Z3805,Z3805⟩⟩⟩,⟨⟨⟨Z35,(R Z4334 u107 107),(R Z7578 u28 28),Z35⟩,⟨Z1104,(R (R Z5393 u90 90) u117 117),Z1104,Z1104⟩,⟨(R u57 Z2095 57),(R Z6042 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3059 121),Z6737,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4667 u48 48),(R Z7758 u28 28),(R u71 Z328 71)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z5517 u93 93) u117 117),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2325,(R Z6214 u104 104),Z2325,Z2325⟩,⟨Z3422,(R Z6850 u31 31),Z3422,Z3422⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5022 u48 48) u107 107),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u65 Z1703 65),(R Z5636 u48 48),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2596,(R (R Z6382 u18 18) u104 104),Z2596,Z2596⟩,⟨Z3656,(R (R Z7068 u18 18) u80 80),Z3656,Z3656⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5278 u48 48) u107 107),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1838,(R Z5818 u48 48),Z1838,Z1838⟩,⟨(R u62 Z2777 62),(R Z6572 u31 31),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3860,Z7346,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4406 u93 93) u117 117),(R Z7607 u104 104),(R u65 Z71 65)⟩,⟨(R u7 Z1135 7),(R (R Z5424 u48 48) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2164,(R Z6084 u104 104),Z2164,Z2164⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6761,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4933 u117 117),(R Z7791 u31 31),(R u71 Z361 71)⟩,⟨Z1393,(R (R Z5551 u93 93) u107 107),Z1393,Z1393⟩,⟨(R u126 Z2380 126),(R Z6254 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3503,(R Z6875 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z638,Z5049,Z638,Z638⟩,⟨(R u102 Z1744 102),(R Z5674 u107 107),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2645,Z6424,Z2645,Z2645⟩,⟨Z3712,(R Z7129 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5315 u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1868,(R Z5858 u117 117),Z1868,Z1868⟩,⟨(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),Z6614,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨Z3882,(R (R Z7418 u80 80) u104 104),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4484,(R Z7695 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u20 Z1187 20),Z5449,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2207,Z6124,Z2207,Z2207⟩,⟨Z3317,(R Z6794 u18 18),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z431 65),(R Z4959 u48 48),Z7849,(R u65 Z431 65)⟩,⟨Z1585,(R Z5575 u93 93),Z1585,Z1585⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6308 u80 80),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3563,(R Z6923 u31 31),Z3563,Z3563⟩⟩,⟨⟨Z683,(R Z5215 u48 48),Z683,Z683⟩,⟨Z1787,Z5700,Z1787,Z1787⟩,⟨Z2668,Z6478,Z2668,Z2668⟩,⟨Z3756,(R Z7202 u18 18),Z3756,Z3756⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z5338 u90 90) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),(R Z5974 u18 18),(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R u121 Z2953 121),(R Z6674 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4102,(R Z7494 u18 18),Z4102,Z4102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4268 u90 90),(R (R Z7530 u18 18) u28 28),(R u65 Z23 65)⟩,⟨(R Z1072 u117 117),(R Z5376 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2022 71),Z6016,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6720,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4603 u107 107),(R Z7742 u28 28),(R u7 Z315 7)⟩,⟨(R u121 Z1276 121),(R Z5489 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2287 76),Z6182,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3375,(R Z6834 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u76 Z525 76),(R Z4993 u107 107),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u1 Z1663 1),(R Z5619 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),(R Z6358 u18 18),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,(R Z7011 u104 104),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z746 71),Z5245,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1826,(R Z5791 u107 107),Z1826,Z1826⟩,⟨Z2720,(R Z6538 u28 28),Z2720,Z2720⟩,⟨Z3824,(R Z7285 u104 104),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4364,(R Z7591 u28 28),(R u1 Z40 1)⟩,⟨Z1110,(R (R (R Z5399 u48 48) u90 90) u117 117),Z1110,Z1110⟩,⟨(R u121 Z2126 121),Z6050,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3092 u64 64),Z6742,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4688,(R Z7763 u28 28),(R u71 Z332 71)⟩,⟨Z1373,(R Z5524 u93 93),Z1373,Z1373⟩,⟨Z2339,Z6224,Z2339,Z2339⟩,⟨Z3430,(R Z6855 u31 31),Z3430,Z3430⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5029 u48 48),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1714,(R Z5643 u117 117),Z1714,Z1714⟩,⟨(R Z2611 u118 118),(R Z6392 u18 18),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3666,(R Z7075 u80 80),Z3666,Z3666⟩⟩,⟨⟨(R u65 Z843 65),Z5286,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1847,(R Z5824 u117 117),Z1847,Z1847⟩,⟨Z2825,(R (R Z6584 u31 31) u104 104),Z2825,Z2825⟩,⟨Z3864,(R (R Z7357 u28 28) u104 104),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4422,(R Z7623 u104 104),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5429 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2180,Z6094,Z2180,Z2180⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z6771,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4940 u90 90),(R Z7808 u104 104),(R u1 Z389 1)⟩,⟨(R u76 Z1439 76),(R (R (R Z5555 u93 93) u107 107) u117 117),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6266,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨Z3517,Z6879,Z3517,Z3517⟩⟩,⟨⟨(R Z650 u93 93),(R Z5196 u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1752,(R Z5680 u48 48),Z1752,Z1752⟩,⟨Z2651,Z6438,Z2651,Z2651⟩,⟨Z3718,(R (R Z7140 u31 31) u104 104),Z3718,Z3718⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5320 u48 48) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1885,(R Z5918 u31 31),Z1885,Z1885⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z6632,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨Z3899,(R (R (R Z7448 u28 28) u80 80) u104 104),Z3899,Z3899⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4494,(R Z7707 u104 104),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1206 u56 56),(R Z5466 u48 48),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2213,Z6138,Z2213,Z2213⟩,⟨Z3321,(R Z6799 u18 18),Z3321,Z3321⟩⟩,⟨⟨(R Z462 u12 12),Z4964,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5588,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2481,(R Z6318 u80 80),Z2481,Z2481⟩,⟨Z3569,(R (R Z6936 u28 28) u80 80),Z3569,Z3569⟩⟩,⟨⟨Z696,(R Z5223 u93 93),Z696,Z696⟩,⟨Z1792,(R Z5756 u107 107),Z1792,Z1792⟩,⟨(R u20 Z2675 20),Z6490,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3776,(R Z7211 u18 18),Z3776,Z3776⟩⟩,⟨⟨(R u20 Z977 20),(R Z5344 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z5982,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u121 Z2957 121),(R Z6684 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4192 u90 90),(R Z7501 u18 18),(R Z4192 u90 90),(R Z4192 u90 90)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37227 ok37227)
