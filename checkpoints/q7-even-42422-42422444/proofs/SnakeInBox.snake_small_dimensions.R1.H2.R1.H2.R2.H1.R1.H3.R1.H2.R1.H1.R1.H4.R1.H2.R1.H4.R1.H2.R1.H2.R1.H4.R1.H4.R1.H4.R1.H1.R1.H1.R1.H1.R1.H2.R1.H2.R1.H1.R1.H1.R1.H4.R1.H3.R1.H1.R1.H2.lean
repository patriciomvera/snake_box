import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s20059 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 116555346772020) (lf 548869) (lf 548869)) (node (lf 1466419) (lf 1130525565817438282) (lf 1466419) (lf 1466419)) (lf 9224371956933029675210) (lf 3244369)) (node (node (lf 81000834017446539126980612) (lf 900825485301841984) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 106115691405487) (lf 8781695104366632828964) (lf 106115691405487) (lf 106115691405487)) (lf 860263) (lf 3506559)) (node (node (lf 50031738740763) (lf 137998105485324) (lf 50031738740763) (lf 50031738740763)) (lf 57729259986953) (lf 1728691) (lf 123154631262304)) (node (node (lf 55528894341157) (lf 1130511268944838682) (lf 55528894341157) (lf 55528894341157)) (lf 16040714443) (lf 3416479) (lf 1008892085149630492))) (node (node (node (lf 1597579) (lf 8043618185729653817398) (lf 1597579) (lf 1597579)) (node (lf 34638307581975) (lf 828753600028393480) (lf 34638307581975) (lf 34638307581975)) (lf 15101321435) (lf 3490145)) (node (node (lf 1433735) (lf 1116998268758032448) (lf 1433735) (lf 1433735)) (node (lf 141300197744825) (lf 936856480001867844) (lf 141300197744825) (lf 141300197744825)) (lf 61030076801099) (lf 9060565016)) (node (node (lf 156132597465100) (lf 1130507969201946632) (lf 156132597465100) (lf 156132597465100)) (lf 127556839309448) (lf 16712130791) (lf 1008900880973791256)) (node (node (lf 7046733833) (lf 1130496976098770982) (lf 7046733833) (lf 7046733833)) (lf 123159329751240) (lf 3277079) (lf 7822284272944942678060))) (node (node (node (lf 11074117765) (lf 9150539923744552026166) (lf 11074117765) (lf 11074117765)) (node (lf 9076653868811560468630) (lf 74772696842248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15101305041) (lf 3285391)) (node (node (lf 12013707411) (lf 981896876067078220) (lf 12013707411) (lf 12013707411)) (lf 15235375299) (lf 16040902862) (lf 119855827861556)) (node (node (lf 10671579287) (lf 137998105100300) (lf 10671579287) (lf 10671579287)) (lf 981896882577490058) (lf 1153058410180968632) (lf 105560230330392)) (node (node (lf 24741897609229) (lf 138000118513706) (lf 24741897609229) (lf 24741897609229)) (lf 12544308436063486623764) (lf 3375413) (lf 1008900881242652716))) (node (node (node (lf 79791760533807327459983364) (lf 8043681238323460374586) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 9224227824150619963546) (lf 1071938082557329428) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 61029808136231) (lf 3506553)) (node (node (lf 1237015) (lf 1117009263874359380) (lf 1237015) (lf 1237015)) (lf 954875284410613892) (lf 679987) (lf 981886982408585274)) (node (node (lf 2886000675) (lf 1130534358286712852) (lf 2886000675) (lf 2886000675)) (lf 8707854107422429315212) (lf 1810621) (lf 7114358808)) (node (node (lf 7449600047) (lf 138001460543550) (lf 7449600047) (lf 7449600047)) (lf 66526963769429) (lf 3473729) (lf 900825483422728244)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117012562409111604) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12550856883) (lf 1130534362313244752) (lf 12550856883) (lf 12550856883)) (lf 15101305051) (lf 3490133)) (node (node (lf 112711552966797) (lf 918839883811356736) (lf 112711552966797) (lf 112711552966797)) (node (lf 864796144299327646) (lf 1044936280029069354) (lf 864796144299327646) (lf 864796144299327646)) (lf 860261) (lf 9060122648)) (node (node (lf 85232590957989897410068490) (lf 138002266234954) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 48933166948361) (lf 958565) (lf 136348502524004)) (node (node (lf 94569074278532) (lf 137999044771866) (lf 94569074278532) (lf 94569074278532)) (lf 5436465225) (lf 3383707) (lf 864785690750517292))) (node (node (node (lf 7158066364012550996100) (lf 8043645207327418089526) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11437512780695877238806) (lf 765686709349597192) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 14967070927) (lf 3391845)) (node (node (lf 1695919) (lf 9150539933640156676168) (lf 1695919) (lf 1695919)) (node (lf 1581245) (lf 8560226106682844512324) (lf 1581245) (lf 1581245)) (lf 1630363545429098538) (lf 85771235524636)) (node (node (lf 10537312397) (lf 1130517864806744072) (lf 10537312397) (lf 10537312397)) (lf 58829979623499) (lf 16577781943) (lf 119852807651352)) (node (node (lf 90067113590792198824411146) (lf 1130514568285077542) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 5704933395) (lf 3522845) (lf 8265042159511796252716))) (node (node (node (lf 13221798021) (lf 1008906378800791606) (lf 13221798021) (lf 13221798021)) (node (lf 136352328261814) (lf 1044909887320686600) (lf 136352328261814) (lf 136352328261814)) (lf 6913040483) (lf 3457393)) (node (node (lf 1220629) (lf 112157300392012) (lf 1220629) (lf 1220629)) (lf 55531042054213) (lf 131407076245678) (lf 7113965575)) (node (node (lf 14966579351) (lf 1130534357749841932) (lf 14966579351) (lf 14966579351)) (lf 44535388921869) (lf 2105595) (lf 109958276907032)) (node (node (lf 11611234469) (lf 138001461477438) (lf 11611234469) (lf 11611234469)) (lf 1098999269653364932) (lf 3522869) (lf 1116987273641754668))) (node (node (node (lf 13422895238) (lf 8486421110491804434490) (lf 13422895238) (lf 13422895238)) (node (lf 12685107357) (lf 936849887629803542) (lf 12685107357) (lf 12685107357)) (lf 1108016365787996386) (lf 3375485)) (node (node (lf 10671546515) (lf 1117012562409193562) (lf 10671546515) (lf 10671546515)) (lf 12027736546106405347334) (lf 2007267) (lf 102263910383674)) (node (node (lf 12013838499) (lf 138001058545686) (lf 12013838499) (lf 12013838499)) (lf 5436465223) (lf 7449862207) (lf 774704901304713244)) (node (node (lf 1958063) (lf 1130534361105285182) (lf 1958063) (lf 1958063)) (lf 66526963769417) (lf 3195205) (lf 105560230330420)))) (node (node (node (node (lf 1335429) (lf 126450683117620) (lf 1335429) (lf 1335429)) (node (lf 12550824083) (lf 6051198663690790535176) (lf 12550824083) (lf 12550824083)) (lf 15101305045) (lf 3440987)) (node (node (lf 918828892453707914) (lf 954868681233039424) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1581121) (lf 909834889216999492) (lf 1581121) (lf 1581121)) (lf 991337) (lf 109960223064088)) (node (node (lf 6862900449933387776138) (lf 1130480481410842632) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 57729796874249) (lf 2007253) (lf 1117019160754192486)) (node (node (lf 88859811120685952352403462) (lf 1103489671851704356) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 5436416017) (lf 3293453) (lf 94565113954348))) (node (node (node (lf 4630585349) (lf 900819987743703094) (lf 4630585349) (lf 4630585349)) (node (lf 101717107859607) (lf 101164197281800) (lf 101717107859607) (lf 101717107859607)) (lf 1585320401457315920) (lf 3539301)) (node (node (lf 5435957257) (lf 9150593976835685220424) (lf 5435957257) (lf 5435957257)) (node (lf 1597507) (lf 999913472794493008) (lf 1597507) (lf 1597507)) (lf 15906472108) (lf 1008900883591462956)) (node (node (lf 6375596059) (lf 1130534357481406472) (lf 6375596059) (lf 6375596059)) (lf 99740291233317385855918090) (lf 1693419988264583272) (lf 136347495333912)) (node (node (lf 102816082665643) (lf 1130534359494672422) (lf 102816082665643) (lf 102816082665643)) (lf 14295916691) (lf 3408169) (lf 9150503889449974857772))) (node (node (node (lf 581639) (lf 100062672486454) (lf 581639) (lf 581639)) (node (lf 34638576050203) (lf 6124994653782087483412) (lf 34638576050203) (lf 34638576050203)) (lf 15504007331) (lf 3391859)) (node (node (lf 46732801187861) (lf 981901274113589332) (lf 46732801187861) (lf 46732801187861)) (lf 117111478853827) (lf 24696914000) (lf 136348770959412)) (node (node (lf 15101075613) (lf 1130494775867523092) (lf 15101075613) (lf 15101075613)) (lf 114912724082829) (lf 2105589) (lf 116554944118808)) (node (node (lf 15906218149) (lf 138002266783818) (lf 15906218149) (lf 15906218149)) (lf 1098999269653250196) (lf 3522871) (lf 1008906378532012084))) (node (node (node (lf 1155211) (lf 8486484160886587736122) (lf 1155211) (lf 1155211)) (node (lf 1564735) (lf 882806692369694746) (lf 1564735) (lf 1564735)) (lf 1108016365787996326) (lf 3473789)) (node (node (lf 13745439023113) (lf 1035951066443448416) (lf 13745439023113) (lf 13745439023113)) (lf 48933166964805) (lf 2023651) (lf 1117002668079775816)) (node (node (lf 15235080355) (lf 1130525562327777302) (lf 15235080355) (lf 15235080355)) (lf 7449731147) (lf 210014103650366) (lf 85769020932124)) (node (node (lf 12819226791) (lf 1130534361507938372) (lf 12819226791) (lf 12819226791)) (lf 1794139) (lf 3260743) (lf 109958276907060)))) (node (node (node (node (lf 1335431) (lf 1117019159478976564) (lf 1335431) (lf 1335431)) (node (lf 11363716796102272647188) (lf 6124994647185017716744) (lf 11363716796102272647188) (lf 11363716796102272647188)) (lf 14832803997) (lf 3375457)) (node (node (lf 1302667) (lf 1008911876358930496) (lf 1302667) (lf 1302667)) (node (lf 2621505) (lf 1044946176573243466) (lf 2621505) (lf 2621505)) (lf 16644907238) (lf 119855827861528)) (node (node (lf 8043618172539877081226) (lf 1130494775062216712) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 128107132035209) (lf 8121147447) (lf 85769020735512)) (node (node (lf 1035927981531652230) (lf 1103496268921569316) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 123709085573321) (lf 3244303) (lf 819749697295401004))) (node (node (node (lf 10000343173) (lf 8043735279319965663286) (lf 10000343173) (lf 10000343173)) (node (lf 9076653869361651925158) (lf 7674728314962298044424) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 123710025212113) (lf 3391851)) (node (node (lf 3422773267) (lf 9150620998433449492552) (lf 3422773267) (lf 3422773267)) (node (lf 13624713411) (lf 1071984262045827160) (lf 13624713411) (lf 13624713411)) (lf 909415) (lf 100064618266676)) (node (node (lf 1302683) (lf 1130494775330652172) (lf 1302683) (lf 1302683)) (lf 981897982156300482) (lf 1153058410315284712) (lf 1116992771199516696)) (node (node (lf 837765199746654346) (lf 1130511270018580522) (lf 837765199746654346) (lf 837765199746654346)) (lf 48933972369429) (lf 3375405) (lf 9150539918246993887276))) (node (node (node (lf 1122313) (lf 8043645209526441345082) (lf 1122313) (lf 1122313)) (node (lf 105015911211163) (lf 747678907909849108) (lf 105015911211163) (lf 105015911211163)) (lf 13134604253569890156580) (lf 3408249)) (node (node (lf 954848892909928580) (lf 1035944469373681748) (lf 954848892909928580) (lf 954848892909928580)) (lf 117111478853765) (lf 974931) (lf 1035927978913873974)) (node (node (lf 15033958558) (lf 1130507970007253012) (lf 15033958558) (lf 15033958558)) (lf 114912724033677) (lf 2007261) (lf 119853881704472)) (node (node (lf 4228243499) (lf 138003608961118) (lf 4228243499) (lf 4228243499)) (lf 16510501014) (lf 3350935) (lf 102261292744756))) (node (node (node (lf 1155085) (lf 1116994970223149114) (lf 1155085) (lf 1155085)) (node (lf 4362592287) (lf 909828290805055524) (lf 4362592287) (lf 4362592287)) (lf 66527500755045) (lf 3383707)) (node (node (lf 1269787) (lf 1117015860944126048) (lf 1269787) (lf 1269787)) (lf 57729796874311) (lf 2056403) (lf 1035947770123173978)) (node (node (lf 1351717) (lf 1130496975293464602) (lf 1351717) (lf 1351717)) (lf 14027448523) (lf 141303889002688) (lf 9150485866255372320796)) (node (node (lf 12886327468) (lf 138003608223814) (lf 12886327468) (lf 12886327468)) (lf 1558297154224275482) (lf 3195211) (lf 1117004865827602484))))) (node (node (node (node (node (lf 286739) (lf 1117009263874179124) (lf 286739) (lf 286739)) (node (lf 3691421747) (lf 1130534361910591562) (lf 3691421747) (lf 3691421747)) (lf 9224371956933029675162) (lf 3375445)) (node (node (lf 95118293049477) (lf 8486403099391829803072) (lf 95118293049477) (lf 95118293049477)) (node (lf 106115691405471) (lf 855785095410728998) (lf 106115691405471) (lf 106115691405471)) (lf 8121032807) (lf 3539327)) (node (node (lf 85231410240267290920763402) (lf 137999045009434) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 48933703852101) (lf 9224480056518695862450) (lf 1117015861950873696)) (node (node (lf 11544076450) (lf 137999044624410) (lf 11544076450) (lf 11544076450)) (lf 16040845519) (lf 3482023) (lf 1116978477548732444))) (node (node (node (lf 1335443) (lf 837769593363054646) (lf 1335443) (lf 1335443)) (node (lf 65425170161703) (lf 7010510420318724866056) (lf 65425170161703) (lf 65425170161703)) (lf 123710025195727) (lf 3514795)) (node (node (lf 1695879) (lf 918844281857867848) (lf 1695879) (lf 1695879)) (node (lf 1581247) (lf 107758045675588) (lf 1581247) (lf 1581247)) (lf 61030076604459) (lf 9329000472)) (node (node (lf 10537361557) (lf 1130511267736879112) (lf 10537361557) (lf 10537361557)) (lf 127557309112456) (lf 2040055) (lf 94565113888792)) (node (node (lf 162734700527624) (lf 138001058676774) (lf 162734700527624) (lf 162734700527624)) (lf 123159329734856) (lf 3195163) (lf 8043645201829859950636))) (node (node (node (lf 13221601413) (lf 981884781036519478) (lf 13221601413) (lf 13221601413)) (node (lf 136902151184567) (lf 1044909887320539144) (lf 136902151184567) (lf 136902151184567)) (lf 17248821457) (lf 3375473)) (node (node (lf 14161191059) (lf 9150566957436944203852) (lf 14161191059) (lf 14161191059)) (lf 1613893) (lf 16040902830) (lf 123154362794036)) (node (node (lf 12819095707) (lf 1130514566540247052) (lf 12819095707) (lf 12819095707)) (lf 981897982089117834) (lf 2056411) (lf 918844280247222296)) (node (node (lf 164929764409380) (lf 1130525563669954602) (lf 164929764409380) (lf 164929764409380)) (lf 12544308434414017740820) (lf 3391797) (lf 1008900881645305900))) (node (node (node (lf 9195012228) (lf 900822186766958650) (lf 9195012228) (lf 9195012228)) (node (lf 9224218816401005428890) (lf 828752501456273430) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 108203214782563847118798886) (lf 3539321)) (node (node (lf 84022336846697872777953286) (lf 1008926170010091610) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 954875284611965060) (lf 13651122103079349665842) (lf 981886982677020730)) (node (node (lf 3422904355) (lf 1130488178931875862) (lf 3422904355) (lf 3422904355)) (lf 8707854109071898083468) (lf 9445858999802391134396) (lf 136347495727128)) (node (node (lf 1433771) (lf 1130514569895690302) (lf 1433771) (lf 1433771)) (lf 53332287332377) (lf 3522881) (lf 954868679756480564)))) (node (node (node (node (lf 1106053) (lf 123152013983796) (lf 1106053) (lf 1106053)) (node (lf 12282388643) (lf 138004682096728) (lf 12282388643) (lf 12282388643)) (lf 14832853205) (lf 3539285)) (node (node (lf 774704907278172292) (lf 9150503900445091135552) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 864796144299262110) (lf 936853188446388286) (lf 864796144299262110) (lf 864796144299262110)) (lf 8121032805) (lf 9328558104)) (node (node (lf 102815008792731) (lf 138002668888144) (lf 102815008792731) (lf 102815008792731)) (lf 57729259970569) (lf 958549) (lf 136348770959460)) (node (node (lf 11544076420) (lf 1130525562596212762) (lf 11544076420) (lf 11544076420)) (lf 5436448841) (lf 3178761) (lf 954857684640104492))) (node (node (node (lf 872488965) (lf 864791190724673590) (lf 872488965) (lf 872488965)) (node (lf 101717107957911) (lf 855785093397463048) (lf 101717107957911) (lf 101717107957911)) (lf 14967070879) (lf 3424613)) (node (node (lf 927837191354269830) (lf 981894676641169480) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 1581241) (lf 114355115524166) (lf 1581241) (lf 1581241)) (lf 1630363545428901930) (lf 954848891969896476)) (node (node (lf 8117414155484147122316) (lf 137997836812296) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 58829979607107) (lf 2023607) (lf 123151745187864)) (node (node (lf 90068884478223274941366282) (lf 1130517866820010022) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1745107) (lf 3227943) (lf 9150485875051465343020))) (node (node (node (lf 73735) (lf 1008906379203444790) (lf 73735) (lf 73735)) (node (lf 16644513974) (lf 8781695088973470040072) (lf 16644513974) (lf 16644513974)) (lf 7181475939) (lf 3482023)) (node (node (lf 29139004497941) (lf 1117004865827799116) (lf 29139004497941) (lf 29139004497941)) (lf 55531042086981) (lf 202317522337872) (lf 9060565044)) (node (node (lf 14966841503) (lf 1130485979774369812) (lf 14966841503) (lf 14966841503)) (lf 44535388872717) (lf 2056429) (lf 1117002666804314136)) (node (node (lf 11611234445) (lf 134703329247300) (lf 11611234445) (lf 11611234445)) (lf 1098999269653364884) (lf 3359031) (lf 9150620983040286703660))) (node (node (node (lf 221195) (lf 918836585679126586) (lf 221195) (lf 221195)) (node (lf 12953559213) (lf 101165136805910) (lf 12953559213) (lf 12953559213)) (lf 9076870068535266394278) (lf 3391869)) (node (node (lf 12282159251) (lf 1035947768177016922) (lf 12282159251) (lf 12282159251)) (lf 12027736546106338197510) (lf 2007251) (lf 1116994971229945914)) (node (node (lf 15235063971) (lf 1130507970141470742) (lf 15235063971) (lf 15235063971)) (lf 6376005711) (lf 210014640652382) (lf 774704904525938716)) (node (node (lf 11745452199) (lf 138001863196740) (lf 11745452199) (lf 11745452199)) (lf 53332287234073) (lf 3162439) (lf 1116998268757737524)))) (node (node (node (node (lf 1597573) (lf 7114358836) (lf 1597573) (lf 1597573)) (node (lf 837769598262853778) (lf 6124985639985762959368) (lf 837769598262853778) (lf 837769598262853778)) (lf 15101305037) (lf 3473755)) (node (node (lf 7527046286980775231620) (lf 981890278594658368) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 21475369022) (lf 999906881764573252) (lf 21475369022) (lf 21475369022)) (lf 860233) (lf 112159246352408)) (node (node (lf 8043492070650799079562) (lf 1130485978969063432) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 57730333745161) (lf 2023543) (lf 136348502524010)) (node (node (lf 127005875298467) (lf 134701180829732) (lf 127005875298467) (lf 127005875298467)) (lf 101553310987325458780586000) (lf 3326221) (lf 1116987273641361452))) (node (node (node (lf 2483134469) (lf 9150485880549023481910) (lf 2483134469) (lf 2483134469)) (node (lf 100617327796375) (lf 1044936277747367944) (lf 100617327796375) (lf 100617327796375)) (lf 193520556818520) (lf 3408231)) (node (node (lf 1204243) (lf 109958277136456) (lf 1204243) (lf 1204243)) (node (lf 4765294659) (lf 1044949469739286608) (lf 4765294659) (lf 4765294659)) (lf 1957999) (lf 1008900883859898412)) (node (node (lf 4228112407) (lf 1130488178260787212) (lf 4228112407) (lf 4228112407)) (lf 99740291233317385788735498) (lf 1693419988264583256) (lf 981884780365135896)) (node (node (lf 102815948431523) (lf 134702523826218) (lf 102815948431523) (lf 102815948431523)) (lf 1794259) (lf 3195179) (lf 8043735273822407524396))) (node (node (node (lf 1122439) (lf 1116992771199893558) (lf 1122439) (lf 1122439)) (node (lf 1414164371814629402) (lf 828744804740546580) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 126459072495778) (lf 3424627)) (node (node (lf 117108525670547) (lf 9150566961834990714964) (lf 117108525670547) (lf 117108525670547)) (lf 117111747289283) (lf 974965) (lf 954863185621057590)) (node (node (lf 12886196380) (lf 1130496974890811412) (lf 12886196380) (lf 12886196380)) (lf 121509793849541) (lf 2105581) (lf 116555346771992)) (node (node (lf 8707709974640019669132) (lf 134704134553680) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 16510599378) (lf 3359035) (lf 100062269456436))) (node (node (node (lf 1269899) (lf 981886980462428218) (lf 1269899) (lf 1269899)) (node (lf 35738356244535) (lf 828753601907441700) (lf 35738356244535) (lf 35738356244535)) (lf 1108016365720846502) (lf 3506557)) (node (node (lf 48929945346069) (lf 123152416669792) (lf 48929945346069) (lf 48929945346069)) (lf 57729259987013) (lf 2023635) (lf 981901276059746388)) (node (node (lf 12013887651) (lf 1130534358420930582) (lf 12013887651) (lf 12013887651)) (lf 6375989319) (lf 17249018081) (lf 1116978477548339228)) (node (node (lf 16040452263) (lf 138002265882694) (lf 16040452263) (lf 16040452263)) (lf 52232909840411) (lf 3293511) (lf 1117002666804314164)))) (node (node (node (node (lf 1597575) (lf 136347495776308) (lf 1597575) (lf 1597575)) (node (lf 1387172460461588500) (lf 828744803935240200) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 14832738461) (lf 3408225)) (node (node (lf 1433739) (lf 1008911876761583680) (lf 1433739) (lf 1433739)) (node (lf 106115691421881) (lf 114361558040656) (lf 106115691421881) (lf 106115691421881)) (lf 15638249672) (lf 9060515864)) (node (node (lf 1286173) (lf 1130496974085505032) (lf 1286173) (lf 1286173)) (lf 127557309112516) (lf 974951) (lf 1116978477548142616)) (node (node (lf 2617548809) (lf 1130525563267301412) (lf 2617548809) (lf 2617548809)) (lf 123709085556937) (lf 3260687) (lf 9150404810258172526636))) (node (node (node (lf 11074084997) (lf 8265096208204882935862) (lf 11074084997) (lf 11074084997)) (node (lf 9076653869361651925142) (lf 882780299661443080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 141302345490641) (lf 3441003)) (node (node (lf 5570256915) (lf 1117002666804592712) (lf 5570256915) (lf 5570256915)) (lf 14161584323) (lf 909359) (lf 109960223064116)) (node (node (lf 1302679) (lf 1130496974353940492) (lf 1302679) (lf 1302679)) (lf 8043708269824413548682) (lf 9445854497302812360888) (lf 981886979388424216)) (node (node (lf 837764100167843978) (lf 138000118366250) (lf 837764100167843978) (lf 837764100167843978)) (lf 46734814781461) (lf 3440941) (lf 8265123224305089069100))) (node (node (node (lf 1677860873) (lf 864793389747929146) (lf 1677860873) (lf 1677860873)) (node (lf 102816351084699) (lf 855785094202769428) (lf 102816351084699) (lf 102816351084699)) (lf 13134604255219358924836) (lf 3424633)) (node (node (lf 116558702747794) (lf 116555346903124) (lf 116558702747794) (lf 116558702747794)) (lf 117111747289221) (lf 974899) (lf 100064618692662)) (node (node (lf 15033958556) (lf 137998641971220) (lf 15033958556) (lf 15033958556)) (lf 8707854109071898132676) (lf 2007229) (lf 123152013983768)) (node (node (lf 7449468971) (lf 134705745166440) (lf 7449468971) (lf 7449468971)) (lf 16510599318) (lf 3375425) (lf 1035930175722176564))) (node (node (node (lf 42334217805837) (lf 1035930175990972474) (lf 42334217805837) (lf 42334217805837)) (node (lf 4228341815) (lf 1044936279626416164) (lf 4228341815) (lf 4228341815)) (lf 7047274597) (lf 3408255)) (node (node (lf 32437673631771) (lf 1117019159478976612) (lf 32437673631771) (lf 32437673631771)) (lf 44535120453641) (lf 2056371) (lf 119856096428122)) (node (node (lf 3557138469) (lf 134702523695130) (lf 3557138469) (lf 3557138469)) (lf 14966989007) (lf 3195139) (lf 954848889621086236)) (node (node (lf 1425580) (lf 138004682096710) (lf 1425580) (lf 1425580)) (lf 1558297154224209946) (lf 3244363) (lf 981901273039798324))))) (node (node (node (node (node (lf 548883) (lf 119853479051316) (lf 548883) (lf 548883)) (node (lf 3959857203) (lf 114357061746768) (lf 3959857203) (lf 3959857203)) (lf 9224371956933029609626) (lf 3391829)) (node (node (lf 112710479093893) (lf 900825485704495168) (lf 112710479093893) (lf 112710479093893)) (node (lf 105015911309487) (lf 1044936279760633894) (lf 105015911309487) (lf 105015911309487)) (lf 8121032805) (lf 85770966892568)) (node (node (lf 85232590831888008332066826) (lf 137999716098084) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 57729796874309) (lf 2007157) (lf 1117015862219309152)) (node (node (lf 94569074278532) (lf 1130514567479771162) (lf 94569074278532) (lf 94569074278532)) (lf 1071978771065200842) (lf 3514795) (lf 1035913683316555804))) (node (node (node (lf 1597587) (lf 9150422830154240180278) (lf 1597587) (lf 1597587)) (node (lf 11437512784544503578662) (lf 747672310840082440) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15101321423) (lf 3539297)) (node (node (lf 1433759) (lf 9150503904843137646664) (lf 1433759) (lf 1433759)) (node (lf 17248559295) (lf 1044942872669372484) (lf 17248559295) (lf 17248559295)) (lf 58830516477995) (lf 136348502523928)) (node (node (lf 10537361549) (lf 137997836664840) (lf 10537361549) (lf 10537361549)) (lf 1663051) (lf 16712130743) (lf 1116987273641295896)) (node (node (lf 1400875) (lf 1130507971215212582) (lf 1400875) (lf 1400875)) (lf 1728595) (lf 3440925) (lf 864785693569187884))) (node (node (node (lf 11074183301) (lf 981884781439172662) (lf 11074183301) (lf 11074183301)) (node (lf 12886417590) (lf 936823495189987336) (lf 12886417590) (lf 12886417590)) (lf 1153045214564942032) (lf 3408241)) (node (node (lf 10403111059) (lf 1008918473428697164) (lf 10403111059) (lf 10403111059)) (lf 46734412161093) (lf 131407076245678) (lf 123154631229492)) (node (node (lf 14966579355) (lf 1130517865075179532) (lf 14966579355) (lf 14966579355)) (lf 1679437) (lf 2056379) (lf 1008916274136809496)) (node (node (lf 1351104630041640972) (lf 1130534359763107882) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 117112149942421) (lf 3424565) (lf 9150593961442522431532))) (node (node (node (lf 109960357789828) (lf 8486403096093294919738) (lf 109960357789828) (lf 109960357789828)) (node (lf 12953559227) (lf 7010510428015306260502) (lf 12953559227) (lf 12953559227)) (lf 128108608643239) (lf 3187075)) (node (node (lf 10256524826167014998022) (lf 9150593986731289870426) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12027628456416746422278) (lf 2023669) (lf 1035930177937129530)) (node (node (lf 6644129827) (lf 1130496975025029142) (lf 6644129827) (lf 6644129827)) (lf 1695823) (lf 7986864191) (lf 1117019159478976536)) (node (node (lf 1433767) (lf 1130517868430622782) (lf 1433767) (lf 1433767)) (lf 48933972287513) (lf 3547567) (lf 981890277923356724)))) (node (node (node (node (lf 1138821) (lf 123152416636980) (lf 1138821) (lf 1138821)) (node (lf 12282388627) (lf 1130534363252768862) (lf 12282388627) (lf 12282388627)) (lf 14832853197) (lf 3359067)) (node (node (lf 918820095354028164) (lf 8043735284817523802176) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 864796144030826654) (lf 104465953390654) (lf 864796144030826654) (lf 864796144030826654)) (lf 7047258185) (lf 100064618266648)) (node (node (lf 102814874558611) (lf 138003608412254) (lf 102814874558611) (lf 102814874558611)) (lf 57730333810761) (lf 958517) (lf 126453166194790)) (node (node (lf 1368103) (lf 1130534358689366042) (lf 1368103) (lf 1368103)) (lf 6510223437) (lf 3178765) (lf 981879282806980652))) (node (node (node (lf 1409359877) (lf 864791191127326774) (lf 1409359877) (lf 1409359877)) (node (lf 105015777091751) (lf 101164197134344) (lf 105015777091751) (lf 105015777091751)) (lf 1008928926708908190) (lf 3457381)) (node (node (lf 1140957193) (lf 9150566955237920948296) (lf 1140957193) (lf 1140957193)) (node (lf 17248559289) (lf 1044949469739221062) (lf 17248559289) (lf 17248559289)) (lf 1630361895557480490) (lf 954848892238331932)) (node (node (lf 2080595991) (lf 1130525561388253192) (lf 2080595991) (lf 2080595991)) (lf 99739700883462732043010058) (lf 2039929) (lf 6711312408)) (node (node (lf 90068884532267570048622602) (lf 137999850078246) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 14698586323) (lf 3260711) (lf 8265060173910305767468))) (node (node (node (lf 188423) (lf 9150593966940080570422) (lf 188423) (lf 188423)) (node (lf 136352328261814) (lf 6051225687487578062860) (lf 136352328261814) (lf 136352328261814)) (lf 7181492323) (lf 3539313)) (node (node (lf 46731190542357) (lf 9150621000632472748108) (lf 46731190542357) (lf 46731190542357)) (lf 97926090784102505085681668) (lf 24696963176) (lf 9329000500)) (node (node (lf 12953313437) (lf 1130488178797658132) (lf 12953313437) (lf 12953313437)) (lf 1495237412451287052) (lf 2056413) (lf 1008918473160097816)) (node (node (lf 130303739125901) (lf 16443179078) (lf 130303739125901) (lf 130303739125901)) (lf 1098995421161226388) (lf 3408183) (lf 1116987273641803820))) (node (node (node (lf 352267) (lf 9150503897146556252218) (lf 352267) (lf 352267)) (node (lf 12953559197) (lf 855766397270605846) (lf 12953559197) (lf 12953559197)) (lf 1071984270166999206) (lf 3416479)) (node (node (lf 12282224791) (lf 9150621008329054142554) (lf 12282224791) (lf 12282224791)) (lf 1646665) (lf 2007219) (lf 105562176782400)) (node (node (lf 11476983971) (lf 137998776188950) (lf 11476983971) (lf 11476983971)) (lf 7449747535) (lf 210014640652350) (lf 9150359765465805717532)) (node (node (lf 12819226795) (lf 138001863344196) (lf 12819226795) (lf 12819226795)) (lf 66526963769369) (lf 3211591) (lf 1008916274136809524)))) (node (node (node (node (lf 1138823) (lf 136347495727156) (lf 1138823) (lf 1138823)) (node (lf 1387172460461703204) (lf 828743704423596040) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 15101304989) (lf 3490139)) (node (node (lf 647185) (lf 981890278997311552) (lf 647185) (lf 647185)) (node (lf 21475369022) (lf 114361557975110) (lf 21475369022) (lf 21475369022)) (lf 136904835915977) (lf 116557292929048)) (node (node (lf 8043618172539944263818) (lf 1130488177992351752) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 99135754527527676485861384) (lf 991351) (lf 136348770959466)) (node (node (lf 819750800901554310) (lf 137999715713060) (lf 819750800901554310) (lf 819750800901554310)) (lf 114912858317001) (lf 3162383) (lf 7084369473998944649260))) (node (node (node (lf 4630618117) (lf 918834386253217846) (lf 4630618117) (lf 4630618117)) (node (lf 105015642742935) (lf 855758701897170952) (lf 105015642742935) (lf 105015642742935)) (lf 193520556818512) (lf 3424615)) (node (node (lf 1812111379) (lf 1117002666804543560) (lf 1812111379) (lf 1812111379)) (node (lf 5033746499) (lf 8781695128555888640080) (lf 5033746499) (lf 5033746499)) (lf 7449960551) (lf 1116987274648551468)) (node (node (lf 6375596055) (lf 1103472078054785036) (lf 6375596055) (lf 6375596055)) (lf 113813212455107) (lf 1693419988130267224) (lf 100062269456408)) (node (node (lf 102816082649251) (lf 138001058709546) (lf 102816082649251) (lf 102816082649251)) (lf 1728707) (lf 3244331) (lf 8265096202707324796972))) (node (node (node (lf 1237127) (lf 9150620988537844842550) (lf 1237127) (lf 1237127)) (node (lf 105015911276715) (lf 738671708655091732) (lf 105015911276715) (lf 105015911276715)) (lf 13134604255219359170628) (lf 3252619)) (node (node (lf 117108525670533) (lf 1008922871475208276) (lf 117108525670533) (lf 117108525670533)) (lf 117111747322053) (lf 958563) (lf 981884783385329718)) (node (node (lf 15033680028) (lf 134702523645972) (lf 15033680028) (lf 15033680028)) (lf 112713566560397) (lf 2105565) (lf 1117009263874179096)) (node (node (lf 1433647) (lf 138002669437008) (lf 1433647) (lf 1433647)) (lf 14899888278) (lf 3440955) (lf 100062672109620))) (node (node (node (lf 1400971) (lf 1008908578226700346) (lf 1400971) (lf 1400971)) (node (lf 4362592315) (lf 8781397866791225835556) (lf 4362592315) (lf 4362592315)) (lf 1908841) (lf 3539325)) (node (node (lf 48929945346057) (lf 1117015860944076896) (lf 48929945346057) (lf 48929945346057)) (lf 40136939708425) (lf 2023603) (lf 1035944471588290644)) (node (node (lf 15235113123) (lf 1130493676758532122) (lf 15235113123) (lf 15235113123)) (lf 7449731143) (lf 17249018049) (lf 837755299711893532)) (node (node (lf 16040583343) (lf 138002668585030) (lf 16040583343) (lf 16040583343)) (lf 50033349713947) (lf 3342663) (lf 112156897542196)))) (node (node (node (node (lf 1204363) (lf 7379535399074901999670) (lf 1204363) (lf 1204363)) (node (lf 1499191) (lf 828752500516749320) (lf 1499191) (lf 1499191)) (lf 1826911) (lf 3440993)) (node (node (lf 1695883) (lf 1035933474257403968) (lf 1695883) (lf 1695883)) (node (lf 12953575609) (lf 1044949475108126800) (lf 12953575609) (lf 12953575609)) (lf 136355080093896) (lf 9328951320)) (node (node (lf 156132597514260) (lf 134702523547656) (lf 156132597514260) (lf 156132597514260)) (lf 114362699776136) (lf 974903) (lf 864785690750451736)) (node (node (lf 7046750245) (lf 1103509463061299236) (lf 7046750245) (lf 7046750245)) (lf 114912791199944) (lf 3326223) (lf 9150422824656682041388))) (node (node (node (lf 13221568645) (lf 954863183272247350) (lf 13221568645) (lf 13221568645)) (node (lf 9076626847213796245654) (lf 8560172030501967134728) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 15101321425) (lf 3457387)) (node (node (lf 10134659219) (lf 9150539935839179931724) (lf 10134659219) (lf 10134659219)) (lf 15235326147) (lf 7449960551) (lf 116557292929076)) (node (node (lf 1564831) (lf 134702523580428) (lf 1564831) (lf 1564831)) (lf 927853687049044106) (lf 1153058410315284664) (lf 102261695397912)) (node (node (lf 837765199679471754) (lf 1130514568553513002) (lf 837765199679471754) (lf 837765199679471754)) (lf 48933972254741) (lf 3457325) (lf 981879283881033772))) (node (node (node (lf 4899086345) (lf 864793390150582330) (lf 4899086345) (lf 4899086345)) (node (lf 9224227824150620029098) (lf 101165002588180) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 1892455) (lf 3449251)) (node (node (lf 116558232961156) (lf 1117009263874310228) (lf 116558232961156) (lf 116558232961156)) (lf 954875284611965122) (lf 811091) (lf 100064887128118)) (node (node (lf 1335331) (lf 1130514567077117972) (lf 1335331) (lf 1335331)) (lf 8117504253868195217548) (lf 1941725) (lf 1117015860944044056)) (node (node (lf 4228243495) (lf 134706147819630) (lf 4228243495) (lf 4228243495)) (lf 135254830104726) (lf 3408193) (lf 102261695397940))) (node (node (node (lf 80999653353768227677749252) (lf 9150620990736868098106) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96111964126363120197550110) (lf 8560226089090658467876) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 8121032807) (lf 3441023)) (node (node (lf 50029725442067) (lf 136347495776356) (lf 50029725442067) (lf 50029725442067)) (lf 57730333745223) (lf 1859795) (lf 1117012563415990362)) (node (node (lf 6778363941) (lf 138001058578458) (lf 6778363941) (lf 6778363941)) (lf 16040730831) (lf 3252619) (lf 954848890023739420)) (node (node (lf 1573038) (lf 1130517869235929162) (lf 1573038) (lf 1573038)) (lf 1558295504352788506) (lf 3490125) (lf 1008922871206674484))))) (node (node (node (node (node (lf 548899) (lf 119853881704500) (lf 548899) (lf 548899)) (node (lf 3959873587) (lf 1130525566220091472) (lf 3959873587) (lf 3959873587)) (lf 9224362949183415074970) (lf 3424597)) (node (node (lf 112711552835717) (lf 9150485886046581620800) (lf 112711552835717) (lf 112711552835717)) (node (lf 864796144299327662) (lf 8781695105466144456742) (lf 864796144299327662) (lf 864796144299327662)) (lf 7047258185) (lf 85771235328024)) (node (node (lf 85232590957989897477251082) (lf 16845283398) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 44535120437257) (lf 991349) (lf 126452897726564)) (node (node (lf 11074289796) (lf 1130517866014703642) (lf 11074289796) (lf 11074289796)) (lf 1712209) (lf 3547567) (lf 9150620974244193681436))) (node (node (node (lf 1597603) (lf 7527136373262611120182) (lf 1597603) (lf 1597603)) (node (lf 11437512784544503578646) (lf 8781397851398063046664) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 15101321375) (lf 3375461)) (node (node (lf 1695903) (lf 954873078876897352) (lf 1695903) (lf 1695903)) (node (lf 12953559225) (lf 936856480538820676) (lf 12953559225) (lf 12953559225)) (lf 1630363545429098570) (lf 85770967089180)) (node (node (lf 86322065875085) (lf 1130514566271811592) (lf 86322065875085) (lf 86322065875085)) (lf 50032947060803) (lf 2023655) (lf 109955995041816)) (node (node (lf 58827831877675) (lf 137999849930790) (lf 58827831877675) (lf 58827831877675)) (lf 6107603027) (lf 3490077) (lf 9150449846254446313516))) (node (node (node (lf 13221666949) (lf 9150566945342316298294) (lf 13221666949) (lf 13221666949)) (node (lf 136352328261814) (lf 8560226073697495678984) (lf 136352328261814) (lf 136352328261814)) (lf 1859683) (lf 3441009)) (node (node (lf 12013723795) (lf 9150593979034708475980) (lf 12013723795) (lf 12013723795)) (lf 55530505183301) (lf 16040706222) (lf 126452897726516)) (node (node (lf 12819095703) (lf 1130525561656688652) (lf 12819095703) (lf 12819095703)) (lf 44535388921925) (lf 3113076) (lf 109957874253848)) (node (node (lf 164929764360204) (lf 134702926594110) (lf 164929764360204) (lf 164929764360204)) (lf 121510330671253) (lf 3473717) (lf 94565114347564))) (node (node (node (lf 109960357789828) (lf 9150485882748046737466) (lf 109960357789828) (lf 109960357789828)) (node (lf 12685107373) (lf 855785094336987158) (lf 12685107373) (lf 12685107373)) (lf 131407277777063) (lf 3219847)) (node (node (lf 10256632915856606773254) (lf 119853881786458) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 98531217785703672605851654) (lf 2056437) (lf 102263641948218)) (node (node (lf 11476967587) (lf 134702523662358) (lf 11476967587) (lf 11476967587)) (lf 5436465227) (lf 7986733119) (lf 136347495776280)) (node (node (lf 1564847) (lf 1130525565012131902) (lf 1564847) (lf 1564847)) (lf 66526426865689) (lf 3178821) (lf 105559827677236)))) (node (node (node (node (lf 1204357) (lf 1117015860944044084) (lf 1204357) (lf 1204357)) (node (lf 12550824099) (lf 1103512766159634536) (lf 12550824099) (lf 12550824099)) (lf 14832853149) (lf 3391835)) (node (node (lf 918828891447050372) (lf 954868680830386240) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 860289795624386718) (lf 1044939579503476798) (lf 860289795624386718) (lf 860289795624386718)) (lf 8121032777) (lf 102263641554968)) (node (node (lf 120409073885339) (lf 138004682154094) (lf 120409073885339) (lf 120409073885339)) (lf 48933703852041) (lf 2040053) (lf 1117019160485757030)) (node (node (lf 6912663591) (lf 134702523777060) (lf 6912663591) (lf 6912663591)) (lf 6510223433) (lf 3244301) (lf 1008900880973856812))) (node (node (node (lf 2483101701) (lf 9150449851752004452406) (lf 2483101701) (lf 2483101701)) (node (lf 105015777091735) (lf 936849886690279432) (lf 105015777091735) (lf 105015777091735)) (lf 1843297) (lf 3506533)) (node (node (lf 5435957261) (lf 1008916274405441608) (lf 5435957261) (lf 5435957261)) (node (lf 2105537) (lf 127550328864838) (lf 2105537) (lf 2105537)) (lf 15906480301) (lf 864785695515344940)) (node (node (lf 4228112411) (lf 1130531058946473992) (lf 4228112411) (lf 4228112411)) (lf 99740291179273090748661770) (lf 13872496543863466164312) (lf 7113965592)) (node (node (lf 90068884532267569981440010) (lf 1130525563401519142) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14295916739) (lf 3309863) (lf 918828889097732140))) (node (node (node (lf 319495) (lf 1035927976699265078) (lf 319495) (lf 319495)) (node (lf 16644571321) (lf 6051207677487115059220) (lf 16644571321) (lf 16644571321)) (lf 15504007363) (lf 3359091)) (node (node (lf 46732801155093) (lf 981901273710936148) (lf 46732801155093) (lf 46732801155093)) (lf 97926681079912863791333380) (lf 24696963152) (lf 136348502523956)) (node (node (lf 15100797085) (lf 1130493676355878932) (lf 15100797085) (lf 15100797085)) (lf 114912724082885) (lf 2056381) (lf 112156897542168)) (node (node (lf 11611185293) (lf 16845832262) (lf 11611185293) (lf 11611185293)) (lf 9003002017000365523092) (lf 3424567) (lf 981884780365135924))) (node (node (node (lf 614411) (lf 954865382698156090) (lf 614411) (lf 614411)) (node (lf 12684992669) (lf 8781505945485701529622) (lf 12684992669) (lf 12684992669)) (lf 1108013067185963174) (lf 3441021)) (node (node (lf 819742003734659206) (lf 1117012562409242714) (lf 819742003734659206) (lf 819742003734659206)) (lf 44535120453701) (lf 2056439) (lf 109960223293512)) (node (node (lf 12013854883) (lf 1130514567211335702) (lf 12013854883) (lf 12013854883)) (lf 5302214727) (lf 210014640521278) (lf 85768618278940)) (node (node (lf 16040452267) (lf 1130525565414785092) (lf 16040452267) (lf 16040452267)) (lf 66526426767385) (lf 3227975) (lf 109957874253876)))) (node (node (node (node (lf 1204359) (lf 126450951569460) (lf 1204359) (lf 1204359)) (node (lf 1387172460461703188) (lf 666607517547266056) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 14832804045) (lf 3318163)) (node (node (lf 81605370723245044590002182) (lf 9150566950839874437184) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 21475369022) (lf 12348751942) (lf 21475369022) (lf 21475369022)) (lf 136355080093896) (lf 116557561364504)) (node (node (lf 8043618171440365453450) (lf 1130493675550572552) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 128106595131529) (lf 8121147495) (lf 85768618082328)) (node (node (lf 1035923583015338118) (lf 1130514568150859812) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 123709085573325) (lf 3211535) (lf 8043600165833586163756))) (node (node (node (lf 9463472261) (lf 9150503894947532996662) (lf 9463472261) (lf 9463472261)) (node (lf 7010591510958326464662) (lf 882780298453483528) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 193520556769360) (lf 3359083)) (node (node (lf 1812127763) (lf 1035937872572366920) (lf 1812127763) (lf 1812127763)) (node (lf 5570617411) (lf 1044957166320730200) (lf 5570617411) (lf 5570617411)) (lf 909419) (lf 1116987274916986924)) (node (node (lf 6375858207) (lf 1130493675819008012) (lf 6375858207) (lf 6375858207)) (lf 120410416455883) (lf 141303956185273) (lf 100062672109592)) (node (node (lf 783720904639398026) (lf 1130507971483648042) (lf 783720904639398026) (lf 783720904639398026)) (lf 1728659) (lf 3309867) (lf 954857686116761644))) (node (node (node (lf 1368199) (lf 1116992771199942710) (lf 1368199) (lf 1368199)) (node (lf 105015911276699) (lf 7010510426915794632724) (lf 105015911276699) (lf 105015911276699)) (lf 13134604255219359170596) (lf 3375481)) (node (node (lf 85771907383428) (lf 9150593983432754987092) (lf 85771907383428) (lf 85771907383428)) (lf 112713432342661) (lf 974947) (lf 100064618643510)) (node (node (lf 123158188507292) (lf 138001058529300) (lf 123158188507292) (lf 123158188507292)) (lf 130306155323589) (lf 2007277) (lf 119853479051288)) (node (node (lf 3154468903) (lf 16443179096) (lf 3154468903) (lf 3154468903)) (lf 135254830104726) (lf 3277119) (lf 1116992771199516724))) (node (node (node (lf 1663115) (lf 102261695742010) (lf 1663115) (lf 1663115)) (node (lf 4362592311) (lf 855785095276511268) (lf 4362592311) (lf 4362592311)) (lf 7047274597) (lf 3359103)) (node (node (lf 48929945329673) (lf 9150621011627589025888) (lf 48929945329673) (lf 48929945329673)) (lf 48933703852103) (lf 2056419) (lf 1117009264881107028)) (node (node (lf 8338730055520019054755) (lf 1130494776270176282) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7449862223) (lf 17248821441) (lf 900805694092541980)) (node (node (lf 12953444525) (lf 16845045830) (lf 12953444525) (lf 12953444525)) (lf 1558297154224275530) (lf 3490121) (lf 112157300195380)))) (node (node (node (node (lf 1335435) (lf 7527109351664846848054) (lf 1335435) (lf 1335435)) (node (lf 34638307680295) (lf 8781388844198808289288) (lf 34638307680295) (lf 34638307680295)) (lf 6510338139) (lf 3473761)) (node (node (lf 1302663) (lf 105560230625344) (lf 1302663) (lf 1302663)) (node (lf 12953575609) (lf 1071984267011932264) (lf 12953575609) (lf 12953575609)) (lf 16644907208) (lf 126452897726488)) (node (node (lf 156132597514252) (lf 138001058430984) (lf 156132597514252) (lf 156132597514252)) (lf 1044949476249731208) (lf 7986798647) (lf 981879282806915096)) (node (node (lf 7046750217) (lf 1130534359360454692) (lf 7046750217) (lf 7046750217)) (lf 123159329751244) (lf 3227927) (lf 7379562415175108132908))) (node (node (node (lf 10000375941) (lf 954863183674900534) (lf 10000375941) (lf 10000375941)) (node (lf 9076653869361651826838) (lf 936823494653034504) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 17248821471) (lf 3539307)) (node (node (lf 10403094675) (lf 981896875664425036) (lf 10403094675) (lf 10403094675)) (lf 14161633475) (lf 7449927759) (lf 116557561364532)) (node (node (lf 1826975) (lf 1130507969470382092) (lf 1826975) (lf 1826975)) (lf 981897982156300426) (lf 1121531563521933496) (lf 981890277923356696)) (node (node (lf 1417261) (lf 1130517867088445482) (lf 1417261) (lf 1417261)) (lf 12544308436063486623812) (lf 3522861) (lf 9150566939844758159404))) (node (node (node (lf 4899151881) (lf 9150449853951027707962) (lf 4899151881) (lf 4899151881)) (node (lf 9224227824150620029082) (lf 855765297758978068) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 56631493189671) (lf 3473785)) (node (node (lf 116558702747780) (lf 9150621005030519259220) (lf 116558702747780) (lf 116558702747780)) (lf 918844288368394372) (lf 811059) (lf 1116992772206690358)) (node (node (lf 2885984291) (lf 1130525562193559572) (lf 2885984291) (lf 2885984291)) (lf 8707854109071898132620) (lf 1941693) (lf 126450683117592)) (node (node (lf 7449468967) (lf 1130511271360757822) (lf 7449468967) (lf 7449468967)) (lf 53332287332425) (lf 3440961) (lf 1116994970222805044))) (node (node (node (lf 81000833945388945089052676) (lf 8043681241621995257920) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 106115691405495) (lf 8781650068370359042084) (lf 106115691405495) (lf 106115691405495)) (lf 7047274569) (lf 3473791)) (node (node (lf 50031738724379) (lf 1117019159479009382) (lf 50031738724379) (lf 50031738724379)) (lf 48933166964745) (lf 1859763) (lf 123154362826848)) (node (node (lf 6778429477) (lf 1130507970409906202) (lf 6778429477) (lf 6778429477)) (lf 14966972619) (lf 3350935) (lf 9150539909450900865052)) (node (node (lf 1573036) (lf 138002265997386) (lf 1573036) (lf 1573036)) (lf 122610379350219) (lf 3178833) (lf 116554944118836))))))
set_option maxRecDepth 524288 in
private def p20059 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7940ca466b8a62176e2a386590cda19aa08ac5db022a09ec5d946db812e2cec03045db90ea2ecc2ed8ba50db60aac4ab46db976604543ba86db0bb62e9407882ab12d11b6e36d8bb30bb62e944a7c2ab123d1b6e43a811517661b6c2a684e709f21dd4031803b007a0f3c42887d5107e05fc067894e90eb150c2a2887500e6254236dc27b0db521d608a8bb30dce258c3ba8875122a252e0298b6690eb03d44c4477584f61cda373c05510e904562a286e7022a252c4b1877510eb02f4437c13b01dd1dd64a58bb30bb62e942a684e70a8a13e44a6877510ea0f2c4c4886f07c61cf23bac5450e7a2ed40a8886f019a1dd25dac54d09ce13e41e5494b831604545d9894b017e0a2405280a7028a25c42b484c712e5252e2a684e709f20f2c2a2886f031604544a587dd0a8a033c39e45858b0a182230ec61d086504562a28823176608842ed8ba5022a257e155897c822b15143748543022a254605f8123022d04565da89510a8a1b9c374854310e604e408c8115004605440ca88750152107c216895e976b15143ee873d0a9a139c27c80c9019e0f2c4374bb397662724155824497671514143882d0286079c1474bb18a2a14c2307c66d0c1d2ebe27784f907ad2eb6259846a9757122c40945d3840e174a5d4c4ef09f210741eb45d38ba6094a32dc65d0cb52e9e4bf818b12d525a64b4818b12f918163368604973f143410282168bb70a442a285db173d2e962a285db10b92e8e4c6856913152e864bb897f09f613bc2a28963048208842ed8822905b0a744be45db84f609d441645d38526176c2e94b9f84ee208a5cec2050429062e0a0818a973701cc2a18545005600b449f8959017e049c08b4b99840e09ec1294b9783ea2e561be84c6969725e4251898481cf0df4055404d809a270c5a5813501cd2e4e2a28147045e0a3a59ec1f5098d16b628685ac964301540a38b3c960b003c03145ad840a2c8225fcb05009e166c2d68097097e06425aac1ab012e2d542d943518a860cfc1a88345005601fa5c8c16108c206425c7c96512a6246c5c6c0f101c52e2e25189a896c301345b04b21842a2c841294b898cf2174a5c3c0a7051d0d462a18077067e25041a889f4970b00e40324b838a8a13ec277813d169a08f41474b81935211844f94ad592ee11844c1464f89c6151c56a864e96ff16242b74b4788ae138c5a3862696fb1654332858c96f7151425b887a96f3153c2a68b77806e00e40954b4586f22d122cec37106ea27ca2bfc5f5012e15fc2ce457d8afa166404b4b758caa17ba5b9c04f00a2269a5b8c15d03792dbe2308b6e968b01c42a18b4496df0ad41754b6d804606f25b5c1510859062e039818a96d3167c0714b4b816602dc5a5897896cf00e40314b6396c6025a5b2c59f0caa16625b1c59b160b2c140714b61812e16642be859f01cd2d7e035806d12f12cee59d858a96a3151414e822d845a0a1a092c12516a12d7633385a295d70d142a1835506a227ec4f88a0900a20da415982ef16b628341bf842d085e2baa5adc36900a204c45acc0970b322d5e2be85ef05c92d56333859696a704f42a281e705460a2a5a8c5450a862d3e0398114969b151409e829f05152d2e0a18288969302f40774b478cf2193a5a2c351067d2bee03b8afa968700dc0314b418cf62cfe3368638967b08bc077418b8a8a150c59e4183830600440c54b3d818a046259dc6650b292ce61b989fa8c9313342c1c5830c912cde560852e8cef15b42c4c6770b1219a63348546851315142a1807302310a1e14480a5050d174628882d5082e0f222c3c5870ba12c8659085d2966b144429e416f82de05c42814b338a1e125429c45858b0a1982598c0ff02392cbe32c85c38cda170a591c547086a2c8c3354b2d8a4a143c2ba82430a792cae138829496532bf401445db8b12176a593c51d0add172e33c85ca964b1814591c66d0c352c8633c85c095ff085c2e2c54715fe17122c0c5810cd6151a299c5070a65194e32984e28c0f19743034185808a0612306c6790c192c7e2a2825f04c2083c0db45a58b4a2c7632e85c49637008c0128452963305d40f781b6962f07ac0db4b158ad6132c33b86790c85187632d865d0c392c4e12f8b0b00ea059c0f681b69623030406b4b0f817a035a17ec2fd148a0be452045418ae6150217ec30d148e0bf451f4b0d81ae008c0c342638a8a099c1314b0b8a8a098a584c26b0ac52c1e0538154861b0c3417b8a4280cb014c0324b058c821682581c50908b62c062a3862b15ff19743374afd82d205ac2814afb86fe0d0a57cc5230a712bde09d815295eb104c1af4af3883e10d2578c05300c52bbe2098362862f10f4574406780a60c5c0334aed855607f2575c2e5072617ac33285fe87b70f6c27983d48877110c2208562887310ec21c856295d30dec1d04ae380ee0ae45714ae7827e10f4572c37b08592b8e1a7837906752b862a382930cd619b42ee4adf8a320fb42994add883609bc2b14adb8836158a56cc3f715af151c3068ad58cf219a2569c32909552b46283853108ae2b3e32c86298cda18a2566c1c31597151c2de864b0ce12b2625784130ac52b1e19483fc87330e640554ac58a0e1454237847308ea12cc2988ac38ada2b0632b8abf8cf219da55ec5070a3214ca1d8c3af076200a2297c5070a5d2aee1c5838f118d) (ReplayFast.packedGroup 6 0xddc02580970b2a166433286550bfe17bc2a189fb00ee0ddc5eb8167141208d61bc8bbf0685059e02582fb00ee150c20f82e507260ac41a28340809b2f5c277854509f2267c02681c9136e07c4147823507b9013602681e3009a022c4cf857d172a2f5c2a28bd102ce2ed40ef878585160a744d141678a8601dc2a281bd004e0d041a28167037206fc27784f708e60ddc098806b0096025c2ca86650b1a2f1c5758089096e12e45bd80ff0f0915f65a989e8809b267c5ca808b06ee04c4035804b138a26844db81df17262f442be804c9727267c0f389b6809b167c5eb8545051e08740268965172626d24cfc99f03c6022c5e5499f972a022c5e8899f03922f2a5e8c07717ae151405680b117a206f400c80ab06f225a44a2499f811609c45da8b9506ee04c4035804b012e1654332858d0ad2267a5e3c02b01012bae49c819b126d267e03b806b17ae150c2a289c5037206f40df802702ce0d044cf834515d600bc0408948972b0fcc5ca8bc703ce278a5e3c3f301162d325cac08b07e6280c5eb85450ad22d6e4f1828b053a27425a6c5691405022e04581e917d1022e0f48b9503d2022c26342e786ce012c15a82e686d7012c173c2fb05cd022e0458a01140e0dac4cdcb5313cd0dce14e89d886d7022c4fc82fb056a02741b380b100d6012c09780b71386076404b85990caa17bc173835b88ba130a05bc5450b5a266a045c1e9098e022c1f984ef09f20e045ef83dc81172e545f48b4d03b22f741f9813106e601ac0258bc713fa02dc058836b012e16542cb85990cca199c32a85ff0b4616cc2f7810317d627f41b580b1013a028c4f982fb06b6022c0d44b4d87e6150c5a68b5b00ee0e0400d834297bb2e5402a837316b607645f483f3026201ac02589fd01620dac04b85990caa17bc5ee8beb899211744f9836b17cf012c17d82e897bb01ac1f989fd016204c4025836b012e166432a85ef0b2e199c2d985a30b2a19942ff8055013a27cc17d835b0352022c0818b39800a0b921adc04b02ba001c0b082e7167226a2045c11b0a9a152c0df8bdd01160244021835a97bb27f41b5894300f6107c1c94b5b87e62d345f38b5b13752d362a289bd00ea16b45ee437386e62d340fa8beb13cd2d365f589e7169a27621b9c1e906e52efe00d80aa86e72fa41b983f313c607d45a689d086e70fcc2a1854504a20dcc00c80150036028405181bd177d2fae2a28251138601d42d681ef133706f44d781670336266a5f4c381098d2f7e4f181f5172627421b9c3f30a8a09441b989bb00ea16b40f781bd02ce2f7c5f3c54500ea07bc0de80270a860e041a14bdf97b626a21b9c25107e603fc080806b17ae012c2a1837316b60e1c1be8be3137a2f4403b833f015a00ac055834500fe07544a84b5b87e62f5c2a18be500ee0e041a182b117be2d6c05581ef137d2f962a289bd00ea16b40f78bdc97c70df45f0c1ef098d2d6e03580b105f62d6a5efc1d501552f760de89a902ce2f6e0cd899697b315a44e14bd7827e04ec5d74bd5928e2d145034bd392922d145044bb793ce279449f83f3176d2f464e1893b137e0fcc5a289bc979f26dc5e6c9c3179715a44e24bc984a204225decb511369243612884a307e60fd40d7890d0aca2ef25e3c97107e625ba5e2c9fb178715a44fc427d974a26dc0ed89e881cb03c407241f9833207e410e829104f92cee02580970b3619042eb85990caa17bc2cb86670b660bd415982e708ba065c0cc815d043a06a459d827c97831d4c5a5898c8667128c1994ba583b22e925dfc34313792ef60b281630c9d0cae0ec8251000a001c084832b035d2eee2bf82e897730b9417a89f096d319545b4459d8b3a27ec1b78a02976f2d144f14bb5976a077c0f089a4976b26c40ee89e8974311845d04651894626da271c66d0ca2138a5bec16104a206fc0d4485984ee2df2414c5430a8a20a413d88589767011406b4bb1938a06ec4cf4ba583c227125d0c2f505cd2ce622e819686ef0ddc59c4b7d8a86151413a882096f302940fe4b3b852206fc0fc4989931226320ddc1670375262612889c492fb02f4590496980e215140e581b892c707a4263495f82522c3a4a8cb7d012d08b62a2822c839301d42d641bb8a8a01d40e481ba929b079c1454933831613ec2778b530efa09023a9c1150356062c27d84ef16a61d4c11d482d8a0e2ec23a9c2410bb30aac3be45b783c606f22d6c5450ea516460228186835716b44a6894b122a06ac41681ab022a13ec2778591055608ea2c8c1ab022a13ec27785910b270aac11c4591822a08c44be41cf8bb2164a0d5c1ab09de151427c81e70516051c0a583d6835716b44a6897f0efa25dc5d0819b03ba02f44ba804501ae046c0c18187037e073c0e4815d126625e45af80ad005606ac03e85b70c2e16423bec1e503f916b64be877d12ea16b448a873d80762bc238cc65b0bbd16b62d6895f022a15143ee87e90e5e09d4078897f045e258a2d6c5ad0e3224522d6c77d12be16b407b89888b5b151439e874104ea16b23bec95f022a15143be897d0e3224540cd897716a208c44bf896301e21cf413a87408e3303242a684e709f225441e5871892a3014c43acb7900c51df64af81150a8a1f743f4872f12fa09d44bf822f12c603cc4c4475382da07ac0de47198e32032c067877c8e331d4c06887188eeb)) (q (ReplayFast.packedGroup 6 0xd241af854510d612f4434402f80820d94054806b17ae151408080ff00fa00ac017890d136e0a2c14e89b4805f010402683830afa0dfc1b2893b005e24e203ec041009a0e0c2be837f06ca26f44d4802f83be00ba015c02b056a0d2403f858f0caa17bc1934041809a150c04980b1008201f207ec37b13e901060268093015a02c44828071120209445eb80590a8613dc277854500820d444b180fd17a611cc5a2833f13560d542308165063a21921a8c05706a10106026837f008124162a18ae7128903f62a1896315ce27f450484a301f924062a18ae7065f251448689be82cf271448689488083024c05880ad012a0134025837b0b5a27f44a282b5121a26fc02086670bda017602e82e48083168c2d985f9008103f627b84ef0a8a267c4d54093812603f40b3804d06fe258c2a189fb06da01f20b3c0fd009a024c1ba836902ce0dfc4b141678a86268c02640fd8a8601345eb809306fe01dc1a182b90562059c0ec812f00d6012c04b85990caa17bc19780fd134e0fd603b85430686006c1a8c1e5015503f604980770a8601341bf834305722f5c216833f068a0ac40b381d900d604bc02580970b2a19942ff85990caa17bc19789eb0062165c333857b0b1a10bc0b0800901fa0d444fb830f07250cbe02582e502cb0bfc17a89ec81270134049816513e60134049816506ce0ade2a1807c82cb150c1b783691381024e0b381d9025e01ac02580970b2e199c2d185b30bf2024c0b2804113e50596049804d13f607a40b184c713f5058e1c189fa8127059c0ec806b025e012c04b85990caa17bc2cb86670bf216cc2d1804d083a24dc020890902be024c172415f85fe27fa049c2b715b1010612881d9025e01ac2a283f50656128c19781af0dd206b41a2800302be05940b181bf0aca040c08d807b0c9e24044828041012519b65c08b7a8c7318e4336867b0ad524de0268937016e280a49bc16703b201ac097804b012e166432a85ef0b2e199c2d985a3009a0cac19384c903d2276417244c9809616b417282eb05fe11742648a0a8b5b0dec1c18a08864f012c1934167825e013403585430a8a059c03b837f0686009c2d685b70a8626ec1b48ae7137d16b62a1837f00ee0d0c01385450b6e150c1bf807706860ac402589bb126e17bc32a8599012e07545f48ba482cf01342a185ad02ce0db41b889c195ce27f20b3c5ad03c204bc035804b012e166432a85ef02ce07244de89bb132f072415a893780960b9417f89c0864f0bec17241678b5a0784097802f13dd01f657389f4805f01d4035804b012e15140f181bb121a06e40de81bf02ba01f44f985970cce15ec2ca86650b1a01ac0258995128200bc193407d80d6012c04b85970cce15ec2ca86650b1a059c017819b135224e415a807c82cf165c333857b0b2a19942c6806b0096265c49b82b5005601f60b3807c93df0784035812f0096025c2cc86550bde26f44d089bb00962dba2d6c04d016e150c50185ad06ce268e5738a088b5b271403a85ad04e22ed4097806b0096025c2cc86550bde27ec15a89a313b30bfc50549a380960b924cdc9c500ea16b44d8819b1761251e0f984c686e70dcc4f989bb06ce2f8c4fa437386de0da44de8be313f902de1c18962811708845b0404d811601341b980b71336001e4a3806b025e09440034947815a02c45ea4007928e28344fc837503b6012c04b85990caa17bc4d180570b2e199c2d98bd703ca08d4503800706d611740cb815d097a06ba003c1db000e12dc0d749a3941a27e41ba804b135e118417440b7809a0dcc05b89c2928f150c4fc82f505f627bc5718a06816f01dc0f180b686e7022c0268a0d14020dcc056894716a6279c48689c3094609444d181e515da27624d1c9af141a13dc277854513f2267e239896988c221ea486c1e312d10dce0268a01121a279c0268bd70a8a079c1b9828a921b022c0268a0d06e201ac025812f03c2025c2cb86670b66267c0e4890d1385267e045804d141a0dc4035812f0096078404b85970cce16cc4d7899f1386128c1288161035d267e026808b141a0dc4035812f009607844cf809689431284327499f80ea165c333857b0b2a19942c6804d00d6012c2a281e312d206e40de8947037e05740158327978e01f4193816781fa0022026c08b172a01344d1899f15d6022c1bb806b026201345ca89a3133e059c2be49e9896a2f9a0b3c1db0096025c2ca86650bfe166432a85ef03ca2f5c11a816713bf2d4c4f2499f826201ac0f2899e93472e5404589a313d2277c05680b103ce2eda4efc08b172a268c4f480770a8602a41a182b9056207541bb813100d6012c04b85990caa17bc0f3808b0afa012c4f089a51742277a4f4c0770a8602a41a182b9056207541bb813100d6012c4f48097015a02c42b48bd293d315a42cc86550bde0ddc0258bb913f5268e4d189e915d702b40588b53176d27a6045837700d604c402689a30afa076c02580970b3219542d58b9517ae08d4575806b0262076c025809713d22f2a0b3cbd70a8a059c4e7c9e105160a744e74aeb95d627d24f4cbbf13d12f2e5eb85450f0b1e144d24bbf8b3219542f7846117cd2e4e10e828e846b01dc2a1823495d7076c5eb804b0a8a26ac4f2816108c20a3c10e819093d32d4c4f049a381162e54026813100d6267e2b4899f015a02c45e9499f83b2) (q (ReplayFast.packedGroup 6 0x724017806b0096150c2a283830702024c02089e1120e26ec4fc89f300fb09440ec8873012e12942b385970cce168c03e8108812704bc09889e6808301ac0258041012e024c0b281d91391059600081c9012626d2020c09307020bec02089c881271764000404d8a86073a000cb53009a00bc000896301262782082c54300ea194437d40938afa0cc44d24001800201344f289a5005e150c27b84ef06fa278423981cf0af90136000804d06ca024c4b182b70a860d945eb842d005e03e42a283750b3a282403b833f046a2b8c1cd81e302ca2624430409381260ddc50683751789024e1b28962809b01340008191025e01ac0258963176a025c2cc86550bde041404982b6820b012c4fd89d902090646017854309ee13bc1bd83830b5a03f419389aa809b01344b1832b025e01ac025804d12c62ed404b802f0a8613dc2778473178a06440e7c461053906462cb86670b4604bc017806b0a861514506890f1336094408488710ace02ec05c845f0c9d0136000804d176a2f1427b84ef08e60cac097806b0096025c2cc86550b5602a404e802f0a8615140e7846110e2094413d856913862dc40c841cf825e01ac02580970b2e199c2d1802f0a861514506890f1412266c1bc8b4d04a221cc08484a50ace01f605d80b90c9d0136054812f000201ac025838106fa27f44d589f5056a077404b85990caa17bc1ad82ea800301f400089a5009a00bc0e789630afa2784198c54309ee13bc193c46108e60a7625b88ea839f00bc035838306fe27842be89e308c20ad417383390bda199c2fc4001800201f61b2836906da258c4fd4001809a00044b18bb50a862f5c4b1806b025e012c04b85990caa17bc03e85970cce17e42d985a30b2a19942ff842d085e269c4fd89f7061e0e4c1a281cf13e6077e03b833e839f00bc03581cf06920ccc4a0890d137501f602582fb02090006097804d00d6012c1c1837f176a025c2cc86550bde00044d3807d13510006035812f0096025c2cb86670bf216cc2ca86650b1a0dfc054809d005e151419382fb02c627cc0ef8331065a128c000829c864f01ac097804b012e165c33385f90b66168c1c1837f005e0c9c4f981df039e0cb2193c06b025e012c04b85990caa17bc2cb86670b4600bc193825116720422193c06b025e012c04b85990caa17bc4cd89ef08c206ec1738bda809b01344f08327009a258c5e24327809a0c9c4f0433986660cb44db8349121a24fa193c04d009600bc1938bc4865726bc2b489b0864f04bc1b280a9013a01ac2a2838113e6269c0ee80970b2a165c33286670b1a168c2d985f903be0cb4000832b053b26ec48681b9128206fc04041df83ba02740358345068e0d244f58941121a010c4dd8b7d011d073e097806b065626ec0cd81bb13290136035804b06d20bec0268963176a077c4f38131039d077e0268963176a0bec1b4806b009604bc0e7c0970b3219542f78104835b26844868938820b0b9417482b1056a06b45c08a02809b0bec1b4806b009601344f389a5026204142be8bb508c22eea082c0a906d200bc035804b0702278c15a810506b60b9a082c5ed0bde199c32a85f90b320cb404b834903ae01fe49f890d136d01361b4838700d6012c097804d176a0e1404b85990caa17bc2cb86670b46165433285ff025e027417d8369005e01ac5eb804b0a860b941588005068204141a2811b072610bc0aa404d870204bc054809d05f60da4035804b0a8a010404b81d903ba2f944d082b5121a06e41728939037e17d41a481cf178d010602585970b32199c32a85a30bde0b94097802f00d6001415a810904a22f92017c04d008200bc05881ae805f2d4c017804113c100be0268041035e01fc5eb802f07ea01041938041009600bc026854317ae10b4217807f03ca0bec263857d06d201ac2a282b505ca17ac2f786650caa17fc2cc8393065212ec04b81010dd20d4203fc041009a01fc0d7c54315ce277a049c3750096024c15882b5035a2e040af82e8835b150c0aec0770685024e1ba804b05ca0bac17f8461135901fe020802f12c615f403f846116a6269203fc04b005e01342a18bd7085a10bc02089630afa0bec03f815d06ea13bc27b847300d6024c5bd415d86ea150c2ca85990cca19542ff85ef07260b94174834505620ce45c0407f85f6010401789630afa0dd427784f708e601ac02582b505ca17bc32a859900fe024e080809703aa077c5e5402f97ae02a42a28041139e2f5c0548545008201341bd802f13ca0a2c14e89d480ff12e45bd407d85f6012c03f402f808201341bf807d005e278c5a889d0805f024c03e8041009a0e0c2be802f03b60bec1b280a9014601ac02582b5094606b40cb815d035e2d5c2da41ad88ba0b9c2f681fb0cce06fc2d981ac812701341bf804101260c9e5a989e281270d940358041009a0e0c2be802f03b6012c08080970b3219542f782fb00ff0ad4172407d80820134017837f01522f5c2a2807d16b601341c184ef09ee11cc020857d01522f5c2a284a310f611843c2407d808201341c1857d005e076c1bf8365015201ac5eb804b0a8a040404b85990caa17bc2d58bcb02c2118417381911726278a017c041005e07245de89b6805f010402683830afa0dfc1bd84f709de11cc017866d00fa01fc4868b53136d01fe0208b53127d01f62a6854b00f2) (ReplayFast.packedGroup 6 0xbc0c58119004602fc0de8ba5000a065c22e80fd06fe036417d80b106ca02a404e804b000e016c4b7895d00da00b407886da81fb000c07e802e800b1514054809d0a862f5c08c8023037a02fc059818b00021d4c07e837f000a0366099897312de128c4b24005974a02c41b280010ea6012c06c80bb00da025c2cc86550b3e0014025846112e62584082c221171903660588365015202740258007140626a402d896f12ba058403680d881fb062c5d740e5824a252206cc22101e212fa05dc9c508c22682017c0b106ca00043a9804b131a078401781c916be2d2c1bf8041012e166432a85ef13d100be000898d0ea625dc05d8b4b06fe00ba05dc00100fb06ec0cd8974805f00045d1400380022f5c2a1854503d202d4045802f12fe27940398119002e02ac0008ba712fe150c2a2807317ae046405f895901e22e6c02583650702278c4f082b5000500be0f484c7016a000427784f9070601f4017806180c2261a03ec001070601041b280a3013a02d404581e917ae012c2a1854500ba260c03681d90316046404b896d016602fc2cc895b0caa03c42cf80e300fa08844d3402f80020e0c1c084ef09f200bc4c2806183160f72017c061039200041c1804106ca028c04e80b5011607a45eb804b0a861514017818b0232008c05980bf032e117417380070be20764320896512a61684072402f80c20724000838300820d9405a808b03d225e40ec802e80c300041c1804107020d9404e80b5011607a45eb85430a8a02ec4d4805b130a07740368060817700041c1804106ca02740f48bd70a86151405d8119004606f406c81d901f707744d040d9856a01bc17d80b50116012c5ac40bb80020e0c0208365016a022c0f4897703ba00ba04ac0730232005c055408b80022f5c05680b1128a04944c3407d80022f5c02585430a8a260c0c5811912da008c05980bf12b603c4071821d0ee901860c5811912de02cc045400385f6000c030404d80022f5c2a1854512fe26dc039804c80bb00045eb85430a8a260c02689ba80b700045eb85430a8a26144de804d96da0462020c133026e25c40c5898a805f0d6c003c04b00de15fc173400196a601ac0178001012a013403e805b0afa02c45eb80bb03ca27840568007046a278c02085fb0caa17bc15a804b00b902ee0268bd7005e000405680b100fa001c02d893f0afa2d144f184a3017326942be854309ee13bc23989e108c223aa03fc64d0bca178c14c405b80b6013600080ad016201f40b3890100fe01340e48bd8809b000405681ad0162240403e8167005e01f427b84ef08e601345e240078a8613dc277854513ca282419782510ad221cc50384a3097a27f4438837f000e11ca03ec07d016b0df44b1407d800202c405689e5065e016e1288001005e150c2a2805b0e7500ae42c8828800b2e2c4d840038b1619942f582e480032f5c00081e500060d94002802b098e0ddc15b89f8805700141b281e506de001c11a89630b39001e1fa89fc800b0d941b4836707ea27ca001c003000a04bc5a981af012500165a98005000600040f28057005e2f5c00384c7032227942be8235020a02aa003c0fd000e2f0c4f0400793f60df44fa400596a6000c00081e5039200bc0358bd7009600ac263827d012e165c2cc86670caa17e42f780b500fa001400383f5020e057c15a8041099101f600081e50056131c06c402b800600040e4806b009600ac03e827d012e02e44f2837b13cd02e62cb86670bf2000c03e8001039200bc0358131000e0dec1bf85ad008227f203ec38306fa281a015c003000207940e4802f00d62f5c025802b04fa025c2cb86670bf201f405ac9b713ca15f411a804113c501f6035804b012e165c33385a3000600040f28057005e150c2a2816504a221cc59d81090ad2159c4f880bb0172243c5048ae3169a1294327402b80d6150c2a2838106fa27f44f2890b00fa26fa001c00103ca015c017806b17ae150c2a28003016a04bc5a980ab00e201dc37189e1127e278c07d802a816b2d4c0018001016a251c0c889e0820b04144f14191839200bc5eb85430a8a27ec1fa89bb04a221cc096c4a313e502d60018001039200bc0358bd700960bec05a827d012e165c33385f9000a26dc2be804107ea278a002c5990caa17bc2cb86670b460004017806b17ae012c1fa82e5020e00145e44007805e01ac50689c3000e010450040d98392015c01780f917ae150c2a280ab0dc615a44c440b5928e0002001cb530005010615a83328007000c4f0800103920104001802f0a8615144fd89bb04a212dc439400380820004017806b00960bec001812f025a024c2be896b06fe278c15a83390bf619542f780d8800700040e4804104fa00bc035804b012e02d42cb86670bf2000c4f3857d06fe278c15a8338800700040e4804104fa01ac02580970b3619042eb85990caa17bc2cb86670b66168c05a81e500ae00bc098825102120014001836b035211740df81f8826307244e1837f020f166432a85ef0392265c4de40b585f60104000806b0096025c2cc86550bde02d45d480d98262272205ac06b0096025c2cb86670b460e1c20e838505f6027400081e500ae00bc2a1854502ca094459d8861020e04242b489f1023602cc05a82b912c20d0402382d501b105962b4899a8263079402b82310332117417440418002)))) (q (q (ReplayFast.packedGroup 6 0x2be210fc05516cd07e632e865283c3197431a41dd8cba173a0edc65d0c5507662f285e283af17942e441cf8bca16fa0e4c5e50b5106f631186208377188c30a41b98c4618220dbc6230bf906be31185f6835b188c2d341a98c9618f20ccc64b0c59065e33c8636832b199c2f441918cea151a0c5c6730a8d0626338854682cf19bc2a341658a1a2e720b1c5211665057e2918b34826f01d458c413580ea2c5a099c50f0a8104c60228b10825b01dc19d408f80e2023a092c0570329046603b833c822f01dc1a0411580ae065a089c0750379044603a81b68213151412f41078a1e14e2082c511079504062a1840281fb150c20240fb8a86101a077c5430801039602a80ee80d3014c034408d80e20232048c0710121038e28883d081b314441e640bb8a220f2205cc511079d02de287853a816b143c29f40b18a1e14f2056c54504c1025e2a2825c812b01cc089409380e60442045c073022d02061928004806301d40184001800224aa03ec001125101be000892680c7000449240618002248a02ec001125d016e57e818880b301545a4404f8af2158a026c5c70097192c2de404180aa21ba01dc42d0766101a002cb530007001402b8003031601cc2a184fb09de151409c811900461dd411d82ab126500ce01282e0800b000c03985430a8a04e408c8023000a00c62a285b6800b150c2a2800300e604e408c800f002e062c27d84ef048200040028063124100162a1854500e604e408c800f002e049407c811503160014031802b8002247a002c2ab00c600ac000854d0a96246449389131236088419484a3000a24c405a835e800b0014413402d82fe2b42001c0030392015c2a7854b006200cc01681e503f500c60f2803103f900ce02b803b00c500c6000894e805b2d0c0e9400584ea0012004c03715e1001e09d83d6800b150c2a2882310420ca440f4003800604fc5d7813b0007001400080031229001600280011242000e001854500ea078c00481bc800b01ac09780050b3a2dcc2a2800300ea078c0de8019037206fc48681bb005a001c017c37b015500b60028545000601d40f181bd001200044988569125900162a2800300ea078c0de8001000a002448a40058006151403a81e3037a00040028009124100160358005016a000c03a81e30a8a06e40df81bd121a06ec0d28b7306e6001e0048001000e249a004c0190022018a003c001123224a448b891103ba00cc1a480af12a20202001c4f709de15140018005178204bc4f189a5136e15f4251847313c202e4230810110f50016002897f016e0102002c0b70125000e0018005000e2f040168055001221d457b400980aa13ec2778008805b000427b84ef0a8a2464490892712620944251847312d22492003c00712c500261558239160a03ba003c38309de13e41e9400580aa00145af80010a86246c4de89a1009e001c4e28371005a025c0048bce805b26f44e283711342013c2cc86550bde00b2004cae7001226fa016c9bb056a02ec175400780aa258c4de80b5137e0d9c4d0804f0002246c0028b5f0706001c04b8009815e2d0c49d4007937a26ec15a897913860fcc1b3800112362d7c2cb86670bf20cb41a389b9007a018a002c00503b2075c4d2400581f626da000cb530001000e27784f907b10006000875317ae012c2a18545000600144bf8ba70afa01cc08c8b9b004a02fc4ac80f1000e01b40ed84a313c60d0c4f0836506f20dfc04589e513ce0bec09a86da800f001402681e3136d00160018bd7000a001c0e481e5005e00b403b8350800f00140008bd70a861514004800700ee0d0c4c180250231001e0048003176a0014000875317ae001c01781e313f604b40c589bd12ca04cc2a1854500e62f5c08c80bf0166062c0008753009601bc1b884a31342254c4b280f10442038c2d086410b36025c0568125127500260018bb5000a00045eb804b0a86151402c8077067e0d0c1a28027004a0ac415c8289130226344bb8ad500620bd41ba82eb0bd617b42f986650cce185c2f3857b0b5e0b3c16685b700021d4c225890300962d7c4bc8161172200240cf819b0446087c1d48b4680b3000c27784f9000e062c1ec402f8a86151404a402d80022f02002c005005a02a40518003039200bc0c585430a8a02745eb8119004613ec2778775047602a4576402f80021d4c5eb8987131a08d45a5402d800a00b4054809d00021d4c5eb85430a8a0dec2d6837f130e27f408c84a3004606f44df402d89de0014054800117ae13e4016823500c100b6000804100062ed4054809d0ea62f5c2a18545000e062c08c8023016602fc0de802d015a2f3407284a3024a250a003c0010ea626344bb807d169500161b280a3013a000c0008bd70096150c2a280b1000a0164020802f03922e94003818b0232008c05980bf137625b44ad806d01e2025c3ba8599043a2da2017c001000a01640208003176a00ba02cc0a9013a00043a9816306fe04b402e402f81620d94054809d17ae012c2a18545000e062c08c8023016602fc0de89bb134e25b44ad806d044203c45b1402d86ca00043a9804b005a01b404b85990caa167c01784a3135225bc082895c805f012c4b98961020a26c2016c36501520274025805900b626844b2806f0442025c5b28b8e800f00044c140058152028c04e800300021d4c5eb85430a8a) (ReplayFast.packedGroup 6 0x21c620c83d081c7105c07142f380ae149c23742ad85f20bca153c2ad054d21be02a84fd09e20f72435c1d7043521a628084f507b921861448b2f042d208e411886105fe219617d8a9a90c32a5c42cc30f152920a617f82fb06022aca413c18104bf086c2fe825e9047014c5168a3105ee28ba06fc43d0b3502061d580de80df02040374821821e0824084481f882e0cf23c2c785061e0c44557478595560c4c55642f385e628e23bdc4fd09e20f62238c5c3043511b623884f108d91a9e17686a68eeb14542b54753895e02241b1473b8b86085238cc17f02c902de2928243016d1c5e02a83d88e23148c37d470d80ae0154029870d143203dc528470d80ae014c07a80f314251bee02a86f587560f62374c6f5031e1b4a371c59b0146027c02a842d0a460ecc1ec46dd802e002c06e46db813e056413681548d7f12e42b546ad84ee2c9c341c29303b21a0a355c5c3042d199605081fc8cc7198c33246a9801600640c343cb880e0f2a353c0a30741173e2ad85ce8d2f0824343c2670211014615982f100a119e620c80ba806f00dc0324675814e0562096c2b9025919ce1348ada85830ed416085028ce3004406b440d808e0c8c16f4349881a0cdc1a4466f888a166c1cc466d831206a4253453984ca14e2333c6670cda1c5c067877a8cdb032c06887508ccf1cb43b780cd0ffd1996342869501a21a22331c6630d4e033c3554663819a032c35e465f8cb218a412e465d8a8a09942b146558a2e14ba328c3ab0a56140a326c577161118e6225825c8bb3136426d85d88a7b107c29e84dd09b218e4253453d883e14f42fa440787be121c1648406877713741dd81028c9714ac1e94457963a076c22b821685c712dc22582e3094d17d620f83f6896b12d422684a68067003c01944c58a1a17d2058c2ab098a02c429184c4816315d405844c58932192c155809d013601dc03a864d15122a64262870d09462a7a326c64b01360aac04e84c50136007c092864d0ca22a7a329c1db0c8d194625a86dc8c9b063c542464b8922192c23a84810e2215d4111464b8c96148424886408c9712441558475016e1906244870a8c7b148405bc575016d18de0b38635963a0852316c575055616aa315c1810385188e28f844d0c9d18860be825e8c2f026c0fd46158afa10ca305c1b90bd1182655f856c8bff106c1af45fd8332171a2fdc2030196085a2fcc0c9025517de29383d88beb17140b245f3889608d22f8c2030bd717ac10b45ef891208d22ebc0cf042e175c2f445eb8a1a17122f4c3e30bcf0e9c14e45e58a460f622eac07700e6102c2ea45e38bc6179434580d10d2d179606680cb0d7d178e34386a9019e1ab22ecc29d042e175e0eb860a8bab0eb407d45d18312160c26545cf830e074a2e4c649031116fe0c4819904b916f60c48583099d074615481d103f5161e2c386628b6f081457f45b5883e0fe22d9c3b301f516be03880730aba157c373812a8b5b007404c80e48b0b161414e45ab8a4602c22d4c1f90cf90dbe283836e8b4f07ac0b6811482e705cc0ba85028b47140c0ba8b0a8b43146c2b6459f827e02aa2cec3a707f1166e02a83da8b33112c08145978af602ac0398b0a8b17162c12645958bb62af22c7c5830cbd162e291813d02b215cc2c5458d8a46162e12280b08aff011406e457d837a062a2bdc07503da02aa2b4c1e70519159e02481868a8f113c29485028a8312a429fc271034a025a29ec1bb0d02184c0d484b7094e14ee26b856a85170a2c12b83308a7309fc10480968a6b124424488148a63112411a44c9886606f434044bf8aea158a06fc4110175036e06f800f01b512ee2b98222895707b414644a5875a02ea171c25d03b618ea16ec2dd00260b8a22fc1890b06134222dc20303ae08520dcc1b90315116620f843288ab102c1d681048803115432c840088af137c12e44558a0e1602203c6050c52097426e8260880b14ac1ee423b8a5608ea201c3ab01b1100628a849105110fee0c481a909590fd620883d1875604121e7c5d5163a2e7a1e6c4b709550f2620783c88797186c21843c9821e04021e1c41f07f50f06308860705390efe28a85328753035405c439b870e10c21c2c10f06fb0ecc080437784ce158a1bac71905290dce0a780aa86e306a40c441c9839206421b7c5db0a5d0db62ed853286d7112c2564367874e0ff21adc1df02ba0ae4577402f827e00ba1a8c0c500810d2621483b301dd0d1e257836080cf00f403343458766102421080ee868702fc09c812301250d062298502867f10642b142a9855e0aa42b1433d875602ea19dc02301ad0a9e153856286730524072433185160a341348330866702940a9425183ce07f20abc43d02ad04be20b856280d70944097806a86630824585432f850602aa196c3ab0ba10cae20b810485430a842b14327971219a2186c02705bd051e0a3805885fb2c0408142eb857a0aec28141f583ea0a32174c5890ad50b9e0c581bd08610b9605e8bb2847f14ac11c4237846e13d411f42e188ea0bf216ac04516190b3e2a28b12856f0c3c18641038a121162035c06b0205014602882e4856b014417442198a1a086210bc50d042d086e286821a8563142c1e1429d8a160f0210ac50d04290a26283853084fb141c29a42618a160efa12fc50908b509762848454846b142422b42238a1e)) (q (ReplayFast.packedGroup 6 0x181c13049e1808604aa047c0dd011d12ae58584ab02111eee26884cd071e13023d6c7ad13c21eea2a0c6450c862cfc55f856b0ae2135c2a04aa5896e14742b54a998a3a12dc1744a95871a12dc2de49a986fe046232ac41d1205163e4d4858f0ca92a2606785e88f9f1f34104810904e215bc26d89e28b2b16543e74a5195ae1672047c08f025529261d38ac6943306440eb821509b60db22dac3a70b69284e3ae83e307ca22c21eac6e707a9283647283a711ad1d763ae874b07be1d522fac0990be91a4606f8690802b01cc00a89f8941727c404b4a09803205dc0da80aa93ff27fc4fa4a0780e6007c0f646c58d8a1b0c4fa4a03883e201a500c38d097927fe050811093fb09a40ac813d021127ee28385da93f30424056807513e127de04c815893eb09a44f8802913e704340f649f1841e084401449ef80e601c409549ed834a02b209bc097026e140a4f5c6690c1a2b1a4f4c50d0afb0ca4256453d865214f225ec3eb0af9113622684bd0a8216824f3c4d904e212a41fc8977834a25da4f2c2010429278e0bd821493c312dc1948ad313b2129c0d2827109ba02b407c8ac686e30ca41b881890cd206940d48abf012e09c44ec49df88320cf24d4c4b908fa132a2fac0a502962c7a256c6690c1a06240d4841f078617d407c84dd09b212b45bf81a513510ff607c83fc8bbf177c14c49d9896e129c26b856c93ab069459580968bf314344e241c58a1a059c0c48b1d009608640e280790bf127460bd81c0939f14644b049c58b02177414c49c38a8a00a410783688e930fb41f4874893831f0c47981810e77121428a873a937f0ae408b49bd81f225a239dc82d15a2196426f873a9377107c5bf41c98a1a07224d3c545134d268e0c089a2937306044ca49b78f7e0d3442349b5883e243a4d8c18108b526ae28e89aa935f14a42288502935b141c40287e710161f4c20f8515135709dc5bf41ed961604240f68110931713844c546ab81921aaa4d4c2710159187630e8532934f082432849a58406268e0b3898b963a076c10c898b0205268615c899f808e0b7a4cdc5070cbd265e16180c9132b17f42cc498d8a4e0da24c5c2c3019202e24c4c209050a025a4c3c52906d1116e286845a896b12f425a8b410b41261658e81c0930705fc4c74981960218e2339c5450ce525fe25e851b0ad525e60be8ad087770eec327497187c225c24bbc0f9015925d60c0895a92e7082429c827f0a4a090c09a82388bfb17f410d49718a2a258249fc683127d25be25e8818869b06040e0c203042906de165850b0316059c1fd81b703b60d340e0860090d721ac0c8496d831206a425a496b8302086a22dc45b03210e061c080aa92d30994104827f0211259656581c48b8703442e1496384ee2b822ecc5fd0431170e2ec85c292c314341b6495d8a8a08242a3431b863600f4191495b8896256658082348cdb112c33643778a8a0dda3c2c78507b5254e1bc83a088e311c4299495180ee0ec405d81050572034c014490580ee00a406b8904929f0fa41f687468753105c16d83a89293141c2848814928f078c0894945804a004c06e42178256032410b4943819e085a4a0c50f0ae6158a49fc51d04ee15b249dc52707a524e629384728b6f14342db4937973e2cbc416493388fa1afc3b7c76f0cf9195623e8654828313f427883d2818b05040628094922709dc3ea45c38a6619642e18605122524c622484770b7d24be59f892d8c8a132a495c38f09951afe28d86be9253112c2f749278a460f4a492caf1063911c6238865892470e9c2fa42e1876e140a15bc2e1056d00b6245802c897f143c25f4921814a0562166c4b7090a0b3248fc27510f10b5e16b836286eb0dd455e491b8a0e142c40149198972168248bc4850d77160432c882c879b037c35d437186e20f3248ac16d03d6044a489c29d09c2085a1fdc44b07f5197e28a836c8bb7176c13e447988f2197a2e7c5570b9d130e1c384c2855b0c04156453d896e14f2328c5110ca1240e2078902916f102c45b46a787ea1a9a3a9c41b0ea524460f48aec8a6311dc298490f84ee2c9a0fac14b03e90e16207838482af04fc0ab490d8a8615140458025169e029c0ae81430005006e05080550036150c051815d00ae2e0c001490b8a0e2b7a484c5730b55241e0ef8119075a241615c80b89207043c07e49018202140458541ef870607bc05548b7821e0e4a414c50d06e117be0bf85ee8f0b192c373476f8cb620b223dc47b02fa14c23b5c5010479162e14f858a8ed3052c216460185961662247c48708fe123c47d44c385f60c2a260c4b9096e22da249c491090222e2170c49305c10ade2498a47056e2922249c8290f0911a6249849111690e4e1d6810086d3140c175834b88a200a2166c515166e15aa09ac16d02690ace159876902fe1daa159c17b02fa1dba0eec0bd045603920cac52708d102be26080a90985014625c856d0cfa07740f0822509be118a01ac303069600d40578369056601442f68b75032a180416683e3072523ae0aa864d02a5197e28b84490cbe0a2243dc417017109861d3826090eb186c21b48738ad62b04299482381920fd22bec57d086d037e43980de8d4f01541ed80a3013e115421646638a02090206fc82301be1a9a188c1510cc50c2e188830706162ab2188caa106222a92439c2ab0cc9) (q (ReplayFast.packedGroup 6 0xd9a357c50115aa0f22321c10f13f918d620e862e838b103c087851d040609a40e28b7f034a1074480462f896e2a945a084a88c4f012c47088d704d2189c35788d28c4f012c4018269021e1ee40c088e10a121604334897508b619ec0cb84751082082458581ed089a069409a817511be2b6c2948bac8b2b14242ca81811431188640d834d10ad171628488090b8a26da30ac7f9069a20da304c5090b910f7e1ef827c8bdf11ec476447f8b320ef410d43df959e17ca1b8c8f911ca1f140db88c6838f189c2cc404b838e0f7c3e0804b12e62124405850d0406059c58e89e28097071c1ef88f304d2012c462847f04122b64471880b0a1a0dc223fc3df038e212423f88d50832202c2f4c2030bcb17ac2a0c0c907a111fe1ef81c70bca1f02025c1c707be226447987010dfe143c1348545083615044248209096212dc02588d507560cb44d3833d075222bc15e898713ea23c40ba851b08fe025c26682710b7b1824321404b838e0f7c134850b0312012c40585bd04121f0404b81a502f6070a2a0c3df038e22642a088f28bcb142c0b38b1d13a2202a2a0c277096e24fa1efc1c707be20342a08973109626c43e14541838e0f7c44d87c3101a09a40c085090312116c025884b0bd2070a1efc54107be071c13485090cd22afc30681970f5a175e0be85090912256a2a0c1c70a821e3c22585090bdd150620d817d096e142403c866c896309a401189f287bf143c134810f0a460e141d985a3085608242f241c7838e25cc2a084b1102621443b082030f120f7c47385d711b516be06485ea896315040e389730f2a0f7c30a85ae87bf25cc2ba850f08321c4432e83df0961185628685810cf609a430a841f09c62a9441e461590861d5c18a88ce8b5f201420f85ae8a83071c4b987950c2a1504284852312e615d40b38b1d0c0e1d04317862108320cf408383d1058611d406484568c5f2a243174621907e0d343db45418a1215d4134854102ce1abc58e86210c6a06043cb871f0406250a31acb1d0c6a086c10180cf0e6518863d986ed107118563ca8509038e148c2ba879f14061e443978189033218544008419067a041c16184750c4118561f186148f3f1e540e382690d5e15d43c6817d0a1212344ad4795838e1e2629189730a1e09a40878385076610ac2d185e5842203942f24741908a0d343de46ed830226122d7c8130fa615d425b8aa50cfe160c266848d88ea088a1efc41b0a1e19cc291832d07560cf41d4810707a20b4c24d80d3138616bc1ec43cb87be0f2a0d7c48d00be06bc31044c9899215ba268cadb168215c20e3c26915b213440e386ed0e82107c3c4853d10261f1c28685810cd219ec306890f10a2082426c81a502f62b323c4c41f11921fd428685810cd219ec3068197121e20d4104853b89b2069425b853b09511d0647388bf100a143454a46ed84d2227c44488930afa14343f345418a46142420c833d020e0b0c23a8980836f0ca40db41c78a12134413481c7083e1abc2a087af071a2c8a2a0c509032219a40e781d70c1a15040c081c3034a279426cc41f012e2c2c13880f916fe13641fc45418b02186c3fb838d15e5071e56c84d10a12071c460838d0912117a271c4b70e7d1346271841b15b227dc37684d10bf2204a268cad90836138c4fb86ed0a8a09a420d8741096e107c37185230a1e1cfc3c4832d07560cf41e880d301aa0b4c26889f113ea270c085854102e61eec1ec809708ea039411780b48f1317e43ff47418bf22012376c5230a1e09a444f88930dda1f9c20f84b70a1a160439f867b111e2a9435f83ab067a0f4406980d5105622744ae89c28e7f107c285858110fe19ec29d471d84d21abe28485810cd219ec30681970c05138e271860b8a122712301c41f089612dc2b889e70ad517be0c481990bdd17a60d28209012e16f61388ae0838f14242c08645096e071a271c50915b227dc2de871d0f461e943c4841f0896182c3d080cf09c617a43ca86030412183455989fc8c1712dc357841b04d20cb419e83d101aa1e7c169835d13e215022dec9f70a12106c56c85bd083e1b8c39f88830fd21d04067860a91072b64134841b13ee16f420f86e30e7e142422584b710ff107c2c086690cf618340cb85710b6a12a4138897689c70e9c20f851d154a19ec30784e30b6a080407c89fc8e7f106c39f87e911220604196833d110a0b0c2438b028e7f1424291841b0a1e09a425b873f065a0eac19e83d101a6035416989f1138615041ae87e1110611dc4ba473f89122b4a2dec509112a1cfc3f284b7030216f444680cf10d516f6196833d10fe0b0c243835d0ca618e21aec4871255071e24484cc80f30c942848191039e071c03c81c3031206642cc84a305860d742de44d18a46106c287826907560cf438880d509a2168a571c62902070b0c0814adf8302071256dc44b09512b661c28ad5885605622d1c5450b4607b2268c2d313e101fe03f84d0852713442f0829287970e3c1e5435d870e0d7239bc18f08c50e561ca80aa8c6f060431b462f8e460d3439b4315819e17c20d7c62f035e0c52569c88f0fc61e8428489748c4f18343134ad18a12256a300c50b16021802047c0110046023a09bc545026d2b0e561853295970fac45445e18b0617821cfc159014e0e7a0efc37f03bd2b061da8502956703e42da4aaf8c22) (ReplayFast.packedGroup 6 0x4443c7813706eb1454047434d8f6a0f9c39041ed85a602e209bc1110096203a088c269022204dc1a6837507da07b420f87230a2a14240c08b7f02ce062c1388b1d0376042410a80f909c20fe21ddc9cf0f310b3620f82cc811f112c047434d82220dd41f6872f03db1c7409bc111026e06dc0f6841907560d341ba83ed07a202ec38f875901920b0c4dc434d826e06dc088878d100e1ca41f6828283db04dc0db81110a2a07b41a6837586ba0442141c17d09160f7a0f6c1b7100e112c3c68515011d04de08882690a1204dc29581ed0a2210641d585a3021e0a0c28a83750e3e0fb41b64375875606041ba83ed07a202ec4cb875886eb14542a28651088e06041d584710a66032432c8ae301710a0e13483ab0a5614442d1810f0a121ca41f6865e83db04dc08881ed050614541ae834d87c20d34468435d8a12197a1a6c44b00590a0e28487fb07c2197a0f6c269021e0e1408481ed085610a414280190b2d04de0888137038a0a0c20c82cf0f461e5c38f827707da0dd2167c3ab02050a0e14189710f650a0e2ca89b107c220e209bc111026e0716134810f038a0e1209bc78d0e520fb42ca4111809609a42a280790a22106414183f107560eec167827f0a7225a42958183021605cc09b8111015210b420f834d02061f340bf84b714fd040e2848102869b206c2eb8792859f09a428883ab0832142420f834d08b603e41ae818102ce062c0dd82cf07f10d7620f82690f9a1e6c225851d0942069404b82710ade19ec33f860f0b060f0c19484a30f620cb41ae87aa8943107c317445b8a1204242d182710a262dfa1a6c2690a220eac20f881b0fae147422d80f9069a069404b82710ade19ec33f860f0b060f0c19484a30ff20cb41ae87f2869b107c1a6445b9036042458585a304e20694293896f09a1040e0c0810302cd0eee03c83ab0a2209a41dd852b0b46042c0ac43bb80f20eac14184190096142420f83bb02ce1604081867b03021e9c487879a87771fac4d587d68207076c58e821b042a032426f810301710dc64e287ea869b206c3eb844b0c5d0b3e26e898a850701e420c85110096151414183ab036e20243df88ef03020b3c42385390a5605cc1e887bf030214441348a070a8a032406a821b13fe171c2a381990bdd0b3e22583ab083214244d2428380f21064288804b04d2142414183ab0a56168c08788090f7e23bc0c082cf019202e41618b010b310b3e1d58995058602ea141c04b13fa043c2e241c5885612aa02dc04900b506de1348a070505023e245897880f3012c134807911ea237447e850b011e1404100820910a614742c0867b026a23a41d384ad09421cfa09ac85311fa0f2420e8aa4811f01e402588f511ba23f4134808f09c623a2047c70904d2043c0848b0b070a17d4214857a80f3012c04787c5101e01e40c0820908b6213203cc0790096023c3e2880f030223e4225850904d206dc506895b0b0219a40b384750cf6065c0fc844d109a23dc29c81a5026a12a4259846c836f012c38282ce80f3012c04787c5101e060447c86270a1209a432188e506e20644334841b039e183431581a500f22c2a047c04b0c4e142413481b7011e1e4c3e6844b069a1404104879b038a1efc1d381f909b1071602587cd089609a408783c9083a17d421481c50d6e1ad414080aa869b012c13483bb0f7e0e9c20f84db01f216d41a6861083f3080c28e81f889b725a4084879b04e2080c28e85a9164d0eee02586b7059f09a4141c10f16160b3c0f6813504d2043c585817502120a0c1c284291411023e0db8627011e082410085010a1218dc025850904d2206c3eb844b0a3a0eec40483a703f21366308863b0cfa180a1ddc04b1036112c134810f079210742fa842904331b3c368826901560a040e2c9ed0c5d023e0db862700961424134808f038a23bc20f85810cd219ec30685b501f225a4084885704e22c9a0e2c1c50a72069423541c58896012c2848269038a06040c886690312075c306819908d6069426c8847040614741dd821888d71424334819707f7112c19bc4b70951071602582690fae202420f81c501f216d40dd86811549071620f844b16160694317408f8a1209a40878969021209c4047881b10ae06040e2408f84d2043c58581a5021209c420785090896023c2c08adf07f619ec26d83250caa15ba047c269021e2c2c09a81ed059e103c503808f021e25a43eb8269161605d40d281090506282419b8635120506de313804b0a122b640db87930f7e059c1a6c60715121c920dbcad90096189c284819103ae0d3410082090c42171428486690c1a16d407c83a70322075c134844b036e193c20d84ad0e7e14742518adf0fad0d3602585090c4e19a4306819103ae160433d8ad904d211ac40d88ef069a107c2da885701f21f3a235c5090096189c33481970c1a06440eb85810cf62b64134844d0c0218540db88c30ff2233439f85b509b225d429484b301f204d423a846b02ea07b230ac2690096189c56c85090cd216043068191039e177430a80f90b6a202444b89d50c5518560258ad904d22c2c0f681350dd91806284857d0c02060440441b78b8a06dc30a46ed88961424334819704d22c2c0d284a90966160433d810904e205d4226841b0dda107c5bf851309b62b7c239896e8ddb24e44764367827a12aa03cc0f900f2))))) (q (q (q (ReplayFast.packedGroup 6 0x149c1dd852b0146027c2cd842d094a0b0c1ef840b09e6023a1efc4790dad0eee2e286c70d721a244858657157e166c20e86be8433148c28985c50b36107410c86cf0b161af210cc5270b8a0f7c10c869f0b36107434a83e109720eea2c5c3e10c3908662e283df0b361074289821887bf028c04f859b085a149c295852309ea171438786f70dba1a9406783e30b42297436d858b07be05522d0c6df0142027c02b86eb051e2e7c13d85c114ae297c55f84610b41173604f8154847b13fc278823c8b0b161429745c58d861bfc0bf86e30e761c0a2dac6490cfd0ce604483388513103c14444a5881612922ccc50d1291165e284858083ef07dc055459583d2167a2beca5d146203c4535453b83a607dc0894533807a0192271c0eb04790b861fc82e089c3140411d44dd89ea0f6200ac26900e601d404c809b0662005226dc3a7056111be294846e89b3030c09544b1805204344fc44ad8a562b02254caaf1245069e0d381c289470eac4c644a180e601d4585447180ee11c2245c24f047111fe01d80fc88e30ae4014445b8a1a246a226c9a901f50ea629483f90a0509d613a83a882cb05ec0b242e18a560b821fcc20b041a00a21f4c51515850eee28a8872877304fc0ac43a990be09ec417439794261d7456588d686eb10641d8802901a604121b8c0890bfd0db6325852b0a0208e21aec21305d50d6e02380dc84eb09dc13a8824869b03b420240c18182030c281433988360d1a19ac76f0ee90cbe140832e86472bd41ad833515f50c6e2848916859f0f6419c83d2859b0c8c18d8af08513043c07d41c7838e2b1a141c24f047901e61658078845310841c241c58c5224b20dbc02d02eb05440ff413582fa1e2a088c5210ae62cca070c2770b12246203cc2c91149012e1cb80aa805b0444016807911e6012c47a81350a02080427a84ff0412202c42485eb0192038446a813788320412070c5190a0e160432c828908ea17341dc862311e211bc1ec818d01c208a209ac02d00f223cc02588f50a0e1bfc38082690a8a12c409a85110832202c09b85810312212433d81a9089a23c429483ab07a202ec06a8368826f10642f44135822200b403c804b11ea23541f3875a822300b403c804b133623d203cc02d009601e447e811107da1d82088c02d00f2012c4cd88fc80f304d427a850100f200b40888419026e0fb44a783d101761bec34e80d505a227c209ac111026a10641348a0700f200b42a281b70a720eac32881751336253c05d82d105b227fa0dbc111083201e401683ab026e0fb439a808f0e5904de4cd8078826b01e401681b70a0208243578135083204da0dbc079005a09a408881c5036d08661f6861c836f141c4cd83ed129e1d5c196857d0e9d04de4d6899b011e0fb439a411180f200b4088899a826b141c2c0899b0cf60f8441e888f136a233a088c3e107da1d42047c20307d101e6016804b102a1434047850104020824429807911d2107c54c4079805a012c03c841904d2043c1e4813501f610a433d86ab026d023e047802d009620542868269036e23a420f8581031219a433d81a90c1a14ea047c02d0096205428688a1011e0824429851d04ee1abc4dd88e8811f00b402588a1102a143403c85110e121c2c134854509620714474841f0afa16040c488cb0cf606a4226890f075623ec1d48852805b0864016880d0096116a016c2190222084410782010a02023c20c82cd005a041405d80c901aa0b0c16782830d621acc390802907de0b443d442cf811e04442808419005a041406a80bb059a0864107872b0d8a0fbc16887ec805b0b3c01682cc859f044410c82cd04121f4428c836c859b012c10c8111101e140404784190f8a08041b8408f811e0b3410c811104120b3c166807904320d32167c3f9136220ea047c07904320444104878f0fa21464047421982220844107850100960864167841906ba041405d80d506ea1d241f682d10d421a8c4f843758e2a1c4c3b3802907d60b4445d435d822208641ae837504120804284819103ae08540c083ba86eb0d74167841904320444280804b02061f321aec2190a12012c32f881a859f0864088820900f20b341f08801107e26c43db42cd86ba01e2141c1810bb2166210cc283005a0862141c2190222084410784f50a020a0c16683ed0d160b3a166c35d04310a0e10c828307c20dd43c5428388e2086414182cd0f1911c60888501070a10ac104821109ea03941ec402d889600b21f4c5af02090b3e20c83e907da1bec08280bb0e4e0354168802884330b3c10c8079022208241008501009609a4238879b0f7e107c28e847f13d21ec223fc32d0f5612dc1c78487162911c620c8370859f012c10c871d10110866167807908320444104820f040214040258269116e043c07d841d085610a409b80d5043210641b886b512a10dc622585091345086622582190fad0b3e03c8419022208042f2850900960dc209bc419017204ac1aa89068223012c0888137059e116e4e088f8859f0b3c225845a859f044402587c508e204dc20c82ce889f149c281834b889e0d2a238c137022211c43e181810e7601e2238c44b00f2116e09b802d8a2a00b21fcc5090302059c58e81db08fd0db6284836c87530ea44ae89af005107162888269075a043c2d1852b038904de088813710190f7e0878108826f) (ReplayFast.packedGroup 6 0x78440d813303c2206c23a851280db078440d81510fd201b42928521122616a440b406d80fe078440d8573020e11d420e806d02c3044440b8093897216d435f406d8d9a1b2c03f842506e607540a887e90e5e10f436487f100d2017c049880107ca29140ff81e703c607941c48391037e28d45148a2504f2058403640938fe201fc21081510fd2078440d8573020e11d421e8415075602ec0ba809306e20f043fb41e19756175a03fc07f0ae606e6200881a80ff1cbc0dc807f0fd205443b8844506de206c204841103c1102603f87e906de206c0dc81510ee21114397840903c3200406d80cd08fe0f943f881e1102511fe397861702221fc4034805f142d102603f87e906de206c59683e787aa0f420f0cb2d0faa044440b84b908920784265436f837201fc3f481510ee21114397851508120dbc40b858f07ce2004409847f0af90dbe222836f0b0b149c1d583d286df1454397880107ce0dba204c4110812200440383e7074e03342c24445888a2eac40d444588ea041c099c5210902205a03fc29100fe11d45d5881b0266041c292824480ff06e403f43d587560f520dcc387037220042088444856312bc3c841b98e5e0e1c2858445082a104c20487710fee201c06681b90561185e40b80af09722982158c3a705620b2c40946118a16059a2fec49508f6205a0d5c7710a8a150c48681ab0fba03fc40345e986de206a183c30715550e761ce84448b2305ac2c845e1896e12e447f411388a2044a0e2c4b7038a18e22dec5bd099515f625c85e280db01b45aa4577875a0fd42b6c4210f0914c61ec80bd059d07762fe853082930eac1e880bb008e0b7c01282bd05720f4c1ec8149164203940ee80030ca10efe28c837f8a0e19aa11ac17f0441078632381e10ad908862868189032206640eb8035046907ce1f683be828b29cc53b822114c503be0f98453163619c2049c37f0af9022e049808b028a03ba249c5770cb9025605f8094827302fc09c8094811b00fc046448f891e124a1e0c38b00fd07a627284ef03d106860d08a871502066c52541a18782289c0d08a7485b70b6c43d457d857205721c0c5e1099907ce012801301ad01de03b805703e60e0207bc07706fe167a079c57d01e6294c07b8a1a81e703d40798a14860f0bbc1838a408bc711dc22485e88b9f11f440b45c980f625922cac2c3064a0ce2278c50b14a10dc62578370847313fc2788238879f12e42e441e9895e1932073c1e901cd0bee0b9811285eb0d3c1ce4205879e0812177c2ef14760bec55342ef85de0bd452243ff87ce0fb446a43f7923e22820a1c2670285067e47c83e311c1001e4eb800712a906760ce8a7b150a066c519419d87ee067c0ce8a1c87ef29cc0d08a208287098c0a18096878306740cf8a1e877b0e9c1e083f6815710b41de80aa86a70bec1778a3c825b0d4c1ff812c8a0b0e3421b40b7892202da23fc2c306790ef62a1809d013201dc039847e872f1424336430b895e2b72078c0f114b50c0623a8301061502de32080b708ea026425d815886c703c452b40b788ea02dc155863d01610c6610484a085c70d8c1af82c3064a0b8a159c08d03a504d6242847d1021019e00f8075001a01c42e78616807b20540be8792806b137c10a40078a0a165403383e70c220fb407b85e30a220e5c034803d077a00d433380070c42054c05481f70a220acc0658134806b01a4004850f02a218dc12789db127a0c644e9803513990ef628888d502fe1ff201ec0690c8600f21cbc50f0a0a03dc48e82ab049d019e07b80f30a1e144430e83bd0c460e5c31a864f0556019a01ecaf10e7a00f44c8464f8a22143c40188dd02fe190c155891c8c87002439e8935133a0c644cc8035132518d6287824f0bea259a1dec50f0a22054431b824f077a247440188dd0e7a260a30ec6350c3918de2878151049e019e4ed89cb00ce2472282c5950a0a143c39885110eaa0ef43b1817f160514162ca85050d7518862ac85510c4202aa31ac50f07ce033c06687728b7f11242df462b87ce12143a34627890a229a311c50f07c6033c407400789ca13ac09f80068c431094337461d8a1e1444401875501961dfa30ac77f019e1dca2f1c0c90ab2156c28889ef0bc5184627284eb0e2d165624485950a1e124440a80cf0ec5165628785110b0f122424888dc8adb147c39b433f8a2209bc19f40c1818200a2241c1b304c50c36008830c870715b41e842e185c200a2112c3830b29009e13d85190906009c2c3882c804f063c1124019804e007c00c801104d2282a2f2c4190bc918361fa84110adb011c05d44d587062cf2269c4190171129e26981a9094e276426a858889a719fc0c484d30ad9180e163825c86bb12441ae460182f605f440a435d8912120447d412d86fe04b2129c20704a507ae013802506b905b60a48ae4824b05b40f581248beb04ec0ac45ef80722c3a2d4c683123115be2d4856e8bd3132c329825c8bcb0ec405d45d9876e0f622ebc5070d7516be49784a68b432bec1e945138ae6041a017c02f07a50e4e205839288c3107421943df84d20422102c20504a50896103822487770bd4554421980ae01545378a6508c229b2047c5230432023c36785230a561b7c10185af0d4d023e10c85270a5613cc051809f07760f7c36c859b085a102c0474479882e02ea1efc2190a56)) (q (ReplayFast.packedGroup 6 0x3c436f40a18b8a0e1402b86d30dbe1b5428a841f0b15009e00d80f30b8a009c05086f707c605141c286fd06de11620a2c51d0b8a028c04f841d085a10cc264810f0c3209c455f83df0ad613fc0b040a181e6171400d802712160fb433081bd014211842e240a181e6171400d802707da242c33081bd08b219643028055070a1bcc05083a5053a033c36040278a3a1a9434a858b083a107c1c28698803703cc2e2801b004e1a54078841d083e066c346869907660db2078c5150b15009e00d80f30b8a0fb40f98661037a10cc078819b004e1b4a078c0f30b8a006c02a81450a2a162c20e841f033603c436a40578cca015c02a818e8337199402b8055083a063e05e852b080a0a7c331414581e6171400d85190b16009e07985c5083a015420f802704f61b84078c3b30143023c1ee402781e6171420f841d0142027c10e828f00360fb402b805307d212cc01386e106fa21bc1a189390dca063c10c83631445009e07985c500360fb420f8abd0cae172c20e80a1013e0874147851900a6081c113835501e20d0c437837d004d006e33282ab0cca015c02a801b0dbe0a8c11b401b8dd6199400d80a1013e015c02a8053043a09ec14789c7150628ac0cd81d102890dbe30d860515121b3a013c057004e09ec37c852715890db602a83dd070a149c34780270d3d03ce33282ab01e50d5610e824a82c3015c25984b912721c3a079c35501e6166c20e893302c21a7a1aac6a501e71994005805500a603cc00b833486a7015c3868a58866b054406b432784d220820b0c0550b361dec20e81608613037407940bd80ae015405e840485e714ac37a416180ae0bcc49c847502c10c1e02389e08607142449841e183c2291c1dd8aac83c3130c0f08a42839f073c0d342f9891211a217ac8e9083e23d2177c4b7094d0ba6133809685c314ac1ec877b09f214040f7c4ad05c103c60788a2a825f01d40f740c18a2204ba01cc05300720302158c28713e212aa14bc489046909ce284898084d709cc2e9413b84d609bc09d815a84f3116c570411583ca0452136c4b700a108ae3f585d7090a1f9a09dc26f0276109c2a7855b0ac2157c475413b8a9e156c2b0826f0abe23ac09d83da81a3034430a80cd0196200a068c7550e3603443984223864e2e620fcc08f0df507b627a84ed09f6140417d41e984f62c9a0f0c2f906a5075620981e8837f105c0f640158042005209cc123027106e61d5860c835f09a425841ab84d614ea0d1c50d03f100560068014831b082c4d74175808a2ca20a9c0d701b6011c252413380860ae41aa82de81c30de417a40bd89e61daa03fc07f05de0bfc17b82f1147101fe03f80bd06120c0c51f40bd95420c3c51b407f860e2a8a028c0510371017e0a4815e80a3017c40688130a1201443f8838f090e117a028c81300fe04cc02887e9017a05d433d86331026142403f8817015e112423b84b90a3601b4070891908c62ae420e87d504e2063429b836c817b02f403f822308ea054c3f88163102e204c28483ce82a7017c40687f7071a0bb41d18a0514021cba05ec0bd0fe2017c4098509101a0e3c25e872e817b02f44098509044611d424a8817031216fc22f819905860e1c2fe87530f2102d605a802c817b017c028815a80ff01fc39740b5895e19ca03fc05f101a0fac3f883e310020cb43fb838d00a21fa403f8807083e2bcc30f86250b06076414b84cf0aca054a03fc5230a1e017c40686cb0d9a150c1d9807f0e5e0f8c400832d08aa12943fb82c305b20e34409857d102e12541ec8531016a02f411584a280ff017c40681a30fe1014603f880100a20eac0ea87f100be20340d5881b0a0e0cb43fb838d037e24ec40b85cf097217420d5c05103aa1fc403f8801075615d40b18813102e01b420e892680ff01fc028c05105d2206a028c1ab0ee20cd420d826d0aea09e40d785ab02c6090c40988170faa14240c78051097e12bc0f0879080a3147c2a287dd04f601420d7c7f1035e200402f880d071e21d402f880d080e204a0d7c05f101a1fc41c7872f03561dc419a841b04da277c1e882c3008e01944098001035e0ac425f43358fee266c40d82790aea017c406838d066a10740a9843109ae146c30d88170c52058c3f8860310250cd63fb899b103615d402f880d071a0cd4403841f0862186455f86bf102e058c1d18ab0866b266c40d83b3124d0ba62838bab0bb506ae0d581750c3509e62ba848c8357017c406872f023610dc1c7838d0fe21fdc196880101b6033413c881b0a2a06ac32d861084f315d40b1861683c32c0423d41d580be068c406413380be2034099841d083e249c1d988068267125436586cd09122adc1128132837f107428a815283572eac297416189660cd20a9c813091201b440b8153100205843f885090b02017c406838f0c3610c40d1c3eb0e5d058602f880d065a1fdc1c685970c3610d20a9c50902a612cc174415380be20341e587f100fe17a4099c163092a15d43be846c80ff017c40683e30e5d01b628485890d7d017e03f841d03c2206c099805f02c21fc202fc05f0faa068c036807f084e054a0d1c1e1165a206a02fc07f0a3a06fc40985090e5e017c20e8b7f02ea09ec2d887dd04ca1424099806d0356078440d85730a1e068c22f817d07161e4456487f6837f01fc20e86ad0fd105d62cb88128267) (q (ReplayFast.packedGroup 6 0x5ee40c817b02fe23ea0bdc1990a7205ec0d98765032e086a0ccc8ff0b8e066449488fa832f032406580cf0f0e237c20c83ab134e0af405c417b91fe14e40d287cb103205ec0e185bb0b722c740cb89e309be0cda020c3d307b60edc02043af8a120eba1c7c38f10290cee008833a81ab0354049403d807a18043e4403d82fe00f2051c14b01450e9620c805e834f0f8c1d24165897222e2026c17b034e01340b243cb8a1214343f743898092010c18f43198a8a0c641c443c5850e000a1e0c50d10d5097e0bf825e815302a40fe43bf96f205621dec3670d0d0e8633a83a0874b116459285e6871b14ac1d242c5858a0e3445143bb89020f3a1d8c41f11550ebe285850d0ffd0eb63a9837105860c9425441c5838a16542d741f38a02082c1068383020a07cc06b42c7858e0e8a1d4c76d01961c921d2c20d09c50e66076813f09c210121cbc39103e50e5620c80d5060e134a1c8c0d505b2134a195c32b05be03621c7c47710310e2e0b982b2871308240fb41138226245423740198366006216bc50107050a3e568805083df14040f741f3851e07ca042c41b010a0b5a1bec10d16150de618e849e865f092c4ed408d811a0c7a03ac40b065d005e1d78016803701d400d427d87da09f433081bd0a0908be295850307b208bc001424384861a1a04dc09b03f90dd600f802108a50dce46588e9065223f21a0cafd06810dbe24488dc86c3012c57a431b85820d82162c38b0635027e04f831c804f0b1401342fd8a120bf20e3c2cb038d0d2e46e83e311e90d1e18682eb08a50b261a58346857b0af422942c792a60d82162c2c711ba0b1416488ca858f0b1c16488bc82ef2aec0bb4305860a2a321b6c351028e04221aac49f06a90da620f83bc86c702bc2608a9e8433149c10c847286ab0be402e4025859e00942d043538a4e14c20bbc8a5071a22c2005c177001611ca1a3c743071a1d1217fc2ff068d0d2e1c7838b0e990d1e54b886514610a8615b8056814b02940aa41e1854207821a1c4b70b790bfe17f8a2f05ee28b217fc2ff10b10ce60548b8685f72c1c1d0426187560f44291853083ef151c10c81f6841f01540f182fa80f3179c13080c900f1074e03a807103a5050e133820f03662c2c0a18094865f0eb42268392838305fc0e0431f928e074a0d7c753035e0dc218dc38f118900be054802e84a713d412940c3878a030a0dfc3af037d00c62a7854b0062074a0b3c50902cd017e291805e805f027401743118a4e0eac16743098a4e0eac298840280f30b0c03c42bb88220aea182ca6701ea28aa180c5190a2e213a170c4190577149c1d582b18a620f42156c025076a0b3a12cc52d04b1030625780c0840f144410342a186020ab451b8305147d030e061835a85370a6c150424181d6090214fc52b075609ba14ec32912d90a3e168818e84df1444281854d020909ae206831e84a7140411983dc8493002411bc13b03a508d607580d6844f06e416f8080844703ac11342138eee17ec3a3416988220f9a02bc05704b222d441988670a1205a43bc8223115a08d4334416985f2015c12c88b5106605a43f98867042622b411a85c10e3108d613d8abf17122c9c20e828f04a5084e433850904f614744dd8151116105a602b82591066219c443816904d622b20b4c259110e0a1c433883304f6092454789c9092e09bc02b83ab0a4e09643f988b50de214441fa81b901020324069823701be0b0c413821302d208d43d5426b8d5a09ac20e828f81f20e4a137c8b1083e1ab212cc2f90bad088e07f822280af015c3f9883311520c543a5405780ae189c2eb40578636015c41887ef04de09644e7426f8fde24dc067874680af207402b83be80f3106c03c42598c56189a121c0c50481081e1d58206846f10642888105017603540f582de846b05cc02ac26f00a904be57e856680af015c433400b801604ba113c00b05c107be00581ee82eb002c0ba422580160ac207bc00b01ed0866005834a840f002c22740e78016039a0fcc00b0c4107de00583a88157002c05541f3801617920e8c00b03ed00be005802e839f002c11241af801611c20cdc00b065d063e00583748097002c025416180160fe20a2c00b0729044600589f081e7002c4fc40f18016241206fc00b06d102f6005859e8147002c2bd40a180160dca04fc00b073100a600580288127002c1d8408f86520e5a03cc26f01120ce4095832507f9014e02985f280af12144314055895e02240e94053839e18c2013c8a900f222d200dc1b30836022400d82bb057e0d1a00dc00b04d206bc014825909b1005e16984788017009c00d80df097611d400583cd046a1bba005c093011e015c00586650036005c38880dd004e242412186a900aa014c08886e90d8e1c1c067817f1422293c07a8a548127006c013859b083a12ec23a8092811f015c00586650036005c38880dd004e0c441a940578036009c2cd841d097611d4348811101261a7a013c6e3003703cc013824b0036028c04f842d00ad006e00d80f3081e1732013c0f3011e009c02a80530016005c37d8308804f03cc047801b0b8a1bec34486950d4a0f842e186850836103c3498699004e1a3455e86590c0a0984165869a804f028c04f842d0179006e00d80f303f1006e07985cd01e6006c01386650b8a028c04f80a1083a10b408789690da6) (ReplayFast.packedGroup 6 0xfa006c00f075617dc075832d005e14ac09d85110a8e063401b800d05de07dc0a980c5070625a42ae8010801b0eac2fb80ed01d61614006809d0baa2dac06b403782760f44201855d05b2074c014400f800a017c1fa800f006e013c0718042809f003c02f83f5000a14ac1d5804f00ba100417c817707b20e8c1188a9c80bb017402781930276017c1d584af05b606fc0e982fd0051013e02e800f006e14cc002813b005e017c1fa852b075614440218417095e0b6c0e9804f00560e3406f404f827612bc0e9852b06aa0a6c12080de80870be41c3403780be0eac01b855d020900de02f840300be0fd41c7813b0a22013c01b8133008601bc2b1404380ba010c017805f07ea0eac28885490a8e0b7c044815a809f017c09d800f00ba0fd40028511009e08dc0f1854502250176002849d00be0fd4017852b02760eac2888065082e12bc0df805d0ca20304229817302e201540ad82a7054a08e202ec05f000a123c02e406580be0fd4002848f0746017403284c1015e2ad404cc40102ed01761d5854d00ba14cc05c4065805e14ac2888651068e00bc328805f0a5604ec1d5851109a602e40f0855d00ca004c043405f8a560eac288805f0a9602640b78115013200bc02f854b0ca212bc00283ab0a22151c232899f044e2e1417c83a303c205a420081770fe605fc53e40998132003c2368b851222067204cc005092e2e14046c401015e17840d0405f85e604ec0e9802f0a560eac28880eb00be011c032806d05d60b7c014817300aa022a036c543007e0ae42d040118022023202fc9df0102055201fc02b1642000a007c49f000b0eac02f802f0a56003c2a484f70a86057c01f82d30b42001201fc3ab0a2226fc117400f805e0eac288852b00be003c1c183d101160bac01f862d0136063c0b980990aa6041c1ec897d05d219440a0841d08ea034c0fb844701920b0c052806d05c60b5a036c7d900da1f6a052c5b700a2029433f80bd04ba18a432282bc817b25fc40840a58b060af204cc13b001e18b44a083be807f00bc295851100be0bac32883d107560e0c04580d30c5a24240af834b13ee154c0b5817302e2058411b823d03ce00fc076833081170bf406b400f80be00bc295813b075614442ae85550a9a105c20c840b078e057c083865105d6021c0c68163001e0e24195408788a60d04008c0110715003e29584650ef6003c590823e80bf00bc295813b07560cf44ef8479080612942ae85550a9a057c08386510676164404680ef08ca1dec4be823e80770a740cc402f8412082c017803b02760eac257808705b6011418f403b82760eac1c1855d08320e242018131011900be10684fb0a5604ec1d5851102b2030404c803b07ea10440f98b850ac6017c017814907b20f4c17f82330116073c10c408b891e125c1b1403b8416026401d815b05de13ec09d81590182248404583a5049d022e0ac815f0076082c04c815b05de13ec09d80c1073e19d404584c7014a123c24b8a9d153e05dc16484c107de27ea052c20d04a60862045c03b013219d405e403b89f604ec0ac80c10416082401d833f014a07b40c382b280770aac105820d041213ec1d5855d055203c40458b0702aa084c01d886885530aac596809909f604ec0ac80c104160bbc1d18401093e0be41c940998552175404e8099075610b432542a9841a0fd419a809a82b30eac0ac843f0c9505662aa855309f6144415483ab07720d340ac415581da05521cbc2d108050e4e0bb8a9c871f10640ad4387880205dc1d182ab15390d2e4fb8028862b02040ad4303960e10b217ec0eb0a56176200cc0190059002e293800a85cf25544ab8562855b149c156419b833604220eec17f03b9075e1818198838307043af8485033106461d58530806b064417e81d700690b16200879a853b166446588e9053a23f213dc29702d108760b481a7852e099200ec3d10aaa057a007c00f0039033606681a6842704f41cc400b88a2002a102c3b507b107a61ff834a82d30e1c44081691062100459688b482d308740f4841d042605a410982c50eee10640f4841d0fde22dc1c9886301f209ec2a0820482d30ec40b488ae858b1fbc2f880cb0e8d084e3f788a7062a1d1a0f4c1e90426170455f8aa51165084e10987ee83d30e1c44081e902a222ba0f4c3cb058a218c2c481e8858b10bc1c3888104b222d42ba850f016a0b14173838f074a229a173c3cb05cd0e3e1f18746870f0f2c4e2438180a2202c24484b70c92202c284818880f31814307807885df0eac1cb42e384e6216c25b838105310b5e42e887708ae177a15ec4b70999034620080d0851f00f4262428183d6267a132c72d0487122402884b70c1108fe1048242836b06d44c44223807a263a110c03d14f5086e2b184ed012d02160d8808482fb12dc20d84af02f9071629385d90621049e13281b1050202b205fc2710d2d00fe01f80bf024e035a03cc3a700f104d609a838e83871ff414b88d480470884147401d803a008c111415d87e205720e0c47708fa1d8a017c441088610f404083ab06ae00bc1ce41af807e257a0bec44b01120b8c1c381c480a705f4244805282c3058411f419991f60a5c40c4197802e105c133868705ae03ca0a2c32905dd02162578145010a06ba0bdc8fb02ce2c7440c817b038221520bdc81911f605ec43e817f0989)))) (q (q (ReplayFast.packedGroup 6 0x47202fc0791142166402f83f715c1017e03c88a10452017a03cc15100f20232042c879102a02142db40798766009440a801111ba033c03c810f07920a2409380f6811b02340168878811b1f2440a804d11f902160428762810f05444504085819e004446e405f80be00b4008827880bf0a441fb805f002200b202fc27105220fdc13b885304120f7c07c8327008a23d402f84f111b901fe2fc881480f316dc43c405f885e10741c282f48043237406680210f0500660a6854500be099c04b80190109017e257841300bd01de5498a9107e629c2017c07f063a00ea003c007005d016e003805a80eb001c18c4071800e0b0201cc007007101be00380b480db001c249406b800e0c2a033c0070b450196003837680bf001c326405d800e10ea02bc0070ac5013e00384fd03dd01261f5803a808b011402487e5138a14244024049852e14342c085dd0532224c022c4010c5a23a414b8808808705f40db4007809213942768043000e164c1518048800f010c02484ed00ae010c288823101d601144c7857f000d0116027850f02f2127c021855b04620114027846713ba03b402e81e50a1e14442ab81fb03a607e420089d7096e067a02ec50f00b31004012405785560a8c11d404f80920aac02280490ab213a42ad85510a1e14442ab89db016e1244027853505f20dbc0ca8025019e0b9c06d8945029a01dc0738371129609aa027c50f0306088a021c0430306143c125898f007b100401e404380ae0d940538045009e0bb4024845d0a1e13ac12589cd056a17b45ae82a3138e17dc021811b0ab2156c1a880e500b225ec059812b00d6072c4d940578092019c28781d104960534021c5590ab6154428785110aae036c021404f8a1e127c17c832e8093094402480a9008a143c12389c70ab213a42ad84e70aa2155c2008275043604945f0893880931394276850f03fa079c0f2848a808b143c24c850f06ba100428780af0bc2283a021c0d105cd00861f1841f004100ee01d8169052e182c3f0403f8a3619da01dc62d04b209ec3f940378a1a258a018c183044100be175831a8057223c14b87e28053144457e805b030a0362012c1a70ec5008603c83ad0c360e6a00fc7f90ee601ec3c94017803e15dc25783f5010200341d5801702660d3c1918784802f00140068011003e15dc1fa8021004a109c04a813b0372005c0388225032e015c0408359080209d41268b85151a28ac1878a8a804b0fd40d783da80430014012801f095e04ec208851106be10e401040258a8a0f12010c3f5000a0f5200fc02100220034002813b07562e14373802513420f6c2fb83d9027e055c27a801f068a04e424b84ab05410096008831480430fd400fc15b002321c4008800d170a00ac002801f049a1004143827514562a34010821d0ece1ce4189830f005d008614382750dce0c1200fc011075619e40068b85004a00ac0028511003e005c0f5852700ae125c15b81510745007e002801100420eac33c802501a60034288801f02ea083c140401f801a007c0ea8226803f0014373814d003e0014010802900ea0d240e8402987b60eac09d801f072a034c0028021005219e40068afb15d20dc41864021875616b42fb80b080230eac069802b0276007c1ca800d000a00c400880f30016051c26e84a080230eac33c82c3170a034c0108017059e13d4293836d0336125c1ed842506f60042018c13b059e13d41b383de805f14741a14025800a0eac2a184ef0a8a00940018147050e0ce41eb81510ed100ae20c800504c1007e091887080230adc0b4825902ca05dc2f1817a801f092c54e400d800a0034170858505760eac1a98455062207140748302801b003c19683ab00220fd400684010ada00ea006c00f08020032008c4010022003c006c00d0586075a008c00f065a00141d58011102a1d8c42982030bd6032406581370f050046008801f06021d6c42488f1040611f443080c9019604dc3c0401f860225841f681c106fd00461328381026a09f43fa400f800a0eac31685230b1a1554158400d93be02040ad80050612100c316849912960c82005c0290222120a002c3ab005e0014005800d0a560f64024852b01d62bc4036400d800a1444017800b0a560eac097400b867a100c4ef854d008a194407783ab046a17da002c02f0a560eac288800b000a007c03883750062140a002c00b001e00444ef82d107560e4401b80d3001a00142958511005200fc2d3816f049e152c124802a807f0034002802f0a560a0c007801113be0eac1c882d1006e034c014800d000a00bc076852b0276122c4a681b503f9002e007801113be0b441d58391006e034c01785f70b0a03b401f80290326002a01fc00d013500460078037075600441c1808a8023003c01b832d005e14ac09d83ab0a2215742a6841108160f1c3288011028600fc2298013040a0f4c0b68924807f0eac2fb858502da17bc18e4037865a00bc295813b075614441e8839708060a7c09b855d0a9a0b6417e81d3040e021a006c00f065a00bc295813b0756144400680370ca200fc1e88397026e1574043403f875614ac1ec8037001e00bc006865106ea03bc1778171000a087c24c808c806f00bc29583ab09ee153413780bb0706022c06983d9043e01b2006c00f065a00bc29583ab0bee1614075800d09ee150c13781df043e) (ReplayFast.packedGroup 6 0xd7422480070042142401e895880270f4406f85610a9a0eac201800d065a001c0028013038a149c188858506a2016c063812d049600f4028806714f20ca400a40078032001a00ec13f01f5006629180050321001e3168005048a0072002c00708220014316838e800b001c002854d0a560eac0148007082e001420c85990042009407c818b003206b402c811f023a032c00f4025800e105c00284190122009200cc419000a0062012c007000a10640108025003301b400c8096804b001401e80248033060400c4025800e105c00284190042037c2b0802500f200661e0803501920062012c599004200940138209021225a45858271034a172404e4027812a0164065807b0b4a25aa012c0ff149a131400f4007800a001c31681fe803700f417c849f14f5001e00283d1000e00841d5801b0206014a00dc0c900f216dc03f4007800e0f44023833c80330b0c2014015814e0294026808480270d7424c800b849600c2004c08d04ee08aa003c00703fe0544016800780a2002400981510016042c2b480090016095c009815101d2042c2a28015050a14ac00c841502a212bc044800706c202a40ae4019801609c400480e9028a004c0a88021001609c4284809c8017004c0a8801700160ba40d280d30041002e00480e90026054410480d700160e9c0158037010d002e010816701ae002412d8209040203a407c80210a122c74028844b042a27ac0bc8055034602ba004c01302a215140108269001202b434b8109034a035c100821100a2112c19b863b163a002c00b814f01ca105406e812b039a015c21f88688017105404182168013004c004801902a2052c00a82690016140413184ab0366013a005c0130012006401080510896002c05d80d7034a20a419b4019882a09a45bb8307087a00ba005c01302a200240a584d5083a09c40108269001612ac14684f509fe07c406b8473004d002e028820900ea098c05981a509a100260098151002e006400984150a8a00841348009095e022402e812b15de17fc06482c306b60c9405d81a500a20dac31d81db0c0e18e426d8586801309c400981510042142400480b900260544010850905960272004c01302a201641388019004200241048263034a014422583370c7618fc30381d90036136c005401b81ae033c005c2950055002600981510016002413484ab09ea084407283d68017053c00940098026053c1da80190a02004c0a8801500360094134854504c606cc0d884150072020c0e6800b0126015c01984430011009e05b80b3007d00260218027059a00241bc403989fa13cc20a81510256035401c80c3013e009c021c24f00ed009615f80f68037140413181b1082a09a425780890036012c1838aee8033004c20a80190116011200cc01302a2005400c841504d202b408481b10a02028407780448033004c0a880ef0146010a009c0250032039c07480ab0032039c07482690af2019403780ad021207342808211025603c402289a90026004406e406f8032039c074854504e2010c12a80d9027a01bc079867501b501be0288325096a02dc29480710cea0462021c27100a2039c07482691616140427a84ff041203c4022832501d607d425a81f108e602da00cc019004b01bc1578578803300640108051096e0094047809a804b014425b802108961424134841f0a7a004405883a7004a069431784d1017e02ba012c41f015a2c2c1388201041215bc28e802480330084244801902fa014200cc0f90032030401080110136070c05e80508033008407c801900a201cc244804280e7014420f80250a7a2a9433d860f002216740584019804200642848ad68033006407c80ed00a100660088209021a03e4039802104d20414037857900a209fc00c80cd00850416104841f0162167430981bb03521a0402884b707f614fc2b840ed86520f0c5248011038502ae093808b0156011201fc50d007d03ae1348b0b015a052c14540ab81d603b405540f381d2039c07940d1804202dc06881dd01ad01ee598812100fe01ec0424101852e0082068c82302a218b406840358a1200d2060c02102fe035a05ac079016a030201dc2f7007503f6178803a81f70fc421640f787e2045a022c101008903ce07e804481e303ec02240ef88460112076c429008903ae215804481d3043c02240e7881e011206fc40b0089022e1d98044808f011c045404f89f2013a05dc2690175036e2d9842c81b3099c1de40d784da16640c485350c91014e028809500a60082069c46b00a10336243803a818b09cc02840c180f217c416240bd874e071a05dc21106f902e6570802a813b2b8404e402588020092010c401004100c62008030803f100400f40b78802066205ac4010751009e2008026816710042f040b1880222f2057c401106d029e20087b0814b10043fc409d8802222a04dc401118d025e200876c812b10043ef408d88021f5a043c40110810216200886c80ff10043ce407988021e4a036c4010ee501462008051052e008202fc41300d9009642b853d106d00860108879102a009402f80790042021203cc81500420a3c43c405f8f06032c2db40218042017c3c1807f1142009403c8814804301fc4508025102a008403c8782804301fc043802d11ea205401280450022008446e81e9019e0dcc1b44079819617c40e48853137a)) (q (ReplayFast.packedGroup 4 0x6c1ec83db003a022a001c0090006001a012c0090be9008e0838006804314dc003401f8ae6001a00dc523000d00662908006802f00243f3401580122272009c495000d004600481fe801b0024006400f801219d2005c00b00120efa006c33303f9002e4848006801318b40034003800213dc24a852100c600ec03e80e1000608b45cb8472800f040406b4005800e003417c8007000a092c0038021003e001c005800d00b2003c0088009075611e420182e50025003e005801100120b541fa400b800e0034002849f001500260038009018a0082004c2c3001200340038081103e0262004c009001e003400383a1002e07fa004c0190012003c00d84af06ae020400a401b8032003c006801b01020bea00ac007001a001401080150045006e007800906b2001c00c800d000a00941fa805f0676092c0d5801a804b003400782fb0033002400780070042006400fc2c30189006600c8417001a02040718129058d00661d5835708f10026007800d0746001c0028019003e08ac0048292803f001c04082c307ea032412f80208033003c0068007000a0e8c11382ad01a1005602c8509031602d40de81810702012421b400f801e001c006849e801f001c002800e80270e8c04c8a69153603d45c28a2e801b004c00283ab06a6001c00680b70042) (q (ReplayFast.packedGroup 2 0x2600380010935001e00d80068007001400b83af1389000600280010006003c009806900110006007801300d20004006800b001e008403580108007002c0078013062e006402083db028208c448889388003002c00980010006018407e8062801f0064003c023003e003c003801f0049002616e802e800f) (ReplayFast.packedGroup 1 0x480070016000c28589c50001000e001800511b10006001800b00020052001c2970486000a005c005075e0eea003c013000d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20059 : (runProg 6 (evenMask 217) (s20059,get4 s20059 0) p20059).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h30 h46 h54 h56 h63 h64 h76 h80 h84 h88 h90 h99 h107 h108 h114 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u88 (R u80 (R u71 Z368 71) 80) 88)
  have u16 := (R u80 Z758 80)
  have u24 := (R u88 Z1182 88)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s20059 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5378 u90 90) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1235,Z6664,Z1235,Z1235⟩,Z2342,Z3691⟩,⟨⟨Z270,(R Z5592 u114 114),Z270,Z270⟩,⟨Z1581,Z7566,Z1581,Z1581⟩,(R u56 (R u20 Z2673 20) 56),Z3885⟩,⟨⟨Z615,Z5878,Z615,Z615⟩,Z1828,(R u121 Z2963 121),(R Z4652 u114 114)⟩,⟨⟨Z882,Z6264,Z882,Z882⟩,(R u71 Z2019 71),Z3331,(R Z5036 u114 114)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5423,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1358,(R Z6808 u28 28),Z1358,Z1358⟩,(R u107 Z2428 107),Z3762⟩,⟨⟨(R u71 Z328 71),(R Z5641 u114 114),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1639,(R Z7798 u99 99),Z1639,Z1639⟩,Z2731,(R (R Z4034 u76 76) u117 117)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5996,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,(R (R Z1868 u99 99) u108 108),(R u121 Z3046 121),(R Z4777 u76 76)⟩,⟨⟨(R u20 Z986 20),Z6404,(R u20 Z986 20),(R u20 Z986 20)⟩,(R (R Z2081 u72 72) u120 120),Z3427,Z5237⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5471,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1393,(R (R Z6865 u99 99) u108 108),Z1393,Z1393⟩,(R u80 Z2495 80),Z3823⟩,⟨⟨(R u65 Z421 65),(R Z5728 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1704 65),(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z4282 u90 90)⟩,⟨⟨(R u71 Z742 71),(R Z6076 u99 99),(R u71 Z742 71),(R u71 Z742 71)⟩,(R Z1922 u117 117),(R Z3123 u108 108),(R (R Z4834 u76 76) u117 117)⟩,⟨⟨Z1082,(R Z6480 u108 108),Z1082,Z1082⟩,(R Z2159 u46 46),Z3563,(R Z5292 u114 114)⟩⟩,⟨⟨⟨Z163,Z5524,Z163,Z163⟩,⟨Z1497,(R Z7169 u108 108),Z1497,Z1497⟩,Z2632,Z3863⟩,⟨⟨Z493,(R Z5784 u117 117),Z493,Z493⟩,(R Z1763 u114 114),(R u57 Z2947 57),Z4390⟩,⟨⟨(R u1 Z823 1),Z6168,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1975,(R u126 Z3209 126),(R (R (R Z4890 u76 76) u114 114) u117 117)⟩,⟨⟨(R u7 Z1149 7),(R Z6576 u99 99),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2254,Z3617,(R Z5340 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5395 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u121 Z1274 121),Z6688,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u126 Z2377 126),Z3713⟩,⟨⟨Z293,(R Z5602 u114 114),Z293,Z293⟩,⟨(R Z1602 u127 127),(R Z7650 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u56 (R u20 Z2679 20) 56),(R (R Z3986 u76 76) u90 90)⟩,⟨⟨Z625,Z5930,Z625,Z625⟩,Z1833,(R u62 (R u57 Z2970 57) 62),(R Z4686 u114 114)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z6280 u108 108),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,(R u56 Z2036 56),Z3341,(R Z5195 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5435,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1365 u28 28),(R Z6825 u108 108),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u107 Z2438 107),Z3776⟩,⟨⟨(R u71 Z332 71),Z5670,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u88 (R u80 Z1646 80) 88),Z7810,(R u88 (R u80 Z1646 80) 88),(R u88 (R u80 Z1646 80) 88)⟩,(R (R Z2741 u54 54) u61 61),(R Z4060 u90 90)⟩,⟨⟨(R u80 Z689 80),Z6012,(R u80 Z689 80),(R u80 Z689 80)⟩,Z1879,(R u121 Z3059 121),(R (R Z4791 u76 76) u90 90)⟩,⟨⟨Z1044,Z6428,Z1044,Z1044⟩,(R u57 Z2093 57),Z3458,Z5251⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5488 u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6879 u108 108),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u57 Z2509 57),Z3829⟩,⟨⟨Z440,(R (R Z5739 u114 114) u117 117),Z440,Z440⟩,Z1726,(R (R Z2877 u117 117) u127 127),(R (R Z4297 u90 90) u117 117)⟩,⟨⟨(R u71 Z749 71),Z6100,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1928,(R u126 Z3195 126),(R (R Z4845 u76 76) u117 117)⟩,⟨⟨(R u88 Z1103 88),(R Z6536 u28 28),(R u88 Z1103 88),(R u88 Z1103 88)⟩,(R Z2183 u108 108),Z3570,(R Z5301 u114 114)⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z5537,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨(R u126 Z1536 126),(R Z7252 u28 28),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2660 u99 99),Z3873⟩,⟨⟨(R u107 Z532 107),(R Z5826 u114 114),(R u107 Z532 107),(R u107 Z532 107)⟩,(R Z1790 u43 43),(R u121 Z2951 121),(R Z4408 u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z6196 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R u7 Z1984 7),(R u63 Z3231 63),(R Z4921 u90 90)⟩,⟨⟨(R u88 (R u71 Z1165 71) 88),Z6600,(R u88 (R u71 Z1165 71) 88),(R u88 (R u71 Z1165 71) 88)⟩,Z2259,Z3633,(R (R Z5348 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5403 u90 90) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u121 Z1280 121),Z6734,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u126 Z2386 126),Z3737⟩,⟨⟨(R Z297 u72 72),(R Z5613 u117 117),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1606,(R Z7742 u28 28),Z1606,Z1606⟩,(R u56 (R u20 Z2684 20) 56),(R Z4002 u76 76)⟩,⟨⟨Z646,Z5956,Z646,Z646⟩,Z1837,(R u126 (R u121 Z2997 121) 126),Z4704⟩,⟨⟨Z943,Z6370,Z943,Z943⟩,(R u56 Z2049 56),Z3378,(R (R Z5204 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5448 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1375,(R (R Z6844 u28 28) u108 108),Z1375,Z1375⟩,(R (R Z2475 u46 46) u64 64),Z3783⟩,⟨⟨(R u7 Z341 7),Z5691,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1659,(R Z7843 u108 108),Z1659,Z1659⟩,(R (R (R Z2821 u114 114) u117 117) u120 120),Z4226⟩,⟨⟨(R u7 Z720 7),Z6028,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1895,(R (R Z3093 u28 28) u64 64),(R (R Z4797 u76 76) u90 90)⟩,⟨⟨Z1051,Z6448,Z1051,Z1051⟩,(R u121 Z2119 121),Z3509,Z5266⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5495 u114 114) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1461,Z7040,Z1461,Z1461⟩,(R u121 Z2548 121),Z3835⟩,⟨⟨Z459,(R Z5764 u117 117),Z459,Z459⟩,Z1740,(R (R u56 (R (R Z2904 u24 24) u54 54) 56) u64 64),(R Z4308 u90 90)⟩,⟨⟨(R u80 Z800 80),Z6120,(R u80 Z800 80),(R u80 Z800 80)⟩,Z1954,(R u126 Z3200 126),(R (R Z4862 u76 76) u114 114)⟩,⟨⟨(R u88 Z1115 88),(R Z6548 u28 28),(R u88 Z1115 88),(R u88 Z1115 88)⟩,(R Z2188 u108 108),Z3579,(R Z5320 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5561,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1553,(R Z7354 u28 28),Z1553,Z1553⟩,(R Z2664 u99 99),Z3877⟩,⟨⟨Z548,(R Z5838 u114 114),Z548,Z548⟩,Z1820,(R u121 Z2955 121),Z4508⟩,⟨⟨(R u65 Z853 65),Z6224,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u7 Z1993 7),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R Z4948 u90 90) u117 117)⟩,⟨⟨(R u71 Z1172 71),Z6628,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2295,Z3647,(R (R Z5359 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5410 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1312 u28 28),Z6751,(R Z1312 u28 28),(R Z1312 u28 28)⟩,(R u126 Z2393 126),Z3758⟩,⟨⟨(R u71 Z324 71),(R Z5632 u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R Z7757 u28 28),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64),(R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64)⟩,(R (R (R Z2714 u84 84) u114 114) u120 120),(R Z4018 u76 76)⟩,⟨⟨Z651,Z5980,Z651,Z651⟩,Z1863,(R u57 Z3022 57),(R (R Z4747 u76 76) u117 117)⟩,⟨⟨(R Z968 u84 84),Z6382,(R Z968 u84 84),(R Z968 u84 84)⟩,Z2061,Z3385,(R Z5218 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5465,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1389,Z6858,Z1389,Z1389⟩,Z2482,Z3803⟩,⟨⟨(R u1 Z404 1),Z5700,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u65 Z1692 65),(R Z7851 u108 108),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u63 (R u56 Z2830 56) 63),(R Z4254 u90 90)⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z6052,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,(R Z1918 u117 117),(R Z3118 u108 108),(R Z4811 u76 76)⟩,⟨⟨(R Z1073 u117 117),Z6464,(R Z1073 u117 117),(R Z1073 u117 117)⟩,Z2140,Z3527,Z5275⟩⟩,⟨⟨⟨Z141,Z5513,Z141,Z141⟩,⟨Z1487,(R Z7103 u108 108),Z1487,Z1487⟩,(R Z2585 u54 54),Z3859⟩,⟨⟨(R Z488 u76 76),(R Z5774 u114 114),(R Z488 u76 76),(R Z488 u76 76)⟩,Z1753,(R u57 Z2940 57),Z4350⟩,⟨⟨(R u80 (R (R Z809 u72 72) u76 76) 80),Z6136,(R u80 (R (R Z809 u72 72) u76 76) 80),(R u80 (R (R Z809 u72 72) u76 76) 80)⟩,Z1963,(R u126 Z3205 126),(R (R Z4879 u76 76) u117 117)⟩,⟨⟨(R u7 Z1143 7),(R Z6560 u28 28),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R u107 (R Z2239 u99 99) 107) u108 108),Z3613,(R (R Z5334 u90 90) u114 114)⟩⟩,⟨⟨⟨Z247,(R Z5575 u114 114),Z247,Z247⟩,⟨(R u63 Z1563 63),(R Z7525 u28 28),(R u63 Z1563 63),(R u63 Z1563 63)⟩,Z2668,Z3881⟩,⟨⟨Z599,(R Z5848 u117 117),Z599,Z599⟩,Z1824,(R u121 Z2959 121),Z4630⟩,⟨⟨Z864,Z6248,Z864,Z864⟩,(R u71 Z2007 71),(R (R Z3315 u120 120) u127 127),Z5000⟩,⟨⟨(R u88 (R (R Z1229 u72 72) u84 84) 88),(R Z6644 u99 99),(R u88 (R (R Z1229 u72 72) u84 84) 88),(R u88 (R (R Z1229 u72 72) u84 84) 88)⟩,(R (R Z2318 u46 46) u61 61),Z3663,(R Z5371 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5380 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u57 Z1239 57),Z6672,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2344,Z3707⟩,⟨⟨Z290,Z5593,Z290,Z290⟩,⟨Z1582,(R Z7588 u28 28),Z1582,Z1582⟩,(R u20 Z2675 20),Z3886⟩,⟨⟨Z620,Z5890,Z620,Z620⟩,Z1829,(R u121 Z2964 121),Z4666⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z6268 u99 99),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,(R u71 Z2023 71),Z3335,(R Z5045 u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5427 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1359,Z6809,Z1359,Z1359⟩,Z2429,Z3763⟩,⟨⟨(R u71 Z329 71),(R Z5657 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u88 (R u80 Z1640 80) 88),(R (R Z7799 u99 99) u108 108),(R u88 (R u80 Z1640 80) 88),(R u88 (R u80 Z1640 80) 88)⟩,Z2735,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R u80 Z679 80),Z6000,(R u80 Z679 80),(R u80 Z679 80)⟩,(R (R Z1869 u99 99) u108 108),(R u121 (R u107 Z3047 107) 121),(R (R Z4780 u76 76) u117 117)⟩,⟨⟨(R (R (R u20 Z996 20) u24 24) u28 28),(R Z6412 u28 28),(R (R (R u20 Z996 20) u24 24) u28 28),(R (R (R u20 Z996 20) u24 24) u28 28)⟩,(R (R Z2082 u72 72) u120 120),Z3443,Z5239⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5482 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1427,(R Z6867 u99 99),Z1427,Z1427⟩,(R u80 Z2500 80),Z3826⟩,⟨⟨(R u65 Z422 65),Z5730,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1712,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4286 u90 90)⟩,⟨⟨(R u71 Z745 71),Z6080,(R u71 Z745 71),(R u71 Z745 71)⟩,(R Z1923 u117 117),(R u126 (R u121 Z3156 121) 126),(R Z4838 u76 76)⟩,⟨⟨(R (R (R Z1098 u24 24) u30 30) u54 54),Z6484,(R (R (R Z1098 u24 24) u30 30) u54 54),(R (R (R Z1098 u24 24) u30 30) u54 54)⟩,(R Z2161 u46 46),Z3564,(R Z5294 u117 117)⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),(R Z5526 u114 114),(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1498,(R Z7205 u28 28),Z1498,Z1498⟩,Z2635,Z3864⟩,⟨⟨Z514,(R Z5817 u114 114),Z514,Z514⟩,(R Z1764 u114 114),(R (R u57 Z2948 57) u61 61),Z4392⟩,⟨⟨(R u1 Z828 1),Z6172,(R u1 Z828 1),(R u1 Z828 1)⟩,Z1976,(R u126 Z3210 126),(R (R Z4892 u76 76) u114 114)⟩,⟨⟨(R u88 (R u71 Z1158 71) 88),Z6580,(R u88 (R u71 Z1158 71) 88),(R u88 (R u71 Z1158 71) 88)⟩,Z2255,Z3619,(R Z5342 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5397 u90 90) u114 114),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u121 Z1276 121),(R Z6700 u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2380 126),Z3715⟩,⟨⟨(R Z294 u72 72),Z5606,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1603 u127 127),(R Z7736 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u20 Z2681 20),(R (R Z3988 u76 76) u90 90)⟩,⟨⟨Z628,Z5934,Z628,Z628⟩,Z1834,(R u62 (R u57 Z2971 57) 62),(R Z4688 u114 114)⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z6284,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,(R u56 Z2042 56),Z3351,(R Z5198 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5437 u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1370,(R Z6839 u28 28),Z1370,Z1370⟩,(R u107 Z2440 107),Z3778⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R Z5681 u114 114),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u88 (R u80 Z1649 80) 88),(R (R Z7823 u99 99) u108 108),(R u88 (R u80 Z1649 80) 88),(R u88 (R u80 Z1649 80) 88)⟩,(R (R Z2743 u54 54) u61 61),Z4082⟩,⟨⟨Z703,(R Z6016 u108 108),Z703,Z703⟩,Z1888,(R u121 (R u107 Z3060 107) 121),(R (R Z4792 u76 76) u90 90)⟩,⟨⟨Z1046,Z6432,Z1046,Z1046⟩,(R u121 (R u107 Z2112 107) 121),Z3501,Z5256⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5490 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z6883,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u57 Z2512 57),Z3830⟩,⟨⟨Z452,(R Z5741 u114 114),Z452,Z452⟩,Z1729,(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R Z4298 u90 90) u117 117)⟩,⟨⟨(R u71 Z751 71),Z6104,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1937,(R u126 Z3197 126),(R Z4847 u76 76)⟩,⟨⟨(R u88 Z1105 88),(R Z6538 u28 28),(R u88 Z1105 88),(R u88 Z1105 88)⟩,(R Z2185 u108 108),Z3572,Z5305⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5538 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u126 Z1541 126),(R (R Z7253 u28 28) u108 108),(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2661,Z3874⟩,⟨⟨(R u107 Z535 107),(R Z5828 u117 117),(R u107 Z535 107),(R u107 Z535 107)⟩,(R Z1791 u43 43),(R u121 Z2952 121),Z4414⟩,⟨⟨(R u65 Z847 65),Z6200,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1986 7),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z4931 u114 114)⟩,⟨⟨(R u71 Z1167 71),(R Z6604 u99 99),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2260,Z3642,(R Z5350 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5404 u90 90) u114 114) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1282 u90 90),Z6735,(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u126 Z2388 126),Z3738⟩,⟨⟨Z298,(R Z5626 u114 114),Z298,Z298⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R Z7745 u28 28),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,(R u56 (R u20 Z2685 20) 56),(R Z4006 u76 76)⟩,⟨⟨Z647,Z5964,Z647,Z647⟩,Z1838,Z3018,(R Z4714 u117 117)⟩,⟨⟨Z958,(R Z6374 u99 99),Z958,Z958⟩,Z2052,Z3380,(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5452,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1381,(R Z6846 u28 28),Z1381,Z1381⟩,(R (R (R Z2477 u16 16) u46 46) u64 64),Z3786⟩,⟨⟨Z387,(R (R Z5694 u114 114) u117 117),Z387,Z387⟩,⟨(R u1 Z1663 1),(R Z7844 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2825,Z4228⟩,⟨⟨(R u7 Z722 7),Z6040,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1897,(R (R Z3094 u28 28) u64 64),(R Z4805 u76 76)⟩,⟨⟨Z1054,(R Z6454 u28 28),Z1054,Z1054⟩,(R u121 (R u107 Z2121 107) 121),Z3519,Z5269⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5497 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z7043 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R (R Z2556 u114 114) u117 117),Z3837⟩,⟨⟨Z473,Z5766,Z473,Z473⟩,Z1743,(R u57 Z2933 57),Z4330⟩,⟨⟨(R u80 (R (R Z805 u72 72) u76 76) 80),Z6124,(R u80 (R (R Z805 u72 72) u76 76) 80),(R u80 (R (R Z805 u72 72) u76 76) 80)⟩,Z1955,(R u126 Z3201 126),(R (R Z4864 u76 76) u117 117)⟩,⟨⟨Z1127,(R Z6550 u28 28),Z1127,Z1127⟩,(R (R u107 (R Z2236 u99 99) 107) u108 108),Z3589,(R (R Z5321 u90 90) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5562 u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1554,(R Z7491 u28 28),Z1554,Z1554⟩,(R Z2665 u99 99),Z3878⟩,⟨⟨Z550,(R (R Z5839 u114 114) u117 117),Z550,Z550⟩,Z1821,(R u121 Z2956 121),Z4558⟩,⟨⟨(R u65 Z854 65),Z6232,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1995 7),(R u126 Z3302 126),(R Z4950 u90 90)⟩,⟨⟨(R u71 Z1174 71),(R Z6632 u99 99),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2310,Z3649,(R Z5361 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5413 u90 90) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6754 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,(R u126 Z2394 126),Z3759⟩,⟨⟨(R u71 Z325 71),(R Z5634 u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1633,(R (R Z7759 u28 28) u108 108),Z1633,Z1633⟩,(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R Z4026 u76 76) u114 114)⟩,⟨⟨Z652,Z5984,Z652,Z652⟩,(R (R Z1865 u99 99) u108 108),(R u63 (R u57 Z3029 57) 63),(R Z4749 u76 76)⟩,⟨⟨(R u20 Z973 20),Z6392,(R u20 Z973 20),(R u20 Z973 20)⟩,Z2067,Z3386,Z5220⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5466,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1390,(R Z6859 u108 108),Z1390,Z1390⟩,Z2488,Z3805⟩,⟨⟨(R u1 Z405 1),(R Z5703 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,(R u65 Z1694 65),(R u63 (R u56 Z2834 56) 63),(R Z4266 u90 90)⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z6056,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,Z1919,Z3119,(R Z4818 u76 76)⟩,⟨⟨(R Z1074 u117 117),(R Z6468 u99 99),(R Z1074 u117 117),(R Z1074 u117 117)⟩,Z2145,Z3530,Z5285⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z5515 u114 114),(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1490,(R Z7128 u28 28),Z1490,Z1490⟩,(R Z2586 u54 54),Z3860⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5775 u114 114) u117 117),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1756,(R u57 Z2941 57),(R Z4354 u117 117)⟩,⟨⟨(R u80 (R (R Z810 u72 72) u76 76) 80),(R Z6144 u99 99),(R u80 (R (R Z810 u72 72) u76 76) 80),(R u80 (R (R Z810 u72 72) u76 76) 80)⟩,Z1971,(R u126 Z3206 126),(R (R Z4883 u76 76) u114 114)⟩,⟨⟨(R u7 Z1145 7),(R Z6562 u28 28),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R u107 (R Z2240 u99 99) 107) u108 108),Z3614,(R Z5335 u90 90)⟩⟩,⟨⟨⟨Z267,(R Z5577 u117 117),Z267,Z267⟩,⟨(R u63 Z1566 63),(R Z7529 u28 28),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u20 Z2670 20),Z3882⟩,⟨⟨Z602,(R Z5855 u114 114),Z602,Z602⟩,Z1825,(R u121 Z2960 121),(R Z4636 u117 117)⟩,⟨⟨(R u20 Z875 20),(R Z6254 u28 28),(R u20 Z875 20),(R u20 Z875 20)⟩,(R u71 Z2012 71),Z3319,(R Z5015 u114 114)⟩,⟨⟨(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R Z6652 u99 99),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1231 u72 72) u84 84) 88) u120 120)⟩,(R (R Z2319 u46 46) u61 61),Z3665,(R Z5374 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5391 u90 90) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u57 Z1242 57),(R Z6673 u108 108),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2345,Z3708⟩,⟨⟨Z291,(R Z5594 u117 117),Z291,Z291⟩,⟨Z1590,(R Z7595 u28 28),Z1590,Z1590⟩,(R u56 Z2677 56),(R Z3974 u76 76)⟩,⟨⟨Z621,Z5898,Z621,Z621⟩,Z1830,Z2965,Z4668⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z6272,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,(R Z2024 u99 99),Z3337,(R Z5047 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5429,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1363 u28 28),(R Z6814 u108 108),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u107 Z2432 107),Z3764⟩,⟨⟨(R u71 Z330 71),Z5661,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u88 Z1641 88),(R Z7801 u99 99),(R u88 Z1641 88),(R u88 Z1641 88)⟩,Z2738,(R Z4042 u76 76)⟩,⟨⟨(R u80 Z680 80),(R Z6004 u99 99),(R u80 Z680 80),(R u80 Z680 80)⟩,Z1871,(R u121 Z3048 121),(R Z4782 u76 76)⟩,⟨⟨Z1023,Z6416,Z1023,Z1023⟩,Z2083,Z3454,(R Z5243 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5484 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z6874 u108 108),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R Z2501 u108 108),Z3827⟩,⟨⟨(R u65 Z424 65),(R Z5732 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1723,(R (R Z2874 u117 117) u120 120),(R Z4288 u90 90)⟩,⟨⟨(R u71 Z746 71),Z6084,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1924,(R u126 (R u121 Z3157 121) 126),(R Z4842 u76 76)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z6492,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2171,Z3566,Z5296⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z5527,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u126 Z1530 126),Z7218,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2643,Z3866⟩,⟨⟨(R Z515 u43 43),Z5821,(R Z515 u43 43),(R Z515 u43 43)⟩,(R Z1787 u43 43),(R u121 Z2949 121),Z4402⟩,⟨⟨(R u1 Z830 1),Z6188,(R u1 Z830 1),(R u1 Z830 1)⟩,Z1977,(R u63 Z3229 63),(R Z4896 u76 76)⟩,⟨⟨(R u88 (R u71 Z1161 71) 88),Z6584,(R u88 (R u71 Z1161 71) 88),(R u88 (R u71 Z1161 71) 88)⟩,Z2257,Z3620,(R Z5344 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5399 u90 90) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u121 Z1277 121),Z6708,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2382 126),Z3733⟩,⟨⟨(R Z295 u72 72),Z5609,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R Z1604 u127 127),(R (R Z7737 u28 28) u108 108),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u20 Z2682 20),(R Z3990 u76 76)⟩,⟨⟨Z631,Z5942,Z631,Z631⟩,Z1835,(R u62 (R u57 Z2972 57) 62),(R Z4696 u117 117)⟩,⟨⟨Z917,Z6292,Z917,Z917⟩,(R u56 Z2044 56),Z3372,(R Z5200 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5439 u117 117),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1372,(R (R Z6841 u28 28) u99 99),Z1372,Z1372⟩,(R Z2451 u127 127),Z3780⟩,⟨⟨(R u7 Z335 7),Z5685,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u88 Z1650 88),(R Z7825 u99 99),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R (R Z2744 u54 54) u61 61),Z4084⟩,⟨⟨(R u7 Z716 7),Z6020,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1893,Z3071,(R (R (R Z4793 u76 76) u90 90) u114 114)⟩,⟨⟨Z1047,(R Z6436 u108 108),Z1047,Z1047⟩,(R u121 Z2115 121),Z3503,Z5261⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5492,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1445 u76 76) u84 84),Z6918,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u57 Z2518 57),Z3832⟩,⟨⟨Z453,Z5745,Z453,Z453⟩,Z1734,(R (R u56 (R (R Z2900 u24 24) u54 54) 56) u64 64),(R (R Z4300 u90 90) u117 117)⟩,⟨⟨(R u80 Z787 80),Z6108,(R u80 Z787 80),(R u80 Z787 80)⟩,(R (R Z1949 u46 46) u54 54),(R u126 Z3198 126),(R Z4852 u76 76)⟩,⟨⟨Z1112,(R (R Z6542 u28 28) u99 99),Z1112,Z1112⟩,(R Z2186 u108 108),Z3574,(R Z5308 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5540,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u126 Z1542 126),(R Z7258 u99 99),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2662 u99 99),Z3875⟩,⟨⟨(R u107 Z538 107),Z5830,(R u107 Z538 107),(R u107 Z538 107)⟩,Z1818,(R u121 Z2953 121),(R Z4446 u114 114)⟩,⟨⟨(R u65 Z849 65),(R Z6208 u99 99),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1987 7),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z4935⟩,⟨⟨(R u71 Z1169 71),(R Z6616 u108 108),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2261,Z3644,(R Z5356 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5406 u90 90) u114 114),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6738 u28 28),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R u126 Z2390 126),Z3739⟩,⟨⟨(R u7 Z306 7),(R Z5628 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z7749 u28 28) u99 99),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,Z2700,(R Z4010 u76 76)⟩,⟨⟨Z649,Z5968,Z649,Z649⟩,Z1844,(R u63 (R u57 Z3019 57) 63),(R Z4716 u117 117)⟩,⟨⟨(R Z964 u84 84),(R Z6376 u99 99),(R Z964 u84 84),(R Z964 u84 84)⟩,Z2057,Z3382,Z5209⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5458 u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1384,(R Z6852 u108 108),Z1384,Z1384⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3787⟩,⟨⟨(R u1 Z392 1),(R Z5696 u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1672 1),Z7848,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u56 Z2826 56),Z4246⟩,⟨⟨(R u7 Z723 7),Z6046,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1898,(R (R Z3097 u28 28) u64 64),(R (R Z4807 u76 76) u114 114)⟩,⟨⟨Z1060,(R Z6456 u28 28),Z1060,Z1060⟩,(R u121 (R u107 Z2123 107) 121),Z3521,Z5270⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5501,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1484,(R Z7091 u108 108),Z1484,Z1484⟩,(R Z2581 u54 54),Z3854⟩,⟨⟨Z484,(R Z5768 u114 114),Z484,Z484⟩,Z1749,(R u57 Z2935 57),Z4338⟩,⟨⟨(R u80 (R (R Z806 u72 72) u76 76) 80),(R Z6130 u28 28),(R u80 (R (R Z806 u72 72) u76 76) 80),(R u80 (R (R Z806 u72 72) u76 76) 80)⟩,Z1957,(R u126 Z3202 126),(R Z4866 u76 76)⟩,⟨⟨Z1129,(R Z6552 u28 28),Z1129,Z1129⟩,(R (R u107 (R Z2237 u99 99) 107) u108 108),Z3593,(R (R Z5323 u90 90) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5568 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u63 Z1557 63),Z7500,(R u63 Z1557 63),(R u63 Z1557 63)⟩,Z2666,Z3879⟩,⟨⟨Z555,(R Z5841 u114 114),Z555,Z555⟩,Z1822,(R u121 Z2957 121),Z4570⟩,⟨⟨(R u65 Z856 65),Z6240,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1996 7),(R u126 Z3303 126),(R Z4975 u117 117)⟩,⟨⟨(R u71 Z1175 71),(R Z6636 u99 99),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2313,Z3651,(R (R Z5367 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5419,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1341,(R Z6796 u28 28),Z1341,Z1341⟩,Z2401,Z3760⟩,⟨⟨(R u71 Z326 71),(R Z5638 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u88 Z1637 88),(R Z7761 u28 28),(R u88 Z1637 88),(R u88 Z1637 88)⟩,(R (R Z2716 u84 84) u114 114),(R (R Z4028 u76 76) u114 114)⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5990 u28 28),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,(R (R Z1866 u99 99) u108 108),(R u63 (R u57 Z3031 57) 63),(R Z4771 u76 76)⟩,⟨⟨(R u20 Z974 20),Z6394,(R u20 Z974 20),(R u20 Z974 20)⟩,(R (R Z2079 u72 72) u120 120),Z3390,Z5233⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5467 u114 114),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1391,Z6861,Z1391,Z1391⟩,(R u80 Z2489 80),Z3806⟩,⟨⟨(R u65 Z415 65),Z5715,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1695 65),(R u63 Z2836 63),(R Z4274 u90 90)⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z6062 u28 28),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,(R Z1920 u117 117),(R Z3120 u108 108),(R (R Z4822 u76 76) u117 117)⟩,⟨⟨(R Z1075 u117 117),Z6472,(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z2151,Z3531,(R Z5288 u117 117)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z5517 u117 117),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1495,(R (R Z7133 u28 28) u108 108),Z1495,Z1495⟩,Z2613,Z3861⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z5777 u114 114),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,(R Z1759 u114 114),(R u57 Z2945 57),(R Z4356 u117 117)⟩,⟨⟨Z811,Z6148,Z811,Z811⟩,Z1972,(R u126 Z3207 126),(R Z4887 u76 76)⟩,⟨⟨(R u7 Z1146 7),(R Z6566 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u107 (R Z2241 u99 99) 107),Z3615,(R (R Z5336 u90 90) u117 117)⟩⟩,⟨⟨⟨Z268,Z5579,Z268,Z268⟩,⟨Z1574,Z7559,Z1574,Z1574⟩,(R u56 Z2671 56),Z3883⟩,⟨⟨Z606,(R (R Z5858 u114 114) u117 117),Z606,Z606⟩,Z1826,(R u121 Z2961 121),Z4642⟩,⟨⟨(R u20 Z877 20),(R Z6256 u28 28),(R u20 Z877 20),(R u20 Z877 20)⟩,(R u71 Z2013 71),Z3322,(R Z5017 u117 117)⟩,⟨⟨(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),Z6656,(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1233 u72 72) u84 84) 88) u120 120)⟩,(R (R Z2320 u46 46) u61 61),Z3677,(R Z5375 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5393 u90 90) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u57 Z1248 57),Z6680,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2346,Z3710⟩,⟨⟨Z292,Z5596,Z292,Z292⟩,⟨(R Z1601 u127 127),Z7632,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u56 Z2678 56),(R Z3976 u76 76)⟩,⟨⟨Z623,(R Z5926 u99 99),Z623,Z623⟩,Z1831,(R u62 (R u57 Z2966 57) 62),(R Z4674 u114 114)⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z6276,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,Z2030,Z3339,Z5049⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5432,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1364 u28 28),Z6817,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u107 Z2434 107),Z3775⟩,⟨⟨(R u71 Z331 71),(R Z5666 u114 114),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u88 Z1643 88),(R Z7808 u108 108),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R (R Z2740 u54 54) u61 61),(R Z4058 u90 90)⟩,⟨⟨Z683,Z6008,Z683,Z683⟩,Z1876,(R u121 (R u107 Z3058 107) 121),(R (R Z4787 u76 76) u90 90)⟩,⟨⟨Z1032,(R Z6424 u99 99),Z1032,Z1032⟩,(R u57 Z2089 57),Z3456,Z5245⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5486,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6876,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2507,Z3828⟩,⟨⟨(R u65 Z427 65),Z5736,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1724,(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z4294 u90 90)⟩,⟨⟨(R u71 Z748 71),Z6092,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1925,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z4843 u76 76) u114 114)⟩,⟨⟨(R (R (R Z1102 u24 24) u30 30) u54 54),(R Z6534 u28 28),(R (R (R Z1102 u24 24) u30 30) u54 54),(R (R (R Z1102 u24 24) u30 30) u54 54)⟩,Z2180,Z3568,(R (R Z5299 u114 114) u117 117)⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z5530,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨(R u126 Z1535 126),(R Z7248 u28 28),(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2646,Z3868⟩,⟨⟨(R Z519 u43 43),(R (R Z5824 u114 114) u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,Z1788,(R u121 Z2950 121),(R Z4406 u117 117)⟩,⟨⟨(R u65 Z843 65),(R Z6194 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R u7 Z1981 7),(R u63 Z3230 63),(R (R Z4899 u76 76) u117 117)⟩,⟨⟨(R u88 (R u71 Z1163 71) 88),Z6592,(R u88 (R u71 Z1163 71) 88),(R u88 (R u71 Z1163 71) 88)⟩,Z2258,Z3632,(R (R Z5346 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5401 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u121 Z1279 121),Z6710,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u126 Z2384 126),Z3735⟩,⟨⟨(R Z296 u72 72),(R Z5611 u114 114),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1605 u127 127),(R Z7739 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u56 Z2683 56),(R Z3994 u76 76)⟩,⟨⟨Z635,Z5950,Z635,Z635⟩,Z1836,(R u126 (R u121 Z2992 121) 126),Z4702⟩,⟨⟨(R u20 Z926 20),(R Z6362 u28 28),(R u20 Z926 20),(R u20 Z926 20)⟩,(R u56 Z2047 56),Z3375,(R Z5201 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5441,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1373,(R Z6843 u28 28),Z1373,Z1373⟩,Z2454,Z3782⟩,⟨⟨(R u7 Z338 7),(R Z5687 u114 114),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u88 (R u80 Z1652 80) 88),(R (R Z7828 u99 99) u108 108),(R u88 (R u80 Z1652 80) 88),(R u88 (R u80 Z1652 80) 88)⟩,(R u126 Z2818 126),Z4202⟩,⟨⟨(R u7 Z719 7),Z6024,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1894,(R Z3092 u64 64),(R (R (R Z4795 u76 76) u90 90) u117 117)⟩,⟨⟨Z1049,Z6440,Z1049,Z1049⟩,(R u121 Z2117 121),Z3505,(R Z5264 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5494 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z7039,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u121 Z2547 121),Z3833⟩,⟨⟨Z456,(R Z5762 u114 114),Z456,Z456⟩,Z1735,(R (R u56 (R (R Z2902 u24 24) u54 54) 56) u64 64),(R Z4306 u90 90)⟩,⟨⟨(R u80 Z788 80),Z6116,(R u80 Z788 80),(R u80 Z788 80)⟩,Z1951,(R u126 Z3199 126),(R (R Z4853 u76 76) u114 114)⟩,⟨⟨(R u88 Z1114 88),(R (R Z6544 u28 28) u99 99),(R u88 Z1114 88),(R u88 Z1114 88)⟩,Z2187,Z3575,(R Z5319 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5547 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u126 Z1546 126),Z7264,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R Z2663 u99 99),Z3876⟩,⟨⟨(R Z540 u76 76),(R Z5833 u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,Z1819,(R u121 Z2954 121),(R Z4490 u114 114)⟩,⟨⟨(R u65 Z851 65),Z6212,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u7 Z1990 7),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z4946 u90 90) u114 114)⟩,⟨⟨(R u71 Z1171 71),Z6620,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2262,Z3645,(R (R Z5357 u90 90) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5408 u90 90) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6744 u108 108),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,(R u126 Z2391 126),Z3756⟩,⟨⟨(R u7 Z317 7),Z5630,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R Z7750 u28 28) u99 99) u108 108),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64),(R (R (R (R Z1631 u16 16) u24 24) u28 28) u64 64)⟩,(R (R Z2713 u114 114) u120 120),(R Z4012 u76 76)⟩,⟨⟨Z650,Z5976,Z650,Z650⟩,Z1860,(R u57 Z3020 57),(R (R Z4745 u76 76) u114 114)⟩,⟨⟨(R Z966 u84 84),Z6380,(R Z966 u84 84),(R Z966 u84 84)⟩,Z2058,Z3384,Z5214⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5462,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1388,(R Z6856 u99 99),Z1388,Z1388⟩,(R (R (R Z2480 u16 16) u46 46) u64 64),Z3801⟩,⟨⟨(R u1 Z398 1),(R Z5698 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1674 1),(R Z7849 u108 108),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u63 (R u56 Z2827 56) 63),Z4248⟩,⟨⟨(R u7 Z725 7),Z6048,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1899,Z3115,(R (R Z4809 u76 76) u117 117)⟩,⟨⟨(R Z1072 u117 117),Z6460,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u121 (R u107 Z2125 107) 121),Z3524,(R Z5273 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5504 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1485,Z7098,Z1485,Z1485⟩,(R Z2582 u54 54),Z3858⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z5772,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1751,(R u57 Z2939 57),(R Z4346 u114 114)⟩,⟨⟨(R u80 (R Z808 u72 72) 80),(R Z6132 u28 28),(R u80 (R Z808 u72 72) 80),(R u80 (R Z808 u72 72) 80)⟩,Z1962,(R u126 Z3204 126),(R (R Z4877 u76 76) u114 114)⟩,⟨⟨(R u7 Z1141 7),(R (R Z6554 u28 28) u108 108),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R u107 Z2238 107) u108 108),Z3610,(R Z5325 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5573 u114 114) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u63 Z1560 63),(R Z7522 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u56 Z2667 56),Z3880⟩,⟨⟨Z561,Z5845,Z561,Z561⟩,Z1823,(R u121 Z2958 121),Z4582⟩,⟨⟨Z859,Z6244,Z859,Z859⟩,(R u7 Z1997 7),(R u126 Z3306 126),(R Z4996 u114 114)⟩,⟨⟨(R u88 Z1210 88),(R (R Z6640 u99 99) u108 108),(R u88 Z1210 88),(R u88 Z1210 88)⟩,(R (R Z2316 u46 46) u61 61),Z3658,(R (R Z5369 u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5420,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1352,Z6805,Z1352,Z1352⟩,(R u63 Z2404 63),Z3761⟩,⟨⟨(R u71 Z327 71),(R (R Z5639 u114 114) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u80 Z1638 80),(R Z7768 u28 28),(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R (R (R Z2718 u84 84) u114 114) u120 120),(R Z4030 u76 76)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z5992 u28 28),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,(R Z1867 u99 99),(R u57 Z3033 57),(R Z4776 u76 76)⟩,⟨⟨(R u20 Z980 20),Z6400,(R u20 Z980 20),(R u20 Z980 20)⟩,(R (R Z2080 u72 72) u120 120),Z3425,Z5235⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5469 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1392,(R Z6864 u99 99),Z1392,Z1392⟩,(R u80 Z2490 80),Z3809⟩,⟨⟨(R u65 Z418 65),(R Z5726 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1703 65),(R u63 Z2842 63),(R Z4276 u90 90)⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z6068,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,(R Z1921 u117 117),(R Z3121 u108 108),(R Z4830 u76 76)⟩,⟨⟨Z1076,Z6476,Z1076,Z1076⟩,(R Z2157 u46 46),Z3534,Z5290⟩⟩,⟨⟨⟨(R u20 Z161 20),Z5519,(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1496,(R Z7138 u99 99),Z1496,Z1496⟩,Z2629,Z3862⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z5781,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,(R Z1761 u114 114),(R u57 Z2946 57),Z4362⟩,⟨⟨(R u1 Z817 1),Z6160,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1974,(R u126 Z3208 126),(R (R Z4889 u76 76) u114 114)⟩,⟨⟨(R u7 Z1148 7),Z6572,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2253,Z3616,(R Z5338 u90 90)⟩⟩,⟨⟨⟨Z269,Z5590,Z269,Z269⟩,⟨Z1580,Z7565,Z1580,Z1580⟩,(R u56 Z2672 56),Z3884⟩,⟨⟨Z609,(R Z5864 u117 117),Z609,Z609⟩,Z1827,(R u121 Z2962 121),(R Z4650 u114 114)⟩,⟨⟨(R u20 Z879 20),Z6260,(R u20 Z879 20),(R u20 Z879 20)⟩,(R u71 Z2018 71),Z3328,Z5019⟩,⟨⟨(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R Z6660 u108 108),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120),(R (R u88 (R (R Z1234 u72 72) u84 84) 88) u120 120)⟩,Z2323,Z3689,(R (R Z5376 u90 90) u114 114)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20059 ok20059)
