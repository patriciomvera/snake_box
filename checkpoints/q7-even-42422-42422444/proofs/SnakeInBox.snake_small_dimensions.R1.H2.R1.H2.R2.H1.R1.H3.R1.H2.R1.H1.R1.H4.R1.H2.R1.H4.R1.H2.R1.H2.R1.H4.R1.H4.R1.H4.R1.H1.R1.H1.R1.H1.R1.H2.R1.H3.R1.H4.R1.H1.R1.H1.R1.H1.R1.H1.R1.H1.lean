import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s41618 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3285391) (lf 909815095994433562) (lf 57349)) (node (lf 88859811120685952352403462) (lf 1008900881645305900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512009) (lf 1026943867457142880) (lf 13490512009) (lf 13490512009)) (node (lf 69826438324303) (lf 138001461477438) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 684626317392527492) (lf 13422878792) (lf 122056528871504) (lf 684626317392527492)) (node (lf 4228259887) (lf 126458065109076) (lf 4228259887) (lf 4228259887)) (node (lf 12396644407632368042000) (lf 137998104707084) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 206716307161204) (lf 666607517547266056) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 792721505079361672) (lf 112160387203096) (lf 891809489148756016) (lf 792721505079361672)) (node (lf 16644513974) (lf 981884782781349942) (lf 16644513974) (lf 16644513974)) (node (lf 120410684874907) (lf 138001460477974) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293455) (lf 666609712141336588) (lf 3293455) (lf 3293455))) (node (node (lf 1812111373) (lf 102258876825640) (lf 1812111373) (lf 1812111373)) (node (lf 15235326147) (lf 1117015860944044096) (lf 15235326147) (lf 15235326147)) (node (lf 15369789605) (lf 138001058660388) (lf 15369789605) (lf 15369789605)) (node (lf 3547567) (lf 693635712381304852) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597573) (lf 3187075) (lf 855785094605422618) (lf 1597573)) (node (lf 1400875) (lf 119858981978166) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 134701181263908) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007735) (lf 134702925807678) (lf 1007735) (lf 1007735))) (node (node (lf 81000834017446539126980612) (lf 16644137080) (lf 101166076264484) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 15301689444) (lf 16040452263) (lf 16040452263)) (node (lf 1744981) (lf 1130512367516958732) (lf 1744981) (lf 1744981)) (node (lf 2105595) (lf 87970057682952) (lf 2105595) (lf 2105595))) (node (node (lf 5704425477) (lf 8412535036313332006936) (lf 1071967774337515594) (lf 5704425477)) (node (lf 103916399648923) (lf 8486403096093294919738) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690034767) (lf 1130500273828397082) (lf 53332690034767) (lf 53332690034767)) (node (lf 3375389) (lf 909804095509020684) (lf 3375389) (lf 3375389))) (node (node (lf 14966579355) (lf 119853881704488) (lf 14966579355) (lf 14966579355)) (node (lf 97926681079912863791333380) (lf 954873080621727816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16577847527) (lf 1130496976098770982) (lf 16577847527) (lf 16577847527)) (node (lf 3178833) (lf 828759098391920660) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409392645) (lf 9060024331) (lf 909817295420342308) (lf 1409392645)) (node (lf 837765199679471754) (lf 136351925076026) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 112713566560397) (lf 1130488177992351752) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023651) (lf 138001997496390) (lf 2023651) (lf 2023651))) (node (node (lf 385031) (lf 112159514787904) (lf 855785095410728998) (lf 385031)) (node (lf 3691405331) (lf 9150422830154240180278) (lf 3691405331) (lf 3691405331)) (node (lf 135254830104774) (lf 1103473178103300116) (lf 135254830104774) (lf 135254830104774)) (node (lf 14093884496544902398014) (lf 7453250292487068925960) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 13745439023113) (lf 9150539907251877609496) (lf 1071965570347958342) (lf 13745439023113)) (node (lf 35738356211759) (lf 981886980462428218) (lf 35738356211759) (lf 35738356211759)) (node (lf 1843297) (lf 134701181567012) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 7453250294686092181516) (lf 3162411) (lf 3162411))) (node (node (lf 6644129827) (lf 11543593004) (lf 6644129827) (lf 6644129827)) (node (lf 8412670172896167502018) (lf 8412670172889455689804) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 2040037) (lf 1130525563401519142) (lf 2040037) (lf 2040037)) (node (lf 3440987) (lf 1071938082557329428) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73735) (lf 126450682626059) (lf 891817190561988670) (lf 73735)) (node (lf 103915728511141) (lf 125357748158536) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449862223) (lf 1103490769484300296) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 138003608223832) (lf 2007253) (lf 2007253))) (node (node (lf 1695903) (lf 119855828156506) (lf 91265371340838) (lf 1695903)) (node (lf 11437512780695877238806) (lf 8412634131997808754742) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691792317210304249880) (lf 1130534358286712852) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3383707) (lf 7305793433487435923464) (lf 3383707) (lf 3383707))) (node (node (lf 3959676955) (lf 13422362664) (lf 3959676955) (lf 3959676955)) (node (lf 105015575691422) (lf 981896874993221696) (lf 105015575691422) (lf 105015575691422)) (node (lf 7181492323) (lf 134703463268422) (lf 7181492323) (lf 7181492323)) (node (lf 3522871) (lf 76971720179724) (lf 3522871) (lf 3522871))) (node (node (lf 10773096719422698307588) (lf 9150485875051465343020) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15503777987) (lf 981901275455766612) (lf 15503777987) (lf 15503777987)) (node (lf 109412288176132714901618730) (lf 138001058758704) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3424613) (lf 93464394285078) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548869) (lf 3359091) (lf 7453223280784909303834) (lf 548869)) (node (lf 819750800901554310) (lf 9150611975841031946284) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 50032947060803) (lf 1117015860944126048) (lf 50032947060803) (lf 50032947060803)) (node (lf 13503584176538181550126) (lf 138002266783818) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 900803498022609030) (lf 15033491552) (lf 7305658340891777351716) (lf 900803498022609030)) (node (lf 7449468971) (lf 123159932829786) (lf 7449468971) (lf 7449468971)) (node (lf 5704933395) (lf 137999447851020) (lf 5704933395) (lf 5704933395)) (node (lf 17249018041) (lf 909801896485765128) (lf 17249018041) (lf 17249018041))) (node (node (lf 1812127763) (lf 125354526933016) (lf 8781560002974881234992) (lf 1812127763)) (node (lf 16644513944) (lf 1035927976967716918) (lf 16644513944) (lf 16644513944)) (node (lf 1126020317460381850) (lf 138002265882646) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3162391) (lf 6124985642184786214924) (lf 3162391) (lf 3162391))) (node (node (lf 156136825323532) (lf 102261695397928) (lf 156136825323532) (lf 156136825323532)) (node (lf 14161633475) (lf 136347495776320) (lf 14161633475) (lf 14161633475)) (node (lf 9003074083391570215076) (lf 1103490771363348516) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211591) (lf 87970862989332) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1204363) (lf 3416479) (lf 855768596964950042) (lf 1204363)) (node (lf 58827831861283) (lf 12214681654) (lf 58827831861283) (lf 58827831861283)) (node (lf 1679437) (lf 138001863581764) (lf 1679437) (lf 1679437)) (node (lf 1007715) (lf 1103490773510832196) (lf 1007715) (lf 1007715))) (node (node (lf 774698310208405636) (lf 1138814) (lf 891802891542118436) (lf 774698310208405636)) (node (lf 35737416622121) (lf 136354877866086) (lf 35737416622121) (lf 35737416622121)) (node (lf 48933972254741) (lf 137998105182220) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105581) (lf 7305649318299359805448) (lf 2105581) (lf 2105581))) (node (node (lf 83572884127876) (lf 918817891968090136) (lf 891817185193279550) (lf 83572884127876)) (node (lf 9224227824150620029098) (lf 8043699252721969889338) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 69825364451359) (lf 1130507970409906202) (lf 69825364451359) (lf 69825364451359)) (node (lf 3490077) (lf 693631314334793740) (lf 3490077) (lf 3490077))) (node (node (lf 123705863905425) (lf 8456585256) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111747289283) (lf 981894678385999944) (lf 117111747289283) (lf 117111747289283)) (node (lf 16577781927) (lf 138001058676774) (lf 16577781927) (lf 16577781927)) (node (lf 3375445) (lf 909828289731313684) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630814725) (lf 1026904286984699928) (lf 91270203244582) (lf 4630814725)) (node (lf 59926672416811) (lf 14227767360) (lf 59926672416811) (lf 59926672416811)) (node (lf 1062962225558880396) (lf 1130493675550572552) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056403) (lf 1130534361642156102) (lf 2056403) (lf 2056403))) (node (node (lf 1187979) (lf 9329164352) (lf 101166210482214) (lf 1187979)) (node (lf 12282388627) (lf 1008906378532094006) (lf 12282388627) (lf 12282388627)) (node (lf 16510599366) (lf 134702523645972) (lf 16510599366) (lf 16510599366)) (node (lf 2105569) (lf 7453277314084833198088) (lf 2105569) (lf 2105569))) (node (node (lf 1261056275853262868) (lf 11543085096) (lf 130849266401360) (lf 1261056275853262868)) (node (lf 69823350956063) (lf 1035930175990972474) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348696) (lf 134701584220202) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3309867) (lf 855785093665898508) (lf 3309867) (lf 3309867))) (node (node (lf 15235063971) (lf 8043600165833586163756) (lf 15235063971) (lf 15235063971)) (node (lf 8412670172895966150788) (lf 9150566957436944203852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 136354878750920) (lf 1130507971483648042) (lf 136354878750920) (lf 136354878750920)) (node (lf 3244383) (lf 84668301131798) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1122439) (lf 11543830572) (lf 107762877595716) (lf 1122439)) (node (lf 130304007577741) (lf 13422805064) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 134699301863432) (lf 14966972615) (lf 14966972615)) (node (lf 8121147447) (lf 7305541231908302716936) (lf 8121147447) (lf 8121147447))) (node (node (lf 1140957193) (lf 819738698689347608) (lf 909828291207708714) (lf 1140957193)) (node (lf 135802505339063) (lf 918834387998048310) (lf 135802505339063) (lf 135802505339063)) (node (lf 52233044189211) (lf 16845635606) (lf 52233044189211) (lf 52233044189211)) (node (lf 3260681) (lf 891787498379329544) (lf 3260681) (lf 3260681))) (node (node (lf 50029859659795) (lf 15033172008) (lf 50029859659795) (lf 50029859659795)) (node (lf 175926223028272) (lf 981901273039798336) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 16442982480) (lf 15369789603) (lf 15369789603)) (node (lf 3473723) (lf 101165002047508) (lf 3473723) (lf 3473723))) (node (node (lf 94569074278532) (lf 8265060173910305767468) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535120453701) (lf 1026937270387376212) (lf 44535120453701) (lf 44535120453701)) (node (lf 7315742765) (lf 1130512369932877872) (lf 7315742765) (lf 7315742765)) (node (lf 3359079) (lf 12348751894) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 286739) (lf 3252619) (lf 7453232287984164061210) (lf 286739)) (node (lf 8486322024707295297670) (lf 1116987273641803820) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99739700883462732043010058) (lf 1117018059967381604) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2105583) (lf 16845832280) (lf 2105583) (lf 2105583))) (node (node (lf 614411) (lf 15436144742) (lf 7305676355290286866468) (lf 614411)) (node (lf 11879702699) (lf 136354072559706) (lf 11879702699) (lf 11879702699)) (node (lf 14698586323) (lf 1130494775330652172) (lf 14698586323) (lf 14698586323)) (node (lf 1007723) (lf 7231817306008113594376) (lf 1007723) (lf 1007723))) (node (node (lf 12013707411) (lf 10201579544) (lf 104465953390654) (lf 12013707411)) (node (lf 32439015923739) (lf 1116992771602710582) (lf 32439015923739) (lf 32439015923739)) (node (lf 761947) (lf 138003608223766) (lf 761947) (lf 761947)) (node (lf 3293463) (lf 7010429357724455305228) (lf 3293463) (lf 3293463))) (node (node (lf 6375596059) (lf 981894675969933352) (lf 6375596059) (lf 6375596059)) (node (lf 46734143692867) (lf 8043699260418551283784) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029808136231) (lf 134701180911652) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342663) (lf 828752501322055700) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597587) (lf 3539325) (lf 909811792493494298) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 109963645616186) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 16845283408) (lf 44535388921869) (lf 44535388921869)) (node (lf 679987) (lf 134703328395332) (lf 679987) (lf 679987))) (node (node (lf 918828891447050372) (lf 1035927978913873974) (lf 90165859713060) (lf 918828891447050372)) (node (lf 11215841098488869093392) (lf 16644030584) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400518164) (lf 1103512759985618956) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1941693) (lf 828753600028393480) (lf 1941693) (lf 1941693))) (node (node (lf 116558434312324) (lf 8265042148516679974936) (lf 8191264200311683235902) (lf 116558434312324)) (node (lf 9224227823600260169882) (lf 918836587021303866) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12913288357382577569822) (lf 1103492969715548186) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3162407) (lf 87970326183948) (lf 3162407) (lf 3162407))) (node (node (lf 123156108132496) (lf 11543248940) (lf 123156108132496) (lf 123156108132496)) (node (lf 125907840344261) (lf 1026930674659786824) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805189808295) (lf 1103490771497566246) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490133) (lf 855765298430066708) (lf 3490133) (lf 3490133)))) (node (node (node (lf 13221568645) (lf 94567060045864) (lf 909823892490108976) (lf 13221568645)) (node (lf 59926672416805) (lf 15435874368) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436465223) (lf 1103478674856214536) (lf 5436465223) (lf 5436465223)) (node (lf 1728691) (lf 138002265997386) (lf 1728691) (lf 1728691))) (node (node (lf 1695889) (lf 109960491778120) (lf 7453340380972290916390) (lf 1695889)) (node (lf 1499191) (lf 7527172402059630149686) (lf 1499191) (lf 1499191)) (node (lf 53332287332377) (lf 1130507970007253012) (lf 53332287332377) (lf 53332287332377)) (node (lf 3227907) (lf 909828288926007304) (lf 3227907) (lf 3227907))) (node (node (lf 101715094446217) (lf 900814488306286632) (lf 101715094446217) (lf 101715094446217)) (node (lf 96114251527134608588390430) (lf 1116994970625966138) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 17181712606) (lf 16443179168) (lf 17181712606) (lf 17181712606)) (node (lf 3178801) (lf 7453340366678639755276) (lf 3178801) (lf 3178801))) (node (node (lf 12013887651) (lf 837764095804915756) (lf 12013887651) (lf 12013887651)) (node (lf 56629748359235) (lf 1008918473831350348) (lf 56629748359235) (lf 56629748359235)) (node (lf 61030076801099) (lf 1103492970789290026) (lf 61030076801099) (lf 61030076801099)) (node (lf 3375457) (lf 111061412429846) (lf 3375457) (lf 3375457)))) (node (node (node (lf 40134926016521) (lf 12214255623) (lf 108862389223494) (lf 40134926016521)) (node (lf 8707709976289488486564) (lf 125358016593996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523156041) (lf 1130525561388253192) (lf 44535523156041) (lf 44535523156041)) (node (lf 16712130791) (lf 5682263782215928414216) (lf 16712130791) (lf 16712130791))) (node (node (lf 5435957257) (lf 7527046284777389129752) (lf 93464394596394) (lf 5435957257)) (node (lf 855785096552530086) (lf 8486457137089800208438) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 50033349713947) (lf 137999849668630) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195149) (lf 909801897425715208) (lf 3195149) (lf 3195149))) (node (node (lf 120407194820755) (lf 16643981352) (lf 120407194820755) (lf 120407194820755)) (node (lf 5033730115) (lf 116555346772032) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 134705073881182) (lf 1876069) (lf 1876069)) (node (lf 3277119) (lf 720660612706942996) (lf 3277119) (lf 3277119))) (node (node (lf 1026915284114751620) (lf 8265096202707324796972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 1117009263874359380) (lf 44535120453641) (lf 44535120453641)) (node (lf 1941733) (lf 138000521101360) (lf 1941733) (lf 1941733)) (node (lf 3359083) (lf 909835981346619414) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1106053) (lf 3449251) (lf 7010555466210603302938) (lf 1106053)) (node (lf 26940786647049) (lf 12214337590) (lf 26940786647049) (lf 26940786647049)) (node (lf 113813212455107) (lf 136347898544234) (lf 113813212455107) (lf 113813212455107)) (node (lf 140753462198448) (lf 1130512370872401982) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1663115) (lf 868363) (lf 7453277329477995986980) (lf 1663115)) (node (lf 11745452199) (lf 15033253984) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 134702523580428) (lf 1728707) (lf 1728707)) (node (lf 2056379) (lf 693629115311538184) (lf 2056379) (lf 2056379))) (node (node (lf 945853788618653843) (lf 7527091320773662916632) (lf 108863999836230) (lf 945853788618653843)) (node (lf 11585104749883086422042) (lf 102261695447098) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241820749) (lf 1103472078994309146) (lf 6241820749) (lf 6241820749)) (node (lf 3522841) (lf 666609716033650700) (lf 3522841) (lf 3522841))) (node (node (lf 10805829787) (lf 981896874993221672) (lf 10805829787) (lf 10805829787)) (node (lf 55531042054213) (lf 918844283602698312) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400238163494748198) (lf 1130525563267301412) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3293515) (lf 7453232284685629177876) (lf 3293515) (lf 3293515)))) (node (node (node (lf 872488965) (lf 3441023) (lf 84668301574170) (lf 872488965)) (node (lf 6862972516324592599178) (lf 123157785346106) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928820162573) (lf 1130480481410842632) (lf 59928820162573) (lf 59928820162573)) (node (lf 2007267) (lf 1103512763743715396) (lf 2007267) (lf 2007267))) (node (node (lf 385041) (lf 981886982677020730) (lf 828759099599880230) (lf 385041)) (node (lf 97318457409680) (lf 8043618185729653817398) (lf 97318457409680) (lf 97318457409680)) (node (lf 1098995421161226388) (lf 1130488178797658132) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826975096895) (lf 747672310840082440) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 10256632912558071889926) (lf 8265060162915189489688) (lf 107758045757508) (lf 10256632912558071889926)) (node (lf 35738356244535) (lf 954865384040333370) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321375) (lf 134700509888538) (lf 15101321375) (lf 15101321375)) (node (lf 3309863) (lf 738667310608580620) (lf 3309863) (lf 3309863))) (node (node (lf 2617548835) (lf 119858310889516) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 109959619362888) (lf 125908377247941) (lf 125908377247941)) (node (lf 15504023753) (lf 134701315129382) (lf 15504023753) (lf 15504023753)) (node (lf 3277145) (lf 891794095985967124) (lf 3277145) (lf 3277145)))) (node (node (node (lf 11074183301) (lf 327691) (lf 108864000491590) (lf 11074183301)) (node (lf 103915728511147) (lf 112163608428616) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989323) (lf 1103486371437723656) (lf 6375989323) (lf 6375989323)) (node (lf 958565) (lf 16845045840) (lf 958565) (lf 958565))) (node (node (lf 1302663) (lf 1008922873824018516) (lf 891803991590617126) (lf 1302663)) (node (lf 65425170161703) (lf 9150485880549023481910) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526963769417) (lf 1130514567077117972) (lf 66526963769417) (lf 66526963769417)) (node (lf 3350935) (lf 7305766411889671651336) (lf 3350935) (lf 3350935))) (node (node (lf 101165808427156) (lf 94566456066088) (lf 101165808427156) (lf 101165808427156)) (node (lf 860289795624386718) (lf 1035937872303685696) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 17181712544) (lf 134702926397502) (lf 17181712544) (lf 17181712544)) (node (lf 3277107) (lf 891789697939456012) (lf 3277107) (lf 3277107))) (node (node (lf 55528088969251) (lf 7527172396562072010796) (lf 55528088969251) (lf 55528088969251)) (node (lf 12027736546106338197510) (lf 9150611993433217990732) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 109412288176133265261609034) (lf 134701583630378) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3514795) (lf 909817289648668694) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760605864921497911300) (lf 12483387450) (lf 111061412544586) (lf 79791760605864921497911300)) (node (lf 8707709976289488437388) (lf 13691240524) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553310987325458780586000) (lf 1103463281961631756) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16577781943) (lf 7010429355525432049672) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879456909) (lf 100065759117336) (lf 7453340386469849055280) (lf 11879456909)) (node (lf 1107989974287311014) (lf 8412697182392592056374) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 104576584816600607743361050) (lf 138000520839190) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3162383) (lf 999873890375827464) (lf 3162383) (lf 3162383))) (node (node (lf 981871590588432522) (lf 954863182198259752) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 6644392003) (lf 1117012562409111616) (lf 6644392003) (lf 6644392003)) (node (lf 13134604253569890156580) (lf 1103475378200330276) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3408193) (lf 7010456383720266088468) (lf 3408193) (lf 3408193))) (node (node (lf 56628540153895) (lf 954857687458938924) (lf 56628540153895) (lf 56628540153895)) (node (lf 48933166948361) (lf 1035947768177016922) (lf 48933166948361) (lf 48933166948361)) (node (lf 15906676909) (lf 1130534360165761072) (lf 15906676909) (lf 15906676909)) (node (lf 3506539) (lf 111056580591638) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 90117) (lf 3309935) (lf 87971265708058) (lf 90117)) (node (lf 100617059360931) (lf 9150593961442522431532) (lf 100617059360931) (lf 100617059360931)) (node (lf 13490495625) (lf 1026943868799320160) (lf 13490495625) (lf 13490495625)) (node (lf 69826438291535) (lf 134703329247300) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 7379382255801213173892) (lf 13690830855) (lf 130852622024792) (lf 7379382255801213173892)) (node (lf 7449485359) (lf 14227947604) (lf 7449485359) (lf 7449485359)) (node (lf 1728595) (lf 1130488178260787212) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 87970057207816) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1204243) (lf 116558433779736) (lf 909823887121399856) (lf 1204243)) (node (lf 136351858475160) (lf 8412724203990356328502) (lf 136351858475160) (lf 136351858475160)) (node (lf 1126021967331868874) (lf 134703328296982) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3326223) (lf 5682263784414951669772) (lf 3326223) (lf 3326223))) (node (node (lf 156136825372692) (lf 954865381221548072) (lf 156136825372692) (lf 156136825372692)) (node (lf 13624729795) (lf 1117018059967332416) (lf 13624729795) (lf 13624729795)) (node (lf 125909316706469) (lf 1103486373316771876) (lf 125909316706469) (lf 125909316706469)) (node (lf 3178821) (lf 101165808386068) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1204359) (lf 3219847) (lf 909828290133966874) (lf 1204359)) (node (lf 58826892337187) (lf 123157516910646) (lf 58826892337187) (lf 58826892337187)) (node (lf 981897982156300426) (lf 138000118751274) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974947) (lf 138001460691006) (lf 974947) (lf 974947))) (node (node (lf 112709673787525) (lf 1032199) (lf 1071957877390688292) (lf 112709673787525)) (node (lf 16040583343) (lf 136354743648356) (lf 16040583343) (lf 16040583343)) (node (lf 48933972369429) (lf 1103492968776024076) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056429) (lf 87970057748488) (lf 2056429) (lf 2056429))) (node (node (lf 10182981044251920580612) (lf 819738703521300504) (lf 12348751952) (lf 10182981044251920580612)) (node (lf 103916399583387) (lf 900822187169611834) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701915) (lf 134702523695130) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391773) (lf 76971719704588) (lf 3391773) (lf 3391773))) (node (node (lf 14966841503) (lf 119855223881768) (lf 14966841503) (lf 14966841503)) (node (lf 112713432342723) (lf 8412697192288196706376) (lf 112713432342723) (lf 112713432342723)) (node (lf 16040911047) (lf 1103478676869480486) (lf 16040911047) (lf 16040911047)) (node (lf 3211601) (lf 7453277320681902964756) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2483134469) (lf 83571943735320) (lf 101166211137574) (lf 2483134469)) (node (lf 1417261) (lf 12483280954) (lf 1417261) (lf 1417261)) (node (lf 129756131049668) (lf 134700912934920) (lf 129756131049668) (lf 129756131049668)) (node (lf 2023635) (lf 134703462678598) (lf 2023635) (lf 2023635))) (node (node (lf 385055) (lf 116557292929088) (lf 882806693175001126) (lf 385055)) (node (lf 11289668611578869858322) (lf 837769594705231926) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 14899888326) (lf 1103475377126588436) (lf 14899888326) (lf 14899888326)) (node (lf 14093884496544365527102) (lf 765686709349597192) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 48929945346069) (lf 954846692342661144) (lf 999907975236354118) (lf 48929945346069)) (node (lf 35738356211743) (lf 9150566947541339553850) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690051161) (lf 137999716450340) (lf 53332690051161) (lf 53332690051161)) (node (lf 3195179) (lf 765688907835981836) (lf 3195179) (lf 3195179))) (node (node (lf 11208532131) (lf 136350985551916) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 954875278302806092) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876169) (lf 1130534359494672422) (lf 1876169) (lf 1876169)) (node (lf 3473755) (lf 855768595756695574) (lf 3473755) (lf 3473755)))) (node (node (node (lf 188423) (lf 126453166161960) (lf 909831589071503422) (lf 188423)) (node (lf 97318390243469) (lf 126457259802696) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 1130512367248523272) (lf 13893198023) (lf 13893198023)) (node (lf 2023543) (lf 138004682096728) (lf 2023543) (lf 2023543))) (node (node (lf 1695919) (lf 119856096591962) (lf 828759099868315690) (lf 1695919)) (node (lf 105015777091763) (lf 8486421108292781178934) (lf 105015777091763) (lf 105015777091763)) (node (lf 12691900407449987383320) (lf 134700509380630) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3178761) (lf 882780299124572168) (lf 3178761) (lf 3178761))) (node (node (lf 6107160603) (lf 13690830888) (lf 6107160603) (lf 6107160603)) (node (lf 860289795624386718) (lf 1008918473160097856) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7181459491) (lf 138001998151750) (lf 7181459491) (lf 7181459491)) (node (lf 3359035) (lf 1071933684510818316) (lf 3359035) (lf 3359035))) (node (node (lf 88255274378863047984037892) (lf 900814491930394668) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503843527) (lf 1008922871877861460) (lf 15503843527) (lf 15503843527)) (node (lf 1941613) (lf 1103486374122078256) (lf 1941613) (lf 1941613)) (node (lf 3457381) (lf 909823886718533654) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 155659) (lf 3391859) (lf 828753601236353050) (lf 155659)) (node (lf 1035923583015338118) (lf 1026915281496997932) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979623499) (lf 123153758896224) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911023) (lf 16443179088) (lf 16040911023) (lf 16040911023))) (node (node (lf 106507) (lf 15033524320) (lf 7453232293481722200100) (lf 106507)) (node (lf 4228243495) (lf 125358956118106) (lf 4228243495) (lf 4228243495)) (node (lf 6107586627) (lf 1103472078054785036) (lf 6107586627) (lf 6107586627)) (node (lf 1153058410315284664) (lf 74772159578120) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3422773267) (lf 126454038577176) (lf 96762929479728) (lf 3422773267)) (node (lf 1531963) (lf 1035927978309894198) (lf 1531963) (lf 1531963)) (node (lf 6510321755) (lf 16442327062) (lf 6510321755) (lf 6510321755)) (node (lf 3211543) (lf 6272559594774731063308) (lf 3211543) (lf 3211543))) (node (node (lf 1302559) (lf 102263037575208) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 8456585280) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 1130512369127571492) (lf 1892455) (lf 1892455)) (node (lf 3227975) (lf 87970863054868) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335435) (lf 3441021) (lf 855768597501820954) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 136351656640566) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921925) (lf 134703328747588) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007699) (lf 1130512371275055172) (lf 1007699) (lf 1007699))) (node (node (lf 918813498284261508) (lf 837769590141796359) (lf 891802892078989348) (lf 918813498284261508)) (node (lf 35737416605737) (lf 15436071014) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400632900) (lf 134699570364428) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2105533) (lf 7453223270889304653832) (lf 2105533) (lf 2105533))) (node (node (lf 116558434312338) (lf 954846689523925016) (lf 891817185730150462) (lf 116558434312338)) (node (lf 9224227824150620029082) (lf 8486421110491804434490) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12913153249393756454942) (lf 1103489671180615706) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3522845) (lf 101165808320524) (lf 3522845) (lf 3522845))) (node (node (lf 88521290481808) (lf 136347898544168) (lf 88521290481808) (lf 88521290481808)) (node (lf 125907840311491) (lf 1008916274808094792) (lf 125907840311491) (lf 125907840311491)) (node (lf 15503777959) (lf 1130507971215212582) (lf 15503777959) (lf 15503777959)) (node (lf 3391829) (lf 101165002522644) (lf 3391829) (lf 3391829)))) (node (node (node (lf 9463472261) (lf 83571944275992) (lf 891806195445710890) (lf 9463472261)) (node (lf 24741897609229) (lf 14630469696) (lf 24741897609229) (lf 24741897609229)) (node (lf 129756131000460) (lf 1103473177297993736) (lf 129756131000460) (lf 129756131000460)) (node (lf 2056371) (lf 134703731048522) (lf 2056371) (lf 2056371))) (node (node (lf 1187975) (lf 954873081225707592) (lf 101166210547750) (lf 1187975)) (node (lf 12550824099) (lf 1035927976698970166) (lf 12550824099) (lf 12550824099)) (node (lf 135254830104774) (lf 101165002874900) (lf 135254830104774) (lf 135254830104774)) (node (lf 3162371) (lf 792708307113869320) (lf 3162371) (lf 3162371))) (node (node (lf 1261056275853246472) (lf 819749693805658152) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 34638576148511) (lf 9150620990736868098106) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401457348688) (lf 138000119103530) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3326251) (lf 882806691430170636) (lf 3326251) (lf 3326251))) (node (node (lf 11476983971) (lf 7379535393577343860780) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167501956) (lf 981896877409255500) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 61030211084363) (lf 1103489672254357546) (lf 61030211084363) (lf 61030211084363)) (node (lf 3277151) (lf 999883785980035094) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1368199) (lf 11543085067) (lf 107762877661252) (lf 1368199)) (node (lf 103915460010125) (lf 116561923440716) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 137997836746760) (lf 16040714439) (lf 16040714439)) (node (lf 8523800679) (lf 7453115184498247565320) (lf 8523800679) (lf 8523800679))) (node (node (lf 3288473613) (lf 837753097467265048) (lf 7453340383171314171946) (lf 3288473613)) (node (lf 135802102669479) (lf 8043735279319965663286) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398212635) (lf 134701180551190) (lf 51133398212635) (lf 51133398212635)) (node (lf 3293449) (lf 891787498916200456) (lf 3293449) (lf 3293449))) (node (node (lf 50031738740763) (lf 15301640232) (lf 50031738740763) (lf 50031738740763)) (node (lf 21475369008) (lf 1008922871206674496) (lf 21475369008) (lf 21475369008)) (node (lf 15504007363) (lf 16845635664) (lf 15504007363) (lf 15504007363)) (node (lf 3506491) (lf 855765297221779476) (lf 3506491) (lf 3506491))) (node (node (lf 125355869642914) (lf 8412634126500250615852) (lf 125355869642914) (lf 125355869642914)) (node (lf 48933166964805) (lf 9150611997831264501844) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315693645) (lf 1103492971191943216) (lf 7315693645) (lf 7315693645)) (node (lf 3408231) (lf 909831583300042774) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 548883) (lf 3375481) (lf 747682206444732442) (lf 548883)) (node (lf 26940786663461) (lf 94566456573996) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291179273090748661770) (lf 125352782151780) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1958065) (lf 138003608961118) (lf 1958065) (lf 1958065))) (node (node (lf 1155211) (lf 15435874315) (lf 7453250307880231714852) (lf 1155211)) (node (lf 11879702695) (lf 14630764634) (lf 11879702695) (lf 11879702695)) (node (lf 14295916739) (lf 1130496974353940492) (lf 14295916739) (lf 14295916739)) (node (lf 1007707) (lf 7305604282303086018568) (lf 1007707) (lf 1007707))) (node (node (lf 14161191059) (lf 6863008534118911098904) (lf 909834889216999492) (lf 14161191059)) (node (lf 11585104751532957909034) (lf 954865381221597242) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6510321749) (lf 138004682096662) (lf 6510321749) (lf 6510321749)) (node (lf 3326231) (lf 7231790286609372577804) (lf 3326231) (lf 3326231))) (node (node (lf 4228112407) (lf 1117002666804314152) (lf 4228112407) (lf 4228112407)) (node (lf 55531042021443) (lf 8265060189303468556360) (lf 55531042021443) (lf 55531042021443)) (node (lf 65427854647335) (lf 137999715794980) (lf 65427854647335) (lf 65427854647335)) (node (lf 3162443) (lf 7453223277486374420500) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597603) (lf 3359103) (lf 909811793030365210) (lf 1597603)) (node (lf 96218878664867) (lf 112162668904506) (lf 96218878664867) (lf 96218878664867)) (node (lf 42336231399437) (lf 138003608412254) (lf 42336231399437) (lf 42336231399437)) (node (lf 111830139851395718072385586) (lf 138001863278660) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 139275) (lf 102263910039610) (lf 828755801064947750) (lf 139275)) (node (lf 11215908654132681310224) (lf 837769590544482358) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 117112149942421) (lf 1130534357749841932) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153058959936815292) (lf 7305658325498614562824) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 30238650343447) (lf 900803495471939608) (lf 104459510874174) (lf 30238650343447)) (node (lf 12685107373) (lf 8265096210403906191418) (lf 12685107373) (lf 12685107373)) (node (lf 15101321435) (lf 1130514567479771162) (lf 15101321435) (lf 15101321435)) (node (lf 3211559) (lf 828752500785184780) (lf 3211559) (lf 3211559))) (node (node (lf 1008894837821472912) (lf 109962706092076) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 112713432342661) (lf 9150620998433449492552) (lf 112713432342661) (lf 112713432342661)) (node (lf 9076870067985174806694) (lf 1130512369261789222) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539285) (lf 855765298966937620) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000375941) (lf 94560953106443) (lf 96767761383472) (lf 10000375941)) (node (lf 59926672416781) (lf 868416) (lf 59926672416781) (lf 59926672416781)) (node (lf 6376005711) (lf 1130500272620437512) (lf 6376005711) (lf 6376005711)) (node (lf 9224480056518695862450) (lf 1130525565817438282) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1302667) (lf 954875280517398604) (lf 855775194571587622) (lf 1302667)) (node (lf 34638307680295) (lf 7822320307239519846454) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865737) (lf 1103489670777962516) (lf 66526426865737) (lf 66526426865737)) (node (lf 3252619) (lf 101164197216264) (lf 3252619) (lf 3252619))) (node (node (lf 101715631349897) (lf 981879282806915112) (lf 101715631349897) (lf 101715631349897)) (node (lf 96114251522628260181950494) (lf 954873077803057216) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101313184) (lf 12349341819) (lf 15101313184) (lf 15101313184)) (node (lf 3211569) (lf 855760900383555596) (lf 3211569) (lf 3211569))) (node (node (lf 15235113123) (lf 837764097147093036) (lf 15235113123) (lf 15235113123)) (node (lf 12027628456416746422278) (lf 9150593979034708475980) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 61030076801067) (lf 1130514568553513002) (lf 61030076801067) (lf 61030076801067)) (node (lf 3408225) (lf 10738139158) (lf 3408225) (lf 3408225)))) (node (node (node (lf 40134926082057) (lf 12214255627) (lf 108862389289030) (lf 40134926082057)) (node (lf 8707655931444491223180) (lf 126457528238156) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53331750412361) (lf 1103512759717183496) (lf 53331750412361) (lf 53331750412361)) (node (lf 2040055) (lf 720657313366704136) (lf 2040055) (lf 2040055))) (node (node (lf 5436219409) (lf 8412490000317058220056) (lf 909828291610361904) (lf 5436219409)) (node (lf 9076653869361651925158) (lf 954863183674900534) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 104576584825608357357961290) (lf 134701583253526) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3244301) (lf 8191264170624869285896) (lf 3244301) (lf 3244301))) (node (node (lf 120409073901723) (lf 1032232) (lf 120409073901723) (lf 120409073901723)) (node (lf 5033746499) (lf 1117009263874179136) (lf 5033746499) (lf 5033746499)) (node (lf 13134604257418382426180) (lf 138003608764510) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3309887) (lf 6125012668180596998164) (lf 3309887) (lf 3309887))) (node (node (lf 125355869642884) (lf 8412670155297269645356) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166964745) (lf 116556689129556) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941709) (lf 134701986283568) (lf 1941709) (lf 1941709)) (node (lf 3391851) (lf 108857020432406) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 1138821) (lf 3473785) (lf 7231916395095520575514) (lf 1138821)) (node (lf 1333091880732508196) (lf 109963377180726) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 120410416455883) (lf 137998105485324) (lf 120410416455883) (lf 120410416455883)) (node (lf 974965) (lf 1103492972131467326) (lf 974965) (lf 974965))) (node (node (lf 1155085) (lf 1138794) (lf 792723700276658212) (lf 1155085)) (node (lf 12819226795) (lf 136354475212896) (lf 12819226795) (lf 12819226795)) (node (lf 1728659) (lf 1130507969470382092) (lf 1728659) (lf 1728659)) (node (lf 1007725) (lf 101165808287752) (lf 1007725) (lf 1007725))) (node (node (lf 1220629) (lf 7822239225953552613400) (lf 108863999901766) (lf 1220629)) (node (lf 105016045559979) (lf 1116994970222854202) (lf 105016045559979) (lf 105016045559979)) (node (lf 761941) (lf 1130493676758532122) (lf 761941) (lf 761941)) (node (lf 3195163) (lf 666609716570521612) (lf 3195163) (lf 3195163))) (node (node (lf 12819112095) (lf 1117004865827602472) (lf 12819112095) (lf 12819112095)) (node (lf 46734143692805) (lf 8265096218100487585864) (lf 46734143692805) (lf 46734143692805)) (node (lf 16040911075) (lf 1103512761596231716) (lf 16040911075) (lf 16040911075)) (node (lf 3342667) (lf 747678907909849108) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1409359877) (lf 3473791) (lf 1071941381092212762) (lf 1409359877)) (node (lf 783720904639398026) (lf 125356808634426) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 59928551661581) (lf 1103463281693196296) (lf 59928551661581) (lf 59928551661581)) (node (lf 2007251) (lf 1130534361507938372) (lf 2007251) (lf 2007251))) (node (node (lf 647185) (lf 102261695397895) (lf 7305703377987562766374) (lf 647185)) (node (lf 1466419) (lf 8264979114614571089974) (lf 1466419) (lf 1466419)) (node (lf 134154714382484) (lf 134700913033236) (lf 134154714382484) (lf 134154714382484)) (node (lf 69826438225983) (lf 6494019600652427411464) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10256632915856673923078) (lf 8412634115505134338072) (lf 999906875724660804) (lf 10256632915856673923078)) (node (lf 35738356244527) (lf 8265123232001670463546) (lf 35738356244527) (lf 35738356244527)) (node (lf 14967070927) (lf 137999044771866) (lf 14967070927) (lf 14967070927)) (node (lf 3326247) (lf 828753600296828940) (lf 3326247) (lf 3326247))) (node (node (lf 2885984291) (lf 123156845821996) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 1117002667207360584) (lf 117111747289221) (lf 117111747289221)) (node (lf 2040039) (lf 137999850012710) (lf 2040039) (lf 2040039)) (node (lf 3342681) (lf 909808493958610964) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13221666949) (lf 100064618266664) (lf 111063023747146) (lf 13221666949)) (node (lf 97318390292621) (lf 116561655005256) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 1130507969201946632) (lf 7449731147) (lf 7449731147)) (node (lf 958549) (lf 138003608223824) (lf 958549) (lf 958549))) (node (node (lf 1433735) (lf 1117009264881107028) (lf 909818389563260966) (lf 1433735)) (node (lf 65425170161687) (lf 900819989488533558) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332287234073) (lf 134700107169812) (lf 53332287234073) (lf 53332287234073)) (node (lf 3449251) (lf 7453340364479616499720) (lf 3449251) (lf 3449251))) (node (node (lf 101165338624136) (lf 12214255656) (lf 101165338624136) (lf 101165338624136)) (node (lf 105015844192430) (lf 109958276907072) (lf 105015844192430) (lf 105015844192430)) (node (lf 1859683) (lf 104464343064638) (lf 1859683) (lf 1859683)) (node (lf 3359031) (lf 909804095912099852) (lf 3359031) (lf 3359031))) (node (node (lf 55528357437477) (lf 7822320301741961707564) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490512067) (lf 1035940072937799756) (lf 13490512067) (lf 13490512067)) (node (lf 109412288176133265261609002) (lf 138000118513706) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3539297) (lf 101166210138134) (lf 3539297) (lf 3539297)))) (node (node (node (lf 79791760605869319544422404) (lf 1105984) (lf 999910178688843850) (lf 79791760605869319544422404)) (node (lf 1433647) (lf 119860995244116) (lf 1433647) (lf 1433647)) (node (lf 12396576851988690042896) (lf 666609718919331852) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023607) (lf 7305577260705321746440) (lf 2023607) (lf 2023607))) (node (node (lf 10805715081) (lf 102264782405656) (lf 855780692129726512) (lf 10805715081)) (node (lf 1107989974220161190) (lf 8486484158687564480566) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 122610245066955) (lf 16443179030) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211535) (lf 1071931485487497224) (lf 3211535) (lf 3211535))) (node (node (lf 981886983952621706) (lf 1008906378532012072) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 13356277955) (lf 119855223881792) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 1130496975964553252) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440961) (lf 7231817312605183361044) (lf 3440961) (lf 3440961))) (node (node (lf 56628540203047) (lf 8265123224305089069100) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933703852041) (lf 9150621008329054142554) (lf 48933703852041) (lf 48933703852041)) (node (lf 15906480301) (lf 104465953628222) (lf 15906480301) (lf 15906480301)) (node (lf 3162479) (lf 999910174259494934) (lf 3162479) (lf 3162479)))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 828752501724708890) (lf 155653)) (node (lf 127005875298467) (lf 1008900882987483180) (lf 127005875298467) (lf 127005875298467)) (node (lf 110514207752328) (lf 9150621011627589025888) (lf 110514207752328) (lf 110514207752328)) (node (lf 13503516619794991923246) (lf 134703463465030) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 900799099506311300) (lf 13691314252) (lf 1071978767843180638) (lf 900799099506311300)) (node (lf 3154468903) (lf 136353669906516) (lf 3154468903) (lf 3154468903)) (node (lf 6107603027) (lf 87970326421516) (lf 6107603027) (lf 6107603027)) (node (lf 206716307144792) (lf 101164196741128) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 1543675923) (lf 119856968712216) (lf 909823887658270768) (lf 1543675923)) (node (lf 136351858475160) (lf 9150593966940080570422) (lf 136351858475160) (lf 136351858475160)) (node (lf 1126021967331868826) (lf 138001997414422) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178773) (lf 720657313635139596) (lf 3178773) (lf 3178773))) (node (node (lf 156136825372684) (lf 981886979388424232) (lf 156136825372684) (lf 156136825372684)) (node (lf 14161600707) (lf 125352782102592) (lf 14161600707) (lf 14161600707)) (node (lf 15906676933) (lf 1130507971080994852) (lf 15906676933) (lf 15906676933)) (node (lf 3195205) (lf 891800697082265620) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1335431) (lf 3375485) (lf 7231979445490303877146) (lf 1335431)) (node (lf 58827831877675) (lf 125356540198966) (lf 58827831877675) (lf 58827831877675)) (node (lf 981896882577490058) (lf 138000521404464) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974931) (lf 1130525565012131902) (lf 974931) (lf 974931))) (node (node (lf 112711552868493) (lf 1106046) (lf 7305766427282834440228) (lf 112711552868493)) (node (lf 1450033) (lf 15301853284) (lf 1450033) (lf 1450033)) (node (lf 51133264076869) (lf 1130514566540247052) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056381) (lf 999887087334047752) (lf 2056381) (lf 2056381))) (node (node (lf 117108257235091) (lf 837753097870065688) (lf 130854232637528) (lf 117108257235091)) (node (lf 105015911276715) (lf 9150485882748046737466) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034719) (lf 138001058578458) (lf 53332690034719) (lf 53332690034719)) (node (lf 3440925) (lf 6272586616372495335436) (lf 3440925) (lf 3440925))) (node (node (lf 999903581619609754) (lf 1117015860944044072) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 117111478853827) (lf 981894677043822664) (lf 117111478853827) (lf 117111478853827)) (node (lf 16040911015) (lf 1130500274633703462) (lf 16040911015) (lf 16040911015)) (node (lf 3244369) (lf 792714904183635988) (lf 3244369) (lf 3244369)))) (node (node (node (lf 4630618117) (lf 918817895927611416) (lf 891803996422455334) (lf 4630618117)) (node (lf 26941055131685) (lf 13422362688) (lf 26941055131685) (lf 26941055131685)) (node (lf 112713499443340) (lf 137999447818248) (lf 112713499443340) (lf 112713499443340)) (node (lf 2023603) (lf 138001997561926) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 119856096297024) (lf 891813892429758502) (lf 647199)) (node (lf 12550856883) (lf 954863182198341686) (lf 12550856883) (lf 12550856883)) (node (lf 16510599378) (lf 1130496974890811412) (lf 16510599378) (lf 16510599378)) (node (lf 2105593) (lf 828759097586614280) (lf 2105593) (lf 2105593))) (node (node (lf 48929945346057) (lf 9150593950447406153752) (lf 111056580640842) (lf 48929945346057)) (node (lf 69823350956087) (lf 981886981804605498) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018385) (lf 134701315784742) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244331) (lf 765688908372852748) (lf 3244331) (lf 3244331))) (node (node (lf 11476967587) (lf 11543756844) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 9150539935839179931724) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16711983305) (lf 1130500274902138922) (lf 16711983305) (lf 16711983305)) (node (lf 3490139) (lf 882790193923571734) (lf 3490139) (lf 3490139)))) (node (node (node (lf 319495) (lf 9329000488) (lf 891820489096872004) (lf 319495)) (node (lf 130304007577765) (lf 13422641224) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972619) (lf 1103492968507588616) (lf 14966972619) (lf 14966972619)) (node (lf 8523817079) (lf 1130534363252768862) (lf 8523817079) (lf 8523817079))) (node (node (lf 7600842271574581133446) (lf 126452293746699) (lf 7453277332776530870314) (lf 7600842271574581133446)) (node (lf 101717107957927) (lf 918834386655871030) (lf 101717107957927) (lf 101717107957927)) (node (lf 1794139) (lf 137999044263958) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 882780299661443080) (lf 3211529) (lf 3211529))) (node (node (lf 6107127827) (lf 14227767336) (lf 6107127827) (lf 6107127827)) (node (lf 175926223028272) (lf 1035940071326974016) (lf 175926223028272) (lf 175926223028272)) (node (lf 15504023779) (lf 134703731703882) (lf 15504023779) (lf 15504023779)) (node (lf 3391803) (lf 693635708220522516) (lf 3391803) (lf 3391803))) (node (node (lf 125905692565667) (lf 7822338316140471222316) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486430125394151096454) (lf 9150593983432754987092) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742821) (lf 1130507971886301232) (lf 7315742821) (lf 7315742821)) (node (lf 3506533) (lf 104465953177622) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286731) (lf 3424627) (lf 7010510430214329516058) (lf 286731)) (node (lf 1035927981061849222) (lf 9150620983040286703660) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 58829979639883) (lf 1117015861346893920) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407076245678) (lf 16845832272) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 221195) (lf 15301927012) (lf 747687704002871332) (lf 221195)) (node (lf 7449468967) (lf 126458467762266) (lf 7449468967) (lf 7449468967)) (node (lf 6107586579) (lf 1130493675819008012) (lf 6107586579) (lf 6107586579)) (node (lf 2056315) (lf 74772696449032) (lf 2056315) (lf 2056315))) (node (node (lf 5570256915) (lf 10201415704) (lf 909831590682116158) (lf 5570256915)) (node (lf 34638576115739) (lf 1116992771199942710) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241869909) (lf 16844980246) (lf 6241869909) (lf 6241869909)) (node (lf 3227927) (lf 6493920523659648335884) (lf 3227927) (lf 3227927))) (node (node (lf 2080595991) (lf 119852807749672) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 136347898544192) (lf 1613893) (lf 1613893)) (node (lf 61029808365607) (lf 1103492970386636836) (lf 61029808365607) (lf 61029808365607)) (node (lf 3260743) (lf 999887088139354132) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597579) (lf 3473789) (lf 8191210137324945391642) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 12214845494) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51132727140427) (lf 138001997799494) (lf 51132727140427) (lf 51132727140427)) (node (lf 811091) (lf 1103492972534120516) (lf 811091) (lf 811091))) (node (node (lf 7527046280383705464964) (lf 837769595577647158) (lf 909817290051633188) (lf 7527046280383705464964)) (node (lf 35737416572945) (lf 16643981418) (lf 35737416572945) (lf 35737416572945)) (node (lf 102762974726248130400632852) (lf 1103503963892465676) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2007277) (lf 738665111048454152) (lf 2007277) (lf 2007277))) (node (node (lf 954846693886673028) (lf 83571339952152) (lf 909831583702794302) (lf 954846693886673028)) (node (lf 9224227824150619963546) (lf 918836585679126586) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 105785658228184424664121374) (lf 1130511268944838682) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195173) (lf 891800696545394700) (lf 3195173) (lf 3195173))) (node (node (lf 1008894837821472912) (lf 100067101294636) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 125908377182403) (lf 9150593976835685220424) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008828350631) (lf 1103489671985922086) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424597) (lf 101165002588180) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000343173) (lf 1116976279532273688) (lf 909820593955225642) (lf 10000343173)) (node (lf 59926403964965) (lf 15033172032) (lf 59926403964965) (lf 59926403964965)) (node (lf 1695823) (lf 1130494775062216712) (lf 1695823) (lf 1695823)) (node (lf 1859795) (lf 138002265931850) (lf 1859795) (lf 1859795))) (node (node (lf 1302673) (lf 1026930675263766600) (lf 999900283486847014) (lf 1302673)) (node (lf 12550824083) (lf 100062672191542) (lf 12550824083) (lf 12550824083)) (node (lf 53332287332425) (lf 138001058529300) (lf 53332287332425) (lf 53332287332425)) (node (lf 3187075) (lf 855785093397463048) (lf 3187075) (lf 3187075))) (node (node (lf 88520954912905) (lf 837764092583575592) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823216705591) (lf 1116994970223198266) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401323098192) (lf 134701986873392) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3457325) (lf 909828289194442764) (lf 3457325) (lf 3457325))) (node (node (lf 12013854883) (lf 7527109346167288709164) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 8412724216084984234060) (lf 1630279) (lf 1630279)) (node (lf 61030211084331) (lf 1130511270018580522) (lf 61030211084331) (lf 61030211084331)) (node (lf 3318163) (lf 12349341718) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1630343) (lf 94565113888775) (lf 999906880153960516) (lf 1630343)) (node (lf 130303739076749) (lf 119860458373196) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040845519) (lf 134699301928968) (lf 16040845519) (lf 16040845519)) (node (lf 8523800631) (lf 630578719991365640) (lf 8523800631) (lf 8523800631))) (node (node (lf 5435957261) (lf 94568200896536) (lf 909820588586516522) (lf 5435957261)) (node (lf 105015642841255) (lf 8265096208204882935862) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232909905947) (lf 137999715434518) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326217) (lf 8781541966586139164680) (lf 3326217) (lf 3326217))) (node (node (lf 85232590957989897410068490) (lf 15435874344) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1597507) (lf 1026937269984591936) (lf 1597507) (lf 1597507)) (node (lf 15504007331) (lf 16442982488) (lf 15504007331) (lf 15504007331)) (node (lf 3522875) (lf 909808493555531796) (lf 3522875) (lf 3522875))) (node (node (lf 1026915284114751620) (lf 918828889097732140) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 40136939708425) (lf 1026937271729553492) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693613) (lf 1130514568956166192) (lf 7315693613) (lf 7315693613)) (node (lf 3424615) (lf 104459510726678) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 548899) (lf 3408249) (lf 7231889373497756303386) (lf 548899)) (node (lf 22542605918217) (lf 1116987274044571692) (lf 22542605918217) (lf 22542605918217)) (node (lf 99740291233317385855918090) (lf 1117018060370149476) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1941681) (lf 138004682702958) (lf 1941681) (lf 1941681))) (node (node (lf 1269899) (lf 868359) (lf 828759099465662500) (lf 1269899)) (node (lf 12819243183) (lf 125359358771296) (lf 12819243183) (lf 12819243183)) (node (lf 14295916691) (lf 792710508083281932) (lf 14295916691) (lf 14295916691)) (node (lf 1007675) (lf 7453178234893030866952) (lf 1007675) (lf 1007675))) (node (node (lf 12013756563) (lf 819738699360550936) (lf 107764488208452) (lf 12013756563)) (node (lf 11585104751532957909018) (lf 981886979388473402) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6510321741) (lf 87971265945626) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 7305577262904345001996) (lf 3424537) (lf 3424537))) (node (node (lf 6375596055) (lf 109959619084328) (lf 6375596055) (lf 6375596055)) (node (lf 46734412161093) (lf 918844282260521032) (lf 46734412161093) (lf 46734412161093)) (node (lf 13208400242012121219142) (lf 134701180977188) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3195211) (lf 738671708655091732) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7158066364012550996100) (lf 3383707) (lf 8191264180520473935898) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 116560715481146) (lf 102816082665643) (lf 102816082665643)) (node (lf 59928551710733) (lf 138004682154094) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023669) (lf 134703328460868) (lf 2023669) (lf 2023669))) (node (node (lf 139271) (lf 954865384644313146) (lf 7453250308979743342630) (lf 139271)) (node (lf 11879702701) (lf 7527109351664846848054) (lf 11879702701) (lf 11879702701)) (node (lf 134154714497220) (lf 134700106694676) (lf 134154714497220) (lf 134154714497220)) (node (lf 69826975227999) (lf 7453232278088559411208) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 84022336846697872777953286) (lf 9150485864056349065240) (lf 891820483728162884) (lf 84022336846697872777953286)) (node (lf 12685099180) (lf 8412670162993851039802) (lf 12685099180) (lf 12685099180)) (node (lf 123710025195727) (lf 134700509823002) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227943) (lf 7453223273088327909388) (lf 3227943) (lf 3227943))) (node (node (lf 123156108083344) (lf 112161729380396) (lf 123156108083344) (lf 123156108083344)) (node (lf 125908377215173) (lf 1035937873914544200) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892581) (lf 1103492970520854566) (lf 1892581) (lf 1892581)) (node (lf 3178841) (lf 882786896731209748) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11074117765) (lf 94567328481320) (lf 104465953980478) (lf 11074117765)) (node (lf 11068532859376786243596) (lf 16643981376) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7449747535) (lf 134702523547656) (lf 7449747535) (lf 7449747535)) (node (lf 2007157) (lf 1130534361910591562) (lf 2007157) (lf 2007157))) (node (node (lf 1433739) (lf 981896878281670732) (lf 882796792335859750) (lf 1433739)) (node (lf 34638307680279) (lf 8265042165009354391606) (lf 34638307680279) (lf 34638307680279)) (node (lf 48933972287513) (lf 1130512368053829652) (lf 48933972287513) (lf 48933972287513)) (node (lf 3260675) (lf 101164197281800) (lf 3260675) (lf 3260675))) (node (node (lf 828750302635262088) (lf 94565113888808) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 105015911309487) (lf 1008916274136809536) (lf 105015911309487) (lf 105015911309487)) (node (lf 140752589668512) (lf 16845832352) (lf 140752589668512) (lf 140752589668512)) (node (lf 3244337) (lf 855760900920426508) (lf 3244337) (lf 3244337))) (node (node (lf 8338730055520019054755) (lf 918828887084367916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 1008918475173527628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 61030076604459) (lf 134701583564842) (lf 61030076604459) (lf 61030076604459)) (node (lf 3440993) (lf 101166075904022) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79790579942186610048679940) (lf 12483354682) (lf 999907979665588294) (lf 79790579942186610048679940)) (node (lf 8707709976289488486540) (lf 13691076684) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750395977) (lf 1130534357481406472) (lf 53331750395977) (lf 53331750395977)) (node (lf 16712130743) (lf 6051198663690790535176) (lf 16712130743) (lf 16712130743))) (node (node (lf 9731940489) (lf 774702705905336344) (lf 101166881636400) (lf 9731940489)) (node (lf 1107989974287311026) (lf 9150539923744552026166) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 104576584825608357357961242) (lf 138000118136854) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3293453) (lf 8781559980984648679432) (lf 3293453) (lf 3293453))) (node (node (lf 120409073868947) (lf 837769590141796392) (lf 120409073868947) (lf 120409073868947)) (node (lf 5570617411) (lf 116556688949312) (lf 5570617411) (lf 5570617411)) (node (lf 13134604257418382426148) (lf 138004682506350) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3350935) (lf 6493947549655459119124) (lf 3350935) (lf 3350935))) (node (node (lf 1368103) (lf 954857686116761644) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 1117009264277127252) (lf 48933703852101) (lf 48933703852101)) (node (lf 1941677) (lf 138000521166896) (lf 1941677) (lf 1941677)) (node (lf 3441003) (lf 108857557303318) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 1204357) (lf 3506553) (lf 7453277323980437848090) (lf 1204357)) (node (lf 1333091880732508168) (lf 112162400469046) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 120410282221763) (lf 137999045009434) (lf 120410282221763) (lf 120410282221763)) (node (lf 958547) (lf 1130514569895690302) (lf 958547) (lf 958547))) (node (node (lf 24740152582149) (lf 16644104312) (lf 855785095276511268) (lf 24740152582149)) (node (lf 16040452267) (lf 15033417824) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 1103489670241091596) (lf 14698569923) (lf 14698569923)) (node (lf 893021) (lf 891800696276959240) (lf 893021) (lf 893021))) (node (node (lf 5704425491) (lf 8043600154838469885976) (lf 111063023091786) (lf 5704425491)) (node (lf 105016045559963) (lf 8043681238323460374586) (lf 105016045559963) (lf 105016045559963)) (node (lf 761933) (lf 1130494776270176282) (lf 761933) (lf 761933)) (node (lf 3244315) (lf 8191020978444014092300) (lf 3244315) (lf 3244315))) (node (node (lf 14966595743) (lf 116555346772008) (lf 14966595743) (lf 14966595743)) (node (lf 55531042086981) (lf 954873079279550536) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007367) (lf 1130534359360454692) (lf 15504007367) (lf 15504007367)) (node (lf 3457357) (lf 7453250299084138692628) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2483101701) (lf 3506559) (lf 101166076919844) (lf 2483101701)) (node (lf 837765199746654346) (lf 126456320278586) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 100344827939109294114947140) (lf 134699301388296) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2007219) (lf 1130514570432561222) (lf 2007219) (lf 2007219))) (node (node (lf 253963) (lf 102263910383674) (lf 7453277330577507614758) (lf 253963)) (node (lf 3959873587) (lf 8486340043499488362550) (lf 3959873587) (lf 3959873587)) (node (lf 14967005383) (lf 137999447916564) (lf 14967005383) (lf 14967005383)) (node (lf 14093884496544902529118) (lf 828755799051681800) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 10256632915856606773254) (lf 8265096191712208519192) (lf 108857557385286) (lf 10256632915856606773254)) (node (lf 35738356244511) (lf 8412697184591615311930) (lf 35738356244511) (lf 35738356244511)) (node (lf 14967070879) (lf 1130525562596212762) (lf 14967070879) (lf 14967070879)) (node (lf 3408169) (lf 7453232280287582666764) (lf 3408169) (lf 3408169))) (node (node (lf 2886000675) (lf 125355869110316) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 8043735291414593568844) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892553) (lf 134701315194918) (lf 1892553) (lf 1892553)) (node (lf 3359067) (lf 909808494495481876) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 100059182333963) (lf 12349341776) (lf 13221798021)) (node (lf 95119232770189) (lf 119860189937736) (lf 95119232770189) (lf 95119232770189)) (node (lf 6375989319) (lf 1103489669972656136) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 134706147213392) (lf 2040053) (lf 2040053))) (node (node (lf 1695879) (lf 116557293273172) (lf 909818390100131878) (lf 1695879)) (node (lf 11437512784544503578662) (lf 8043699250522946633782) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769369) (lf 137998642053140) (lf 66526963769369) (lf 66526963769369)) (node (lf 3514795) (lf 855758701360300040) (lf 3514795) (lf 3514795))) (node (node (lf 101165808427144) (lf 12482723880) (lf 101165808427144) (lf 101165808427144)) (node (lf 105015844192414) (lf 1117002666804314176) (lf 105015844192414) (lf 105015844192414)) (node (lf 6913040483) (lf 138001461280830) (lf 6913040483) (lf 6913040483)) (node (lf 3408183) (lf 909804096448970764) (lf 3408183) (lf 3408183))) (node (node (lf 55528088969221) (lf 8265042159511796252716) (lf 55528088969221) (lf 55528088969221)) (node (lf 13893181639) (lf 1117004865827848268) (lf 13893181639) (lf 13893181639)) (node (lf 109412288176133265261412394) (lf 1130525563669954602) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3375461) (lf 909818389160312854) (lf 3375461) (lf 3375461)))) (node (node (node (lf 79791760605869320014209030) (lf 524299) (lf 1071967772726902858) (lf 79791760605869320014209030)) (node (lf 3288719403) (lf 123159530176596) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502292496) (lf 1130484879725854732) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2039929) (lf 7453151213295266594824) (lf 2039929) (lf 2039929))) (node (node (lf 11879456905) (lf 10201071640) (lf 7453376415266868084784) (lf 11879456905)) (node (lf 136901614297241) (lf 981884781439172662) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245066907) (lf 16845832214) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244303) (lf 999873890375893000) (lf 3244303) (lf 3244303))) (node (node (lf 981886983751221386) (lf 1116992771199516712) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13624713411) (lf 1035951066443415616) (lf 13624713411) (lf 13624713411)) (node (lf 13134604257418382180388) (lf 1103478676735262756) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3506497) (lf 7453178241490100633620) (lf 3506497) (lf 3506497))) (node (node (lf 88858040197222780681601030) (lf 981879285223211052) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13490512069) (lf 119855224012890) (lf 13490512069) (lf 13490512069)) (node (lf 1957999) (lf 134702926594110) (lf 1957999) (lf 1957999)) (node (lf 3211631) (lf 5906235414) (lf 3211631) (lf 3211631)))))) (node (node (node (node (node (lf 286725) (lf 3482023) (lf 7305649328194964455450) (lf 286725)) (node (lf 127005875364007) (lf 1026915280154820652) (lf 127005875364007) (lf 127005875364007)) (node (lf 1663051) (lf 1035951068054077536) (lf 1663051) (lf 1663051)) (node (lf 13503584176538449985582) (lf 134703731900490) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 900803497552822404) (lf 14228185172) (lf 828753601907441700) (lf 900803497552822404)) (node (lf 4228243499) (lf 14228111444) (lf 4228243499) (lf 4228243499)) (node (lf 5704933443) (lf 134700912967692) (lf 5704933443) (lf 5704933443)) (node (lf 16712130745) (lf 891787497707847688) (lf 16712130745) (lf 16712130745))) (node (node (lf 1812111379) (lf 123155503644696) (lf 8191264192615101841456) (lf 1812111379)) (node (lf 136351858475160) (lf 1026920779055136822) (lf 136351858475160) (lf 136351858475160)) (node (lf 1126021967331803290) (lf 134703730999318) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3195157) (lf 6051198665889813790732) (lf 3195157) (lf 3195157))) (node (node (lf 1279072873453092876) (lf 1008908577555300392) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 15235342531) (lf 1117019159478976576) (lf 15235342531) (lf 15235342531)) (node (lf 15369543845) (lf 1103489671851704356) (lf 15369543845) (lf 15369543845)) (node (lf 3162439) (lf 909815095591780372) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597575) (lf 3391869) (lf 7453340374375221149722) (lf 1597575)) (node (lf 58827831894059) (lf 126456051843126) (lf 58827831894059) (lf 58827831894059)) (node (lf 981897982089117834) (lf 138001460928574) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974899) (lf 1130534361105285182) (lf 974899) (lf 974899))) (node (node (lf 112711552835717) (lf 1032203) (lf 7453340379872779288612) (lf 112711552835717)) (node (lf 26941189365801) (lf 15435907174) (lf 26941189365801) (lf 26941189365801)) (node (lf 51133264076821) (lf 134699570298892) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105589) (lf 828752500516749320) (lf 2105589) (lf 2105589))) (node (node (lf 117108257235077) (lf 837753102030815256) (lf 882809986475393086) (lf 117108257235077)) (node (lf 105015911211163) (lf 900822188511789114) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701855) (lf 1103486372645683226) (lf 69825498701855) (lf 69825498701855)) (node (lf 3473693) (lf 7453178237092054122508) (lf 3473693) (lf 3473693))) (node (node (lf 123705863954585) (lf 136347495776296) (lf 123705863954585) (lf 123705863954585)) (node (lf 125907571876035) (lf 9150566955237920948296) (lf 125907571876035) (lf 125907571876035)) (node (lf 16577781959) (lf 134702523793446) (lf 16577781959) (lf 16577781959)) (node (lf 3342673) (lf 855785094202769428) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630683653) (lf 954846692946640920) (lf 909818394931970086) (lf 4630683653)) (node (lf 26941055131661) (lf 13690830912) (lf 26941055131661) (lf 26941055131661)) (node (lf 129756131049612) (lf 1103472077786349576) (lf 129756131049612) (lf 129756131049612)) (node (lf 2056419) (lf 1130525565549002822) (lf 2056419) (lf 2056419))) (node (node (lf 81605370723245044590002182) (lf 136348770959424) (lf 909828290939273254) (lf 81605370723245044590002182)) (node (lf 12282388643) (lf 981884780365217846) (lf 12282388643) (lf 12282388643)) (node (lf 16510501062) (lf 1103478675661520916) (lf 16510501062) (lf 16510501062)) (node (lf 17249018081) (lf 7305703361494888349704) (lf 17249018081) (lf 17249018081))) (node (node (lf 48929945329673) (lf 9150611964845915668504) (lf 1071967769371213898) (lf 48929945329673)) (node (lf 69823350956079) (lf 9150611983537613340730) (lf 69823350956079) (lf 69823350956079)) (node (lf 12986944728738600517712) (lf 137999850668070) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260715) (lf 7453277316283856453644) (lf 3260715) (lf 3260715))) (node (node (lf 12013838499) (lf 7527091331768779194412) (lf 12013838499) (lf 12013838499)) (node (lf 8412670170696942895236) (lf 954875279644983372) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2040009) (lf 138001058709546) (lf 2040009) (lf 2040009)) (node (lf 3539291) (lf 909811792090447894) (lf 3539291) (lf 3539291)))) (node (node (node (lf 581639) (lf 11543085063) (lf 909834887606386756) (lf 581639)) (node (lf 103915728511117) (lf 136352864600136) (lf 103915728511117) (lf 103915728511117)) (node (lf 16040714443) (lf 1130514566271811592) (lf 16040714443) (lf 16040714443)) (node (lf 8121147495) (lf 5460866824533992112136) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187857) (lf 10200875032) (lf 792726998811541546) (lf 1187857)) (node (lf 105015777091751) (lf 9150503894947532996662) (lf 105015777091751) (lf 105015777091751)) (node (lf 52233044189259) (lf 16442982422) (lf 52233044189259) (lf 52233044189259)) (node (lf 3227913) (lf 7453376393276635529224) (lf 3227913) (lf 3227913))) (node (node (lf 6107389979) (lf 14630469672) (lf 6107389979) (lf 6107389979)) (node (lf 21475369022) (lf 1117004865827602496) (lf 21475369022) (lf 21475369022)) (node (lf 15369789635) (lf 138002266587210) (lf 15369789635) (lf 15369789635)) (node (lf 3440955) (lf 87970862514196) (lf 3440955) (lf 3440955))) (node (node (lf 125905692565637) (lf 8043699245025388494892) (lf 125905692565637) (lf 125905692565637)) (node (lf 1646665) (lf 1008922873220038740) (lf 1646665) (lf 1646665)) (node (lf 7315742797) (lf 1103489672657010736) (lf 7315742797) (lf 7315742797)) (node (lf 3539301) (lf 111063023042582) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548875) (lf 3506547) (lf 7231871359099246788634) (lf 548875)) (node (lf 1035927981531652230) (lf 1035922480751755308) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 58829979607107) (lf 1035953267077333092) (lf 58829979607107) (lf 58829979607107)) (node (lf 1958125) (lf 16443179096) (lf 1958125) (lf 1958125))) (node (node (lf 352267) (lf 15301640203) (lf 828755800930730020) (lf 352267)) (node (lf 7449600047) (lf 14630600794) (lf 7449600047) (lf 7449600047)) (node (lf 1745107) (lf 1103473177566429196) (lf 1745107) (lf 1745107)) (node (lf 1040507) (lf 7010456377123196321800) (lf 1040507) (lf 1040507))) (node (node (lf 10403094675) (lf 136349643374616) (lf 104465953325118) (lf 10403094675)) (node (lf 34638576050203) (lf 100064014712886) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869901) (lf 16442392598) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 828743704692031500) (lf 3277079) (lf 3277079))) (node (node (lf 4228112411) (lf 136347495432232) (lf 4228112411) (lf 4228112411)) (node (lf 42336097181763) (lf 7822338331533634011208) (lf 42336097181763) (lf 42336097181763)) (node (lf 65428391780391) (lf 1130514568150859812) (lf 65428391780391) (lf 65428391780391)) (node (lf 3293511) (lf 6493992585651732906004) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335443) (lf 3506557) (lf 7453376403172240179226) (lf 1335443)) (node (lf 90068884532267570048622602) (lf 12482773050) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 59928820162635) (lf 138002266234954) (lf 59928820162635) (lf 59928820162635)) (node (lf 811059) (lf 1130514570298343492) (lf 811059) (lf 811059))) (node (node (lf 918828891648401546) (lf 100059853537291) (lf 8781559996377811468324) (lf 918828891648401546)) (node (lf 91880723694654925561987088) (lf 1032298) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 102762974726246480931749908) (lf 1130525561656688652) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007229) (lf 738665111585325064) (lf 2007229) (lf 2007229))) (node (node (lf 116558232961156) (lf 7822320290746845429784) (lf 909831584239665214) (lf 116558232961156)) (node (lf 9224218816401005428890) (lf 9150503897146556252218) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12913288357932668928030) (lf 1130512368456482842) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3227941) (lf 909815095054909452) (lf 3227941) (lf 3227941))) (node (node (lf 123156108132504) (lf 102266124582956) (lf 123156108132504) (lf 123156108132504)) (node (lf 117111747322053) (lf 1008916276150272072) (lf 117111747322053) (lf 117111747322053)) (node (lf 131407143297191) (lf 1130511269750145062) (lf 131407143297191) (lf 131407143297191)) (node (lf 3473749) (lf 7453340371076686266388) (lf 3473749) (lf 3473749)))) (node (node (node (lf 11074084997) (lf 94560953106439) (lf 891809493980594224) (lf 11074084997)) (node (lf 26941055082509) (lf 15301640256) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 1130496974085505032) (lf 5436465227) (lf 5436465227)) (node (lf 1859763) (lf 134703731114058) (lf 1859763) (lf 1859763))) (node (node (lf 1433745) (lf 109960223342664) (lf 1071957877524906022) (lf 1433745)) (node (lf 837769598262853778) (lf 1116992771199598646) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769429) (lf 1103486372243030036) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195139) (lf 891813890416492552) (lf 3195139) (lf 3195139))) (node (node (lf 101715631349909) (lf 94562295316520) (lf 101715631349909) (lf 101715631349909)) (node (lf 96111964126363120197550110) (lf 102263037968442) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 141302345490593) (lf 138000521756720) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522861) (lf 101164465651724) (lf 3522861) (lf 3522861))) (node (node (lf 15235080355) (lf 8043618180232095678508) (lf 15235080355) (lf 15235080355)) (node (lf 43435608825923) (lf 8486511192379956658252) (lf 43435608825923) (lf 43435608825923)) (node (lf 59930564976683) (lf 1130512369530224682) (lf 59930564976683) (lf 59930564976683)) (node (lf 3342687) (lf 108862389141526) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1122313) (lf 94567329153068) (lf 909835987118014534) (lf 1122313)) (node (lf 6936768500368374268044) (lf 123158993305676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071978770998051014) (lf 137997836812296) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7986798647) (lf 630578720528236552) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473609) (lf 774702703086764056) (lf 909820589123387434) (lf 3288473609)) (node (lf 135802505322663) (lf 8412670160794827784246) (lf 135802505322663) (lf 135802505322663)) (node (lf 52232909840411) (lf 134701314785302) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178765) (lf 909801896888844296) (lf 3178765) (lf 3178765))) (node (node (lf 102815008776339) (lf 868392) (lf 102815008776339) (lf 102815008776339)) (node (lf 4765294659) (lf 1035944469373550656) (lf 4765294659) (lf 4765294659)) (node (lf 1035953273856082082) (lf 16845635672) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3244351) (lf 81369766215700) (lf 3244351) (lf 3244351))) (node (node (lf 125355399856260) (lf 9150503889449974857772) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933703852103) (lf 1035944470984310868) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315497005) (lf 134701986218032) (lf 7315497005) (lf 7315497005)) (node (lf 3457383) (lf 999903577189629974) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424633) (lf 7453250302382673575962) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 102266795671606) (lf 26940786663433) (lf 26940786663433)) (node (lf 99740291233317385788735498) (lf 126452293779558) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2105521) (lf 1130511271360757822) (lf 2105521) (lf 2105521))) (node (node (lf 1400971) (lf 1106026) (lf 7305703376888051138596) (lf 1400971)) (node (lf 16040468655) (lf 126458870415456) (lf 16040468655) (lf 16040468655)) (node (lf 1794259) (lf 1130500272888872972) (lf 1794259) (lf 1794259)) (node (lf 2056411) (lf 693629114774667272) (lf 2056411) (lf 2056411))) (node (node (lf 14161240211) (lf 7379517368183718068248) (lf 909835988728627270) (lf 14161240211)) (node (lf 11585104751532957843482) (lf 1008908577555349562) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 794717) (lf 137999447965722) (lf 794717) (lf 794717)) (node (lf 3490073) (lf 7453151215494289850380) (lf 3490073) (lf 3490073))) (node (node (lf 6375858207) (lf 954875276826345512) (lf 6375858207) (lf 6375858207)) (node (lf 55530505183301) (lf 9150503904843137646664) (lf 55530505183301) (lf 55530505183301)) (node (lf 13208400242012121219110) (lf 1103503965503078436) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3244363) (lf 828753600833699860) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1089541) (lf 3408255) (lf 8781559990880253329434) (lf 1089541)) (node (lf 102815948431523) (lf 119859250413626) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535388872717) (lf 1103458883646619656) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056437) (lf 1130525565414785092) (lf 2056437) (lf 2056437))) (node (node (lf 253969) (lf 981886982408585274) (lf 765703202024013862) (lf 253969)) (node (lf 11879686289) (lf 7822257256844736544822) (lf 11879686289) (lf 11879686289)) (node (lf 134154714497172) (lf 1103466581033435156) (lf 134154714497172) (lf 134154714497172)) (node (lf 69826975227967) (lf 747672310303211528) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 10256524826167014998022) (lf 8043699234030272217112) (lf 891820484265033796) (lf 10256524826167014998022)) (node (lf 1564735) (lf 9150539925943575281722) (lf 1564735) (lf 1564735)) (node (lf 15101321423) (lf 137999044706330) (lf 15101321423) (lf 15101321423)) (node (lf 3260711) (lf 738667310071709708) (lf 3260711) (lf 3260711))) (node (node (lf 1335331) (lf 116559775957036) (lf 1335331) (lf 1335331)) (node (lf 117111478853765) (lf 1117002666804592712) (lf 117111478853765) (lf 117111478853765)) (node (lf 16711999717) (lf 1130514568285077542) (lf 16711999717) (lf 16711999717)) (node (lf 3227993) (lf 891794095449096212) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221601413) (lf 1105960) (lf 107764488863812) (lf 13221601413)) (node (lf 97318390292645) (lf 1032256) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214727) (lf 138001058430984) (lf 5302214727) (lf 5302214727)) (node (lf 991349) (lf 16442392656) (lf 991349) (lf 991349))) (node (node (lf 1695883) (lf 981901276059746388) (lf 891803991053746214) (lf 1695883)) (node (lf 34638307581975) (lf 8412616117599299239990) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865689) (lf 1103492969312894996) (lf 66526426865689) (lf 66526426865689)) (node (lf 3318163) (lf 1071957875511640072) (lf 3318163) (lf 3318163))) (node (node (lf 87971199090824) (lf 1116987273641295912) (lf 87971199090824) (lf 87971199090824)) (node (lf 105015911309471) (lf 1026930672914726976) (lf 105015911309471) (lf 105015911309471)) (node (lf 140752589668512) (lf 104464343015486) (lf 140752589668512) (lf 140752589668512)) (node (lf 3309873) (lf 891789697402585100) (lf 3309873) (lf 3309873))) (node (node (lf 1351717) (lf 94565114052652) (lf 1351717) (lf 1351717)) (node (lf 12027736546106405347334) (lf 1026932872340865100) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 58830516477995) (lf 138000118448170) (lf 58830516477995) (lf 58830516477995)) (node (lf 3490145) (lf 891802890870751254) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760533807327459983364) (lf 12482723851) (lf 111061412479050) (lf 79791760533807327459983364)) (node (lf 8707709974640019669132) (lf 136353133035596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53331750363153) (lf 666609718516678668) (lf 53331750363153) (lf 53331750363153)) (node (lf 2023655) (lf 828743704423596040) (lf 2023655) (lf 2023655))) (node (node (lf 10805715085) (lf 774702707247513624) (lf 1071957878195994672) (lf 10805715085)) (node (lf 1107986675685277862) (lf 954863185017077814) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 104576584825608357357895706) (lf 134701985955862) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326221) (lf 74772696924168) (lf 3326221) (lf 3326221))) (node (node (lf 837756402512576650) (lf 918834384642424872) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 5570650179) (lf 119853881704512) (lf 5570650179) (lf 5570650179)) (node (lf 13134568224772871192612) (lf 1103473179177041956) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3375425) (lf 828747003763834900) (lf 3375425) (lf 3375425))) (node (node (lf 56627600613411) (lf 9150539918246993887276) (lf 56627600613411) (lf 56627600613411)) (node (lf 44535120437257) (lf 9150593986731289870426) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906676941) (lf 1130525564072607792) (lf 15906676941) (lf 15906676941)) (node (lf 3457387) (lf 111056043720726) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 1335429) (lf 3539321) (lf 792718202718519322) (lf 1335429)) (node (lf 1333091880732491784) (lf 116560447045686) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8043708269824413548682) (lf 137999716098084) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958515) (lf 138001460625470) (lf 958515) (lf 958515))) (node (node (lf 5167751181) (lf 16643981323) (lf 909828290805055524) (lf 5167751181)) (node (lf 12819226791) (lf 126459138850916) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 1103490769752735756) (lf 14698569875) (lf 14698569875)) (node (lf 1711434936395595868) (lf 909815094786473992) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 5704458261) (lf 8264961083723387158552) (lf 111063023157322) (lf 5704458261)) (node (lf 103916399648939) (lf 8265042167208377647162) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826911) (lf 1130496975293464602) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 8781316788803793485836) (lf 3326235) (lf 3326235))) (node (node (lf 12819095707) (lf 1117009263874179112) (lf 12819095707) (lf 12819095707)) (node (lf 97926090784102505085681668) (lf 9150539933640156676168) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007335) (lf 1103475378334548006) (lf 15504007335) (lf 15504007335)) (node (lf 3490125) (lf 765693306419363860) (lf 3490125) (lf 3490125)))) (node (node (node (lf 4630585349) (lf 3539327) (lf 891802896910827556) (lf 4630585349)) (node (lf 837764100167843978) (lf 12483117114) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100344827939107644646129676) (lf 137997836271624) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2056439) (lf 134703462613062) (lf 2056439) (lf 2056439))) (node (node (lf 385035) (lf 102263910547514) (lf 792724799788285990) (lf 385035)) (node (lf 3691405347) (lf 837769593363054646) (lf 3691405347) (lf 3691405347)) (node (lf 16577716423) (lf 1103472078591655956) (lf 16577716423) (lf 16577716423)) (node (lf 14093884496544902529086) (lf 7305676339897124077576) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1253401) (lf 954846691000483864) (lf 999907975236288582) (lf 1253401)) (node (lf 69823350956091) (lf 8486484160886587736122) (lf 69823350956091) (lf 69823350956091)) (node (lf 1008928926708908190) (lf 1130534358689366042) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3522857) (lf 747674509326467084) (lf 3522857) (lf 3522857))) (node (node (lf 3422904355) (lf 126455380754476) (lf 3422904355) (lf 3422904355)) (node (lf 125908377182341) (lf 8265096220299510841420) (lf 125908377182341) (lf 125908377182341)) (node (lf 16711999689) (lf 137999850078246) (lf 16711999689) (lf 16711999689)) (node (lf 3391835) (lf 81369766690836) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 123154362794024) (lf 12349341784) (lf 1105927)) (node (lf 103915460059277) (lf 123158724870216) (lf 103915460059277) (lf 103915460059277)) (node (lf 7449731143) (lf 1130511267736879112) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 138004682096720) (lf 2007269) (lf 2007269))) (node (node (lf 1433759) (lf 119856096428122) (lf 8781559997477323096102) (lf 1433759)) (node (lf 11437512784544503578646) (lf 8265060179407863906358) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426767385) (lf 134700107235348) (lf 66526426767385) (lf 66526426767385)) (node (lf 3547567) (lf 855758701897170952) (lf 3547567) (lf 3547567))) (node (node (lf 1269787) (lf 524328) (lf 1269787) (lf 1269787)) (node (lf 105015844126878) (lf 954875276826345536) (lf 105015844126878) (lf 105015844126878)) (node (lf 7181475939) (lf 134703329050692) (lf 7181475939) (lf 7181475939)) (node (lf 3424567) (lf 8781559983183671934988) (lf 3424567) (lf 3424567))) (node (node (lf 55528357404677) (lf 900814490588217388) (lf 55528357404677) (lf 55528357404677)) (node (lf 15503794375) (lf 9150566961834990714964) (lf 15503794375) (lf 15503794375)) (node (lf 109412288167125515646877738) (lf 1130534359763107882) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3391845) (lf 909820588183601174) (lf 3391845) (lf 3391845)))) (node (node (node (lf 110511187370117) (lf 1138752) (lf 10738139216) (lf 110511187370117)) (node (lf 3288719399) (lf 125358553464916) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502259728) (lf 134699569823756) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988264583256) (lf 666607517010395144) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 11879587985) (lf 109961363914776) (lf 891809488611885104) (lf 11879587985)) (node (lf 12416630936) (lf 9150566945342316298294) (lf 12416630936) (lf 12416630936)) (node (lf 122610245001371) (lf 134702925594646) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260687) (lf 1071931485487562760) (lf 3260687) (lf 3260687))) (node (node (lf 8043618172539877081226) (lf 100064014286888) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 14161584323) (lf 123152416636992) (lf 14161584323) (lf 14161584323)) (node (lf 15369789637) (lf 134702523777060) (lf 15369789637) (lf 15369789637)) (node (lf 3522881) (lf 693635711844433940) (lf 3522881) (lf 3522881))) (node (node (lf 88859811084653856798556166) (lf 8412724198492798189612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514274869385) (lf 1117012562812010586) (lf 110514274869385) (lf 110514274869385)) (node (lf 69826438324327) (lf 104465953677374) (lf 69826438324327) (lf 69826438324327)) (node (lf 3244399) (lf 891800697484918810) (lf 3244399) (lf 3244399)))))))
set_option maxRecDepth 524288 in
private def p41618 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a2e4118742a513019493952879b6e319c93980ef233d4a1637c88210ddd4a0e02b80aca48b024c92246cd80721b5c03c81ff0dc60054366878707a94a0622d845f1c7949463c886d9818e1b6438146d78e621ce436686d70dc61e3c928527f8dfa031a93ec0c70df21bf436686d30dc61e2c928d25100f149ee408878aa4f31d5c158527780ca019c6d95275836e0902939c1bd03fd49c634c864b0c7e0bdc1ad526f86e60f62936c02f048149ae6f691a31bd149a68d18e46a4cf1c3409a526580ea001409a52638d461a8430c526190461d4a92dd25b018d497e408870ca4bb1c3440886fca4b71bfc92cd1910269495e06386fd24ab1b4c386813c8eaf1b5c3ab5253831a0644688525180120f52927c08d011e347a926c0f301de31aa925c5ff137d492604991f4a48f20843845245809602a290bc063242d490e09f8080a46f01d491ac0c723ef47dc371521d853e01ac1738208a3cb1a64173835a86bb100426341f383e648d46fc41f386ba07cc35286a3054a09c414d921c909f09fc0328699018e1bf4369835b0e6a0b440fe435da3ca0d748fe8d3f246e07cc12e8ddf1a26063442747078e0e1cc21aed23703e6098c6fc805506ba370c10b8c751c2a45e46ba435d80d60a7c0e1835d041149060c68134a47f0a7c17b523d8d9a1c2409b523b90421cc291cc069010148de0f99231246b488c6ba523390461c6a918c6a50d461a6413a8279012e0a6c0e28240a45f20843c3522d88a2019c0c8922b818e1bf4914c6d3244f1e2c1e9522590461bea911c19b24431a6490fc29506bd07ce0f9921d9aea486e34c921983360d7a90bc109242b031c37e92138da61c3409b5211833e23da0f9c1f310aa377c06780d5052a37e412282471b3a32cc907c05501514836387920990021cda900c13500ea47fe384870790421b8a36dc8230e0d07ce8f2869906be07cc36d829f052a370c6fc821303d636728f2c19b1ae9460641a880890ab1a64429c09723fd213e427810302124792428c0992301213e031869906b60d7c168827b053e04f46e18711037a07f4114c6d70e7107ce34b86490c7e254c0f981a3033e399469f84ef1caa089e8d184ca83e7255434c894d10aa48046ef822704521b6c4de85e50abe213c42888530d2e254c4ac81f30c9618fc19b835b06be0b44067829f052a370c17b8df903fa1cd436986fd2412031c07580ef196635d463a81532417012c04052098d1a47cc20686c30bb2481e41b920590521fca901c739018e1b5c38052018d3247fe14d823c83e747fc69f818d1a2507ae0f5801f03e547fe0c591fd8d321a5c0bdc09502f547ee0de81fc855f0abc8fcc0c70ea247de41086f8a3eb014c05451f38d2e117422c91f19c92468c72a51ef86c6068c8f6c6490c7e13128f5c0cd23d3033c1b151e780d60a7c50ac1c3041121be03480868db721bc2e086db14212836010803303d11b6e43785c31cc6278450a85b5141a19ac2b091e710721b6c3f6859507de397a8f3ca150d1a0cdc35f51e591ee34fa61ac66b13fb1afc370c8330dc22096412869e93a703ec04048f78d321a5c04a817e90df0cdc61a868d0c9218fc8aa8a1310de278c2dc8a0f0ac2199c34088130dc21fa42ca83cd098d21be34b89fd0d32274c4378e630c9218dc26f84d311ee27e425b812502fa059c69f51558cca45528f1c6490c7e0f9423484c4a3c311a42a8435d85ce38521adc35d01be0d6a3b0c661075e12d236fc6df0ec1477e0e681cf0ca5477641986e1102619fa8edc5170a914766333867ea3af059c0c151d58cca471a8e4c69f0a96472441351d3a30a00d28e8c66d0d81473e370877706cd47361b382df23971ddc3adc8350eb5472641487d2a38f1a3c36051c58cae19a4340480d901a18ca3dec7250f5b20643d647178f7a20d439046dd8dba1c5a8e1c7c50fb21daa8e0c8350f7946fe07f82b8a37b1b6c3af82dea3771a64195832d059608ea8dcc1d3053a08ea8dbc29b047146d614c823aa36717dc1dc8442891b1214246839f002e1e0c41086caa363205c40c87d4a35f19b41a282dca35b007401883c2a357071c0e2919aa3530cac8cd8097038a0a6c11d51a780d203f404051a5822204a28b4c38322d1468e04c84630706109a8d0c129005e07ba8cfc2b1233b1cc44108750865f1a64199832ea3371a641975199819a034429f519780da19dc1f2519580d203ec0a6808280030024002800108a20fbc1e9813723271e348c8c8010e1d463e0368463231b0f942d3c59d0b4e194a8c5c19d0a7d462606b80dd0069461e34f87e1103220aa8c2c1c70392194a261c677098601b423183e4a3070264638918188ca109a8bfc46d01c945f6320864d098945ee227847ca2f303ec0348153010145de0a78130836b032c06c81b0835f06d406681aea2eb037c0d851738d322d3a8b8c06901fa02128b7c069080602128b6c47922d71e1c41087a0a2d30264231841e8993132432184c2a2cf319c2778c70a2cb1a7c1b2882710521de28b1c50f0d26102c2f3916189e61a7c3de915f906a20928aec6570d0215d48adc8150fbf20a43ef474d8d3e1d34403882ca2b3192431d85fb0d65455e28584f4a2ab1a0435f91539026454641a8832a29f045c0bc514d8cae136434246838cae19a4341514b8926125401a421b83f2086a33fc6570cfd) (ReplayFast.packedGroup 6 0x6849a981bd011e034c34b86a30baa4d5c9a38e52a6af0a2c99b81990316018434b8461018e1bf44088735040216449aacd672346358a9a9cd4b2642350a9a8c0f11ad54d3e35d934d8c2635d29a5c199033e357299bd33726814d269908dc901c2037c06986970d464c1c3098e270baa38749a3c4232546109a9a2c0c70df220843a882b2a687090c15c5341833233a299bc199033e0b5c6ae4cfd9bca0b5c67c4b19a66e33f2566cacd163133f667e81451c214cfe1b78451244b005c06392250d9d4cf63e68748a66f19f499b533b837a4cec1a78351061e1aec3098d3ea6771dbc3b988110f9a1cd43808201018e162c23091f3052e183299cd3391a7d4c860e29320a6730c3c6ef5337827e0c2299ac1c504e94cce3ba8790a663024c34c825b04794cbe21480aaa65b4a14063532b8df6031a96dd2db1a8d4ca66e2830f1bc94c9e04b8cb8a64b4c341b5532381f20ae2990c699012e095c11f52e9828233a290ec1c3243935be9748d6ea63f053c184531d8302326a98dd2b10de54c660848134a6270c3c11553098d32067c90f52f3811e08aa96bc65725e5274e31b92db0c6e01bc4e992d702ad4b8e155836aa59b0cfc1b252cb8d4a1a8c34c827904ee45de148824099731a649844b0fa59632f23b2c8290ec9274e31b890d0ff733a40a092d7197918de68b8b0f259a32e431b8c4100d201344e946378ff634849668cb912de18dc3248219042e349468d8d1d00b2070c0f78587096a45da587d2cd19722c3c0a78d24961f25bc58792cd19721fec09f8d2105a2339494c806302761c2441086e325c6310410c82171a36347402c81c31a7607bc9898587007e34b2971c1511a491fee9668cb9161e192c31f87fb00d2013407e808102a24b8c17a47fb8ff63102988c7a726171dd437b47fb9a764b8c98887faa5c718fc34c8649052a0d7c0d184c48ff734ec694931925c60184149930b262a1fec03b814519c94c6607f8d168ff71b9c40887a50dc620843fd86131a6e34fc14784550c0e11fc35d85411a7a345c98bc19d03614c2e01c803d1906346c983c0f904c60ae2966cb0f05a225bc08d930b027e349468b815319ca310469d806300764c1c6948193259a1c2441086e3262201dc98ac0f11a6d4c4e077807726230fec69b530785ce488c983530f812603e4131920ea61b205c3bd46d98db21e9a985c90d19ca050c69d530983960a6412053079a3a085c6905305921a047c541530385260822980c68125ff1a7c40a8829104d4bf62d584caa5f718fc97bc649098147de06391f700ed4ba6674814518892c3e51492f7161e4ba250ac29314294be68d88548a5ef1a6451f52e98d324ba451f52f58d320d6a974d2e914514bce3328680a5e308b4909d2130e894bbe2ac853ea5db16ac10747bf90521efa974caaf0d1a4bac8e892e9106d4bae31f8649239d4ba641487652569473e28f84c48ec7473c3b148179032205a973c701018d1eae41487aaa5c309046e44acd8d322b349709172a51b06f494691faa5cb019434c91fb03fa49d468f52e39a3a34a4325863f0d32339417d82d7157e2b365668b0f86720d345c54acd961e0cfc56652e1868a2afa96fce1d08b6389a96ec19f06c54b6e0cc91fca5af025434b869925954b5604a86970d3200ec66892cb821e05f295ac2bd069a0c52938c0f7249120ce41a883323a9484668f85d51a65021e04392caa2cf459c62051f582d614a469e408785464b5c15180870c7e192407081a30c1a47d49384087854a021c93182a3243618fc34c86491a8e01ac1738363041e068c8fac5af0995467e07a924492ab033406991f4810f4b2c04389550bfa0cdc4e186570d1a45544e249558d320bf41ad408792aa4b2c151921b256a01a4040808701a216f43064955a5aa4b2c151921b10aa4a6c4aa801d2422493c8cf52878c1a168c265495590aa2554908924f25960a8c90d929b25aa467e6a5884f042e3112427c2a304fe01940de884f089a18342c5919f24e5255696582a324364a6c96a827f03ea019442a8697005e00a401892db01c21834213858b033e493c0f492b91a961a5c4a989552522103494352dba5964b6615192d78d320d7a96ad2cb0546486c34b8699031605ec94c52d38d461862968c153256d4b3e0a989d2a5334a646745259a4b2180a966c1350212041465c460380ca1bfc39b80c70c060802965c2a524c54b261169297818e48943a1474190421d026bdcd7b252e324a963c0f501014b0e34b8dd32346373a369c0650506031c37e86d30e6a4b0a962c09705361a6412081b7109d4b0e34c91fb05a20d6a960c1bd0b22080295fc8110e694af667a8cc5189e4aee0a08134a573084c10b8c489af7093c1238d7aa56f03ec0d552b5803a012c02692112567322465e81811a2d4ac640886e6a55f1a5c63391a318c54a56032821725294ab60318136a55717546db52a98d2e116c22f8db7234636ca92bc06324ad4a9e07980c6a54b20d43b152a386fa112a950c0e106c54a7e34b929da346390294dc0ef18894a660c68d16a4c31d0c93082b0a52f09146465195809a465294ac03b00e94a4e6db85911c791bc641186f0a52347e4158515f85a247ea404c6971a3a34cc2c891a31a5d1b86319869f22be2022360c6e10d814a3e32b86e123a946062ba863323021f72946c22d0e66)) (q (ReplayFast.packedGroup 6 0x4d2c06386fb10461d0c38d8d43061e05b4008822b04864e226a1c227197b4c9c6a542d58b9a174c16a4955844e4c9c3fd924f25ca4d2c9bb818b00c2031c37d88230e86059c97486fd10224e349c781650e1a25546748cbd028204da4aac7fb044e4c9c9278c891a96350c4aa81bb26b14e3e6a58d430376092c115538d844e1fec06f80d903864c3c10592b300b24e2e2da81eea7134ba49c3c0cd01be0ae29c2d34304554e0e11393270ff64e064e9937fa42234fa20bc5d5082d4d2e143934aa6fb147c9bdc3cd25f54de637e88110f160db4019806107da4d1c1ea5377a5ca4dd622f84511cbd4dce8f28e12a6e34ac43d2536b838206fc9b4c5ef0dc14d96143830f002600540b6840f04614d260198208a68b0f3431f864926770674265527d80c249f2398d25107ad0b6e22d86970e62118499d42d585b60b54370533b88be06744cc5315a346394a933c81124cd4a069408e4908ae395297ac2451b914bae37c80c6a5d3498c972d2e9044d49a69af82811b91480e9278d1f037a0d3a5bbc5a31bd12ace559828d051e36aa559cdc30516389a4ccd2691ca5263612182b092ff1b8c9b549778d7613bc29849758d2e1a3434c86bb061e2d141a98b4f09de13b427485d30b9a36dc61788af85b20b4c37046038baa2d02113c22723d90d3e90181fe844f089c0ce8ce8844f192c31f822712ea25dc19b82fb069d0d460c59208869f0b5c1a7860306a11cc634b845b08be4d52301c699158e059c559435185161fec0c580df01a62c5497287310e6a208440887510ede0d4435d8d3f0c26348407782b2869f0b5c14587fb031603840308217042a0d3c58a8d211a364c8498a88af2676347a1a7c215042e0b5c145818b01c2037c0308699011a25fc6a7935126a606f41878ac3069e1dbc3b8881110021cd4301820123e635d24bfc19d25d64d924bbc2270ff6037c9b6897f133234a40468977042e08549a449778ff62664694822725c2192c31f82fb01be4db44bf897500c225dc4c68e270c2633f407792f4931b1fec694808d25c2062c06f80610d2e0a34230934519fa26340ff87390f9a1c043c780c726d203a470e8c9b09de4cc45bb936f8baa37224c6c6970b2238648d18e1d09de26329a2c28d00c203bc9a2534d848a326c9078d84a5eb09fc07080df0c1a162c0ff919d0565266606f936d12fe089c3fd921b1a2e26643fd8d17021202340c58217042a353c9a9934d25e925d64ba91ed26db06740d18d5ca69b0b449a88285269a118492b53498316033406f806125c237946c282b926424c1c30993490486372464d8e27050a03a423092c8a6d70f941f38078a6d3038406986972346109c70c836d08ba0f629b3c82924eb202c3194977a5c204240c5806112ee35be90481fc92ef038406f80d30d2e1a8c34c827f050a37946e48241266200cc64d84271c3e111c70e843112ed2666084822701be018434b86a30d32486c1ad82d11ade359c277927504fe0a146a78d4b266232246b584470862266293ac0610212062c93a92098e721f34388813c9adf062c07080df01a61a5c34c84270066090409e8d4b0e1e0a1490491fa92ff389490d8d7292eb089c3fd864b0c7e0cdc16b82fb25d62c546b793650d3225fc19f8974a6cb0234145818b019a037c0308217042a37dc6cc82b926424c1c30982431bba32bc7328e5b037a0c3c0748455252e08aa6b7c08d05ae0a2c0c580cd01be0184037819d1ade4c6438788010e6e1d1c93a8217042a353c9a982b926c706f41879359848608aa58acd3d033a345a113c7fb01be1a5c325863f0c9234746a3921b033a0bec6d58dc1162a089c5bdc6970d324d6419c834516892c566a3819d1b82037c90d8dab0c9618fc17d87fb1a3a038406986970d324d8c6d082410066109c6db84ef158f1a5c34c8ac716f60d3458a53639a8e06746e080df243636ac3fd8d1d0d2e18fc34c8649061e2c54113c4ef044e36da9b0c061042a00f403a535d861e0d3a9add2b10ea94cde91a807ca47b48f437152e181be034c34c81b7037a4b8296dc3fb1c4547ce2c5860c961f377c9908d9c8ff72c3c0d0932726b64b6c3fd846125d247ca96dc6970c7e19240478091044e374a3fdd3270332352c0cc87fb26ba4b6c99b819f0316038406f80d901a6018434b869902fa00bc0188103084e04d438788010dfe1e3406382870512082c70e8e270b1616bc9378e18a6bf0a1c13e8de4a6bb06649a8535b833206846b9535781c2037c22b845b1c8e399497ec5af0c194b6e97e8b0f961e4b6a9a5c28f1bbd4bf616881a101be036431f864925fa083a9a3c58b04154d0635d8608a66f2c3c678932719ea057c4e980e101a61a5c34c92e91a2617546848427006205f2974c0e101be4a6e2d2860c961f4d040cc806f268e2c3c94d8d4e961f4d1c0cc8b0f042e353a587d3370332062c06986970d324d2c145920125d22c3a93ac0df01a61a648fd81fd24ea352a900c06124ca1f3439c81fd0022001c9005347833206849a38d72a4cb0184375871124c94d3e23091f2a68f4d1c9a59337033e192c31f81f505f625fc0cc934ea68f057c4e9819f042a4d1c9a48d84a68f037c0cc821526a2057c4e981a126a6023c0de935b0baa4d1c9ab93071b314d6e0cc934ca6b31a5c34c8b01067e2ae29a3c199042a4d440af89d301c2) (q (ReplayFast.packedGroup 6 0x394c27584f11866059c04680610d1a396c078844f163e09ec14b82a105460a746fb8dc11c4a377410b81bd031e031c37d86fd104620443a18735252208c48fd82490bae22ba58fc9771ca6396c2278b1f25063774929860d0b1625dc729939f1c4a48b49ce9383889e01841b99382a73f18342c5844f01e202340308287018e1bec37e882310221c6c3a1878b26ca4e6c9cec5a31c8d4e6e030938387e20f52941c9771cb603c4046822700c21a6404b8cb9047a09046e08243004a07140728d99056e08546fb827f02c64a4258fc9771ca6396c58f8e250d32089c1af522d9ca6113c078808d00c21e2c40886fd018e09f46fb92231ae5486e0b28016963f25dc2358e4707e2034406b844f01e2059c0468061031e1fec6ee8287018e1be437d882110461e843a1847b0852102c2158431045e38dc657824325051fee0308699197209046e081c505161fec6cc4977963e0a8c13d80e301aa13bc34b897726ee387470f842706da48b24bbcb1f05420a5c13d80e301aa13a427684ef0322059c04680610d2e25dc90d91a30846109c214836d06fa4e0c6dd8df11c8238cc10b80ef08ba00fc1f687038e06031a9c1c191011a01840788453245a031c71586f907ee4b9641087a108f5486e030868d185e39346f68db701e2114c0de8217018e0d3c37c86fb0dfa208441188110ea21d0c39a82b1046207f42f48561115d25de58f829d01b613bc0c88976963f4b940b382270d2e1a84351939b273a183490d80992346108c2138033004e00841be80e5089603dc05280f90aae16d42de81ed27062c7c593c3f107da38ca58fc699164e148c58f521ba5ca13bc70e921b1acd4e7631f864908d6132a9cdc4ef044e1a649cd935106be37229cdc22727331a649a3c35f1c394c569118d66a5cb089c34b86a325ca0a1c98a80992346119c2118427004e0db41be80e5089603dc9cd8d62a62b4b9414384ef0322059c0468061272239340788453018e1be437d86fd1042208c40887a10e861e2c39a93150c1a162c9cc8e3d25fa36dc16b81bd04014c56726845301e2035c06e9346a5cb13bc0c8808d0d2e4c54972809908ce009c213539ba45a35aa9ccc453272701841f883d6a68f03442358e3d07e24d1c9c9822aa72f004c1e9534780c206dc00a81bd07aa4d1c6db53938d46090c9c980a9015e015c22153939c9a114c3518699088e329404f8b310a4611e2972c4ef0322023498a935112ef4b0c4bb92e4a62b1a647268dd308a6025c65c824112aa06dc0e29314a713009c0725383a6ee362c6f49369848a021a9a8c699012e0a7412080330d2e119c213531580c238f47268db71b1e11ac078845305160854306858b069d25de22e84ef011a089c34b86a312aa02642338423084e00cc1b6837d089625dc07b922d01ca0a746eb495580c21a646e98e4d012e32e414e80f112a94b9627782270d2e1a8c34c8d670132119c211842700660db41be844b12ee48b46eb829d048148b604680f107e248b24bbc69904f60a04072824101f237124aac24107e236dc0e2828b1b1e1fee0638215007a1c0e37e92b100f1089e113819d23d90b5697e8e40844f4d4411387fb01c2037c34b895505aa34bc8d192fd27050b564aa87fb044e4c9c927818b01c2037c03082d50e06066c0ce9355262a031c37d86ff1046200438d87430f2a1f2c9c492fd0d2e4e248d1868d12ee4b949a4810902da0c3c1888c271c4a38742ea8417082a2ff400a837706f2147435a936904594b9668992e51c4d25de6e492c31bba25dc6ef53899a0a373c70c92e58212350e187816c8e074b9438181a305aa255434b86991a864e4c9cb91a325be0c3c5a28b410c024e229cbce4925024e5622a929ea727350c97280df01c2089c4aa870303464d5416a87fb264e493c0c580610d2e031c37d88230e361d0c3ca8d751ac6468c9a4810902da0c3c6ae53499a0234249b28416a2e747946e34703844e1fec6aa81a485b71c0c06342d592aa1fec1139327249e062c07080df01b2034c030869705b6066c0ce937726aa4d6498a80c70df61bfc41188010e361d0c3ca877125ca4d248d1938f27220c3c346851126d6394c61784ed0d7645cc16a8352a6d71444187868d0d32175427784f126ca2d3c1178231082630cc35b936aa72334442778d08a71f399427791f0a6934c9c9ac830f0d2e392472384ef0d7638f41a9842705a24d229c6cd1308b634229abd3271b9e4bf49ab5355a6aa0a1c1448e1925fa389a9aad3271b92373c97e934a85b74d5497282db1ae94e268f8844f1cbd4de640886d0a6af4b0c22d8ddea6ab4d540d18227264e4b949ab933ba6964cea9abd35525ca059c4aa87fb044e4c9c927818b019a034c0308697018e1bec411871b0e861e546a18d63234635d49b68d6726ca1754209822f0852027c12180af19114d566b989550d2e13bc9aa531581c2037c34b9379269e391c9ab9314a6f34bf472384531c8147c634b91f0a6ef1a5c70c8e25234613bc70e5359a58613bc6ee533b9b920a247134955879a18fc324933b12aa089c6aad1e51aa925564aa8d5ca68b1aec29852e98d760d4a4aac22725ca1fec993924f26ee062c030934b018e4ba49a28954a5d34ddc97282270ff6038406f80d901a61a5c9c1842726f20df4696495592aa1fec1139327249e4ddc0c5806125ca) (ReplayFast.packedGroup 6 0x102422a845b1c9910269d8828f031e023403080c70dfa20443868409264e33f667a8109026e05146ed4cf1a64e0dcc646c06107a60fcc6ed458f87e20f4a204d3b1051e063c8fa84090b1e13a40c7828f011a018406386fd10221c346468ced80c233c40848137028a36fa646c097051e018406386fd10221c3437c88210ea20cdc34c8c8d01b64ecc67e821719da263411f4ced8dfa204439a86f910421b8c0308033036e07140ff81fd0b160b5c8f18ced07ce4e2267ec06119fa37d467c814502754ece04b86fd10221cd437c88210ea20a3c03086991bd2085c9d98243047e06dc0fe82d71a094ece14782b0991b025c11386a50d2e1a843518699047a09041218025038a09e464684690a7e039407b8558991b1be44108751051e37a410b82b08b1f0a3c046818f00c2031c37e88110e6a1e2c1e6858f1b6e4a4c6f6821703fe00541ec458f811a018406386fd10221e2c1b9858f07a60fcc6df458f86e6018406386fd10221e2c2c74409812e023403080c709d2089c34c8291264226a411e8241048600940db8c8d2436102471e521b8d2e1a84234853f01ca03fc2ac44098df6208c36786f910421bbc04680611b16328401e8408991b023403080c70df6208c3678c8d007a4ecc6db837324354ece0308591042a0d3a646c6fb10461b3c04680611b1e32341b98039243547d6147808d031e47d29d8c4e9115e0cdc325863f0d32377c72a80971972370c9d8840d05f6344c16b8167157d4ec66ef80971972370c19b8ab3031e02342c68d12a75f0fcc73153ad8dfa204439a8ddf012e32e46e18337156601845878215037207f416b8d12915f11b445793ab85424a6a457c46d031e184c9d088af274e25dc6d08ddb1b8a33d40a2821727530b5c90053a7a74638f49d2c44f1c814e8e22b84511c994e86140828b1b4922be309846d031e023403080c70dfa20443c58735115e494c6e78975053a47ca929c46d031e02344bb91f59b42163467a4977853a168c306497580c21a646d98dcf1bd2025c14e8241042e06dc0ff48af88da01844aa837307b20f4c2c583f30c1a0a746ed458d82120b5c92b44e98d2e25dc274858d2346391c45793a10ee238949298e6523ea0a2422f808d00c206f49108591274e0d3a3b8d3a1011a063c18792630d2e468c9d18e651c8e117c1448061018e1be441086fd10221e2c9d2806b0dfe20043b886fb10461d0c3d082931cb625d49cd858b0416083c0db82d1046217fc1a9497581321a5c1b68974a74b3994723845f00c237042c883d6915f25dc2748e650d2e16348d18e4708be02640468ddd197237041468591115e4dac712818f274922be2748ddd01de22bc1488df6a74b026465c8dc127461a5c8d18e47274a49f49d3c2171bed4e8e34b91a32746391a9d2c6972346391c04c82910ff64e8e1f88e5a8b1b13a42c693a181e2396a9b9c5b3266316445a449a985224cc22c6c97709d23994729845b0b1a38949b58ddd0baa26a48fad3731b8126a64bb84e91cca4dac6ee808d02be1a649108df7042e26a436991f5131148861139220a6d7089c34c8c3385360d7a2c6c97709d2399422d808d00c2063c14780c70df6208c38d87430f2a1634993936b1bb916364bb84e91cca116c046818f00c20a3c06386fb10461d0c6e0858d1bba175418781bd046116362748dc112ee399422d808d031e018414780c709d613c49d08df7042e16322c7c59107b1163604b828f018e1bf4408873518661a3434c9291048608fc0db81c5069e07f46cc858f0b1a0b4c12886e0a743025c37d88230d9e1be441086ef09d20234030869905224cc411e8241195e090c0db80390813174c204921aa73f4794706539d818e1be441087a10dfa20443c580990d2e0fc423d842907a60db42125389807a01e29bbc35f1c314bde113869925db0d7c6d5522d85a20d8a71bc37d1c4f03e42254df9a712109a58fc1f31c4d13a631f869709d2468c97b497f80c2370c7248df91c76085c01f83ed00f125d6212842908f522be07780e901e2375c6f893311951174e01c80a089d325dc2778e55269e064404680611c9a03c4274827b018e1bfc40087710ba6374c4578e1d053e0a546db8ded042e1b4a457c6a10d4622bc45fc2930c3122be27789751ca9174e35086a309db0a4430c44e989de393407889771caa13a4276934f032202341138061163e25fc6e98289018e1bec37f882310021d0c3b885d300d622bc70e931524c522be72a86a10d461a6418786bb117e03946b380ff0c31174e1138699268e36dc0de8289185e0644046868d061e1aec115823106a617a42e988ae92ff018434c8097197209046db8025006606dc0e2828d1b1e031c10a803d0df20d3c410858b12fe4a4a58fc4ef1c9a03c44bb8e55269e0644046822700c21a6406e846f079a2c7c6e98289018e1bfc40087711c6e0d7c9bb4e3789de39541448191061e1aec1a982d125da25d60c8828912e92c7e06b897709de39549a78191011a089c0308699197209046db81b7038a0a346c780c7042a1bf4408873503fa0b441b1939105ae38724bbc69712ee2c7c04c91a308ce108c2138e4708520db41be8e37007e0fb49168e5aa5074ac43a2522d811a0184078845122d609ec14b82a1054637dc6e08e25042e063c381516b88a203c4306858b08f645ac9cd4b1f92ee)))) (q (q (ReplayFast.packedGroup 6 0x4cda591c00907a5058e0b19263245a070494f82270d322c8a976c2a306bd4a7e1518e1ea45b058c34b84e9044e05ac29f85410382498c8b0c3f108a201848b082a31ca20f4c1b68373245238720b1c69709d2089c0b5853f0382058c8bdcdbf1cb145ce0af92989cb31a842ac416382c6089c0b58c1b0382396498a8e1c9cb301840b584e90d2e089c29f854107e2114472c516188a218342c591609b7f488c70f4163838205ac3098b1f08be02348b9917b00c236fc3c588110dfa058c0634dbf88be0f340308dbf06da0dcc914929306ea0f5a914c69723cb0264213517b851a36ea6dfc45f00c20f4c1ec83f30b2236fa8b9c1c10c262c7c8b985911b56488c6a3517380c205ac2748697044e14fc2a081c10c262c7c1f8845f22c339441eb4e5986e60f4c728c78710422cb63d0847e82d7089c0718699038213a42349377044e038c34c81c102d62c8e1af8e1e96430fc40308b2c82d70704274846502d62c8470e91e51c112c860b3816b038213a42368b1f16420a241f8844d01c60374046806106e61754591820b036e08c4914874496471a641f885bd16452cb61b983d282d707042748b2108ca038c113869902d64d1c274846d0c7e11a432385b303822c7c07182270d3217545a4859125d905ae0e084e908da2c7c590828908ca1134071808d044e018434c816b018e1bf4408878b0e6a4bdc0de8591270608049168e1c964313a423686a10d4618640e08b21264e45cc6e44b21838213a42368b1f08ca11a407182270c8e18fc2d981672732102459089a91b92488c6a54b218382326c9118c8888131a8c04d8431088e1a645968b310bfe2caa0e0c4e9044e070407380ef01d203c46f88989061e32a404984090902389c94f8b209c670b5c593c5d5157d2c8619b864b0c7e1a647268d0d1b760bec16b8613157e175472f448188d23902204c1c101d203c4654809301de37c44c4830f01ce089c03786970c8e18fc34c83cd0902389c30984091cbe16cc2118dbb0882164459384051641389e035829301c912062748465090110263098e4d1cbe17542044989995226a46eb47f39bbe26a46594481838203c407480ef017613a4030897f1c9a37c465483731352375c18785d5037e208c3c483d30d3201c44c441bf8e361d0c3ca81be88130f34323863f0d324dcc6dd41c189d2070420384650fe61024240929f0d9711549d591f08903026434b84e908ca109c1be91a31c56089c29f8541084610a46d986cb0c2637a494f8217007e01841fb80790dce20443d284808d971a5c8d1840723e2115472044098fe613a40e084650812117c2288e5f2756026434b8465084e0df41b68613011a01846dd8df11c6606f410b803f07da01e437188210d96005c0848d0c8fe71a5c27482270382119429f85410132109c1be836d084610a48d18409050e063c0468061018e1be437e882110221e843c587f31c564a7c6fac3f708f1306e04c8697084e0df401384230d460a4c71380e48fe7018459383d283831024187818f011a01840e0844d27461fcc71e8d091ca204240a281370e1e20043a38c1b185e395422a8e4c985f0a8497e4c1b9a120a1c19b864b0c7e1a646db82fb037a0b5c1188ac32402180410b8e550c2637b23f9c40903824e8c226830f08b6113c2068c1b1cbe0a843f94c1b866e192c31f869905f62b323f9c60d0b4639020e0c409050e063c0468061018e1bec37e882310221c6c3a187950e1a07040df8d09021204dc0a28e50838307042048287011a063c03080c70dfa204438684e90b1e262c9d58ced0fe61634684498b80c2344c0848137028a398a3f9c69709d2089c2c7853f0a821024143808d031e018406386fd10221c3437d88230e861be441087a1061e33b40de8231081616348bd8d0c8b2701842c5834f042e2dda2c6c18f011a16322c7c46908da39220e0c409050e02340c78061018e1bf4408878b0df6208c3ca87430e360c3c274851f0d1a163c0df8c2f06ea07041e9437587e639420e0c743011a00541ba82310a2217348b041bf861e0a1c0c7808d0d1a1a6427884eb26ca17542098231117a08bc5a784290bde06ec0e081bf04861adc04f86e11836307c02a80b08b1f13a42c785931caa11b49d5459388120a1c046818f00c2031c37e88110f161bec41187430e364d949c482a11be9163e9ba8409050e02340c78061018e1bf440887350df6208c3a1830f09d2147c34686990b1e36dc6f681bd042e08c411592730bd215842ec85930fe620a441b86bd1315163e2048287011a063c03080c70dfa20443c586fb10461d0c38d93650b1e0f4c1f98e58a7131024143808d031e018406386fd10221e2c37d88230e861c6c27493650b1e36ba9bad3750c2639529bac409050e02340c78061018e1bf4408878b0df6208c3a1871b09d24d942c78daf052e37d69d783d29b5f01844bf83d307b20fcc2c5860d1cc525fe2368e5e8b1f01842c74409831e13a40468409080e25fc65c935126ea4e548f84cb9880e4b0c646c4511bad25fe34b84650132109c1be836d0066468c19b80610d32323465c935104822acc14880c70df21bf441088110dc61e2c4bf8daf276636ca6d7c06107a60f641f685911b5d323634b822708ca14fc2a08099084e0df41b684230852101c9618dcd191a0fb43c388210f4211e46eb4409a762) (q (ReplayFast.packedGroup 6 0x397a590c18f011a01843098ab3018e1bf4408870d19da14b43098ab30b1a3432369c51d021a042c370452d8da614b404680610c262acc711473190461e52296c52d0da7114422a844f0c2647c2296c18f0a5a058c046822700c21a5c35086d30a7e184c55980c70df61bf441188110e361d0c3ca870d0e62262c676806d234616349a4855923ea03fc4ccc09705220392398c697044e184c046818f00c2031c37e88110f161cc437d88230f2a1d0c38d86f910421e84371853f0a8236cc7248e4507f611e421489991c7a268e04c84229333058c0468b770862105c65089a91b9d1cc603083f10e611b4e0c7852d011a0184234846d08ca2acc06386fd10221e2c3698db3164236da369c08d031e018406386fb10461e543a186f910421bbc232846901c6035c0b186990da60fc42c78e3d1c56105420885d5001245ea369c08d031e018406386fb10461e543a1871b0df22084371846d08d211940b186d31c7a38ac5bb84108da702340c78061018e1bf4408878b0df6208c38d81630da60c3c470d39702d91b4e046818f00c2031c37e88110f164eb48fa8591264249f49c182151b1d14b60b1808d00c21a5c36987fb0a5a38946d58e190322468c70e861315662c7c06386f90df6208441186e30f2a4a6c96d8e168ff71a5c229844f133114b63fd86d302c6089c34b86990c262acc470806d0a5a37046e186bb168a238c1878da11a8e0a4407f80e48a5b1a5c8d1808d031e018406386fb10461e540b186990a5a0fec4d18d8b061e2d149168e629b171bfc40087cb0df6208c3ca818f02c602346c593ac934702340c78061018e1bfc40087cb0df6208c38d8163002605b41878e61275914b634b91a30df6208c3ca871b0df22084371818f02c602340308699261614b41878b4502da001403b813f134648b620b922c9347089c97e8d748a5b1a5c8d1806d0dfe20043e586fb10461e540c78163011a089c9d689a30d7614b42a292f71bb54c2e37d88230e361be441086e3031e058c046822700c20024009807700f205b409f8215061e4d4c97ec0ff0355238634b86991c8e392435d8b4511c20c3c6e792f785221a6404b823d19370adc07247fb8da6058c04680610d2e1a3406b80e3089a1fec7128c271c3206448d1846b1c3a2acc58f80c70df21bec41088230dde1c6c3a1879525360024009801506ee0de40b68c9b1b920c442ea8bfd045a105435a85ef25b310b43704c9b8d3226a411e8c9b048610c4050529b882e10446e484311352326a70bc6972346387403086a306da00241b880791c2e08546c283fd0b0e01749878447078948b635d8e529b171a5c35189a30d7614b423a841117964b0c4d484469347394c6ee8411135210c465747fb8da601840b1922d089a02340c78ab3018e38ec4d186ff10021f2c6c587fb07f6063c2268e61a68a398271dc6fb10461d0c38d818f011a47c49d693651c75362e0c7844d1b824d146e147fb9b161fea71dc6fb10461e5422680d101ae058c04691f1082210a421584311c7632cc02b80aa8ff71a5c8d186ff10021f2c37d88230f2a058c34c87fb275a0c3c1ee8b1c8ff7063c22680e301ae058c04693450ff6394c20b8ddc9b171bec411871b0df22084371818f01a2058c046822700c20024009807700f205b409f8215061e06ac9a949a382c61a5c34c8e471b66392435d8b45061e373c9908d8b042a268a916c18f089a038c06b808d0d32119c2358e3d1b660a2c06386f90df6208441186ef0e361d0c3ca8e2b082200249b2917b9b9e26a411e8ca104860282715c28b01a2035c0468429085610c47158ca11352015c6e7936301592dde0c7808d00c200249b280791b9e08549908d8a8da70234030845107e21b4c3098ab322f638940c88b76a2f71b4c3098ab307e211440468061031e2dde06386fd10221e2c39849559b4226a46484731879a0f4c1eb836d06e648a49498e548da70fc4228808d00c21b4c7128dab0322184c58f8ab30b221cc23c8cc9b13523722369c451079a0234030818f0da62acc23780c70dfa20443c586fb10461c6c37c88210f421b8c0c780d101ae0fc42288163011a089c030869707a60f5c1b680090026109403b816d085204fc1878479275a15042c881ad1a8d1b4e233818f01c6035c1f88451011a018434c84e9018e0a1c14589551b420dcc4d4823d07a63244121879108624c2c2e944e980c21bec37e882310221c6c3c583d30383063c0b1808d00260dcc0b6830f12a9058e0e0816301de03c470f8df102d7488c6b5416382d6058c274922d053e4a6c93144e996ee1a5c274822702d614fc0e0917a82c72ddc0b192d925fa4bdc04686971b7637c47208d0d042e468c0c68e4d08b61b4c9628dd6a5ef4bf4274822702d64bda97ed2d90bfa058c0e086971c324bf48d192dea5b3070458f929f245b070470f8b7782d62ddc9d5926302d613a434b82270a7e2ddc350829325b207040b5816316ee4eac58f845526aa48b25bbc4e9044e05ac0e086a10d462ddc58f845525fa4bdc30c52fd956648b297bc6970a7e1a8496cd2230ab148b60e0808d00c2388e6808e23021206340a2921496ef058c0b58613245a09ec30685a316ee09fc6d9522d8382184c0b18697253e386491691a3089e387294fc22725b148b60e0808d00c236ac6f282171a02388c0c6814507f6) (ReplayFast.packedGroup 6 0x47c40b186970d3236cc70c8e3d042e4d4416a8cb8855f0bec6848249861e0b5c55c41c1842e0b520b5c69724d5042e0b086a10d46042c30c410d811a018406386fd10221cd40b18217055e07f41688b7a82174a7c0b5816102c6023403086970d1a1a640e08249264e4eac934846d08ce11ac6768c2d1c7a391c70c8dcf018e0c3c37d8b41168a208c2e785d70d721c6c3a1879526ca05b4208810d02164b62124ce2b02d607041bb8161011a01841248e191b5625dc10b827f1b9206f42c9860d01aa033c9488243048e4d32124c16b038217f40b08163011a018434b868d0d320a0406386f90df6208441186e30e361d0c1bc830f16822d1420b816d07ee0044086810b04560924122842d167e158433585950fd21fac41a88290fba202c2bb8633167a307c2c38c28885b168c2c98db286f30584046806102d6070414080c70dfa204439a8377085a373c1bc806d0b460f9c1fb83e506f63732216c29d12ee18342c5897486ef058c04680610d32035c071846d08d633b46d98e190516085c06386f90dfa208440887510e6a4a44159824316f608f416891fb1b9d07062fe816102c6023403086970d1a1a646f28de9184a063c8d1846b12ee37b46178dc5265236949d081bd16822d142c980c70bae2cfc37d866b1046165438d87eb02da20a4086810b24e905ae0b086a10d4618641bb83f102c61a5c34685fd02d60cdc151860d0b7a16d42dd8ba917462e9c32c915482d70ddc9d582270d2e05ac0c78ced0a7e15048b0416b87e20584046806102d64d7c06386f90df61bf4410882310221b8c38d878b0382105c1878dab042e2c8c03c441782c6023403086970d322c740b6800500ee171c58c8b4283830234030816126be031c37e88110f161bec411871b0442058c99488e082d705840b581c1274209fc6d541c182d60ddc1f8808d00c2031c1bc9351053a47cc0e04379811a018406386fd10221cd437d88230e361be441087510dc6058c6d08dc9042e01e4002800702da07f419c82b282d705846f28dc526a205aa1bbc1610d421a8c1bc861885ab0c3c4c2416b87e205840468061274213a40634161844e14b4035932705260584226816b06ee4d5c16a8417163e116c1884417a69e058c11386970d3210b41878e411172486a1bbc16b089a115c188cc1b1c9905ae226845108aa113c8f88c2f183638f20b0c16102d6063c6df917282d705840b5831102c214b4149932702c60234030837705aa4d5406386fd10221c3470f86031bae1ad472f437789020ddc6eb84171c3e10b435ac6970d320c3c35d8b44882f397c1bbc46b1c810c460b0852d273e0c421bac0c70e621bea188c1610a5a0a4c9938163011a089c03083110c264cec06386fb0dfa208c40887950f16387c1bb87710d6a306c678837506e610546d74377811a0184296932702c2184c99d8377018d0c460b0852d264e02340308311082e4cec0638e1f0df6208c3ca8161082e14b49938163011a363c35a846512fe1054726441788da396a188c1610a5a4c9c0b1806106224cec70f808d00c2031c0b0837782c61a5c34c8d8b061e2d1435d8e5e8623023434b868d0d32119c7268e1f1862375c1b98287061e031c5a08b450df6173c2eb86b910461c6c3ca86d302d90586296829300d6058c11386970d320ddc188917301fe03940b088b886230c4420b852c86230ddc296829300d6058c046822700c21a5c4719355018e1bf4408870d06224eac3018b1f1c4a38648d1921b11be3872301c293264e01ac0b182270d2e1a64216898b1836180c1878b411172175490d8e3c8c07018467e442d8d2e1a647238ddd1cca468c18786031ca50c46046806106ee14b414988e326aa031c37d88230f2a4c9c0b186970d1a1a64309842d184e372458f8e1923460c4470e48e386ee14b49938163011a089c03083f10c264cec06386fb10461e543b88dc9163e105460d8e1c8ee31bf4408878b0df6208c38d852d02c60234113806118360f4c67880131a851ad60b1808d1cca37743b884151ca510b61bb852d05264c9c035816302be089c34b8699085a03fc07288b911c61aec99c442d8a5a4c9c0b186970d3235d435d8b45061e352a1bbc52d06ee105e9118d54882b0dcc20b43798c9218fc1e6846d09950dde70b8377031e33b42348e1886ef385c296932716ee4cec0b1808d00c21a5c3468699018e1bec41187951c76309c6e48e19163e468c2348e1d1c4a0c462ea929b16822ff420a837706f20c4435a842d085e1b8271dc52d264e2ddc99d808d00c2031c37f88010f96385c0b186970d3238ec9a28e45061e2d045a285d50bfe2cfc2d58e4708ca38f2722cddd08d2373a70bce171c57063c711c18d1a01385e296932716ee4cec0b1808d00c2031c9be86fb10461e5470b8e25163e119470e83732535385e296932716ee4cec0468061018e1bec41187430e364df4068829302c6363c187816d00224e126c7d3271bba1194678c6fd10221e2c9938cf11ba5362e37f88010f96058c9a293ac8da71b4c2084ced831e06447124b7788d611b497d41c18dfa20443c586fb10461c6c9c1939b03823872296c2270d32487c2964b21800e01d257ec28523f5237e34b809726de237a296c52d1c3e14b40b186970c9618fc590861316ee39048d182fb271a397c95482d71602180457e4b7788be))) (q (ReplayFast.packedGroup 6 0x2044151873522be0d8a211d22102ff042c0bf85771a510e8693182d588ce4eaa0bfc69702fe468c16a42d98d2e468c085822700c2119c9a8922900620df447b8d2d1a4234bc68e924f007e0fb4077821700f21b8c41086f9018e114469b42d38bae344a0bfc17f24c6042c1138b7705a612040bf822723fa0b621bbc94f129a0cfc4ac42d9a742042c6908d1d01de085c6728d3b03260b5c0a2920085a7089c8fe82d285ab18fc32484c685a72ddc0858d3327560dcc22b817f0216348407782d31a761a5c113853f0a82042c03083f307a6394469b42d38216347410b82d3053a347c0de845701220a0407789d300c21a5c34c816b018e1be437e882110221d443d0873505620acc0fe8d37044a0d141f8847b08162d12169c3730216274c34b860d0b7a34dc1f8916b08162642157d35f24d237120bfc10b13a6089c03086970d32184c1698d291a022c7c04a817f25aa00c40878cd102820abc04782890baa38748d184271c321134232842d1c3e38941f8819523ed0abe16982af05223722169c613044e1a5c35182d505a64c9c8fe83110132108c2138e371c4d0b4e16a810b044e1a5c34c82d305b202648d184271a5e00c40bf42d985a6184c16a822723fa042c1138d2f062201b497b42d38c262acc16a810b044e018434b869906ee101c04c8423084e10a4019803106da0df447b8d2d1a7e3474404803f07da117c1ec87870f121e3c41088230f9a1e0c367873907420e7c8bb810b13a617942af8c1d00c21a349278d1f037a49cc9608017042a0b64169848923010dde1138613156647f41bb4577844e47f21bbc3cd2502042c0308d3f1a3a34cc188859106e64c841ec8d1b0f1e06e410a87cd0e7207fa188c10b27010b5630982d506ee05ac18893272696037499385770d2e1a6406b822702fe00bc081844d26060b442168d0d1bae163e04792568aef042c69b431182160b541bb816b01c6035c30982270d2e1a64559937b1a6e05fc0178103021e090494e842d06210dde07180d70216274c11386970d3225fc2328d371c9a05fc2ea802f0482375a16ac44d01c6037406b8613044e018434b869901e20b541bb816b0b1e4c9c9a5857702fe00bc081810f0416180c20391a32586341466a808f0282031c98186fd05a2499a301c5ab08dd163e16a837702d6184c559860286ef038c06e80d70216274c113858f243611941bb85d51c79180e078844d01c6035c11380610d2e1a642bb817f005e040c08782410622101c8d192c31b66341466a808f05ae050492d4311889a042c4e980610622023c06386fd10221c3435c85d51b6e34243018cd88d7301846898ce10c06370a188c44d01c6035c030806f0622368467a809105ae031c92e92bc8aef03c422680e301ae042c4e980610d2e1a646978d3f234648446999321135208f40488d1b1906090c063803d08624a1405042d581c6037406b86130216274c11386970d3215dc0bf802f021e09049a582d50416162c9bd84650d720fc4078844d01c6035c030810d0622342466c808f007605048fb42d58d32038c06b8697044e05fc0178241021e040c08589d30c9618fc17d937b08ca0b5435cc1931a2634242ebc5d519e90b569a580f1089a042c4e980610bae164c04780c70dfa204438682d500c216446898ce10c070b5c95d45d7879a18fc32385b301e2113407180d700c2043472a8db70622342466c81bd011e0b5c0a092591615164e6ef85911b4115de078844d0216274c0308d3f051e15dc993924f242211940b5939c8aef042c69f828f07e203c422689d31a3a16442c9921108ca15da2c9c10b00c24c844d48d1b190608543664577821634fc68e8591079a18fc32385b3051e03c4226806102d634f435d88e50a5b031c37e88110f164e4a274c28b1b41120661791fd1a5d10b6085822701e247f469b4417a45e1b8a157c10b044e1a5c34c8d291b92025415743778216089c34b86991a5e0abc6e743118216089c34b86991a66374c157d26d02fd05ae0c981971a21058e06392e50df10436030809124a24e0a085c10b01de03c46f89221021905866d58b1f0d2e191c31f85b31c3216445fc410d844e058c08580ef01d203c408686970c8e18fc34c8df11c3e397c4c4830f0d6a2d045a28e5b0baa17fc7268b3f2346119418885b2821b042c07880e901de039c0b182270d2e1a646f88e1f1952262414b830f012622dc5bb80e482170abc0b0810b021a0ddc0b5844d018a058c04686970d3237c49d58dbb042e213c4c2822513410dde1578377021a113408581630d2e192c31f86991c3e4eac1878dbb1a1a0b5c17d8ab886f32dec5634377855e04340e08dc9191a4b0c2038459115e37720e0c44d26a225dc9d3410d82c20434931416ba6d6375a086d29f055e042c0e0808d00c205ac0b0810d264e49a406386fb10461d0c38d83771c3e042c0b1808d0d2e1a6418788b902da0044083822b0486091c1228cdd1952364c9d5805901a202a21bbd3271bad0b569558dc2821b0434157c16124c507060c78e1e821b04340b5810b02c61a5c34c8dbb0382387a086c16b02161a646dd8dd71c3e0a2c04b829d048208f40c781b7048604320b5c10b02c237c2085c16102c61a5c325863f0d32042c226845108aa113c3fd91f10d964a7c0b582d5234638746db82af115d0b5622a8451089e) (q (ReplayFast.packedGroup 6 0xc3c34c80ed086216344e6824719f117469d0818f011a37146498dd71bb603ac2c9c44f018e494c37e8dcf10220dcc1f79226884701949d0818f084e164c18781bd0ba2396c22784228ba3109c02584ef22f20bca211c0fb011a37dc0798423018d164e02580691bba13ae27782f30903054c96344278d4a1a5c351869904ea111c213830f09d612046f88e5b048e13bc4e744eb8d4a1a8c13a86970d32325c65784ef139e35ec1798489809e45e2179c64b0c7e0bcc1bc44818d2e1a6421889cd1652091c2778df6884f1a9435182750d2e192c31f86991b8a324c6ee8dd709de10c44f38b29179635ec1a6804f22f20bcc56e4161813a06949d0816101ea01940c7808d1a960c3c0de840908471bec41187430456103e1219244881335ac22780c701e6353a0b0c6a1013a1a5c351844702c21a9435182750d2e1a646a5830f1ae613bc59489cf013e32220d2d3a1031e02340858c4d18d6313c629806501e6113c18781bd018e1bec41187430456090c1238245187231240498055044e03dc054416188da4bba04ec63f0c9202740b091cf1629058604e81610c9618fc17d936d0216316c0d28e010743054c17f416182c2027406f80d30216192c31f86990c2610246338db705f6342416b840f0742374a207ce550d320c3c56186bb1ca606746b3440982c2027406f80d30d32103c0ce8409048215dc1134409813a103c325863f05f6184c0b08409033a033406c81f3009613c2207c64b0c7e0bec3098161079a027406f80d30d32103c120857702161a5c6268c3f18ea459c63882d70845103e213830f081e1202213cddf1b4233d416b842689031a5c34c8abf157217549c743a18aee090216cc4ef0d6a0b62169c2d702120a2c03281bd05a507ce35184471a960c3c0f98ce905ae351a0f9c6970d322afc55c840b15690586046809d24ee184c94081f31c3a36ac58f8e1925c20dcc2c88d01021205842ea8dc90f224c846c2804309d5058631f8dab0c262c7c70c85910c8e16cc34c816083e718fc30986470b66192c34c81f31b6e395494982fb1a120b5c55e8b0b067e2b2a0f9c09d0c2618fc32385b30c960bec97d819d03e626a46ba83a11a8e0b5c244830f19e90e8634c83a1061e2c9a204c10b189e0c3c24041f38c7e191c2d98d751a8e1a8c22384090bae164a04ec10b0d32027404b8291048207cc6208577013a07cc3098d3f1a3a34cc69489a90c96191c31f86a30b6634bc2c882fb19ca0b5c223859283e71a6404e80970522090408581f318b615dc04e822103e61e449908d85008636ac032861325be2c7c70e808d0d32025c1488241036e38641b985911a020424275c0170d9e208c3c4926e83e702343098699013a025c148823d048626a4990818f03e613aa2bbc0fd004a007c278c401010913ae08584eb18cd07ce04e80970d320a44120802503e6007c07e80e507ba0212275c10b18ea116c626806509d507ce3098ab3013a26a4325863f25020bec0f98db71a12393465280ed0b1907ce35189a9088e025c99082910d3208f41218241011a063c278863f0c8e16cc93b81b7044215dc2e884091b5207cc6a344098d46111c16b8d0d1902341421884090b220d345ed45d1935208842c985d712aa17446dd45938d2e164c57d45d78b22390465085d188622b942ff8ae88b272c242058ae28aef02346898e5f0fe62c3c72481090aed13c6940927709e115de1b98043086203b4050801726f21bca278c10b18ce13ae0858c4d18d6312461c828b008610c4076842da65a028204ec09d0c2638ac188409da49e042c3098311085a027462d8e011aba07ce07e815303550276325863f05f607cc34c830f013a36dc6848e5500ca06f408482d715862afc2ff82d3a412080204ec64b0c7e0bec0f9830f090203f404e869905a6370c274c5d515990b4e187869905ae0b4c566440f86f21036277939105ae370204ec30f0d2e1a6445588ad15722afc20682d30baa103c0848dc3037a163409e870f10021b543a38017045600dc04e8243015232ca244c69905ae341468982d3266112060858699189a30fc7198c74885b184c188864b0c7e0bec0f98dc91ba6368467a8ddf05ae116c1d0858d0216313c07e80690d46375c0768c93009610b422183ff010910b6025809301fa02aa213c6971bba4d64211c6bb16010e866ef8c230d2e191c31f868d0d32373c2d98593157a2bec5858b09061a13c427586b70ba2172c37042498c9618fc17d810b0d2e1a646268c3f18b6459c12442d985b23992188d37f0c6d05860b0816716910b6635a8d74844f042c62241f383e60a1c1428daa83e713a46e4417f89de384a085c17f05b2042c91185772531042e18883a10aee05fc08582270d3207cc6198d1e83e7108c0858d211a3a085c34b8311234634bc20382d9018a02dc061817f00c2109c0f9880924e61b5c1f88d36884f4a7c0bf43118aee05fc1138699186605fc113869925da0c4216cc22723fa089c0bf842d090215dc21384230d2e468c0bf810b00c2191c31f8d1d1a5e348410b827f05b207cc2d9845f0b22480c43092c4884f089c8fe817f084e089c240c699053e0d8c173810b1a49109e21684270d3205fc113827b06bd109e2bb8423021634846998d1d084e113c69b4427842e042c699809102fe089c0308699018e4b1437e83111a3e) (ReplayFast.packedGroup 6 0x1a6404e829506be033415c9223055d0b4e04e9223044d07064d481a5003e089c0e08080855f1a943518277009e469c0e0c1512565031e31f8649018d027604e81c1034247b20e0d1fd0139069634c917682ff042c62b40c7a3fa0684262409d813a4c9c0638d3306220584697806708ae05fc68b8d211a5234940858c4101f64c9c68f8287249e01ac0a984890102346c01b804b00a209146418d2d19ca03ac2198193085905fe063809d264e184c18840c7818e3804063809d02fe042c62d80fb00d6054c040804d00964c7466840c7834a05fc04e864b0c7e031c15782f503820a84035864b0c7e0bd42d2820e855f03ec3508153035e06ac0dfc19d0aa1031e0d2830f018e05fc0df9262847b070c11e41bf813a08f400f9327037e03dc04986a50d4608f40e18271015108f6150822b80d6169410541bf8216314c63386a50d2e1a8c34c82751872091c4e889cf088e180a0d2c17f013a4c9c0358dc70216313c07d815304560202063c17f013a4c9c03586a50c9618fc35180ff0c264cec0d280c7055e06fc13b804b0102054c17a81c19c2a08f470441bf81fe0a4c15c40c7861e0a4c0c79327249e01ac08586970d32319c63a845b038217540ce8b41117a06fc90d882318c61bec3fe8373018e042c63580ed18721a6463a85d5117a116c07f829300d60ae4121822f0c0a1d242c587cd04161e6400f932f08250abe244806b0c9618fc17a8a14834b02740bf93270216313c0d2822b809a012c6628181192506960859327189e03fc035808102a6371a0bfcd5d1ace08ac931809d02c20a8411586a5044e063c99382af249e01ac35193ab01ae034423681a51a9605fc02584090df61bf441188110e361d0c3c5936505a6021410584030386110c2c942d382c205fc035858b05a60f9c04242d386a20f546b1422b9aba359c309809d044e08ac65e830f01764c9c99d829300d61a5c31f86990c9235d42ea8b41037e208c3fe86050b16082c2bb84c684570274993924f05a6184c11380fd031e4cec0358377061e08ac063846909e210042d5802107c9031e34c9281018e019c45d85d51c9108ae18780fd052601ac37d88230e860ae4121822f262606dc0dd820b0456013c2ea8d9c86f30f7c2634377a64e4cec149806b1bbe375c22d83771b9e15dc2d5820a86ef03f40338373018e1bf4408878b07a64c9c03583e707d202140288dcc86a3115c9d242d385a63572179c0c70dfe20043e5852a85a7359c04e8613264e0b4c6b942d9a52e08c2169c2d91a9505fe0338d6282c311ac617409d85a6058404e8d291a3a3494690810b18821a943518699091205fc68d8d1f04e2084c122837685a7345c0b0c09d0d421a8c0b08e1d05a618646d58de50216316c1798e1f06a236142448e0086a311b40468e23042606e4079844f04fe019435b834f0df2162c410860d0ea20a7497a82b085e736ac71284ef1c0237940858c5b09123614109817f1bca361435286970d463724138824512a50b4e0b08d5c84930a74306423f80d2013c042423d8d320c3c274417f81f601a404b869902a612240bf808083e703dc0d541c18216313c8b386b518e105fe00f804b259608fa0b0c6a1013a4b4c04e810b0d4a1a8c34c8161012e0a7411e8241003e00940e2827903e607040bf8c67090238220e0c6a30d4a02740b08097053a1a6411e8241038a09e40f980f7036e00949d080e10c1a162c124868d0216313495c8c3f00ca07fc08482d706a105fe35186a5013a058404b829d0d3208f412081c504f207cc07b8025003e4e840c7808d03820394236846b24ee0b4c1bc848102fe0bca1bcc699053a025c12081c5047a090c0858c4d249a4ae494842d38216314c2758df683e7359c04e8161012e0a7434c8241004a007c0f980cd01c2183411582268493009400f810b0456314a0f9c6a30d4a025c14e8699047a09040e28279036e00940f9846d01ca03d411341f39a9e089c07a80e508d649dc6a3808d031e4e8420486fd10221cd4325863f05f60de4277840d1b32084c0fe4161831e058406f80e10c1a162c0f98db71ba60b4c68441f382c2038406f860d019a03640f9819d084e1ae434682488d73033406c810b0d1a313a213c09d0d72109c12446b98d4a1a8c13a864b0c7e0bec0858697189e37146d08ddd19ea13bc16b82f3139212246bd41f382c2038406f860d019a03640f9868d044d07ce325863f05f607ca346c04b045716f40424161813a4e840c7808d021605846338db71ba601940de830f1ace08ac02591791c11175e0798453018d08ae6e98ded0216319c35286a30d3209d4652824701d608ac3a188230df6031c726844708a2273471e8471086e272c1ff8e2e8ba3012c8bc459384e202b2211c6ff018d069635286a304ea352c1878d4f034a13bc6b941a58d2e1a644e782471911058604e81a502c2368418784230b26012c8bc8da88b2736946d08dbb0d4a1a8c34c8275088e324421882471399108e6a38161813a06949d0818f011a01940b084230ba2012c2c9830f037a1a3412185d7045645e43a487cd0e02383435bc44f254d1a3607d92448baf45e46f04593a742063c0468dc51bae376c07985928ba31a5c03293a10d4a1a8c34c8275088e174418785d71be232a412389d1139e180e20589cc8baf113c2eb8c9701e6163464045d7889e))))) (q (q (q (ReplayFast.packedGroup 6 0x1af2189c695062513e634984f889eb1a4c27a48038d26455a18cc69506310c5e34a8316862b1a5418a46858cae1a12255c65b09551afe34786be8d871a3c361422f811e08ba2bec6590af915ce32c85728aeb19642ba4801903220323f6c8190fd91d7e40c875e8e2b206438a47e190321f823ecc829101d1c8e41487228da3204436847b790221eda397c8110e5d1e4e41092ea8f0320843c9477f8f021dfa3b6c7810ed91d3e3c0874e8e7f1e0439f472b8f021caa38cc7810e311f5e3ec87d68f8b1f643e247b18fb21ec23cfc7d90f3d1ca63ec87288fef201c3fb47ef900e1fba3cec8070f391f8e40387e28fe320d43f847e9906a1fa23bac77510091f3e3ba87ce8f771dd43dd47a78eea1e9a3e6c7cd10050b0e40082c28f7320043dc46cf90461b3a3c2c8230f091cb6411872c8d3f20c434f4827905e1a7a407c8270d3d1d66416869e8dab20ac34f4633901e18ca161c7590585005e36a80168da31b4400b46cf8d9e005a470c06515f9237e0848063248122f607a804b247122ee0cd92d09173025c8dc48b7812e46d2457c097236d22b602c91a4915701748b7441f8132107a058c093016102b604980ac841301ac104442181321082212c099084908460358210841b01ac106420b80d6082a107c06b041d090604b82408473025c11c423b812e08ea195c699065512de33084b68a0b1a5c28245078d2e141a284c6970a11140e34b850287cb01b41f2408380d2020a044c069011102ae04980aa8153024c05440af812602ba2c4c65f0b1112ee33084ba896b198425a44b98cc212e2042c06901091a2e32e868a86631a64198432d8d320cb2194c6990651218604a914e82f302540bc4177812a05da0bec09502f9070620381c0834b025c0d247fb88a21fea427c10b255d202e02791709013042c63a47fd821631c23f9c10b18dd1f2e0858c6a8f37042c63347958216318a3c8c10b18bd1e2e0858c528f0f042c6274773821631323b8c10b18911dbe0858c388ea7042c62047518216316a3a4d0df08aa436a3a3c1811f391d0e73e81811cd51ce679e873583023e6238dc0ef25291c3e36485508e1b17ec13846fb9e5e06047c34137848e091479a4081826e020486890f9204e43ac1d09062881f03d420743a187423d4437d90a7009e1c268bc910c8df709fc04681bd048e08b43a188230ea603ac35bc21305610e86034804b259e4432040c081203a42f48728fe3011a063c187810900ca0a2c0de82d70d6d020614086cb01020e8480b8fdf031e042416b87012126413402786fa8e0301940dc82131add0e863808fe707423f42380c6fd200206f40478281061e08c43a288110e1a1ad409f86ff85fe416a37ec2d7037a023c03282810d723c9c123822d0e8a204439a91fb04261b36366804f20111ae616b8193037a023c0328281061e1ae2040c06920223cf40c090471f3203ec026814d01011b2e20686cb0096413437dd17921d11b2e36586e68df3012c07a806924851b9e80086d380961b3603492cf20451b2e0de808f05020c3c118874510221c3402580f500d2490c35a8fe70ba23f4235ac18f00ca0b5c98c440d881a40422c9c0632425103602580f500d2490c7ee810900c6063c85a830f01ea0a049098592826f103409b90d121f2409c8758edb1fd61ad40a2912e8d6b04240c681bd011a09fc03285d71f5e418c07b924904864bc2346c5870789175e084818d06a303bc032923d252904de2068351217a42d475a90111fba0c3c0c78109208e018414080f70b261d14408870d026d164e0478093046208bc0dd8243241e422a275c603031e03bc030830f011e0a0498c87090e1e1c34410880110221b8c27587470ede08bc155935c89d7018404792650f9a1d24590823086a31034032828b09d60d4416b8fc71fc63a247ef808d031e0c3c0de82310e8a1d0c40888230dce1bec2c98ffb1fa203bc07b819d035604fc0a792951ed9164e2eb8ff68aef014c09444eb851601942758e95203a405c7e380ef042e023c0de819323f648048008735028220447be874524e2090c11644eb85160194046818f09d60c3c0de82310e8a2044386873523f60ddc2bb8fe3263204fc17f4577831e019434644eb831e0a2c27590e4881b164c2bb840d217a42d475a90111fba3cf4140808f061e063c0848247045e1d14408870d00c204de09b8603828a4372206c2d7081a3f1a2bbc5930aee164c046818f0c0642f485a8eb51fba3cf4140830f00c2042412386b5045d180e0c7808d00ca0a2c30190e51fc60c3c0de86b982121ade11886b5a4aa1d12301c28b00ca063c0468603061e06f4118874510221c3439a91fb0d1b085c74481090279180e145818f09d73f7c760821709d5164e86890f9204e43ac76d8f5104fe02340de821701de091c930822c8aef404474a901d1e4e405c032828b042e022c123928c89d703bc274d2010903051487744278a7e125c284440d811a0a2c16b8fe31d123f7c790821701de0c3c0de824724c208c2204c7cd0ee50dde87982171da10d4686382d71fcd070604e9309013a0a5434c91ef0c9618fc0e082f686231dd43cd42af809e469a0e0c09d24460a5434c835f01a6036406681c10d32027414a835f019a0364069864b0c8e1a8c32482d3055e012c9059307010a05440ea8119006a02ac1d18442855f) (q (ReplayFast.packedGroup 6 0x8b43a292b11321268639b8080915b09cc0778689115a2b3409f8afb1f0e279c12182451342410257dc14720f12b36456827301de41e47e89077021206341fd840d00f922b6139868901022b344564ae9a30a07c2572d2b100f12b8e2358ac786f60f92456c0ef037a09f44a98ac7115a49c4121822d0e8a4ac403e8abfa23e0fec88e48ad92a62b1c456805501ee06f413e8fa9157e1c6a563c8ad00aa053c07b81bd04fa264455fc6e30e822ae4116499181de1c6c03e8fbd07f63eea456c6ff213e1bfc0a78f930bae3f6237fc0ef04fa09144c842738d1206f413e8273027e2b8c4568f2f048e08b43a292bf03fa0b4437f48ad827e22b40758e6b1e9a06f413e8489026e08b43a292bf158d22b609f81bd04fa22b47358247157d22b609f80fb115a013c91c4ae384e62b8c37c8e9e95c709cc0408acd81ee066c565c13f03552b1e0fe82d105fd2afe1168745257e07f416882ff1da123961b783d484e709cc07988e520ed2ae612180a891cb23940798eee91cb020407988bb223909ce34481bd04fa23941398f2f1d3e091c1168745257e07f416886fb15721bfa139c1bd04fa09cc7358247045a1d1492f8e89157b06344e5c109255909ce35c88ad09123d3412381bd04fa09ca456c1bd026e2622139c22d0e8a497c456426f84e61ac413748e5810223944e58e9f117a2ae60a8905a9397066c07b81ab029a053c76848e58d1206f44728e9f081e2622472c6891396239255ac37b07fa0f1a559c05501ee09ac05448e581ee279c121824511ca3aaa50ac2a306c1279e0de898984fa26224e5c40f1395274e8c3857a93a300bc0f849cf91c2483446f49cd854603924e5c689037a09f4116874524be1744456cfa91fce2086083818d25591a2634490468d0f161c1e34305a38213ca174c821115a04a42c081130ca60ba4343830493930c2c1ac49a986f60f1a4d0c053026204a4058802f236607c24c8c1bb007a262e116928300e91cd62c9822c8d1309f43448f3d048e03ac4c58eb5218e26440a7873493233cf401c8061011e3f7417f818d05a243740a288df0e16464437886e90846028403b847121b5262e35c873493134984116497f8d3e1dfc1b346898102066c344897f1f32431c16885d11fba3ad40a080ef0076237c8c886e9130b01dc86e83fb21b525fe4aa90c692ef0e041bf865292eb06443c9495980ea1cbe8ff88de8d1336dc6da83a11d6a1cbc10c908b218e09b602a80f7015209b413586b30d120c02397d0c707423ad4077808103361cbc7cc8955829e07ca397c72f1fb9254e07b8737833606aa397c03b020e06340a0870180ea1036371924725590e862e890c685f31cbc3a240818102103417c83a1203a43947a3905121f206f40c08fa3050e0c3c16882310e8a4afc0fe86b906ee3b240a7821521324c7c37ec675115a0bea35cc0fb0aef0534274c04d24710e861d0904d07424004206808105a206f413f82f909d21d1495f81fd042e084c1d08e9f20b61bec8208151009a208418485c510dd13a61168577048e3c9a1d0c081081a0e8480b82f91e8243ac0c782d105e23f7c08486b91d82085c16880eb04fe063c08486b909d23b02365c737232204f235cc27f09121c0484943a1881a06f413f82f901020b4417883a1204e3c9c7e382470dfa08b474a8745042e4afc47043a1837a09fc2bb874524be4afc0fe82170d720e8476d46b9842e084c0c786b909d63a2235cc4890d723f622bbc231045a0c3c1238f5085f3103404082f905a243e480e818f21ca0c3c14381bd04621d1492f84eb1fc50be617c840d01021b2c80b8ec101de085c13f90eb031e0b447ef9201027e05047ce8577059223de33d82fa8d97103417c80810d96418c47b894f842e3a7a47bc1bd04fe0b444708733251608c418790008d9706f413f82d10d963b6c10b88e10e6608a494586eb045a090c9388faf0e36051c89746cb85a21b2a472c05501511b2e0de827f0d96085c74a8e89061e063c08482310e8a238e92f813c8d9706f413f88e10e6608a49458231045a0c3c1218e951f8e49c4077819324ca05047be42f985f2414417c86cb20c50be6025808122f20bc6178864505f1103604082d12022434485a90bd061e0a1c0c7840d1e7a091c117874524be3f74275c1090279103680890d1216a42f404082d1081a3ad42758fdc881b434420690bc8d8311849a0442d811610b21a7c065069d123634786c08917122c246483580da4632086c45702191b5e03386d68987130c26248318706463a417c08f262520b60788df4882b024420a458d85161632415c68f251d20a603691e290471a3c8aa482180b2468240cc699235113c603684f0902303f4905480f88a24e6a2e9c08b0ba5203634a92b4900f1a3c8e848058d2e460a03cc06100f101d6030807480f7018403d407780c201da03ec06100f9178634885e08bbb1a442ee45df8d22177a2edc6910bb5176634885d889ef1a4c27b44f38d2613ca2bcc6590af115ee32c857a83fb01940fe40a181160282116c08f045905b6046816c87ab019c1ea44138122104a1e9c06707a50f6603383d887af019c1eb420180ca08020ffc06503fd04f6031813c8273018c09c413b80c604ea09ac0630269104604884108963196c25844af8cb612ba256c65b095908c604782308d03195c34046bd8d1e) (ReplayFast.packedGroup 6 0x2c8610a8b1fa61e402258ec3fb00ee1b3637687a708fd1036171822f081a085404086cd163a429c8868f5120c606047d786fd829e4c7c37e82fe963b08bc14281bd061e08c43a2925f0d6a4ac404082e3081a085436686d39e4200e403b8ff907f63fda366c6d3050a06f418782310e8a497c35a86cc9313185c35946cda61e3f62206c081045e0b8c14281bd081a3fac18782310e8a4ac49b080751fb200e4366440d93120a1490082d7081a418a369d30f214d1036142898924020b5c8868109081a429c168930f1ea206047d7814f05fd1b369878f2085c708bc04086cd05c61b4c74a4b1988a640c2369c6d320011d2607e826c8da722ec81142e38da61d241718e88962b4a2c22a932a85c73b441718e9f15f7066c2eb874285c7063414a8285037a023c03282e311572bec99542e381260b8c77747498e9222ac82d809b162922ae45d86b911552c260c081ab029a3ea23a4cb090e923d3458ac6fb04db0134136474980960a5414281bd00ca0ae404282430e9208b2587c18d1fa11d263a587a707ce012c05584291fa241dc0c6847b0e92114c0d1907a93170a140de808f00ca49fc97392bf267a262a584c19b052a22ec7f38285037a01940c687491e992bee15c928b048608b23a4c069011e024c8cf80e50486113496446cd81021b34369c0fd01fe3a7a366c22f0e92409c74a90010da63c9c7e382d703261b3435c8f7c8d9b0a140de8105026a1c2c945822d04961b323a4c22f0e921c2457d4afd8a161b5257dc285037a2686831830f04621d1492f86b51fa11c2614281bd030226144d08faf009a1c224d0c285037a0c3c118874524be1ad435c8f6c881f164c207822c8e9308bc14281bd1342261414281bd0e6a1d2414281bd011e01948cf8243045a4a2c9958afb20c5273603489cc95f706f4142919f048608b43a2925f0d6a012c7fb845109e23fc24e6c151102126861178285037a26141178285037a268439ac7351ea1268614281bd233e012c121822d0e8a497c8bc910d0d6a3f9a4c4c18f031a3faa4c2cedb061e08c43a2925f0d6a3a223a4c18f20c51cd618782311e421d14380d25f0d6908be04090110e023cf41178181208e3e6407f819b0356053c863422fa02242d41d08eb50e023cf407480390102261482380ff21a2063c187828701d2018404686e30e821e4c117824305720a5c3a4470187423ad4040930f211642d40dd80f92022436c078870121a20a5415c8fdd0c26090c0c6810921be0a2439a4701a61e422c0dd8287061e08c43a292b1261e422c01e8984874340441d08701208d1ce61b082c523351c0635c873887430e848234273834609ca17cc1bb045a0be40f14689891e1d8209bc36f07a50206040813721e50d462c583e4826f020409b90e885d325dc1e34273854645fa09bc081026e408a040c08104e60d4485e9051203a3d1c45d8ec901d200e40c08fa31fc606341748701028a4412174c14f1bd637b410a909900b20ba21a8c35104e6020434490171e4e40040de824701d622ec74a821713111a261a88273010204dc7a0904d11763b0434484811fbd1a2645d8ec1042e03ac7ef803900ea0dde371924715790d468088689216909ce040837704e642f4764835120a11c06084870092ab090c39a46ffa30a07ba1a8d01d011a439437f8fe31f4606340a0803b06a1253e9569191002d0d4607b828500ca024c88180f106a201dc37187931342114403690fc86a3440c1fd910484e70ddc0408273216a3b041a88f9d0dfe4132206c40d26c11bfe0cd895486a3405c0838fdf031a05041a84273939a0ddc37f80f7129e1bfc07b827283e307c4566c03307892b2e3c982db0dc64ccc566427384e6400237fc9cd06ee2bec37f8aca93230fec03e46ff827e27341bb82731d2a400437f814f2012264402a8ab8959727341bb8acb15f7085c09b8e94959b01e400483d295970204139873720012736344901086ef0ddc45e815320a1268622989a10346441a4d0c44d08aa0394151910886ef0ddc4a9c8bd02a641321bbc04b026e45e480042e3889a114c22884551de63b9c77a81a300da2732136c151247104de344808104e6084c10b826d026e359c6b28e9f2082416c02786fb02a20ba209bc217037a09f417186b906ee04dc0a782ff045a3a241688745115b063408488e285c70b8c7a688ab83023ea2171c8bb0e8504de1238137091239aa136c217042606f4032827d011e09b474f904120b603d402588bd010a054445584011f0e3f4483b906720de041c0c682e284db066c07b88ad159609b2456c0f7042606f4032827d011e0ddc84f804b0d7202144558fa91fce100488e9113020e063488b82e381e6011c99f426d81ee066c10b82e304da175e0a781aa85c7066c07981f302a63bba136c21712a6054c73e8e89020e3bbc0c68213042e3aac5598c650f36066c2eb8ef5054609b4171919b06bd175e032827d011e115490a42738d1206f413980ef115a175c57d8f2e8baf22b413986890102175c0678acd01de06f44d08afb848e2622566c19b01de09f44f386e300ea01f401c8f5b07f63d724f3c1bd24761d044c5c1fd04620b444e445d7915a09cc0778689037a09f404085d70e6e04fc0a78f4d048e00e44c549a19e4205147ae45d7915a09cc34489a1027e26441238f170bae3c824c8c1bd04fa))) (q (ReplayFast.packedGroup 6 0x1b143594c4580ae11041be83c298831ec44134c3f8a46142c2a44c39892212da57dc5e515f530c63d587df0ae618b42554c2f892212e218bc33f062d177641287f10bb930b633d84ca98531b242ac4c278eb21fdc2ef4c25891e12da611c3b90b11307e33d82f4983b147c2824c1b866e0caa5fec729104d2fe633d84c4975346c433f4ba78a4613da5d1c7b1103a19fa5bdc6650cfd2dde40a867e96931f4c3ea87ab102e12b4312867e967f15a42b38034967b12442814b29892e1412593c2b519352c8e19986b292a714344a94b21a61a0d9a58fc8170d052c663fb8758961f4a943904b09838a08ea57dc091011e255255fc8170fe9279e97f867e939f261439249cd8a2e0234045818493431f044c2c8170cfd25562af85de92a7121427c48bb85360c9c96e48ab80ca1e3c93d822924fe00340ff4811812603dc0724749803a07a23a3c6b108851d0e02b80aa8e6f268c95191e48e6b01640f747098e6a063438447358e6a3f0c0ca902c8e6b064c0c781971f951c260c8818f1fdd105e1ea841700f11c0632f81ee8dfb03ac219804508591bee01f83ed07aa105c03b46f9809602aa373c02302f11ad629d8603892e140a2e8c5fb089113f627e8860890303f41c2c05122dd0d460c982d702690b8e24b85330a050b66087819902ed08be0768045086e0282040d2790e2101ee03d80811fbe08bc2408ec0845f413480b90e90ba20d447a0408180f608bc04080f11fee05148a24081845e01ec09f8081070a3a7c3808069102108be16c807b045e3f440a2907885b30b8c03d813f01020b6497e80ff01be066c0ce90271f8e40d458c8285037a0194047819311550b66040807b05c603fc09f873705b10e862b7865285b304fc07f8285037a019404792fd01be062c0ce82d9225a0e8489842d9850a06f4032830f05b208c43a2925f0c06042416b813c8c073fdc2298ffa8baf0854470447181be06aa117c385045e3a7a207c2670d6508be040807b081e04fc117440fa0021be437d4385810201ec09f83848743114c455438581fe06ac0d7819d0e1d0d661c383850ca50b8e03d83a11d6a180c7ee42d9811e0a1c18782d8845f03f4274407b85c601ec1178ec101e243b21a5c2d70d6a48340fe422f80f6413403d82e3045e3d0407690ec845f01ec2e890e880f70b8c1a580f100f640c205cc2d7020a2384906813480f70b8c1a580e901e23d6c171834b01e202e4073822f01020d64238840f20ee0a540cd92710bae279c131909f0dc600f455f807a88e30854373927104c642b2207c35905c60d2c078822f037a02e44d081bd24e2090c116874524be103c896435985c60d2c078822f010211c41ac8215163d1b9e987904086b303c483b80f1016e02e47dd810706b1164e4bb83c286b3066c14a81bd1fee273c16883590616164c118447185c60d2c11780b901e206f4896830f04621d1492f840f8d6a3fda1a5c2e306963a543738f2701da40c21a5c2e301ce08bc040834b08e2103c37e8e9f15f63b4237ec7490d72416a367c48f0969103e238840f1da2039c2eb8e9e881f02e405b89cd037a3f9c084840e88e311c43a186cf0dfa416a380cf2f01da41da37ec6cf0336039c5848f4c8d9f22ec37d4471816e02e407384711cfa041c14a81bd1d12255415c447181ce012c8cf80ab04d245bc221434b845e0b8c05c81bd13421c2436781bd069611c2367c1bd08e2174439a4471837a26121a5cf4d233e090c1168745221a1c047f342e3845e0204171834b08e21b3c87446d3852a46fa367c6d3052a1b3c10a9093260e3d040c090168d9f1b3c369cf9d209a03fc2ebc19b0bad1b3e80b8fdf007601d43719247104111c617190e905c608bc1a5808108e2085484986cf0dfa4132367d093261e3d043a3901688e3405c875818f05164ea47ef436d83724d8438381fc86a306047ce86b920990d2e17180811d8243a480b87491f3a254c0c08f4085c708bc04081bd050a0b8c1a5829506a211c48008f27007203fc15c824306da08b4941807688e30d4414a8471042a4c1c804447186a20a54142930720124d8423886e30316279a238c295050a023c03293610dc61e4c4f38b19034640d21a8c351161e0d440c686cf042a11c414a80ff0572090c0de8285045a1d1495886d2963f4c3c85646cf86a206340c58295050a279c371936100ea00e47908471852a4c1c7ec4351850a06f4032835108e21b3c07f905a962b0ff41f246cf852a023c4558613223a1154890447188e203343678295011e4b9c99e823106160d7a367c0ff20ee1154309907c88e30a5404782b9048608b43a2928b267a4ac499586f50d9e00e42e9807708e2060483b819b0356053c7dd46cf8c263d6c22a8f5e881b03e4924435186a21b8c14281bd0e8208b412180f9079f0a5415c4351852a4d8407c8285037a023c03293070572090c309822d215a2c54857434b881a409c1a581931f8d0d2e171840d010208bc1a5835120010db681883fb20650d468138b23204608548048f2700720a1404780650dfa0d4403b86e30f26184c8188455206d0d4679380391efa3f1c1f38285037a023c03282d7020a04d4385871123221b3c114842306da0f3c100844d06a240ba1a5d027164e2c841a586e326c22c7a1a5c285037a48ec3a088e1069608c2593d02716422c8e14293a91f8d) (q (ReplayFast.packedGroup 6 0x3d7c86b4e7fa1560fec8544e7b9cfe01b40348e7b1f6e0fec7dc485f842a217a73fce7f07e60fc47df4e7f80d239fc0348e809cff0fbc73f4ef58f1a49ec8c8927f00164ab2422c5411e5e3e1c77a8069108a3bda7ecc55f0bca15d27e1c64d0c82131a77ac8451dea0fcc42d8fc28e6b161c39a4fcba16208548704fc39e5e227277acf2f1dea3e1e26c889c9deb2114036913c90b71a1477a881c8d0f009c00c8686908b01b4034885b108a3b3c1fd911a95732ae41584eab8b0e3aaa631cfff03023cb2422cfc307f6211409f8c631f0d0f2e32f83ca9f0b01b47e781411f0921167e18fcb108a01a4423c1b502ad21161fb83fb08ea3cbc42688450d0a205440e87df0fae211c2a4484b8cca1af2424c2151085211e34e8513108e123c25c83b9109215cc2af884a9f973f0c1fd885b1e5e3f2c4268fd18d0a20743eb91da9f9701b40a790729f87216c797806d00d23f0c26c84cd09b6236c4268e9d1f8f053c6124fc390b601a40368eea9f5f0cfc8ea4f5586c23b7a42dc3e907e20fbc034885b1dc93bf60118019025122c60c692168dcf0364373485b804e00641f38faf078e161c2da83f107de01ac0348efd1d1a3ae47578f270cf63f0c76f82d71162216c7aa82130c263b2a7e1c0db01b20d827d7c3f107de01a477e8ed500d2037406c8023003214fc61c8129029e3a8a7d1c5130a91105e00a8007082d376e2f68dda9f3b142c2464f998dc648bc1e94585804e00642c283c69f2717e43594efd80da01a477e83f122853e1e03683f120e507ee9b086e303f61e4a7c1c5c1078d1bee1b786fa9efb171c4404f6da112086485d4f5f80da01ac03483ef07f63aca7aec06d098d3d6e10982151d953d5603680691dfe16447754f51a6b60ac27a3c0d900da3ff489e82d70b2244cc50a91489e4f037406c806d1e4e14fa42bc21510ad3d063398f3d80da3cd624784c69e631e141cf4f2f998a037406c806d0a7e19cc793c497098d3c867c181411f991b2e365820098c7036406581ac8fa3318c3e84ef58fae145c2a34ef3868a201c777c3651db71dfc41f4ec984ae0ae2760c217042a425275ac21710853aae00c802503dd36163578d849d3f1ba43c683f107a63a5600480768daf1b5c0ff4e89831a063c8e64e7da3960d9a735c64d0ca20752732c2c51cc70ccc1954e6186de0fac1e94e5f8372396e14681fe9cab11e4572cae50f49394e02580f50105394623583e49c9b16ac6884e498882391e1be841e9c8b477c1044799882618143e687989c8313bc0b64e3d832e0a3c97444eb831a13aa71dc063032a4b9a71bc0f7015138ce27f91689c5f0a141004e2b832604f2712c41b0d69388e07a80848eeb08b43a587750c0936ee6dd86049c3f2c843424e1d8eb21fdc2ec47c38fee1f0a70cc909023e29fa015c06b041600ac0724e17902a1f7c2b94e1589ea1c5e38b81849c27123c706c67b0ca537c62f58df09c1301344374e01873237de2af85729beb125c2818c4f099537c61cb8572887b15742f58573087a1e7c3f24ded806a452c25b8125035513ce285852309e537a62f681db055609526f2c34506cd378602b80b09bbf42cc86385d5219d377632b84d90a2e279a6edc1db0af9375e32d8c349ba732a42a448d38a3a372446946338c66373e3d884aa9b9b1f6440a86849b9317cc6d74dc78cd2371632b93009b87205434048d58a3a144446a4dc18126006c04b802b03de09da6dfc093012e09d413785f91ad50de633b83789b771f349734db7854a18626d9c657069a208a6d7c0990126111a6d5c4850959367604c80951b3936962688f8a9b43102c2ef4d9d892214226ccc03900e9364e28f84f49b1f166c3294d8b8d8a34f26c2c70104ed35ee3fb87689aeb1d643f185729ae71fdc2ed4d6f8aca194a6b5c01b005607ba58ccb190bb5359e34a87d89ac73ecc0c08f548ebb1d943ae4d5da37a20e236fc6df103d355629184f49a9f026404a8d4b892e14226a3c03900ee4c6c2e94d438cd20af419c91cc9a7b19cc3454c41988212aa69dc6570cfe20543ef87d90c5215d269bc1811e6134b614c81cb041534a61498d109a4b123c25a8d21898a131c2348b14986b1a3c2f485ff1869346e35386a103a307440e986529a2f194c0e9919a9a27023c13e92e69a23070c1054b1586f62c52686c59107ad342610a81b903c134160a2813a8a5f15142974d01a0d615148364cfd833e0c9c0bb4cf98cd61afa67ac0ff19e3066c0724ced81fe33a60ce80e48473071411c48339066204a672d15b0d0115ee2af857a99c33284072809523353376218842b1e25336697f868299ab3c6c0a28f0099a30bfc3454cc580da132265ec0f71e3132e62778410996701640964caf890a458a654c7d7104d3296078844f19250b3e00f801d059d328604b829b01c9326e08281091e05325e3bc83669927018c90a4c91848e06f49794c8d80ba32262c381ee9907017401a4c818ad619e43294c75814a09d2638c5890bee17e40584c6f81c60344105801f0109313e2318c4e915f0c9c4574c6b8bb60cdc1108328815b03e40564c67869a1a0c8a991c686c70a541b14c658f52318e8a886bc98bf15742ba4c5b8fae20f2098c10f02ed04ae098801d0255315e14d836098a7124425a4c4f87060f92626c7e10fe90f2e2f886b287830f0401083ca9893) (ReplayFast.packedGroup 6 0x70c1064e6f957e19fa734c0ef082d1b5e32882f6882f105c36b4e5b834614fa717c1bd1c5d385e02c812e9ac70e742bd4d619ac640aa69bcd37200520668cd8257103132a633d82f6992306e414581fc8df303d437c4c6384ae161c0e281ec988b12442824ab9834204c24c4c0ed08aa10b246ec51123ad236e329897711b315b401a471b8cca1c6a208c3710856104246bc5a31ca122de0e588b69187074412048b59eda085c45a48af88ca13fc29f485f804204a231cc6410c72191c32691df0526082a42dc0570151215e1fa8437008a03b4228836f1cc21e2493d87850f4a0e7c2688478909b0234084818d2449212602884030105211e2f58572908b199c2ae8e170d01210e2ae8681102a1f7c9b3869b0ae5078e2c88e5a80bf078c02f884307e60fc47fe484380d23a341f78e8a8e6b143424284aa8e37477435e46f582363092346cca90a991a1e27f81788b0b18ec1c7c635099507a60f4858886db4bcc99e8d12836b0b4445d405f8e6a078c08d83e700d601a402f83f307da0fc40a0884921c244e40da8157071e442c077871b042e09fc371923b1d5642c41b681b905a23d1c0ff438f8216036c06c80230c2a40244c491bf1ec20ccc0bb8181207106d61f381b503c6017c1f883f307da01ac42487350282042c06d86c90ab20e3c88586151312210c8df82611f950e3e03590e102823ad20dac1b500be1cd40a0811b00d23cbc423884c836b1cd402f81e307e20fb41f9811b07ce01b489c84c90a3e06d442d838e836b01b426480dd01b206d21c7c06b21c21a1c42f41b5987214fa02fc1e300be0fac1f780691dc61cd408d83e7036a22740138019184a3e0a0dac3e703c6017c1f583ef00d23b8c0358eb70e6a050c08d80d900da008c26988d90992309428f868711ba3ab47f892d7118605e40dc8347103e3a5c1a5877f04260daa02fc0691d4616140f1873500d23bdc1f484511dca1bd4422838f00be064c0da8ede80bf0414034805f24b6022c0488e6f1de211047f3438f80d231b43f980ed01e639bc3468eca836b0f9c03481e31dee0fa477281b50e6a046c0c68e99063a0e3a422c0d905a201a406d806b1d720b5c7aa46f580d601a475c827f051a3b2c3098efe8dcf190c32882fa8b0b01a409f8ea301b2032c0d5438f871e30942c2438f80d231b43f988d70d650d4608292ac84d3065495641e384d21b9c036838f03c644041fd90fe83c71bd439a86e701de21140a081e31ebe085c13f871b0dd61d5c46d41e3908a0504077803b07ce01b47af82170e361b8c37292470de21cb47558e7f03c63d5c1fd8f5883c706e4013801906a2093c21481e30ae20f121a8c06d004a02840c090170486091c1a89007115e4242422c06d1fea0fec7f9435180da3f5c852810506a11bd6373806d10890e3e1f3806d0c2a0e3c37a4845908a0fec1fc9134908b44dc1fb913c8deb01b4034879501b626248df82611ebe215c73f438f9fbe2112134c6e70e6a01b455c904f071e3f8c134806d1ac201a43ca90088d1b1854804438f80da3cb40748fcf020a01ac822811b1f0a00ec06d80d90196008c631817706161a34830819305164ea410a903f0572090c12b838f20951a3601180d902ee0c2c06d80cb00da33f48259343071f01ac0369045037a0a14074808b07ce017c013801925e61d1499e92b10da21bd49b085d3207e10a41c7868d20c92ae639a806d1f9e0414035904502361b9c7c280d900461c6c13f86e30e82491c1a8906115723cb46318cfd02ee412c1858c9095731cd4373806d02363e1403590450e361bac3ab827f042e03bc46dc0cb00322ae245ac215212d1c060368019004a1c046c446e78e6a01b40348eeb00d201b474383e702861b9c25084a91dc2236c2c2806900da31843ca88b50d6606d446bc54f198922d6034806d1d0e04140358eb301ba036c06c802320464ab438587112516102411488b51d2605dc18e830b06463b6475f828b05ae0d4c0de8231040217fc2c5860d1dd922d6034806d1d0e00640358eb3019602340c08e69188a02a47738ee904be099c2278ec71d7603cc90b46e780d201b408d80d90046236437381791d251b9e034806d023623643738e6918c21e540658019015602a446d85fb00da132461288d702ce22d419986b30a9e06d246dc06900da3a72373c06900da1b9c0c08e9291b301b461c84c90a663cbc46c84d911b50c7606c80230639408e034806d1d0e03640118193031a3b64749831d863a05da75dc27f050a3aea80ec6770995405e12780a0a02314ac3e78712a013036c06582b9081f185c207447d85b61e9c23e5001837207f27ffc64509951cd639a851f19893fbe077821704fe1e4c64986e3000a01d27f5c3f1224539ee1fd9118908b38fc1fb8e288e6b3fac39a83f307e239ec42286c91fde448a7fdc1bd069d21267ef8e348e6b39ec4228feb0d9201b40128f5f1ff60fe41fd913522323fcc39a81450ab242a40a788489ff701b47f7911a9ff30a149444ff7842a0db2692c67b1a493fae4228e7b1fd61b247f74ff190664b5a7f7c559029e3bf27f5c06d00d23b3c76a83ef1da53f9e065801901553f8e065801901513f7e01380190cc2197c1e34fdda6d21e1a0e0c1c10f3536ae2868daa9f6f42041f890749f0f0854850485f90be42c2422c84511113d7e036806b21b2)))) (q (q (ReplayFast.packedGroup 6 0x2332467c05f119d436632b889c9beb05d411b8df5006a02941dd844aa1af00c4010812ca15b47645554027804e42b2868c499006942f6152836a92ab17944aa50bba64a19fa85ac3091afd42be33683450d7d42b606e91e4a14b0e2c8f2509f964e186284cc6770b65370e34885610cce4d9c6e1509188ce0a7484850978cf20bea849c2911fbd4246120803323c9409e8138838a117126c01a5077899e134c5d55035868e10b23fcc66b0bfe17843fc87f7066e40d23fcc4850d22158433585e10fea1fe440087c5057641dc4a95089868a28a2840c4cf13cd41f63478abe9d6f199475b87f4a0f7205c3425079899e1a0a83bc15f1cc541d65fe8188a0df19cc260506d86ae0bd2835c561184d232e465906889e712142795069a3461322833c035059a419624d86529f6f41941b04ea5951e2a645578a650a463edc7525065893630b2831c64d0231418624d8118a0a303cc0b1504f8a463fc24d0c6651341312632e8c48a09b00840f7504b8c6a1aca823c5a10491009601280db048141168d886849197232c5944833906619fa2f0c5610bfe1782820c1c50b1140fe12080db006940de2679030a06b20ec35f503196421a0a6a2c3bd03ce1622465cd451195409e40b92d69a8b1b2420d8d450aad3e3632b865b1509155e7fa8557033205dc0178023048226647ef4d7b833203926a2c5010836107434b8099066605d411b86b31af637d401a80a50aae112c07f8d449cdf17fc2da8a969a8b017413c4abf8fb2205496b48cb957e232c6a24c278d22309a6b8c6650bfe158473785e08bbf1a7c3ac876d0fee177a465c8cb089635c43558f6d8c2e161c13c4d71a02e1aac30b8d709d773a1c13c48cb8896106c20e809902ea08dc75d8f8d1196409a75dc23702ea112c20e80991d760ec41de80351103017c4404ebb88961aac20d841d01323aec32d823702ea112c20e82210132101c1d98f6d0069232e1de803500be232a817ca7f150640b632c8f889f1b02641d98f8ca04f1aac04c8ebb878e006402e8ebb1be93db64468f89112d35167b68ff5202e3512811c1cb0532090280bc01f003a090406f81769feb033c0668241005e05da6a2c41b0d2e351432f86b304b23fd2804c10f025d3fd630c829d0b6a18326a2c41b157e112c7b68501083a1a5c21483c71a8a09647fa5007833206c27fac6191fe716f41244d7184f235660e281ee9a8b026435982431a8a0a448034d459fea0904012802f03960394097818b033232ec64380411ad235c46ac8ce71a8a03b42298063051610b27b6cabf0a02106c20e869701320ccc0ba82370d6635ec6fa80350896017475dc2b704f135ee31a8eba957f14040af841b083a1a5c1108099080e0974220825f014e02947fa8abf1eda1a9c4448df51fce16242ad864f0c821594461829905f628e454c8a97153a288c2ff880d1af617827f3ca951f0a3f9c54c4f6d81321a5c11084070d66195432f88891bea3db27efc29d0c313db654a8f851eda2a626fac23502e6039255fc25d157e3f7c6fa8221080e3fca803c6350c320a749434ff5853633f40cf802301c93fce53f8a831f0a3f9e32c8f6c9fbf02640ba82371f1b221c01a4f898d223db62f28f6c957f097455f8df58b12159432085c31be93db62af8c269eab1a3c33289e69d7701b42654abf84b614040af86970442101c75d802f004605d40878171022a3284120829d05322afc30c4d019eaa151468084a91f193d567aa9068957f3e1432d86c503623e247b68abf104a4a943f88fdf0bbf177c317855f063228ea7b6cfd71fc61994334866305f628b275dc25b013604bc7b686191eae1a9c32d815f0442026420386c51d7600d40e88233046e198c07281991f123f8c55f88250fb24a943f888151fbe19fc2ef855f15453f8e7e78fd70cfe20543b28fdf0bca28ec18b8aa49fbf28fc18b8aae9faf2a8c2f28aac9f9f294c7e5c5e5149d3e267a38f5902ae10042644ebb9d7e3aea7c2c6950d2228fa7c1cb7b0d0628b27b6c25f053a18447b645dd8d2217727b6c6b30c6a4a1a7afc3011c1d3d6626684cf14cd3d5e3478691155d2afe52a8a53149e295c5bd855f157e177a7aac4a91f113d1e26784d1121d3afe44685e5112d38562888e149cab03c472a479988b61e62633c66d18cd048e02381229b0b1ab46c24e9f81e23a7a720c49717f110f61cb843c9c2703cc159452f88a614ba05cc19301710d2e145834a821b03c408648b98c9e22e2700c0ff0361358e2f28d629a7f010c80b4d3383223902697c5e51c01347e3308e129a1300f46844d0d88be343267ac29519e92e9e2858ba6905f0a1c417441588ae1052411c6571045318e02e8c628823113c20848af834222ba343c1a10d0d15ee2f2857a942b0d14403480583462852278c0fd09e1174e07485d28217042c4024d1d811a1a5c0488d33234634bc0478d1f264e34749a88d3f0c8e18fc75f46398b3e18e2797c6c71a79388e0258e2289fb068427e4c2f8156015c6174f2d803e0084778c23b01c6108220bc591082d3b9e2828651233530be0108053185e1092765c46d053a039275fc5910b66224a75dc69f0e56061275bc8170d013ad60e182089d5714cc2a84e93871a314a746c1db0bda317a745c293041d1cf63ef873c824712a40914e87805e00740f748b986560cc419988b89cff) (q (ReplayFast.packedGroup 6 0x3bc479685dd205d2f5e7c4910b140f16ec55149ed940e17b42f589ec940f281c2f78bd693d717a42f389ea8bbb0e3c2ee8ef11e5a08842038ffea3131b140719183857244827ffc65b1eae3edc6138f890b76442a2eec38f1de23cb420390f904423ffc32d88b70d323d5c6138b2906461772613c65b230517767c485dd184e2a5488585fd0ab61b2482585b29de300bc0188ef09fff3d5c32d8fff230727045508a750bde0e7404f88270f3e10fa796cf2d230600cc0f4c38b06fa07a28c1c4212312074c0e291809fff133c32d8ffea30316242e183c2a2ff09c42af81d722b90e3e1c7851722fe1c3c53e517f8a360e3a5dfc51b0a2e14745df517b8bfa36da8bbc0550155211628e8b5e8b0b14745e1438f86661a64624838f1506232c1c78585108945ce2f28abea2d70d144bf48458d2229247c68a6b150e179c34f877f22be0b146f28a1e8d1b35c4556438f8b0a232c346884522d643e454c838f2259211619988cb0b0a45bc8b58845225a3b9c31e817306520d8487c8c2ca2e3179c8a2c5e514e1211634688cb0d22196c54d8a9d14de179c55f468d9196150442291450a821a328b7c0cf01c60ad42108275004202aa8b5c6510a020cba346c585108a232c3468a5514ae291c2f38665099e1a4432d89e6a1db17fc528468d8cb643e43468691156229dc2f3869f104a457c8a882c50b6a28ac55485ff215d1a3626786910cb643b42f3869f0fb21a3440a84750d06457c16291678b86286a8afc72b0efe0ccc197832902be0cdc0c2836901360a9413a50ed899e29e486c8a1d058a0cbc2808c2c908b16144658407108a2a6419990eca213179c2f28bcca1db1a4432d8a9514de179487648459196211455684cf0cb64422422c5851196101c422833322bd45862f385e517b1457e348865b15463f5c53b90ed904e1d641ce879f0fc610fc876857a908b161446583331dce057c2808844a2af211c8ad8b7aa1db075c66cc09b04ed211642284cf19b2196c8764cd9899e1a4432d915719b2199486c9143143933663488a79145a179c66c5157a1f219e42604845880e133c348865b108a19948ab484594f22a9455585e71089455e8a1915594e229cc8a9c5ff1c39453e33386809ae32a645299037145116162c288cb0b8235c454185b50b8208842038f8d14d641ac5404d718b0a232c6b89145955a2abc332865f225a2a642678a751eae196c594815f2287279c33f8815103a1c8c3eb818508721532898c665210144be0af8b28a25b1b245914d718b0a197c4658d711645448623386189ae3088420386c91ae226162f3865b20d616d45548a97099e26126b8c40714f229dc53784cf1ae2447e2da8a72a233127c0ba8504887b11d421e4845873a211288bc5eb1089442e5388aa1153e41ae2f3906a8b0b0ccc34c8c49119643e488586c90b0a2c8a884caa1155e442453a510b880e232c1108fb7205e196c8858a9915422abc53a84cf2211442e32d8f891ffe133c54a5089a1122aba884c5eb1ea93ffe7ff8f891eaa2a922eecfff0bb943e61c184630841309e6138fff8bce40b45384fb7954640b455649cf88ce1832465c8cb139e468c19990f911960ccc4e791a31f6e466c3288ffe8e7305e439c50ff8bca1f6287cc0e123ca0e2487f90f8a20f2bac1a28be0a20b057c27b510394f629fc5248a1f14fa2a145418a870a4617941a2882aa2030b141ab8328a1ff067c87ecfff233543e67ff83289f6f0ccc46589cf234605e401882cd23ca0ca40718fb6a1df067c0bc49cf9196273c04c8333083a106c773817502e6331459390e903ca09c24e7c70f139d43ae348855f0bca34068c3857498eb0a8c30c49cf8d320ccc6248f8d1eae232c773817302be106c04c89cf18ea29fc44385e5164e1a7c13a872b0136061263ac0991196106c1998ee7139e1a646248f8d1eae05cc63a8a951112157c2f28b270eb209c43f181d70ae931d666288cb0666026420e841b0d323124773817502e643ac1948f8d02be2c9c63a827104ea033c1aa8e17013611048038d01030a3d5c392872b102e1a7c7c18fd6a1db295c7e78f5514a943ae19982cb198a43a65938035014e09d24e7c6990666312454c8aaf155a2a0c33284cf0d320ccc6248aad112e057c0b98b2704ea026c4e781849c3b1a442af85e51c3931d65938c7501c943962b290e18cee194a591c699164500960129068930b195c3488c270daa188c4c24ff5846e02640128027207e452c7fa50df824a046281fc3bb014e112a80bc0e106c13fd63b084b51fcf0df42614ba99752152275dc0991d7612d27f1c37d09693aee1be8035021e12da466c17901c247922efc10f0251155e32b8659154505c616c8554804b124428288cd08363fd40128557005e05c40878241133212e414e83b9088218643558eba8aaf1a5c33084910a0a233404c901702be1074110903f0ec2074c0e281d11846155c36486c5080e177a2abc4910a0a233480b8761083a106c3308697013240fc0e881c503a6308c0af8221080e1acc2ab825921c2177e3318f851fce437c8168aa314c2195c26c8fe30bbd437e556867b21bd438633882490c31437e5298a99147e299451484d9067240c2466c41b083a088404c8407119a37d286ec4d91ea9233624887611e82233486dc3b9096943661a29030919b43644678f8900be) (ReplayFast.packedGroup 6 0x157c32c8a6b0a3a19f48e686d50fc246c23cfc369080e1e7c2f985f10bea146c7ab8c268f3f1fd46ee869106d2101c840879f0be617c4203851b231942062f985f114e2027c2f985f114e214642f1840722ae1e7421f83950b7a29823fac7f51bbb37741b447f58d220da42f985f1080e4204203836921da1a442f985f10bc615842ec87f50fee1f848ab8e8d0f3e258a8abc65b14e214643ac50ed8be617c4817c691205e17fc840ca730f3e2a7a817c69114f22a943cfc5190f3d37762f985f10bea101c4de89b5138a157c1ce8ddd073a16ec2de89c31366134c8ab4ddd8bea17c44de855f0be626d42f191ef0bb246843fa438f8bca17a44de43698e1e40bc2e0902f06d20e3c2e189b71eae2a0c5438a7d150a296c2f486651bb940be3878369080e2a1c8178a8314fe29f432c8517237940be203838f06d22a1c4db8a8314fe29f45428f8d0bda145c70e85ff15023d5426c8a5b092e41e26b7ca9d1562144c6b743698e1e0da27d1c2c50cf20bda503cf5516f617a440f896f0bbb1dfc9714369871e17741b48a0718823e8c2e08aac8e2b1dec38a814a9f473d5c28d865b080e17a43ac87f7236a3b9e2e085b5155131062e089c2940f170455845dd871e0da42e1851b0cb63d5c7738d6f1f46177454c8a5f0bd2281a2eec38f0b863e8c26790d90bba310451445dd8bd217727d1c9bb099e436462089ac9adf3d5c32d89c5153a2abc2f484cf0daa205c6b74ee78a36196c52b89b114a629342f4902e9ae3125c61645dd8cca196c2ee4d6fa3b216d45554c418b6a125c6278c2c986b19ec6b74b1f81fe11c415c47198cb631022eec51321010da62ee838f06d11a363d9871902950da628d865b0d323d5c1b489c1154217b436a87e11c821a34556865d1892171c5328399092e19cc59483210ca6156c2b9468d8cfa1a3452990890aa235c2346c6c90d1a219e8448a5286d33d5c2038867163e0da461a85e50a36196c2038ee71c3a1b543f08fa30b7629527d1cce10b8e43b48ee4ee78a36179432d84071c3a1b5440b87e11dce16f46978a449dcf3b9c26791d69dcf47643418a26986b101c1b48a4e940f134c7aa4369940e179428d865b1f12387436a8817186a196c28d85e50d3e1dfc36a87e106d216f42dd865b0a36179436a87e11a5e299a1b4d1ef19c2171c8ee85ff144e298c1a2839906d209142bd4ce1956217fc5544c35a15a16f48f1855114be33845114a078a36196c55289bd144a0d142f48c350daa2a7c40b85bd14c2281c670c4d30d052c7e7ab851b0cb61b243628ce114323f3c5268a550daa133c58f4ce18a36196c20391d10bca3e2470e86d50d3e209c11088170efe1cac3eb8ee702be33845158ab113860d144344ce199c23e8c511834515393e8e2678fa30d061aec5164ce199c2146c43450798cee0f7c2604ce1935a41e44dd48679eae219c67051eda1da295a670c40719c247b42f2851b0cb647c670e86d50fc247c42de865b21d634bc8f981db12c147ce4e185c7136547c68f791f10bfe2aa42e38d2f14c547c65558e8d12e547be92589c4a3db179428d865b1c3a1b543f090ad0cf2478c2a88d2f14be0f7c24b84c0a3c7196c28d85e50daa1f8488085bd23bb34bc53450ad8bca42b48ebc55122632a742ff8a96a15b196c28d86d5102e133c85691018a36196c8174ce18a36196c2038aa5137a17a43ac87f7236a2a7c503867d0aa2475a433cf570a36196c36486c510ce295c7e78a5522622932433c6c50d921aac162851b0cb6106c20391d70bca3e2470e869f04421dfc3958ee70652057c19b886710d2270a433c6ab058a08841948355066e440414485e50d92146c214886710d30614123836890cf0cdc28d886910ce27144dd8ce10c0220ac0c2818301ce149c090842ca3af146c8e8c65b154a2a8c4de8a950cca17a484051cf8cde196498045dd8bba3cb628d8f2ca36f460c21045dd8bba2a0c2ee838f080e46dc2da85c1150e473634891a915023e348c451b78bba0e3c8db51cb8bfa18628dbc407236e2a1c53f8a850cb246f670e85ff0b762a028dcc6911b892afe32b8abea36f195c4f5869114d62a1c53f855f1c3a1b542ff87e1150246c66f885bd14b51e7e1ce85e70cb6209c36a8f890f3e1f8421f824b1ac517761c785dd0cb6101c7ab8a75138217bc04f8c27104e1e7c21f83950b8629928c4c7591fff1fdc8da4ee78d563b9a778c0d1231127ae2f289ea8bbb196c2ee838f1ffe07a421091b123521a44068869f2306462439586ab14ee270c773809f1de146c68d486910cb6101c8d888270eb21e7c3fb85b50b8646dc8da8f5509a6298a0f4c033004207a28c1c0e301a2460a8dbc40714f2027c21f83950b8629a28d8c9c52352197c348865b21f21a6420387d90eb220543fb91b11652140419091b521ca26fa8dac5610bfe17628d8c6991dce1acc28086c91376133c3418c2d135946a62f485e7136945562af91710d22196c36a87e122aa463e1ce8846a2ab29e453b85bb22a93ffe1c78ffea31b45c4348918c9fff45c43488fff231e469e1ce855f0d22196c8d2c6d523431f84423518f8d2245c47ff8407231b196c53c91550daa442e3f085bd1a5e2962817c4cf1ea93ffe32d8a71137a027c34f872b225e0612778c15f030917762ee8ef11e5b14745354ef18a361776203838f0442))) (q (ReplayFast.packedGroup 6 0x220e2f8866106662c8c2bdc5f1030a060c04d811b1eda12e2020c5e70bd2291c5378a790082136425a83b514b1010633288830af619fc33288151026207439191510fae06140c1884b0d7e153402090348af717fc88f4025802e009461384910af614123f0c70f1bb915ee0af840713861c3c5d38aa31fae155c34886d5104e3edc3f087290306061408d824b09720e342bd4c279d7e41ac34e8517184e005c24884b507761c3c24884b5071a157c28291190cc21a6404c840711123aec1658df70fba1fc42ec91310cee236a835c70f208140d6229852701da40d275fc025002e1244282838f0cae057c34888270e52060c08d84b6804b005c33085f5225a3afc0128ba78a2e2a6a012cebf174e106c20e85f5002e1244282817322321a4404c8025066617d42ab8fd7113a295434f90e90596457a75fcba7002e12442828ebf0d3a106c20e80990a2e17d4330912d066605cc4448a9d152a37d48354ebf974e17d400b84910a0a05cc0af80251d7d42061628355065141ae593866522fd3afe32b841b066612443488ebf19c3209c3948ce103053afe2fa80991d7e2c9c13a84410969377628e851717a5150e1a290d90a860d9c76d8806979b145c5e64ce1823630e25b1c5170a3a2d8a5e6c51d17992f5628b851d17a92e9e87c85f5002e198489683330d22101c2ab917120822e9c7db8a551546088434f8e1d22de457c2fe8ce10c8a193c16582c50ff12e9e00b8ba70aae199433085f5225a41048b88ddca083145c28e8a6ea05f1474538502d8922306e02e805909712e9e8b8855721f20ccc2fa8691080e29e45588a57154a147470e902d0d3e17f4110916f22be191432782cb058a1fe451691cf15551f0629187c110722e9c465d1d502be306a1b4c5f103d1005e00b8a83119617041b44f89855645921b4c8cb0b76005c1b48a7b0a2229fc5408659080e454c5434f8397c2143c5e34ee78bce17945e04eb78cba1a6416286750ca51e7e3cf823a9d4b3adc8da4ddd8d224c026e7c2c5066133962f28ce51bed35be33b87f891971c3c4654c41a64a2dea465c369002e29ec53e850b080e2a1c2918d6f0be2373c46589b70bd231026e7c40714d6179c620c5b518822a026b7c01714fa0da453d8a870a462a14332850b1f1a1a442038a7f0bca12347c49103104e0cdc11082c50f8a44141984c41a36a481c1c94bd78bda1f625e5ca8f154227045568aa714521a4c2f691ce940f0e646fb89859b9e1f920efc5f103bd21a68c38df6802f0da48d180170d6217d42f989a3084a038c019823b071200c4070817921f910f62e3843c8ff308242d9443d95422a6453a8aa7087a29923cfc56920811e76266839909551c66286851917951b863f0877a887f01741e343938bfe19ac35e42c3890a1c62111c1db22b9005e1b4801704460b0c0f491e50b82460c3648aaf0a36196c4e08a53155a2a642678a068587005c1b482230a36196c2038a8f1eae2abc55089c10bda20948e084f30e1e2a62111c0170a360da48d183331196268c21280e301a20384018838b06fa1ce411185c30b1208fc12b91210d9206c47524223880e0da400b851b11962abc347851b0cb62a3c53a8aa1090a17ac1ce86d5104a1d643d691c10f3a12bc4a98181087d077e0f4918323c9059608f8910802f146c1b4801702ca232c11181df0d22196c20391f083bf0da400b81650a36232c11186910cb6101c41291c10fe237742e081de844717a4620838e83bf16d455891b5155105964d1842500620384071851b0cb6101c3cf81650ae245520b2c9a3084a077c3488407104a05943f887f483bf07a47788aa282cb109401889a301c2038c20383330e7208845eb906b1dcd005e348851b0cb60da418584070ff217942af898511963e2436a87e11a5e005c0b286650586077c2de8a4483bf146c32d88270e5220948e087d90ef2077c88085bd0aa2297a0efc6ab0d92088c0ef42c38cb60aec40084850b7a2972111c2210a36466c194815f066e21a20efc9b909e626ea0b2c5bd14d1005e28d85e50d22196c41287f1238238748f78017236a2a342798a970d9242b200bc51b0cb63e2411185e50d2220948e086d50fc2023c2af8a9311462aac24289530cce473c370816521d637dc16181df0726005a4c2c5e50ae21a4428d865b080e268c21280e301c200c44c282210e720ccc8d38e1d0daa26d4885902e930b146c816473982f21ce23fcc6910a36196c1b484070ff2232c4c2882523821fc46ee81e923ca460c2da86c91ade46d454684f3152d35be0f491e523061b2433e8d6e9bbb2a2c55284f3184f1c3c54a49858bd20e3c4e289b903d2479406880e108ce460c2da86c923de26ec0d8852321091fe6348851b0cb6468c20389a3084a038c070803107121e7c4c281e90ff1261620389a301c6038421280310f3e05e428d8333084a0df41c5838913460384071867d0d22196c8d184070daa209440b87f10fea309c2da85890b8626141b0832d1f060884269906b14c526161998407058a0cbc40c822122421b244c24c278d22196c3fcc8250fe22a948da901d153d1fd653c8a71236a447a3cfc1790cb6179c8b891a914f229b42da833314e61fe411087398e720cb21b4c3690bea17cc3cf85f10bc6101c7ab8a6b15062a1c53f851d0fea2a142f88a7f0cb22a0c20391bc8feb) (q (ReplayFast.packedGroup 6 0x2dfe0328fee963714545bf4acf96360d345674b7f88ea153249acbad126a2e7c5f24b7d96fe17fc5be4bf5a3da294a5f3c21904263ac25d7c67b09360b243294b8197ea2ebc5f34b558d8633e45fd852318092bd677c8af4956f133c55b4945928a2d745b984cd170125164a284d3099e2d525facbbb17ea13346064baf89a6133c5d751d1867e0c4a493c339124d3b1685c8ec11d89473e02d812c96272c4c1a68ac4a39b0d1419f8ac0a37b04440898652a3630af48d7c1f9235d46a64d281f91809469e06c835f05e1468634092d71de1463650c834d145d2f7e5ef87191f07409c42547198e323e0a8c1c51f0aa11296332865919ca129483e4419888e1cdc20c88509267460c26984d71265460e5ce84df127d45fe1cc8868a15b121428690aca2e729e42878a92a2e3033c06683608bb3157c2ec516f852a0d828afc68f0d222fca1b2c34506c9456e535839714b542b68568824a2af3b6c35f4de98e621e8a5efcbdf0a1a143c5e24bdf97be14645e4474f9d1a1d3c6f447c38bb21f0c27b48d98cee194c2b5c56b11b107c602e81f0a2ab18c427a48cb902a204c3df9151119613d2111c55f0bca088a8a9ca470d122912419c6651065452e19b897ea28717cc225513f8bda1794508513b81e611ea1b6c27d06d927d62f685e513e92556902840712a90c1618287dca2631efc27a4df9813237e2896c2cd1d491f463e88548a23f17cc62451198abe176a68bc6991a2e3a92885c2fd0d154416335848c90d31a44434474f8e9e1f9a881c1db11cd440626683990e6935ce3ac855f1ae5281e0fc859693db133450349eb93d627b2875c65921d5358e348865b230e358a87ec4c5098e11a429f4b9f89b62e7a877c77925c53d5632b8f548bbb177434f50ed88ca268a874c4990ca54376203838d088542b68e084f4a10b0b9c1944c57a336315c195506f85563bca835c4cf1ba541a63ec88370d7930663478691183140fe3ec88370d8540d623284209fff1a443ec4ff5838a233a5d1c66917461cd25e1cbc30bde179c4fa4bc3978617a44f24ce1a35233844e04fe3890a200a7dbc01f00660f0a61ac65f186935562428d5493d33edc2f385e913d13ede5e885ef14012eb65d689349eb3133c26984d712613d06334866715e12eb626884d517592f9e5f384d917413be658284cd15b125164a28b6a9de3199c5554b5396a6299c54d84cd15092d4e5a98f5909b2296a5a9ca5f09a629f24a2c4d916a5250657684d315a924d64a28935099a2502777cbf706512c2e33286690cce2c2a6b7c6930d222a3a670c5ef14e93296195832d012e2fda635c095012e0cb25fbc2cb059a00d25e5c0911949233e148823a8f3f0df421046718ac217fc6358cf8887b3bbc35f438b916e0cb2161c693058507a634c80350596236a0efc37d0849009e38788cf004a101c0138a8f1532142c0ef843d004a009c53a81df154217ac4678a99151e10941c58017155e195c52986650a46142c34c848d03d242220efc6710bea00940138a751532233c547842506fa0e2c4d180d12346170c2c48a65047e077c5574671804a2a644678a8f0a16009c212840706d219c421ecaad0b7610f2338c025119e009c21283690066268c0718a990716119c8d180170cfa2a3c28586711ade2f2a39cc5eb1b89077e23a8523227644fc1f68ef8804f233c01280170be63bc40ef8a8f155a2a6455085570a161e7c4e0903f1fea009c39c479f8a1617b43448a6509b23d5455741df8be6233c00b83b903be40fc25a8027804e02643cf82372295233e3878017119e12447a088cf002e12443b085bb17ed233e4678017092214140af8025155a2a648208fb714ea2a842f586571eae33827dbc025002e29d4248850502be3d5c5578fb709b212d41da8a649f6f199432b91429d7717d45914df58a2e060a467c025002e12442828761119e106c20e80991d762a647db84411bea27045578aa1155a155c53285ed0a2e43726fac5f302e60ccc5938df504e93ede62980168ce31a640f44025804a005c33891a31de210941c4906e9de319842f98ef123ca0e247f14671802e124401286711e8343e48374ef18d8a2c8c7784671802e009424885050cc21b1434c85f30d660c843b0911918a60eec248866101323d047db867111b53ede2488bf7989e41ba5e9cbf70a1e142c5e94bf797ee14545e447398e7212d27b6c6790ada194a39cc3b90e713afe28b851117ed3a968cd832b053608ea012c02520d1373632b8dcc990b145c2888a88985f11d42a3479f8ca212543cf90ef065d233632b89e68feb195c34891728f3f19442498495119a0cc239cc3330be60df422091e504ee038c0708e870e7107a61628d1e83bf17cc0ef83b903d21aac22591e501c60344070879f0152007439c47e1a2b619fa393c491096a30e42bdc37d0083016c1e24025802e1244282815f0cc2101c01285f100823afc38787e114ee179c3fa8c2f06662c8c2da857b15522ac47ff8726985f29dc2f881e91386108404f80d1185e401c6424bcf8a2e2e02020c025002e010475d870f080e16d45ea869d0a3a145c7528bce8083010475fc025002e3aee1dc8c52984f19943338bda8083005c24885050e1e195c012815f00821fd2441c5b514a11fd62b88691080e209c41287290fe2220c0c287f50b6a027c4df91b51389) (ReplayFast.packedGroup 6 0xdac1b382a5066e0bec015932d85421862994c63d0d5e29a452e92d71fe2232c91e52f5861a046c97a8156a64f2a8c4b881db13854c964b48a9503b626ea97ac6350c760d74353855925e94ba632f804f03de07140f586af0d5a388c40582749e8f18d431d84c690871a9c2ac430d8d4e0c3442184d709ba3d1c2ac92e89e8f3d1c07d92ef03554ba63308a7c9e8f0c340a381431879210e08f92e8861b0c3432e890e861b197c31e86af0cba19844818f471212241c25484a3094e134c47f8911264a199428f8533120a16f448592d71fe2210c40a88cb0f7e23ec18684f4a64b1a9c2a8532187f20fec718531d814a09e298cd22f0f0545b68b6926ea62b11041e4531383260d42985c55d1ae94c260789258a6070d1459053018d4e4bee0d385390aa94bae35392eaa5ef009c28148698bca21a28adc65f0cc2456c53f4b218cd22c8297ac65d25e319845a949a98cbe19844d452ef8c6a18ec0ce84c4a5d714dc2a852e98cba198454252e58c6a18ec262819d02ad3d7631a863b1eb94b860d485588173085c05c526d808e49b2709c0f31c251f0e2f3840b0a1e1f0a503c66f140d4b7e0878686a1531a548b24389871213ec8f24c318a122ae42814b7798622dda5f3c6530b66477c5f34ead9d5a0fcc8544acd803e2b325f3c29f05da08225f1cbe7006922162368be28dbf0d3433488850dbe4b5a905c1a1241522160fc8884a5bb1a94351827110a5437e24882c502ea437a96dc48f25b319ec26352d58cc24b4e34b86b2a5a3148c42552cfa3da0df404e52cb891e2fe25d1c4cf174534be3328ce4860b1434242855f073a211c20583048fc334bc26987e0a593309402d84b4a58f0d3415e8312a58b043c0898504882f117c20b52c381d201e2960c29d0481498e33781f924c54af676d8de4a577196c28d87d8a57328940ed89ac91a3175446852b5807a01da959c20f04160bac8ef52af805e04a2955c02d07894aa60e5822aa54f167c3294753818e1d4a951c03900ed4a7e15e8314a3f306840bb4f25811e02347924e13850647e4709529d83960a64104434f809a04b200ac00f002a0d3a94dc48f098918e631c8d290b114a661be90348a8f118422a854685c3018c03282e0a52f0a8410745358a6a154294ac0ef1ea201e2949c44f08f54a3e28d811f096134ee32c8d3b0c461884680468d8d1a12c220fc465083d4a363288645098920ee3f7883aa513126c26352878a221f62942c05d23e5470e8e184f49ae719646b94e9781de03cc74b514788b2114c23091469cd309fc7344d5d8cda35744035283a2c230445eec5eb17b91c0e0308702a503477c106527d8b562c5293cc19506a149d62288e60a4e703ec2ac5271812e0a64072526f88ae0dcc1e9413d832a04f2936c36f07d612a41cf526b81de01e2934c6e900ed3316180815c910f285476d8ef8910b0af416e40dd8ce62274443867701ba03644488cc50a7e2214629526589b24be48ec4885871a220434483b5110a445c44648878ce6198c4448cc50a3e22749328886a4cf04bc0ab52658a26133c5d45263857a0ce416e52618ca2131a74fc4511d3d384e1418e128bb317942ec51198bca44626a2c5fb1a8937de2f28df6984717dc6114d3f81d634fa885c6750d8e442a92ed1a3013907ee03281fa8d830a3c36048438cb2210a92dc06324b53bd60318ef4a4b30fdc01f8076916302344584bd78cb22f5a92ac50f0da944c63588618a0ef059c8984b2196421a023dec511090a047c25687bd11b92f8e14b8cec973b14cc83b8b9d09b22f8a7f4cfad1daa05047f4525380a221ba224c09301321122928c09501321422927c4c72497469c2624be7970e2f9a922cbf92487194460f52418c86191408c48ad915a1c7290ad1f30a112d8690a8b610a322da2161c50d058548f619f8a3096b32d642ff8b5aa45b488c04e4fef8c9e190417a4913867e244a57ac37b170d25064a08af4971b3fbc5c65227934602728f8c56923e143a633d90e8a4432eb430c521f84ee09e415a8240a437066c62b52178a662ca290ac50d0a1e2d7a790cf211d35021e3c580870edd484e34a8a42a423189c8e3520f812a025c8cd51f18be247c28f9c09923e522be29f88af2417068c19551fb8d2e47ea904c33f0629214e3c5809d10a61dc2903c5130a99480e0a88308a3ff032406a82b8a3fb0ce451651fb970e383624b8e0ca3ef109c28351f586d2108242ac0e310a9087e155821e90ab034415c408790aa021c12387868e9300bc3a451f386fa00d28f8c01f006646027e9cf8b1fa647be0a08ea29fbb0a6c120485390a63f72116c5d5045947b6914809ca3c70e2420f4ad58c9a16224a0c94109b22b528eecca9183e475e14f820aa39b0a8c30651a788d20f92832c2fb06013fbe5a8833916213be619f83669d8b10742214ad595a62b542678ad89d83264c4cf84cd1349370e33d8c56981b19e45c38652959f473456747998baa1e625cdcb9b1d4e3b048434b7396e60cfc59b4c05834613225fdc0cf019a0d7a17cc03d042a0be25f3c67b20c9276e4ee84cf13b5279e32b8b0b13cd2e1e1638b86940701ac06d91a693ef278450184cd13ed2eb606780d10c192e7e32b8dc297372f9c7624b87859200d25a5c2a1041524c6498892f09ba2e6a498c4d7099e24c235ec6bd0d8619ac5a5833f170d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x366131825b1af2366c14489971b120fc42288799011e024c397865d056e0ad46c3803f06de360c6c6846f00d603646bb859126a61bea237c46f08ca33b26c1c42b19ce1754410c7a30e62104a237cd971042360c67a9219004e11ba410c0610cba065c3c986e31041265e1318d908f33098c0788d908e5f0ad439780e91a824c1c643472f8cbe19742fa87990e5e0f9c30985c91b96098c6c38d9126b2265a6e5cd2b1b220fec6ca4d2b87ce090c12b93571c62112c6e58e3907e20a2471493550b5643e43778dad1c5a1d040de822c8e5f1e646958d411abe095c6c2865f0cba1984121805d079210a4643872f1a8d4c5602d812ea5cb0df498a4d2b84c635023ccc2b504861e62691c053025d339e215929287ab43e41ea8e4a904301dc09f90b48f3300fc32e8d411ad24c1c1fb8c87045e1bcc95880770e5f04fc9a843d586e210cc3cc434b8cbe1974743882106960c240a78d41104219741a58309029e0f5497286610cbe1cbc00e8031078e208432e834b0612053c1f3830105a204fc1ea810319cd1cbe1ea865d06960c041688821061204fc0a7810f25ca1cbc6918d2b1a06237c8c886e926424ad2972c0f11ad1348e32e834b06020b44184813f1042053c1ea81030e5e0fe4673d2b50dc6491c09c8ce68e5f19741a5830105a20c2409f8821021e0f5469c92e51a1e1cbc95a434b90421984095882107aa0adc32f8e871afe00f41a5802300522c9c691806f02b9348e2268d23027e06c47078541163a382a691c66102550d2e4108661069604fc095434b81c220840878d230cbe3a1c6bf83d500de008c014802f0cc20ad41a58cf502ba04aa1a5ccfb0c6a18f417a8dfd0412369c10a81b90695208632e936906122084707536d8b7a082a9b4c13f10420f54037865f1d0e040c6ca803d1ebe0b440ad8d0f018604d48c886e925ca01dc0788e56a5cb0f54018801d0cbe19841f383c71c6a3fde1fb8e5681870b4406180b703263fdc71082e71b793d7e32e8f5e90430f540378023005218d431d824b19924b944108b26999319741848cc8963b03c458e4c73849633221eac01d07aa13c47a343d598d20adc00e936926d600c4017865f0c6a18f433082b518860f549b783c687ab4db462182b7056a317400e936926d600bc31a863d0c2631cc22a83d526df16f410582f7187b053c636824b18750f5600e936926d630f4168813f0206197c32e85c90b164dbc630836f07aa1e348c88138a6df008c01486350c7a16ac17d83e319e94db600e80310cbe19841f383c718ba0fd4636536b8cba0c0462a5369a4724d729b3d31108f535962188d64a6cb197c357866104ee361421f53639a5a34a413b535f8612307a9aec65d061231526c2c033004236129acc05713514d5e32f866107820174223837d078d4d562258c9d1c5243e42e984311c594d4e09f81ab26a30c246a84ef599263bd49a7c01307a54d36197819f06514d2e0d38552922b069c2aa49139226245255dc33f068a2aea9a4c53f23ee03929a3c11502ed4d1657b8b3906722dd29a0c0fd267f0144042533981fa0222870c48f21c14cde04c8097012a0cc432885089a6f34dc7c548d38a36234a95ed2bd14294cc61da86cea3ef1a5c06b80d3013202548fb532f8126025c35486ab04ed4ca6143925a9c3b196470e531b867e27f297ac51712fd4bbe93d926ea3f30b14907515b812e0254162832ea2af025c04a8333065941de6278446989317d46244de38d22179c28e87d89667145c28d8b329a4f00c424e850923f2140a67fc51716d52cee2888517167533ce1998cef046e3bba677c03502ea3292671c27701f202aa63fc33f22ae3be262cc5170fb130de1ce8df6978b4c6c2e944a7894e2a124cbc3f11b1120862628469098d1c160cd8c1e894f0e7453b430da39a1862125cf5d061a046c31a863b20ee092c1ae815a8497129c97a824b25de3802125d2f5061a054c83b813f0c6a1a9c356863b25de131c26283dd07fa092c30c8c3d18ba0414254812310421c1462c924726252086634851f0cba198435683370546204461b844b086e2f147f88bc6849741dc31d8635098e0f7c35386ad0c320ff426292f525de456c186813f00764bc403b86e30e82491c6f1932905a2092c17382a31022232c356844b0cc2342c6778d0318fe085c2548437132d092e97a830d027e18d431e86af05f60a84696820b1a222044194802f036e05dc410931319e633ac63f8ce3049620ba410ccff1042349a994c65d0601378e186813f19ee041498981391bc60b4440252f181e203bc6f750658c6a18f432e8cf51c4e41928adc3e720ef197425392f09197041409c44a7a5ea0c340d4811b0cba129c180815b0c6a1ab431d84c70802388c04280511c06112c254915a894f4bd41868f5d0352069c31a863b098a14cc31a863b098a147c31e86af0cba19849948a4914aa295c52584a3094e4b5c465881520ee28ba994c65d0c6a18ec26284c708d2197c3309329150a2a8c55884a9265e0d9c3bc87df1bee2ab2997c6350c7a1abc32e8337067e0bec9978a40a65318d431d84c50a3e131c234863d0d5e198499484a9150e3fc419f8337146a0bec997d27106514ca632f8661265229fc543866519ca2a0a994c6350c76131428f84c708d2128c25384d326520f7c8d0881f0efe18d431e86a70d5a) (q (ReplayFast.packedGroup 6 0x162c6968d111e160a7c58b8d12991f0fc422f83d68eeb0a243ba438988ca0e22645d29d190f0b9c7874c7387fe4cfa62ac08f1ff530f61098f071e322e365b68e671e1e12247824b6d81e60a3410b8b5587e2105a5a0c4ff23452cd67808cd527512b965728b179e222c4e0c98f0095cb11948e64ac984323c1a55bcf1b07de3c620f0c1bb048a07824cbc5a11b1d24d61fe88d687db0fb477283f122710fb61f483ed1ded08be348822e926324d44988f5909be136449e493b8d7e19945aa48f391e624b62f7893a924f17ac478491396da0cfc59a482f897a12fc8ef47998e66249c49647339226248a397d05f1d3605147e64707959e2e32380cacf0e020cfc55d8345156d1c0658984cf15920d3458b46ef828a051c7b345d79b22361c21b8c8a87ab125c262434f86664d321a5c45316390cbe5c38c1e84db23b408f89b6845f1a4c34a8b40826b04d47dd84331e3104d621b842b1e2d03660788ae519cd005e00b80d926ba310c61e801718aa036606c865d026a0c240a98cbb02c7092c6b641359c1e31cc06cc34b0cc20adc136834f029a3542061c04d025d01be01083e4802f030c32e81630612005c037834b0cc2348c0ab40c38cba058c18082d1061204fc00b825b012603641a586350c7a0adc15a8243029e04d40d3822f07aa0cbc90c82fb1c4e11341258d0f0186388472b810501e2376429ac08f26510f5635383d4845f1a9c6618cb5045e32dc1eac1790a6a3d74832422f83760b4446f870b0e224a2c114882f07a904d60b1865d0612053c18082d1002e096c06c82b7048604d466f8cc3196a06ec11743d5999e0b9c2eb8cc0845f3804803818b033632dc6828ccf0e164a2c417413582c61974184830105a204fc00b825b01b20adc121824b1bb2343c0dd8105018604d4385928b1c02401c0cd8d39105e38820b1c017012603641a58661056a35446918163199233ec0d7822f0a82050401e86a71c16383c2a88b1d19da11440368e04845f15040a0803d089a382c58e8e0e82c719841a580171a4601bc0ad4017802e32640b18c79049632aa0b1c65d263e321a00bc6ef01e2058c06c803d0e0201dc37286f10696090c6a3822f085210c438382b70e02058c12186ef01e2036401e80770dca1bc41178d470bea1abc0eb82770696197433083d5002e04bc98f805b1abd005e380816304861bbc0788d47086210a406c803d00ee1b94378822f0696198431d8cd3002e335a1eac4290cc218ec0c083d51aca005c6af43d587aa092c69c43d5812e33f40cc900707aa05e2383c6610c76380c703801786fa005a380c65d027e0c24330812b132d1bbe32e86ef027e0c2470546ef82c60d2c33082430e0204bc010805b194e03a46a384290ddd1c0666d85f50d5e03640eb827706960adc04b8ca7030235a469a8cfd033205e48038e0b07ab18d431e86a70cba0c0417d85351c4d058e06c865f0cba090c1f386130b92162c0b18e5d07aa36e42d58e3f07e6395a1eac2151cbe1ccc3968d0882c7197432f83e70b92184c06c80f107f60fc40b183d50e0204fc1848e0e8e03197432f85c926c236f42d58e4287ab0fec1fb83e70cbe198412186e50de2174c21483c11c69058e2c587991962327c09f85ab191e08549b087071cbd036632f865d0bea03640b183d50e020f9c1fb86131a561722380c3d501e203640b182571b0a197c6b5872f056a35e43cc813f1946360c64e92590dda1e9c23d844d08a61144656870119d9360e06c816304ae36141ea8d790f32328c09f80f10cbe198402e81ef0386323c3098cb108aa2ad423d8c9f0f4a164493d92b11d2a203a651c65f0cc210a4651805d0791328e214813f01e23274215925919461b8c309922f196243e422a8137193d35e61ea80d902c6095c6c2834b0cc218ec2fa82431b06112c6bc8431086e005c7164d7981e219743308d791a8d360e078865f0cba198402e83c90852351c09f8309239e265a1eac0d902c6095c6c2834b0cbe19842fa82431b060f549b2805d07ce0f242148ca70df703a46a343d58df6058c12b80d90cbe19742fa83e70b92184c2c58d2b194e37542258e5d07da0a241ea8e3e8df70364653834b02c6360c12180e90df6351a6c1c65d0cc235e609f83091966265e66481471c1d1bee06c86fb194d1e6632e830919311bee21480d902c6095c6c2834b0ddf1bbc72584331c611bbe330863b002f108481a842501c2005c0bb850482c7364406c8c8b0072058c07486fb027e01dc37687a70486351c214872f0cbe198415b8431086e36346c3837d0dde0f246c4805b08a232fc23f81810a82401c68c46fb8cba42d2377c3fd02c6036464580e90cbe198412183c10c2610a46cd85d308aa4d9a0b1c0d9191603a404585f50d5e09dc030865f0cba198415b824307ce17243098d911b360fdc1f884551b0e362438083c10b5610a42238d770ba6118c14686ef1332062c3c940d984c6265c06c816307ce0fdc9ac8d8682c703644cb879904c6096c0b180a700ae361c3098d791b3643e422a8d8d08df0dc46c1416381b201b44cb879904c6096c6bc808f0e5e018432f8661056e0ad42fa80ab0852184c55a8d9b08861154144846302c6062c40840d98c26265c1318d8907e211443cc825b1af20adc6cd80d908de36342ea83730e8610a4410847a88df015c32f866125c9) (ReplayFast.packedGroup 6 0x40c66a92ad19264644001926882730c9c78540bb9e0202fc081844d08d2118c78e8f171e3206540488981192601c466440079e0202fc0818007089a11a42318f1d1e2e3c640ca80911302495a003cf19006202ec1f2858b017e260478d80711cce2e9409c8cd507f63c343889191031608a43748f0900ee001c1004ba59e3602fc09c87112322335411483fb0dd2238c6568f0881772eac8c886e900e2399c05d8f0903163c3478c8cd511c723ac92c927d1e25062e01788e305262e9205dc0711cce2eac8c886e90e2208a41f380bf195a062c78680bb11c5062e1fe8cd503163c62656c21708be001c0fe4bab9e0a078473381399e02040c66a813891c73c0403180bf02062eac14a82911e223c2c0c9808f11c60a3c93f4c91a41a38ba5d5c0230052003c66780e4974b2adc78f85af0415206623484631e3a13bc78b471f817e040c017925705a2083238ec2a10b5e084416884ea8b6310041f245ad87ce20d220bcc99082e399a18dc4651e2d0a3e4c08f18849b16b42d88652845731e463e8677254d02fe05f827b005e082405f822b1e3e0a3c126422b817e09ec017822a8183398c45b8330817f09ec0118029005e003c784827f050a3c3478580bf164e08ea05fcf09050a3c2c13d802f04820a3478f84671e2e11ac78a837308da3c740118f19050a3c2c13f8f0d05163c4406080bf020600c400e802906162fdc193831b1e0613bc699871d0e3e0c442088f1310323c1c0dc86d1007a1204733482187ce151422987a719390d2e2a2834a87af01842a2845313021e4c3d0882d07ae10a48b484e505e50f7663e8c79105e3c7478d8f1f03963c2c144808f08aa2604019801f07ba0f9493e84011e26399c0308f0119aa065491a92588db3115478b813507ae17541b8882087bb3c7c7858289011e2604068846307ba3c5c2ea8529010a399a294c54508aa01841fd8bab05c62ee45d2847f0a521b6263dc5d51e152ade22a8f188e771154147927e8a5b0194785808f0dc62c5c3c9445f842e49aa1ebc9811e2e04d4227847883c73c240dc8f1503c61cec999845f0b222adc1eb44238e5a0fc44c0845f00ce0a24047842305b646449998c7b0a5a16447848e8b05a23c049a7813c8a5b023c144845f00ce26042964c7b80ce260416d9333195931de696820b1e1606dc116c2890459261e1fd8f1a83174964789400f9e32003c2298f1d033a3c12007cf051e3226040078f09031607840cc819b1cce3c047818c9b1e22023414582d719aa496a4c0c0f111bd04de1f48136929b0b5c64848eb81de237e78281e11ccd1b062298f18801f01c4007424d990e3c420e6c5ab0415003e7808e6719aa3c140cd8f11033a3c740cc8f0301be003c10582091a72162c1688f1f11be1c443e686c0801f3c140cd8f1103323c0c0078c7718f607340e181cb1e0e3c2c198830f11d6069c4c389810a2e062439587290d3e1df4126894d217a09ba007c0711cce33540074cc999aa399a645c45f1e3d01c60f08f04801f062c06f8e67001e34441058d2d041e335c78582d11e3e023c1448f011e323c1466480f10332326c92d400f9e02169478f85ab1e2a117c733800f1e1e16ec180400f9e2a3c7c2c5818b05a204ec389933307ae0f64038800f0026496c147828919163c4269cc0df0455335e783821919ad34d60078f0b07b2162c6964d2ba53a023c7854d0985a20822682cccf1e19322e6458f0a995b162c9c942af8f4e1c4a0f0ccad1e2a0abc78f81e119ad33ee2288f1883c307847804cad880232b266bc6131e1932b607d8cac987b0a8c46b846b005a0392300cf1f08aa03cc2c5827b1e02018c0c98c091e120a647858d130f9a181430485d50d763c5c78e8601234530260c9806305ae1b2c93f9257257e004410046cb801600343654b9d81e609ec14f829b1e123c2c5c68c3d1e0e3fe48ce86b68c030f843008f01206a162c27f8f03173a3c3478d808f04f610a46048f18973b09ec14982951e123c440de82d7173930260c6806301e6414423e84db11612e76100920d09d5180678f845f08c2116c78a8f1d1e2e3c6c1ef91a3184a14cc2dd8b810c022e745f8cbb7181213345f8495184322542158c27d048a0ac2667c0ff1e09332663e8c7908a2114c78a882f1e39272613e824513924bca661cf0f243a3c1a65dc4010b5631bc1f24c8380d203f40724287811e0a1c93f497792ee320a65bc6131e3d329e13d827d04fe0a0c7858f0925523c7a64fc27f01e611b42338f1d1e2e02442288067109b3264937927b24fe1cb60ca8f0089133c3410c80f3050634b415882451e150e1607d8cbd1cce326410c803d1961078664f8f0904fe03ec03383851e363c4c1b78f0f091245e478380370372084c78c845101e649d442687890f1e3c0c396822903fa0b4416b8f1103c222ec7854c9f855e3c7c15085a50416007c64f42af9e020abc7868ca7196d0abe65384811e26117c78d8e610f1e08a407d82af011248e4783801f19760a4c9b64cbb9e120a342c881b904020b5c788819b25f932de07d923901f62124789845f0042022478d83e71cc23c6493d80f30f4a11ec23f8429026a151481a8f1c996303c403c4cad8112329e0a98f0e99471eec2714c9fa2f23c3a64ec0f308fd32661f78f1a8d6f091435b47ff971a3c2407987ff24f61f3422f8067191e))) (q (ReplayFast.packedGroup 6 0x8a41ec43119e32260478680b700da04d40078f0b011e0a147fc92bf04520c6c18880e5089a11a478e83d99c763c02188cf0b0132218c1888f1686373c2c047898100e2399c0308297052a3c7c7888b170e750c462d18f1f0baa2192116cf191e1a02dc03680711cce003c4cc8c6308c63c4c78b80d9807e0fdc06c40b786223c5409a80711cce003c78c898107e211441ec8f17270649ec3d280b71e16025c7138f090c2611ec78f8cdd051a0c6c63182151e0d02de1ec8f171e2a01c47338f1907e20c44007822d1e120a4c01580b71c4e16f44688f1e845b04d40388e6727061e2494581bd050a04343098f1f162e08b414a934287b30c4400780991c4e3c2478a80711cce184c78f8f19051a0c6c10a8f070c2a185c63e8c7905223c2c2118f1d0d6609840f58a0d0b0e112c81a429185223b2218dc0711cce26045aa43119e2a215430a8243026a11340388e6718fa31e43098f1f1e32185c359825904c23c2c78381bb08461dd478e85d5063505a61f88cb0826b3c643098f1f02d23c242c88f150b1604d46278f1708b601b40388e67001e2604188829113320ae423482571e3a3c1c10a803d1e360f5e1fd85450d9a32c2188c9810c263c7c0b48f090b223c542c58135189e3c5c048828d00e2399c78585d503663c4c1bd91a71e3a14a478d41b388b60fdc237413587ce05a478486131e3e0a341fe8f191e260c44007806d13323c2c0388e67007e3c644c081691e12115409a809901ca0a5466a852d00ed04d678c8455130201c4733800f1e2e04d436c83710baa15042098f050f2e06cc958813f24b10c4623484631e3a3c5c04881b787fa3c4c78d83e700e2399c39683d682d33c642c58d2d1e16003c3098f1f0512023c149802b07b23c540388e671a523c1c01e820b036e113403080031302108c78e84650c2a3c5c1b9885504864d8c63b83330e8a1d2c94581770da20c449958f0302d210521ecc29303c23c62147d1df041501be0428c6f00dd0a1e22883e911c9078e78a8f09050e3c1c64f81e31e3d0a1e13f8067130211345c68f1f08ce11b478b8f1d01222132115cf1f08ce3c5c2368f1d19320dcc0488067130211340e58f0b04fa1cb491541e183c211ac100c3dd03990786667800f005504ee007846902760a4c667802a827711a463e8c791e1a20bc7808cd511c61b8c923820d04160b4414f813b03263c420c5c21711d64ac466a807c822b3c4c01f83fb042e036478b86ed0f4e1b8c92383fb042e000c2318c4f162a3c4c4108f1d1e02335408a92ad0d0e326a08ac0c5031a16c478140bf9e02064c59a40bb9e360fcc90e8f111e0233540c98ef4816f0a842d2802a802b0dec49a4007905e082a001c0031e2a33ec78c8f05031602ec08a8f1f016e005478e828f000e3c240018f151e02018c05f8023005207844428c991cce3c3456582010f1e4ccc11486ed195a04cc03e420180063c540038f09193200a401181151e3e005478e88851e1a062c0f08e671cd2162c78080bf00c602ec14780b7159649bc5728f168317045478f80071e12005478e802300523c140f088851cce085c78641159e0a062c05d80151e3a008c08a8f0d1e32001c78480bf00063c542c8802903c233b464c8e6708ca215468682151e2e1e3c78387cd04ae31ec302418b9e32000c78a80071e120a3c05f8f0503c2105a08ac0031e2a001c7848f0503c2399c5b68f188177001c78480031e2a3c0405f828f01763c7c2c88c091e220a547868b9d1e3102ee0038f091e0202fc08182a3053a3c44785819305ae163a003c0bb000e3c0c08b8115045502ee05d82931e1a23ac780829f1e22064c14c8f0b011e1c7a05dc0071e06045c018801d004600a40178c7d18f20824105859f1819005601780151e1202ec14f8d09002a3c2405d8f01032a001c78180bf02060a3c92b808f1e160c9c811413d8b16082a05dcf1100063c540818f01017604f4389933324be0054784819500c602fc1479257050e34d205dc0151e120b44001851f000e3c0c08b802f203a083200acf0101760b5c00a8f108177000c78a80bb1e3e16447808195017e040c14786cb24ad005600a8f0d00063c5405d8f1f0b22062c00782d106c1062e780810305220a547858f1105ae324409e40bb802a3c347808195017e040c0078297051e02dc649813f25fa3c1205bc0071e0600c4017808f01223c2c05d8f16802b237c4758f01032a000c78a80071e0602fc018802f042e00542c88f1f016e023c0488f0b1e2e0a7405dc467048205d48f240b79e0202fc0ca810319aa324a00ac8ab002a0f62003c15f24824a24001c0711cce000c2c5800705a23c0405f8031004600a463e8c7903163c2416b8f11017602dc0ca818d02663c747828f0308d2045408b88bb19ea3c2c78681bd042e07fc91d86e30b5a01f205dcf01000e062c78482d71e2201c473380bb0006162c16880bf001e0d8414a829b1e1a3c2c475821718a9062e2d580028177000c2d18ab71e3d000e78c803101760f941f38f011302062c78e82011cce335400180c5031a3c0c1fe8f1324b21bb43d3847b085238cc09a45b1807e260406c847b1e2e10a47194003806208047338cd513023c0408192ad0006464422a86e91e3e496449a8f12840300c405d85b083172604780819508a6237c001c03101760f941f38f01017e) (q (ReplayFast.packedGroup 6 0x3c4a0dbc05d06f600d425f9184836702dc7828cbd00e2261c7334135816e3c1465e80e700e2399c4c3807c817b04347868f0100e22dfc73340bb9e0202dc07380711cce023c04680bd1e163c0c0da9200802302dc0388e67042e3412005c0b71a0a002c0388e670022086410b81b31e0e070c7844011816e039c0388e6700c23c047888193017649fc95f925f026a3c2416b81b7002238aa0c5c1c3016e033c104413580163c04788819300e2399c03080b701ce02ec3c986e303163c4c0678f051d6a04d478340bb80163c4478080b7019e032c001808f012200347858f1701763c1c0e292851e2606cc0c586e3247606dc75a8f08836f0b5c0fe41b3816e033c0388e67042e0824784418b816e01c47338169036d02ee0058f011e2201c4733821901763c2416b885c817734ac005cf1101763c240c581b31e26000c0478f0b0396024478b80b701964a14783800b05a23c04038810d1e1a040409a86e3248e38aa09ac0b701a204d20d9c0b71a0a062c0468f0301223c5c0478f0b016e06cc0dbccbd1e0906ce0db922f039602dc0678d2d039a06ca0dbc0711cce0fdc05b80d118fa31e43d08d2d1e1e167c33c82e50ca644ec280842923c5062e7808193016e039c06780711cce01843c9927f0dc649ec78c810d03163c34789816904323c1c7268d1103673c542c5828683173c040c980711cce018405b80e70f261b8c06880cb0192000c63e8c79021a3c340808f0f05ca0bac08a8f07026b0e1493e8f14822b070c4bb410d999e02da05dc0b71e0207d478880e70006003c33d858d05f63c0c1628176816f043478a8135016e11a43968f1c816f3c640868f1500da01c473380b701763c2410b88eb001e062c7888ca11e1604542c58ff924761b8c78d8cd51321045678c810d1e2a01c473380b701763c2410b88eb1e3633541fd807d162a04520c5cb13026b3c6409a810d1e2a01b405b80bb1e1209fc0388e67042e23ac00781b31e16062c789803f07ee05a438186e30122003491d8f1703fa118c650831a831706cc78580971e3204d40868f1500da02dc05d8f0904fe01c473388eb00c2003c1bd818b24fe024478b846319420394788829d0c02043478a80911e2e118c58a418b83663c2c04b8f19021a3c5403680b7001e062c0db83e519420394788829d0c0106de95f80711cce018405b88eb026a02ec784827f021a3c542318f1701224cac919821701c606cc785800f036e3c441b08c3305a20c2c19381fd1e06004440c816c836f02dc05d8f0904fe23ac0388e6700c204d40868f1508c63c5c04882db0f9e11a478e8f1908d63c7c35d852f1e3506ce78c8135021a3c5405b80bb1e1209fc0388e67042e23ac030800f011e06f462a8d1324fe162c99e87cd256205a4789837b0316313c72883e51e2e3c7c07185d51c2608c4303833f13163c420c5c0711cce02dc05d8f0907ce062a0b4c03f07ee32c209acf190d823c7405b80bb1e1209fc47580711cce085c05f8f11021a3c540368455089e3c7c78b809904e504ce0998f00821b3c641e680b701763c2413f80711cce085c475800f16da078c1f884511e3e04347858097053a03947808169108204d20b4c19303663c42086c0bb1e1201c473380b7042e2db478f83cd03c6043478881691e0206ce151800f18fa31e40c68f03012a0394308860f063a1aca0b4c0bb1e12023c22880711cce0fc405b827f042e23ac09ac0611595043605d8f09011e11440388e6707e202dc13f821711d601845898aca817701c473380b711d6043413d82a11e3e0a647858f19026a3c541f881e11e0e115404780bb1e1d04d609a8f19021a0a6478582a11e3e038c05b88eb00e2399c93e85ab1e26313c0d98f16826b04341508f1f016e3c6414c8f0b011e0a7c788827b01aa23ac0388e6707ce0784783816907ce115447580711cce04d40e1806b00e2399c0018037007e00d478983a703dd05a605b810d04f60a647858f19011e06dc78a816903d906de0388e670b5606dc09d8f1c83db01c41e6840483c300f410c80790dd61d5c158416980e2399c10c8f070386323209acb130e05043678c80b700e2399c0078c7d18f204d478a845103c2162c2d285a90b3e3c7c141820102d208647838f0f0ffe487475a86091e220b9478086bb0ca6064c78e810d1e2e119427d8df882d323ac0388e6702d200dc004803f007a203c7898f070f1e161c0e18757131a07b2100c0711cce1b8c9178c8e83c304d478a80b7054a01c4733800f1a223c1c01e821902d21bac3ab8489041608ac01541358b5608042d5800f08d600aa05bcf0d016e3c6409a8f09052616ac0f041359e323c3405b806d001e0a4409a8455089e3c7c78b82970132039209acf0d196e3c3409a82291e160a1478c898100e2399c0308311011e49fc95f8e2f052202dc036800f045a3c5c04c80e5052a0c6e78882d71e0108b6786813504523c2c1428f19130201c47338061045a0c4614882291e1606f478680b700da04d400780c5162e0a5407286130572026478f82431e2e17543ba429184523c2c14280711cce3c644c08f0d016e04d4030844d08d2118c2358f1d1e2e3c7c396822d8baa023c6dd422980e2399c11482151e0e0a4478642299e32260478680b700da04d40078311133208b4226846908c611ac7838f1d1e2e3c7c0488e5f051a) (ReplayFast.packedGroup 6 0x1fbc3bf87d3057e0b042bc8a070b320dac1b3854703ba0f4415482ad0686489238fd2811a42435236cc48f184a4a040a790488b5f164454c86730b5e35bc547850b0b8e17042dd8a6515422a9c2668a83091e181c53a84b50752493a2d7c5c70b222a6453284cd1506314c24b86730b8216ec2378e250b5d1b3636c85910d9a2a621eec51f155e19941ee46d1824e0edc25c43dd955e1b4455383dd155a19cc2e08aa112de1c7c19b886714a60cfc51f82c50dc227040fec33303fa0ca2370ce8d0dc24b8a38fcaaf0da22a9c1ee8aad0b822a842ae896f0b8e19cc36291c7106e20e441e87df0ebe1fb43eb8e8d13821c7c396890d0846294c51481f9235e46c42cc82bb147e0f3473184fd098d1cb653285910e5a2a6238fc5c714ca164454c871f121a1cb626d91da8e3f1b1432e84231d760d6a1eec3dd14ca170c550871192de2a9c5578a5325ae3fc440a833721120cfc3ef8a3f1d1a0b144e083330e070ca469688f687bb2a9c2c88a9907ba2a0c289926487bb164454c84d9154e476440e87d707ba29d41f3867d026a172236cc5910a2e2a62368c591153216f42dd8a65155a145c26c86cda5f22dea365c20503a91b0611b919a89830f7c33b848f09811aee32b907c8c6f17ec59146298aba281a30ac65f1f25183e2e085bb1542181c55346098b822a82303c6590aba17ac8c38df08c0b015c71b4601a1f213222c8c6c90b221542104c661041116c634c8697018e18dc51f8167151d16b69868ef88b231b242c885ad155a2abc96b8aad0a3e204c40f91510efe212c2fe8619054a0dac52945ad8a6e19cc2dd85ad1506123c36785af962a131a2d6c5c1154216ec553896f0b8e29945578533151e14e429b85910a3e1b2444b889b090a14341cc85ad0bfa16c448684d509561ebc3f18ddb0b5d16c628f8aaf0b8e29944b785bb154e17045508533151e121428685ad0bfa14e429b85910d92225c44d910b1452294c83785afa13e27022d6c3990aba19ac63284ab09aa24348858a2914a6281c41d8a148b232abc7ab85f1154219642fa85f314ea1ac42f1851f0a662a3c2878a530fb220dc50a8a2912fe19ec19b833f147e0b1419488b705f504e609c913c8b1f40b457441778ca20b141638177242916360b38bfe8a5f19dc263452d8ac217fc2cb4255813e14743a682548a5317bc62c4501892214cc7f382e289f71154828448985ea0bdc14f828e88f7059c19c88dd161e4a7a238c55d231d11be2478c25096a016c1e2837b098d11ae3f68a06889b13745bd442385fa34f220bc1eb03de17d499a4415a10e427416b8fd487bb145461743d98bca45fa1d3c5a5252d0e168ea88370eca1efc8aa831486c3033c238431d80b60ba218dca81023e242a057c0f7015d0c4622c8cb885db066c8f481b085d7032406981b085cf1b5431485728227044c868429997fa237214bc10f033205e2148c0f7050f014c0554231835e417a116c5230fa108ae027886e845317cc104c6c90d6508062f28d7283fb34b417d41fb86722c820f6c2c520d9078e314915c83c312641f084c6836f1aac97d41b580b2013c0ad41b38cca2a4a0c5c03110bd051e08f8a7a827b02642328ce882773fa409d8f69028e3a1209dc145028639da09cc3ed07ee3baa09ac48f21b504ce1d784ba822b17e42c4410d983a20ca065c51b0a2e2f92062c6a9088502fe34980bd8cb642b205dc453032e1e4a05bc0551c6d01c61518cf0802311040ef400f821e05e2006c7330f320d141a68924801717ec225400582ae0bfa001cf05000602dc07f8ca71e19000e05b80e700e2399c001800d000a004465e845308aa002c78e8f1f1e1202fc4028f10800b003c78680711cce085c0028f08802301c40078101016d00160078f0d000601c473380051591003e0018ab7196d003605b8ccf00060b440068f09018a3c0405b80e700e2399c786821719aa4802006cf19001733ec78a80711cce114c22a8f1d1e3e16bc09d4005838602dc067820b1c9a16946458f148007002c0068f090006321c05b80711cce479c78382191a09000e0068f090016000c09f8f0f05ce0bfa001cf05000a04d437587570dc648bc780818d1e06002c0068f09021a3c34001800f05da0bbc0088f1501763c1c09c80b701ce0ac205dc0b7197a033c06580c9000631f463c81c3022a3c4c09e8286802302dc65e8f01032a3c740388e6718fa31e409d84bd0499003e05b8005026a1b8c3a08f01031a3c0c005800d1e12043478680cf0006003c67e8f0b198606ec4e440058016003478480111e0202dc07380711cce018491b8005007a496c78382d103150046001808f011a06ca006c0711cce003c05e8f07037202dc07380cf001600440da86e3247607f4168800d0e82043478689c91e1607fc78080bb117607ec0c68f02801b02f478381b9002206d4371923b03fa002c05b80e700e2399c0308133001a1e4a0dac0bd1e0e01c4733803d002202dc0738cd500e902f60388e6719aa02f20d9cf03027333f4785400d811e02340068f0b1e0606d40fe40bd821a3c34008800b1e0202dc06780711cce003c05d80bd031a06547818f1d1e0a32f409a86e30dda48ec3d381b31e2a2db478f880505a20d7c4708138836702dc7808f05197a065478e818d1e06004406580c900e2399c0018c7d18f212f40d981b70b62)))) (q (q (ReplayFast.packedGroup 6 0x2a748ed84cf18722a1a472c09b054a09ba470c2d915620ccc1ea8ab90a3e057c16c800d11c1238e19f868f104a123495286272411238661c868f1f1a032c3ec8825106e4a9452088df94aa0cfc44bd2112411214e619826e8c3f1abc35288968b8b0ce494f45bf8a2e3d5216cc2d90b4719cc238c4970a66131216cc3330b46214c00682d9166628cc5218a3514721a3c46885c714610b6642990410d2a11c42e382d925761de477c8a7914d2234454e42d98d2a2a1c19f8ef912fe1de43bb861b0c3e1d948a891c705b24822238ca47149a292432d87590fc6234452285c50b7e293c2388a5091a34aec3e98475099a1532429c673092e1b3c612885310c630c4237846307be2c5242ed15119f1168e19985a28e23193c24445a38b76171c71287970ce6125c1f284c68987146c67f400d8b46171c2d185bd0b462174261853d0a7614cc28f800d0cf6125c92888d10bca1c42468c5c30a3e1aac35888d10bfa18647938b2691a33e0c55248c38cd631fa42ec5a30b863f5a2d1c4c30a660ccc006867b092e1aac35887ff098e230c6a58c4f0b46217430c48c38a7a14ec33d84970d5e1a949a38359106922be33d90f9098d22ae5b785ff16e1217e0ee8a4114aa2ac4554866b0bfe31fa426c6af0d4a093417d45ad92262fb2261ce4100191186230834282e316b45bd410d970a17945c5400d801a0ccc0b8885f021a28bc3558eab0b82170c5218b5321b22902086c85f02e20ccc1ad800d0d56043452b834d1d5617042e18301128a4442086c85f067205c441088ab021a29bc299884c821b22bc0b885c110be003424b86ab1d56170c2618a9b16a60432457c727153922ae0b885c110be0ce400688ab156240dc54348ab90be05c441f884c91370aa450a485f82e20ccc006885f0a82286450b8a2d1df21dec40b85c10b8628ac4a08b7a90bf1aac7558a22900f170c4a0417182e2226451247278a661c3a0b8cfcf0e4e05c40ee85e5100e20fe28f92bc900f0ccc5948a3b098719b4199815f0f2e125c35586b1069a20343b6883f100e1afc28f85fd0a06130c264861907fa099c225472783ba179455242d98a3e44ba0b8c821113229c2006c49706661c9c344800d184a218c61885bb189d0036612817105b21aac35286af06661c9c3448797001a037433d849710be16440888897849a0bda42fc85f001905c6393868902e2172216cc6ab0d4a1abc19987270d121e5c006830901bb125c61280dd25b630c41a88c4e801b0c04199835b02e2003409f889b05b100363938333104205c4432835b092e090c0068c25096a110444b889b8fa222662f281dc912f44448878f4920aa0534766889587f61bea006c33306b6003416ccc2520aa06bc16c921690cf029c0944865892e30c4612485d892e494429d853d164d1c9e199882102e2125c25a8c3918621c9c1fe885f10c629dc42e8a4690c719cc263485f892e4b6242eca79143a28cc19f8b2082e3125c199933118a60eb41dc8c2510ba30c206ec49724a230940b887cd01ba3cf242ed0350987125c2614853a662125c33986cf184a0eb461885b70986469c263484d892e140c26484c50706118c2e1919690670cfc4194841947229347d78a9c9043179c0ee48198cee19cc2e4480f8d5644c23ffc0dd1e4d05c690b853302e10be6322863d0c961944461407b8bde17ac2f3807b086a10bc7a18f531cda3cfc79b828b05f11f465128a3b0672293a3e6c125024e00d23cecc6b237514b6335852c8f3319848704797883a349a3c7c69925b91dd628b8184826f114409b4087a462021a3a6c5f308851d2e07492a28e8b00e49614741852a48620a1c14324f11cce03592708e5b022c792471f891e4b22252c5e509491c26347916a8d7b212c35e46d988ca22ba36bc5f5243d1b363628cd08a27144c4f6468b8bd6358a321c5f1230118ce0a191ee8c571a64429460f8d2e383222cc50d1aa90d461638f6c868740441a842af855e30940a79110855f147c247813f0992131433b834308521d8425a8c25189e4654571837b029e140c8a39197052e0344070870903623b347f2910f2042150407883fb08f20abc4e54343984a053c09f851f09920d0c28f84c9052e45a438490211fca44344e584590e261f3c2958545221d182607b87428b63195c548405980b2474a2d7c29319d91646094812b00b6314a2a3c4ff10a10fb614e8b0887d7190c36b413982720fb41f983ef07d63b8a09cc1390a8e0fe41fa8ee88a8f44d41fd8ee0827304e489b444d853e083a1eec515073a133c5bb43d189ba3f421cacef9261a11320eecaaf03ba2ab42c88a9914a60f741e883950a462a3c24b8547067e4bdc51f454794a607745568e1f07a3077455683dd14a6164454c84cf15064b2c514908916410e560ee86cd15590d0e87c8b3c83bb1b142c88a9903ba29d41a1847507290d0e1a183958b8e29921a1c5af03ba29d41a18a83072a164454c85150c1d0e561ca85911532145431584ab0f561f4c2a6434383ba19cc2e385c108dd0b063af82dc83bb18242c881dd035e25bc2e38a65121a17cc2d780731d460ab6711886f00a2112a154cc5b23b5077632c8a530b222a6428b85b10b5e197444a88990ce6171c211868b14ca16ec5148aa712de19bc0fc855d0db22a0c1cc871f0906125c3ce8d6f0f5e1ecc3d586330fc6) (q (ReplayFast.packedGroup 6 0xbc40168cbb098d0b7633d871f184a1b3c79e92db029e0dec157835f24fa0bc212fc081050a1aac2ac81a90aa214dc0db833304be053c501826b0e3e1b3c96d837b055e21e407242af81aa0a8e5c382ae84d70ccc0a78a0304d61d041af8c33053e32a41648d231c2e09ba135c14f0d5e1a947f782f1175e1ccc0978d231c2e006c2d7826e84bf020414286ab0846003419985590aa2147c0db817b027e1ac412182a314860b3c18985fd05ba3ff481c9133157a06041a3870b1ec24a2c12f826b21e20d24858431394861c6c52042dd8486203c12c826704c21cb416e8455062616340c08f228b1b2af40c0870b1ac23d1479c928b068e0d260dd92f2862740ac7e48f2906920d1c08280ed19250b767b1818120750b3e3a08c7506bd0a8e09f8f811ede3efc046818d157a497c8c882cf0e820d7c7d2827b054603cc45884551f810b3e7b78063027e3ecc1678e8102a63eb2167c6e901e23a7c984873b1f723ed400a8fc0850b020435585590aa214dc28f8333001a06dc0bd813f0d5e1a941ad858d1e5e053c0a98c25050a0b3c52192bd142d0b3e28f82dd051228b419c902b22663fb476f8abd01e200ec8c886e91d3e01dc984912b07ce449c25e8b1506f616dc41a82cf078d0a2619f8ef9205644cc7f68edf0ef21ddc04681070d7a03c43b291510d86471c22a862719260a2418942dd9f023ecc19f833902ce2c02142c17b145e295c50c834d205644cc7d98edf007603c41a6866d057a35748e38109031a2af441b883923221d943af86e91d3e0c4c16e8075261244ac1428215224e468c5e590a700ba161c55a458d8d5606dc1ad85510a3e05ec358858d145e1bcc5618ac10cca1c6c8bd90ba8de74af4521458d8de61c0419c90312056221c2c647018de628b4419833f15fe059c81546f39432295c6338a548dbf04bc0ad4303a35a4c52157c67b247e0cba108c0e91b3102060408c250e3e04a40888029005e062c77e86cf091e0abc19986a50d5616fc1b085510a3e14e429b8ced1bda0d7c07d86df162a08444318f350bfa19ec38d8303159e444236fc48f0f32167429742118aa214dc612871f025200bc367848f162a218c79a867b060608448918ed5223644948658b6d21e91af60c7818d1fd916fe355855889d7051c48240818666037429c86ab01022fec216c1ab0ab10206199800d01ba14e40bd853702560abc35582430ab206ac07380fb01ee03fc6b085bf1f023dbc7d28e81085a0a047cd82d7042e020427545bf88f60cfc52588fd0f7a292223dc47b11f510b635786a51f023dbc7d28fbf1d02000c0c78063050200e416c8fbd0b7e262421685d31f8211443798fb924be20bc38e45bf885210dc7238fb485b310c416c447b823e28d216cc44f08590abe006833301ba147c29c853702f6295c54988a91222290c45388a50a221ef40b38a8720061c7c6128361035604a408d8ced06be40e4073810308f623747e4901f20561c84140833d2382495c22784f68553167458a40dd8d561542065c90f023e2a12006c6ab1d560ccc16c800d019619ec06e82a9055e16fc28b86ba8c370cfc50b45bf855e0ccc00682d9019619ec06e82a90cee2a5c51c8a230dbe25a2157ca9d14ae0ccc00682d9019619ec06e82a9055e14168fe8a42855f195c1ad8a5725ea37fc6ad8fc706050aa65588a9b159e1a3c1ad84e505524bd452a42a99bf629545158303257a0abc6ab40dd819619ec33b82d90666003415480dd0d1e3e3428292f5159e1c042df450594aa16fc2678a4885530ccc00682d9019619dc33d80dd0d1e3e345268a7d1576146c4bf40dd953a2ac47c6921314ae145c4f3897f099e4d12065c2d90666003424b88e10a0a147c06580dd15623e3454e8a43150e145c34a906a81bb032c24b88e10a0a0b64199800d1562037432b851f153a290c48885170d2a13746e940dd8666003416c88e11a96032c55880dd14ae195c1998a9d148628b428b8695067225fa065c49711c2141428f8d4b05b20ccc006882b019629541548a9b0c36037441f8a2a8c37125c2638a410a2e0cfc48784db14ce4cc41ef8557220a2aa206ec497096a0df435786a50d56037434488ae8553125c282851f05b20ccc0068a41067e0aa435e82d9174d0aa630d91c705522a6a35ec68f1219032e24b850505b22954199800d05b2147c7c6868f01961aac35886bd16e6249459b46bd8666125c928800d05b2147c48987ff15363e3434780cb0fb220dc29e853b0d561ac42668935164a0de435e85fd213d24d67c6868f01960cfc492d03f0bfa032c7c68db72151244e7c6868f019624366e98a9a9057125c47085050a3e003432b868f1056243426187d9106e212c2fe853d0a76494435586b10ffe427a486c90d1056125c4708d4b1226136425a837d092e141429d8d4b148a1a242104913921a00342df490d949a20ae24b88e10a0a147c199882b1083409c420482b892e2384282853d0a3e352c199800d0d5e1a94486833f0a2e20aa486c6570d1e125c92888750a2e20ac3ec8dd3066e0d143e9883709ba133c50b891311f628d496d8125024e1b3c1c18177006a23ae8ef88f691c30ccc00683d515722384475890d0d75244e42091db099e30e451a490d8a2e146c61c8a7c91d723ac28b8a9c91d70ccc521800d11c2195c19986950fb21f4c1ea8ab90a3e) (ReplayFast.packedGroup 6 0x6461282ff029e156200cc0bf257a001c05f83330c360ccc00380bf001a285c5108a1f02ce121428884f50f8e1f143b6883d112d001e01680070b760ccc35586b10aa214e403d80190056059400c86ab0ab2001c2a883330a7222a429b80db0352030c072402b8cf6123c38f8f3d1e6a0f8442688a9170d006600c80bf0d56154428f80070b76003477c87790eee1d948a88faf055e237a003c0dd0a721aac2df800706c21ac42a881ab0a6e03fc3068618800f001c06e851f0d56108c00c80bf001a0abc0b38a931df23b6c7d740078cf6001c26484c70a7214dc32883330d561ac42ac807b05f601ac14982b7005501ae03586ab0d6218641508d11102234b4137407b86be0a5463a4007800e0c1458a86ce800f1aac2ac80dd0a721ac400381ab01fe4882003c26b000e037429c830500da0ccc35586b100f61864976802d060a1ac43558b150c3217f42ac81a9027e001c199800d0cf6037429c817b0a3e01b400c80bf04860bec1788153027a0cfc45480e5036e0a743a6825909523a447e2901b202a02e4807425997e62f845e38bef0ac21f0a09ed029204a3a3c80c8347201901ee35584231f1a15640d48333001a14e40bd851f003202fc12c826704c21d0415a8b2705e204f400d88a911a637248bc833f053e238c03d8a7684d700b43558559000e0ccc00680dd0a7205ec182806d00320b4405f8243051606a41358b151ef60d243a08b271ef20cfc45443499ee63dfc09f806d0d561ac430c8f75068e39c40a98401187a0bc21a3c27f01e64c2410b8f5085170ccc0d592b70256039c5fd80ff1ce23d947ba8f731ef2051410b828b067a4802003c6ab0d62001c15a932c800f1a94357800701b90c1635591e0855f059c54842a386be491214fc367261a4b5a144c33f06ce1de43bb872322a2475412fc8dd152105964888a8709ae2ac203fc165150d006619986ab0d4a1abc0168019084601fc12f85c711f628d426a8a3084bf108c33d848f0e3e30943678f3d098a218c0c583fd0a6e2e1c41a407f866621e200cc33310f21aac00c855880471fd40ee401980460ccc06d801900fe06a418441598c9e418a03fc29f001a037433d802303560abc29b80e501023e34199851f0512194426382a3170e01fc12f85fd0a3e235c7c185c302b10a8e2fe8f8d001a0ccc358837b0886097c7c18a40853f0374011853701ca0ad44074289a5da0a2212fcb4516722d3c6578b30836f19ec12f8383189e0a8c5c340c38d561ac4593860b0c3101fe35880a7088d008e00c86ab0a72245418440198d56006429c8555251a1c1200cc0190cf60ccc35786a51406008c247871f184a1b3c0c58313170e3f0c30f848880471aac00c85510a6e0ccc006817b0d62090c095847b1eee008c73b80610ab23eac0d580f117f603dc07f8fa700063e840c7828100720b6439b8fa880474adc2df40198cf60ccc35786a5036e0d241a38019053e1944164928d098e030c29b826b01ca01fc0ad40198032008c03486de82b32cdc5a18b4d165e0c145a340c382b2030c0ae43498d564b8214fcc1f19520a7c1af43478cf6123c38f8c250d9e3cf409283130ad61c4216ed1a71f8502fe0068a4b066628bc0b385110d561a9405f82cf14aa1b3c16e887f10f6295c38f85510a3e0e141a68a1906274b6c57a8d1e85bb1904367848f098a3f0c154c53705510b3e367848f0ce6218c1fe837b098a16ec8d340bf81ba00b405f8a49059e295426b88fc859f23f426a85c7148906d628d8167090a0b7205fca570d560ccc0da8559027e0b3c52a8f2f029e054c5178243001a00b4199853906b605ec28f8541017d0b768e1929e817f292450c834d05ba128c5258167017e38548148e8f0872225216ecf791f623dac73c8abd07f6328c38942cf8a3e0ccc8c68ff0836b1aac2ac83330a721ac42118a5514ae0b3c0da420382ce14441c241b58d56156429c8537035209ac19980db0cf600340bd851f0d5e1a94358887f01ca06d420c80a7055e110c16e84bd06f62e1c42688f70ca604641018b3f0add0b7633d86af0d4a3f0c2638baf0ca2126447b820300690abe1c491a3098d0a8e05383b3089506d635584231f1a00340da4289854223da0dacb61036a2d7c5b882858bce1aea0daca4b148e32bc0ee408181aa1c7c61286cf25b6053c1bd82a2805b1ac4199800d010206dc35585510ab214dc0d482850846036c01681b50a3e295c52a871b0bfa0ad430c425fa2d2478c26341b582f62044072813d1166231446388c9088e23540b38f55118240e4217903281b719ec035806d01b6131c1af86e6805b02040db86ab0aa2156429b81a9050a0ccc006817b04be0b74135851f027e00b40a981b506be0394454833f05123eca0dac6ab0d6206d412c8fde836b02040db86ab0aa214dc2ac81a9050a097c199800d05ba09ac01681b5056a09ec355855902a606dc0bd82d1027e203c9768313067a0d1c1a4830f1f3e3f8476190f1055e42da1a4cfc91d32404c74b821724010d1e80f830f21cd0c4e81591331f663fb487d8edf21a60abe078803b042e25620dac6ab0d620a8445f402d810206dc35585510ab214dc0d4828506660b74135867b02b600b403f84c724860a7c1f5407f80fe00841ed808480ff0ccc15781b500fe012c8d3820705e21d04429402d8cf606a41af80e52486))) (q (ReplayFast.packedGroup 6 0x39a20c3c6610d65061616e917c82cb134c26789dc823725cc0ed89c482331a3c303411786b62fdc62b40dda3262af2061cdf50a2e2ff205ec44710b6110a04dc09b17b217bc504409b8bda17ac4f7406ba27e28242f48c108033436c3268c22801b0b2408c40078186006405e8333001a001c642806b146a171c518865b0b8228ec1ec81dc80d71aac0618019017a0ccc006806b0136059c5468a7b01ba108c5108967067239f493140bd8b8e170405e40dd801a00642e3806b02ce29740038a89120a136c0d784a1023e04ac7c5409b9496059c517406b8032030c003800d0666026c355851f030e19cc2e38117023632140b284230b8201ac06e84cd2006196c176902b03ba0f643e841658a3e061c33985c7022e05940c281dc830f19cc94d4185835e34542e388ff190a04ac4818f7107b2170470c4165835e1aac33985c70a3e045c08d85c1200602f426d84d114b5046e5268a39152e046c0d789070b8e297c2e09003017a135453e411b8846288c4b485c50eba498a08bc17d02f6045c01880e107ca132a04dc6ab00320ccc0068007013501ae51a8a4900d6287a06eca31148a01ac50d40bd8ce6123c367886308de0ea4925409b8b8e321411781dd013628e45448a5f017a170454a40bd8cb217941ec82990dea29f204dc1dd045e171c04d8a5d0b822a2c32c85e52392374c1fa88688137171c06e87d30a9615242e0811b017a293c04d8a60817b19642f28869017a0e341fa86cf14b5046e5188a3b07ea03ae32c886881bb1d943df8fe3100613dc30e863108161f642f285cf063228d4519813514750066003800d00320ccc54d8a911482059c06e80eb0e461efc12f8fe30236309454240eb8186006455480dd03ba20dc1c98ab081bb001c00c800d1522037454d40c38032001c00685bb15362a4406180dd8a462ac2061c0190b760ccc520800d1522059c52a80071536030c64b87650f7e0c5431888028187290452a833f1561026e26d806b1212108c512406b8672030a02cc48f096a4b6c965837b234d00b62478c2525b61f341bd84b4803300b432b8007001a0ccc35786a5190a01ac00c8a39145e21d451b88790d26026c51a848f184a049425a838d01ba1364518868926620e945198a3b0f9a17ac88b87d90d3e28f43bc872b0cee0dac0c4805903a2239206ec0dd06ce40c43be8a170fae03ac96540dd90f221d419b80dd142e0d1452140eb8a3e476a04dc4cf1692061200cc007001a321401686570d621a5400c8a8902ce03ac53e848502ca06dc39087a9104a061c257809b0876112c53741b78d620034003802d003203ac0b28a8914fa12140b38c850cae47044a984f5080e147c0db88150e46359c0c3809b086a174453741b7840606dc26442038cfa2d4c5bd8a9c836f0f7c0db4165951229f424281670d2a321432b838d095e1ea43d987b123821cac4138953030e101c21a809b088e29ba075c007001a0064544816711162934444806b190a1abc352848f184a049425a812701d6059440a8203062647145114203911622242b581b7a29e2a5a0b2c7650f7e4a7c18a8a230c62364c5fc40eb9116222419b833901ba288a00cc00d0cfa00b400c8a4b01d6059428f82891525059696581fb144103ae00680191496001c0b280ea8033001c0068c85005a006206ec127091e19ec96d831306f6193c47587cc8033059c34a865711ba0a6439287210e561ca440b87ad23821f6c3be81470032292406e852314ad03762a484f70a96136421791528033059c77c83670672006428f80dc803300649658a2c81bb037427a406b800e0034016833300d623ec482890711fa059c6fa87290efa3be44884185987e290a035c18500d506d62478378830b001c006802d030a293454488dd0e521df477c8a9c830b0034016818514960e54549418589ba237483d8724828f133c6d540bf81f608fa016c6f5000e003401680bf028e059654484cf14f5051e0a384cf14920066543833f0032080a0a3ca4d01b62a7205fc007005a02fc5268171153902fe016800d017e292c075c171152502fe006802d0dea051c05f8a5702ce268422c40bf801a00b437a8147000e321412180bf114604840b386851c3e205440e881f06760cf439187bf0fae1dfc0c289530a9a0dac07582d8828f29ec52480bf150d04f632b88688037006c95540dd8c4a1a0206dc33f053d02fe2918832805b046c612802c81731f5440b914c80d70ccc0068007147228dc47d833301720f42016c333000e28e40068a37005a2cec0358a3b0b6a28f43338ba90173148c521406b866600340038b3b005a28e451b8a3511321a4c32b82c30daa374c1cc88170a3e28c48ec84c907be28f2016c333000e046c6128a35099e28e2015c561140d006653e852314f5001e00680bf0032001c015802d00d6046c612833901722a4c0b380c38ec64a7a05cc3390a82325c3b2929f057a19a47448167028e31fc95e84611a8501ae08d8c2506721aac5488a85230606d2016c00700560064006802d15622a440b3880d0ed61ca412f402d800e02fc0fd802b866602fc00c800714864c0c5204007817e001c199800d0032285c516833f01ba147c5108203145500660038019145a006405f800d00560ce4549897302ce4a7c3b3875f24c616ec555402b80320ccc52140198d56460c0038f2f0d56) (q (ReplayFast.packedGroup 6 0x234e2f28a24916722cc4bd48c9846228623ccc5650f31231695d8902846308c446288d311b219a433f88d5103e1dfc46448db90a2009a46cc8d30cd219fc40a86910cfa0c1c4af88fd136229142f4807311b24aec52448d9984a382476a48d3918e19f418388d30cbe07ec86c88851485235686c897291a71b2447e88d30256292408f8007199a0f2a469c5f1114b001c45248c9a5c643644e248c7835e19f4183905e918b170c11848959d164a5c30c4863842e218a17cc5f5019e0adc17c8270846308c444a90d91549225611886690cfe205434885e5118a4aec44a48c58cd219fc460c815117f1f7c38e8df69167145c6e642318cfa0c1c118812b11fa2924457c11f1f5908c6334867f102a1f7c45780070bea229411848af949e3f6443fc95f03b626c2433c6cf071a37dc433887f0d121402454c6cf266204d42808810914b3844104489d8bd2179c4ea4897a082371a3eac7d51539225686c8a869123378c538488d8bd2179c4e3488998a62472443c4b50d561d1c1c485508e6f17a462c416f805205ba0c2c56503091c2e1ab870a86c3133c1b0428b81e60a2a0f1c62103c5067e6ce873680d3067c03445398a724d2a176c65705d9069635286a304f2069413b469b8d222c62173c65905cd163634c858c8a1719cc2374177859205da116c50b04590f5e07883d689f70a0c27d42018d2208020f1c69b03c51ade13e86b68b8b4cdc2e2416582ca27da289c5e50a251a2e28c868a8ba3455c2e8455598d61552442c6c91d751df62888a6c82cb276c0b284d913e110862fa820882631ddc21080e102621df2406c6971a9e2032440c51b0a222baa43fc51115f121ee95d8aee84c71aa43558270815b098c056487992d2133c4b2486190c2133c26e891a90eb14445de48699446133c50f45858a361612433c51d15c112561998c5682670ebc2fd876102661254433844a90c709fc94a4507a21230020b9c17310c6141c328920a90c705cc284416f866600c400e855509ea08d40b780e490c3247c26b8aec90b71a448af84cf1815214e5f784cf180d21360ba912c8c03125c3008502908f145c28e8ade908b146c422483f8bd2304a41ec9f513e617a45f448338bce2962417c82f13b2179c4ef482f8bd217bc5ca46df8cc21b7a415c6271849204628e851115b9203e33286be901b125c30f4087810e4b3a3e2c7c504e11f6e69687da9007146c28b8a7c8fff126c3e6473b85c643e439d47f58b060b723edc20b052609c23eaca39067e29323e8c9e9099e2f0a3e6c67b249d1f1e81a80268f8b45dc13a47c38a1a347a0c2c56703091ef606880e103611ece2f3840b23111cde61c873718a51c0e16287028f5334b468882708efb31142328777892230c23b6c1c1010d1dae1aa835701c91d9e223850301460a82135c27104d609d23b1c017270d0e3e1c781dc8ebb135c26988fe88c3134c23047418e3e0f14367458f8922163a39dc5331ae109562f782548e6f0e94313458f8cc21a5c2c747338d1e27f2396c68f0d22304a395c3df25b50d96857917b06c91c9628e8ad08e43146c28e8b8e8e3b0e34367471b8a463e7238bcad309ae245a388c275230a09aa385c2c50342030417d41fd858a07f2382c6591ae91c0628b8dc489f31c5c27c46f38fba1fc488c46df891e187a2c8d2c50b211b0e288851d17211af628b8a5e8d63147428b8b928d3f033c8ba443388661a7c218842b1e951a7e88984371e9910ce7a7911d0866445210dc1db1d1a0aac3f3873f043508fe24b92f680bf017c11f42c380be0b0a15ec05f05790a8602f82a085bb017c16e42d980be0b62157c05f055d00b602f802c8103017c040462780be1f3208bc05f022d05de02f81768227017c089456b80be15aa30fc05f11b1187602f89768c37017c942407180be01c2197c05f065d174602f8cf28b9f017c60645c580be33ba2dfc05f167d16be02f93488b1b017c833455580be3bba2a5c05f110914fe02f91f28a6b017c8fd450d80be2e1a27bc05f17ed13d602f8ca483d3017c0f444d180be236a257c05f1331128e02f8cec893f017c650449d80be33d2244c05f164d11ee02f881084e7017c13940e580be039201ac05f00691186286851917210d8628c839d06c2188c3128985108d116605e84590151117e2f9870f0ab2106407b8e37017a1166010885088770e7428c886882f70ea425a4069864e05ea02fc06900be3df21b7c36f073d061e2f98186886b084c625442f8a3a3712202d23b0dc6117a036c25112fd01a644e806d0cce01a2036c42f112101a6440806d00d210141c68435111a10e667281dc886b170c440442f8b7a22021eec69324a90e562fd8278870b0ddc3a543618bd60f721afc5eb0aba469219cc33906cd0d3636486188693086475c433d8922218218ccc4d0bb101360268084862b001c13843138baa43ca161c0951af5013e02782c3010a033c68881c327150c16199832885db196432d8bea8143113c21884792622028216ed0e917c50b663e684b88587013c0e185c303dd0af634b86530543127c15042af86f2126484542a1893a00d214cc4c9092e14fa145c45508fd064e0c98534837f06fc2ac42899c2e4c542c4426b80aa07ba12fc68f0d2a2d4212cc467084101be2008cbb0b5600cc03780cf041508fe04b8eca840702344ba41b787e2) (ReplayFast.packedGroup 6 0x4cc3348681103e1dfc1b38de50a0904ce09982cb0056051c22f816f0bd24c0c4e24147859604cc34c865f0cd200ac340881322a2001c1148147153a39bc8574147859600ac099823103f61a743348681103e1dfc40e87d7102a1eac39184cf0b8627348ed836706d637942a681970682228c53480f308a60b6c3e78531174612140a38047072204742da922515560afc5cf4339812e024c13b4231826a22a20fdc65f0d32001c114816f826a1752099c2cb0266117c334869102de200c1c78dc482df19a434088150cae1b3c1c68ce5137a08c454a4133859617cc334802b0d02207c3bf881322a204cc0b786c906ca14141b3416f826600ac334869102de200c6e285e503f628ea0b7c6690d02207c3bf86cf071a339419c8a3a826704cc16585f30986221461486c90e4e1c3c31e9301002e4bac0d48619100a12540b78178898700ac3348681103e1dfc27985e5098513ce27985d5900622ba279c6690d02207c3bf86cf071a3394261cde51549116634484258a021b3a015c2cb0056109409a85c308b2117e364872708bd116633e894509861a444d885e91b99109601582cb0be604cc2128c290e4e1c3c0d48459083100ae16585f30cfa001c2ea865f00561c9c38782290832170c1808e2302fd00ae2ea82cb026a1a4433484c31066295c3408dc5102a204c3df9151108a13cc2da802a89e7172c52684f3149521165b48b6b108a4b42015c81b0fde2944015895e906717541658669026a130c34886811b8a2054409876522a2295c419884b1b6628ba425c5cd258e28ba419c497110620cc42548838bfe220a422cb750b6a22aa419c51f004a140a2eac007059617cc0998861084a30a4364870f034e147c29b84890c3217f47c18a56884b20cc26186910cd23f2c6e242cb884a0b2c34886c90c0217543348681102645442a8851f142a33848b98dc68bab109444e86910baa371a38bc5610bfe281a212c8450bf219a42128681103e1dfc409915105961b24300820911121c5c1b28a78911319a434088150cae378c535420984121b3a422c691108a3cb44448717228a371a444c6911dce371a430c5f51b8121162fa86690d02205416586cf116608260ef82088c0314cc3004425884a2114348866910c23712341d0f92039109616586cf106617e41da83ad0a02109410445d58a3a291a104c661000e08242e8c88506b60272165c6912082371c2f38a6f0d220b2c8208dc70bce13642e885c314b1174634886690d0220548208dc70bca195c44842cb8ba21a4482082ca8ba319a44448683103e1dfc34885d1177e23342f38de514f1174644b81330d0620743eb85d10baa29bc53691db0a4629e244bc683102a195c44886910bca225a459c6690cae314c1c68ce511211c5e348871691132d8c3488669119a21862f38a468ba317e40038c3925aa314c6ce8125024e0eb401a81310ba208dc39bd1710c2e1f12392c6c908bd1c5e2f385191b8d17563348681102a195c6f145439da23b5c2ea8ebc894b03c403b42cb99c2371a142ce23090209e20dac333036908c63488736836b0b2c11b919b069e003a099c1dd046204cc0da8285094a248448d84d30b86245a252c1b5026608c4142891b094a248a142c133036a0a1409a89190bce147435d8922850b04cc0da8921050a199449144e7871a03aa142c5e50d2233946e2838d0a2222220dac1330462137c26b81b5158a218438b82850bca170c5774285850a2204299849715ee41e42738af0850b1aec57b41b58462137c09981b5026a4cc456d8725050a2b420dac23109be04cc367838d036a2b5c6978ada836b1b3c1c686570d1206d4585868119ca20546f18ae089cf4b5c4099151102a48142ff91b50726208c20384e705c6441a217cce50cca28b2099c6910cae19a4099842f0a8622cc34088151026454447685e91b8a146c2f4869118b224f44a18a15118b147c38748b38a8610bc495851b026623bc2f488af8cd246e22a1c231085e22bc11884d7149210be09986690d22195c46288b3085e1a0440a848f026a23546e388c9266212d42808bd50a86378c49c48d58bd2179c478442f9166231409986690d2223bc2f48135085e24a2459c8c50cd21a0440a87df091e22cc25a48c99bc6144449b48c5826619a4348823109be137446288c90d9e04d4998882f0a021b0c6e248c98cd21a0440a8657026a4cc46f18b92918b19a441986811026454440a87df0462137c367838d1bee298455281b5215e17fc54f48338cd21a0440a87df0d9e0e346fb8a4e826719a43488231026620cc3408815118a240c2f2875d118f170c48448338cd2195c34088150fbe378c48086cf026a22ca099c231026620cc457c4d7115319a4340881f0efe3794543483389ae2922099c8a90462137c34881330d9e4cc409a85010d8620cc6e341338cd21a0440a87df0cae1b3c1c68df714c204cc44848a98462137426b8a7d046222bc45448b3871a37dc48448af89ba137c9988a5e915313743348681102a1f7c24784b5071a37dc54a48a5846e1552118c23103b917de2fb83ab1d8908c611888f9119208c445288af11521a1440f877f25c626b2454c685102a1a444a585e91b9a22cc45488c6915f1a1440a87df12b64ae47ec8a24914b08c433e8307114a04ac4578a1e918f4aec4bc48a58cfa0c1c46385f51149))))) (q (q (q (ReplayFast.packedGroup 6 0x14764e88128898307e454f402380460304817859304810dfe003833482ef05dc90f402386fe29e401188990d7619941b281dd1d263392011c37f14f23cb4011437f8a3a0dfc2f586bb0cae05bc1c6839714d218546e286250cce2aac62984c11526147c8b181dc8c2b1a4c6298a9286ff17ac79686bb06fe05be32b816f0c4618846ba45999eaa046c69d4593904229c22c8c5710d7d15b601887fe836f085c0db44938ada1b2a0bdc49302f5161634b91a3245a02742348e591cb5150e34887b28a7f146446844f981921d9a1ebc51109f106de22881b68787164461c439198da37cc10c8d9486ff0e74543430d83c61c746e24303873a0e5c5d042d98bda17ac4da429f91e6166449342418d762a92060c5b5018107de33d849b21f9028607680a082fb2b5425a417780a60902060c02b0182170c44e4115891e0b62060c177018205f4015867d03ee1a0440f877f23e2045419b85c306ce25120bbc65f0182001c2fc887b23e200ac08a833702ee0c0c1b3829f0ef6205c3408667184e179c60b417d82fa2efc44380c1060600ac8f88115066e387a08ac0070bf21f6c47b87030c9e0be436b874302290c0e4108a4682fb170c36480c1000e17e40c28115050a1fcc30a40c182fa030433e83030b8624c20bec5f10cbe0dfc060802b0b860c3443489330d2205f4333875c861b338432b86850f860c321bfc87b0a660b8c0138334861b35bc6e640c18b8603020bbcd6f02ee199477841778cae1a043e18dc4818303045df830303ee1f440bb4303977e22220bec6570d02371440a858507ae0e42060c0c10d9217c40c28589060621cc438815709921b4c29b830c82ef150c6e240c18f9a03048d68fb71bc200ac32f867b10664cfc02880cd01a211dc1e185930a7e2c541bf82c5185a109c0bb817c906703047db83030056055c34f87bd04162c5445440c18d9217c40158833013a21c426492d909fa0302438cb1515c621c2060c6c925b219441e588f701820cd2454c67b24c223da425c8b510963aa2432c3bf075a0e6a098c8651872314c1be8130913b123c96592db234e0eb425a45df896e4b242ef47cd8be206142c446cb858e1b2a0c5cc25091e062c3e64897858a183a448c40302b9223607e827891133384443cf571b99220e7ff81dc8a5314a44b148818bf209e23aec75d150108465e28210851b0a344c442418baa0a1c067824090f71b2496948759a5a4212439c48124424cfa438c8550c3121a641784d317850d0e0ca834290cf28042f289fe90b7111c23d8558909722d475982131d8d1bce3798fd8869f0d3c0bc440b96ce2e242058b78874346141d040ad80aa02b2423c51d0a222f22422c1db0ac50d7e1ce835e90670df48db48118cb2274a403c2910ab11f3e50880eb1411044e08984c48f87161428d839110291e3e83f90732092414c5b68ea28efb02a407c834c8e77026406480bc8e3b188c2b145978aba165a1a6cbad06991afe8b08bdc8d071964985442d837e10b2071c0e3202d0b0633686bf058220e22f7c5ef07de0fec77645ef9df60fcc8a045e38d1e41a22ecc3451289173e2e785eb0bda27922eacce304e1173e4f985ef178116662f6892c8ad744cc76f83f12255158e32c8d0086270c4c74d45438d1e216a298c79723ee00d2282c5f10b110d661ac84c688ef1a5c351809d259e11da159c2b31bbd14061498e4489e70dec8cb44c39fba1e3a24ac031078d11c62388494895b432c0a28fda892b446c7f58ed486930d247ad8eaf042e426a1a4d0bf06924232241ceaf21620fc485543f780b60f1a189c3f720b90ace15982170a850ace871831321ed01d6159935b00e911de22589a284af095c7fa431986323f62238c4711da60fbc767447187e639ea230c0e325410fde1fb905687b319641ec442fa3ae0bda20cc67b08e10f5e39d8460873716fc3e143919bc621d20f9c1bf03e50d9628e877c8683146c2888a7a85cf1f7c9028df721ba176216dc3af110d0b2e20c870e84630b143cb850c83f732042b585ce83ef199c33288528173136405c8b1a805700ac0ee41338a660b8c24b8682805704cc0fd802b059604cc01581f708be2234118420988a60f5a0fbc1f70be204cc32f867d000e0c04104872704521c3c0bf8419057f170c711420980560afc11841fb805607dc09981350d9e4cc428088110462178c104888c83ef07dc34e81330d2200ac0fd8b0725ae20543ef886710f507ee015813303ee07ec165c727110107ee367838d085d07de01588d3046104ce099802b0a2e288a099c02b144607ec165802b0d2219f409981f71b9a37144a084cf0b723d020fbc02b0bd226b2099c1fb059600ac33e8807048607ec165802b0d0a205440d881d103e1eac3f787d70efe28644388873143e476c2e181331c3e0dac2298a1b08ee0a040cb82db25221f3c17384ab095a0e6c1c883e9023a16d49128a270ac607dc333859885cf147c2418485144214c42818ef9004a285a165c1fb005621a416541fb83f604d40fd802b05960b9c581871d01d50b9e26c82310bca1a2456b42cb80561a444698dcc83f700ac423802b03f60b2c51184d922cd0b2e01586911b9a0afe2f38a1c83f700ac423802b03f608c635d8a2c83f717942f38ae0805700ac0ee416f8d02205440b87df05cd051e71182788267133c903402b8056) (q (ReplayFast.packedGroup 6 0x297c07d90c504060dec25990c904723ac407890cb008a3f6c11380bb00ce369c6d4854520864334234819d234e465c0f4900b157a4644374874b256a3cec8438093097a20ac0d641e980b6025408781e91571080e11c8eb121923f6c05d90c318a64c243719247040508e60228238844f019c1fa83fb21863ac402d808481f703ec86480451fb6089c7588239a32a410a113c0bb1d3e4644101d043157a0a5c80540fba19211441e680450176019c6ce8fdb099214f429d80e504f6410c8ca8eb101e222c4803900a808b080c862868907ce432c86484a10176019c1438f3b008a430c1d284031d623a7c07d91910f72431c2708545219a247c8058abd1fb5011609b8045086e0dba101c68907ce432425080bb00ce10041fe8eb12186314c01f930922d20a1c37290c708661e141014211a61210ac1b88f310dc9080e1b8839e837b2af480540fb87e60dcc22b8f990e9502ee86480fb027e22f405d40fb817603ec861813f00ce21220b4c43122d903ee05d80fb1e7501a6034878281f704fc03380890802432c42b90c48193115422990cf0a964332050c29709ca13fc20890c680cf0b4c1138eb1095a028406480d100ce033c82184a32172089c758828d0df6090c1278247210e2c2485940f5889e431a05dc4ad1d61028603390c9085210c421b90c72532430a034d22f026d019e86490cd00ce15148654067a1924334229828d00d2431415f8f3b208603ec07f8eb1217200e403390c7086202ec05082a71ca9019e07d8eb1007203fc85c80672192114c14680e701ea11e472a87a317361bc42e98243048e06f207ad0c901a210a421b879f2185019e86782030116019c8648453051a039c141828b0f421e4c0ca8fda80d343248668453042201a4863838304ee3cec07a80f91d6242e4141827d0472433c85987a504b24ac4052844107da430c5cd816884ef4334864845304ee1bdc3d3823884ef4334108827700d2431c864845304060e0c14682830472433c3d28259256210a43a282a70ba501a6864845305aa1e8c3988069040742e407f904280d34324140828304fa430486790b30406104427284ef00d2402a16ac28d2192039c23c84311e7603e464e90b884230844169cf3b057f03dc8214239851a4324073847e842343248668453051a039c0458fdb00c606541084203802a430a05dceb10072018485c808b2192114c14680e7019e10c405084791caa090c12387a1173642cc10180bb0472402c19390c084231e4c17987a109ca11e4214843104210a3686490cb07f609de758822781f6410a108d169218d070637d8d3f0486091c84381bd87da42ca0c8c697223d063e2848e6b054101c60a08210808702743b6921d02fd00462fc80710022161c12e844a80231a640389023018e347435286970c96191c31f8649085217e4121890d07620eac14287530ee21dcc032801104f21dbc0e080432122042c3e5880903220a32008c69920461dcc03280970d2e10a400880a504b602743cd87cb0f16113c079827f2396202446b82730f2a1ff41b9831103220dd2038c6471a8a1a9434b85f900e209dc638870d0022120416940718bf2161c2258227014a4c3c2fc85870892090c221892105aa0afc34b91a324ee101c3a987870f161f2c427924d0ee6202422881bd08ce01c43a8830f031e0db2490c5f91241089e15f822685ab0b54027880892434c3c8e54513890a144a48cd2270d65243632f85890d46194a337c66f0cd62c4246ec91911b920be32b85c30b6a243441792fe923f13fc20f491d803e4aba48dc91b123a3a841f78ea2923b0fc41f9907e923741c474e83fb20e524661fd83f32251046e08d8aa4907f1cb47f88dcd107e282a48bc2c50609245656b8b57257a2ec2489c65914c1120e2418ead07f60fbc754490d8d024b5c3338bb491e748f452248f183ce079401a48ef8d1e01fc66548eb89ee0cc2405c5c30be2202c2c484810c31202e405861891cb2ecc5dd85ff176d140674585a90a01238e13f821320011aa6354844a91c321fc5274845898e132424b91988d97017402b921e8a871a648fc88448a1f143c2a144bf8d9217cc3658618897b12fc25e918491bf1bbc6f484108ddf113c215882c88bb491c917845d269e09a2319cfd30dde237c3198e8291bf1bbc73948dd9db20fbc76e48d9874e1862446c5f51119235690d8e62892b007424a488d917a223404448d3a4e6022212ac9e105560952468c47b04f123362fc8d2d041618e406787c49193197c1d583bd0afe143401a82dd018e22aa2b4c5f90ad207942c448b59c461112459c3511a4921c633d8870915f0b1416e433d867a003c25b48ab85924182454c5ff0bd2178a44ec5610d3522261a88058910f0eac1de850c8fff070c3ff42a3a216035c06a80d30132025421186a10d56109c8fc82a286a3123c1a8802c90e7440c476487185920bda1afc6590a320d7a2b1c68f0ac517560e885d490d303ac0ee485d8cb24c2c55443eb8a36240a157c379055e08141f54845858a07ea1b7d31906dd09962fd8265004520ce0ce90fc90431a2402c47ff969634a430c47d19d0e385a06fc0df01c218323e1c63f20951ece019904c8ecf17b4422475d8a3628d238ec69315251b2e2fe82e6845f08bc3ec46bf8a22145c4fd462598be21743ee4621902a1f7c30acfd903b9) (ReplayFast.packedGroup 6 0x24140ee89090ac224442ff866b0be60b9c3f588150b2a4b5c1e6890f0d8a19744848085000e3aec88f88fb02ce1d4a042c1eb10e6120a041c5f30c3101f60fc800080d3077411188e680cf203c02685db066e23ec110891680c71704484404d867e208a025c9a70d224bd44d24047800e2202022c6670cdd00ee38390548027034c0d081590069000682180010852004c86190c9001e011486340018176011c758800907ce00047cb803b219203c403b86ed0f4e003c94990c68027432c00483e700023e5c0238eb10076003c86380bb095208448644009808e3ac400490c300260fe486540138176000400484bb1f2e430c86584a9125e011c0ad4009a192003c8638013002a433c22d80471d62432c1fd804b219a1514004404b808e012c821800100ce06740ad81ac809715040238eb12192003c8638013002a433c22d80011f2e00ec05d8b1d2195011e009804d002610040008f972186003c86390c90856432c25483f5008e22d45c74047800212ea004d043001e431c0008f97017600ec078800900ee430c37687a708f210a4022c4310c123cea01cc46d2399004e862800f218e3f6c01c804524de004c864404580023e5c082800f218e0dcc22b80bb00ce1e243c687312322104c4658269157a4c4c16890cd2016430404a82731176377a01cd0c90852003c8639043086210ac79d86092185004e1f790ca801f003c79d8013009600e486690cb00023e5c05d80670156110486490c307ea151425484e100023e5c3da9247008d004e01c8013219900e600080670072410c0ce815b035500e6034800f1e76110486190c90852432c0008f9700720114862403980d2003c79d807d014e110401c900b0706430c86590c907ea10a40468fdb00c6063420084f111ae42e427d90ce80fb00047cb800f1e7601a422090c3219200e4805810700ce02a40008f97219602ec0258eb126121b9436d812280d301a4010903480d3003c79d806701550116034926c807301140078f3b2192004c865854508a600047cb86f90852110486183f5007211e43d2925f008f050c7ed4039a192432c0078f3b080e004c37c844121860fd40008f97008e10a48cf854508a6057c05d80b5016603cc85c825b261e3f6c859908703760d0c24583d6801f410c01c846300023e5c864818120163f6c0078b412199003e0768453001d01360338c728073432c86290c907de431486580011f2e02ec86480ed0302402c7ed804d00fa43342a2803880fb13fc232918a809b02ec2a08039008b433427f86870062214201cc45108ba2cb2009d0cb00023e5c758803b01760d2c864400f811600047cb80bb00ce04140ca8c9304f60b0c8214009a6124dc437740019fb6432409b8eb10002043c8058009218602ec1bb93088003002486190cb00ce00041f383f900990006821800f2016432c00085410176019c55e871323221eec37484e10942004c2bb8eb0802702ec0f4400f8012430c00790cd00260a5c629812b029a3ac486484530089004e00785530001003e00481a10d0e13f400790c7096a139409590430012430c0008541029a432446f8eb08013432400490c5219602ec03383ef00261e94958807d218e00e479d874b010a3ac201cc441050d004e00490c50072020c86583ef08a2016c0008541017604dc75880f1002611e479d84290e960f2437487b90b0e008c2714085810a13a2041d0cb07de11441be90d7218e01f43d280831d6202160a69042810700042a080f10026066423c407da1960fbc9774039a18a432c1f7845100021504033803906fa05ec86387431e7603b40b440398942431486583ef08a200042a080bb09c21ed43db922f0f4a49bc86384c90a66119420f8e4908523cec07684788013016c86580010a8202ec03380a100123ac41ff8083232a4c542508fdb2192154c11384e10f6a14e42999247001e06f2004d0c900123cec01c90cb0002150405d807d085210c48639169163a114c29990cc80fb02ec86583fb0e961bb43d386e50de203a4000854108f2115422790cf218e02640e090b90192410a004d0cb0176019c9248287088210a486490c7089e021475880f107f6004c3d287a325621cc495a807700fa421c004930f04ba104c00a82b2810b016c03383ff0109028605d80670206043c7ed900b031a028479d83fd255a1c4c3d38013267e3ac2009d0c900ce0a1c86580010a8203c41fd801281433f6c087900b017602841f383ff070a3ac2050cfdb021e402c0c68103219602ec95691910dd2410c8ca8eb10e960fec86440458002150405d80dc802710a422080f508f1000605090c3219208e47ed800108a20ff486240018142430c02d804500264314000818d040506662188f3a8027028486183fd0471000686590c904720f9c05d800100261b8c09b84a51d6104de35c9042802748bc92383d300264ab2050c0a12085037698486ed0f4e091c41640a1a192028486684532196151405d80671fb603740ca900b052e066427281ad0a5605343e48eb125624c2206ed0c91fb608e405d8abd01ba464486286e92612100475840a1a0861ae48218fdb219202ec75893090dc6491c3c080a10379037606e8136848f019c2148437050e3cea11cc0451b162d4c865404d809a3ac2101d009201507a63a58d231e7503ee99f815c808b43248658045044e))) (q (ReplayFast.packedGroup 6 0x45c2069c005001a1b248fb86ab0d4e17cc8cf844701a6009a074c02701cb47dc069c4970a7a10742a384f71b86345a025c06b0f9e306404b8f890095001634b8005001a07ac1e580d30b0e1d1a069c005001a07ac32f85810b6a170444b800f805639fc02983011552020c0fc800e80ab197c872404f8be6161c2da914300aa1df2004c76b1b9d0016002804f0b6a00ac2e08aa90602170c2f98053010607e444a8008810700ac5154053805625c2027c005009e0b1432f857f0c1d013e00285f70be636bc34b83cb0b6a1d1c2c491430836009c2a386410e1603243b580e5117213b46e740058d2e013c069841d004e151c1c48083000a014c1628dcf05de0d5495380e880a7020c01383890be6140446c4005801a0014069802700a6238408d851f257a025695c895a80a7013c0698027083a151c041800d0712147c6e78053066e450c08d8ff1012a4c9a002c00501d6034c0139143071203c41fe92d881e31a5c02780d30836107401385470712020c07580052286025416288350b9219e42634095858a1a5c2e386751d6e16ec2b7801f012903ae002804f01a6009c20e854708360034075914301e22014475805b00a203d407c8301200a3ccc0c08f9081f316ec30692170d3d03d63098805020103c62f98619001a03c48b883ce81e300148a1804f01a6009c20e8547080e003407588eb0766016c2f991430c321204152851f0be603c418080f50b7641dc241891481e3105480290a1213a423c8518fd51d4e3e4408480f108aa05040c940f58be60c042dd9077090629a40828ef314350016002805381a617cc0278027083a151c041841b001a03ac1628dcf0ed6032405180f9092619e415e859b0c310016006919f01a603d4013805301f20f3c2068103000a1054790815511f1040e20e8547020504165ac831916b5014e00685f3009e467c06980f5004e10742a380eb0c32201447580a300a60404081d21703610406002841517363c840aa88e881eb034c29e802681a7003406980eb8be61cea073c8731211034e2f98447001a013c05e80f90c32034c2d280e70a0639ac27c40e78be6111c2218057009e003405e80f90c32034c2d2818f02ea16842de858b002a03dc073919f0d2e13f407586b301ea35a46a681011b3e36c4625824507e22542080c213037209fc0ff92bf0eaa0ac46a440f59b22311c6be8d89036e35da075c6af06421342069c5f3088e02f4064c0f92441025e5c48b83179e03aa041c6af0c7a466a027c0c9063e1abc02780270712003434b80970d12020c467881903a1020e34b841b0712020c4cb8248812f013c013853d0be6032418f86af009e009c1c4800d083a106c84980970d2e08ec00f802f03a60744823812f01ca17cc30c84a3190603e48a1838d078e16f42ac85c71006183c0ab802b060218cc477894700d62172064c697030e17cc027800d01761acc013841b223e0e2420e8407242e18f4752801f24160cac24f85f30f86147c064861901f2450c55a84c6819318f4752801f0bfa09242de83c7228638dc401863d06560cdc0648823170220fc2cc8e1d0bda284a064d3271a8102ee27f8026809f17cc34b804f0d660c8c6a5404f8be6013c22340a584963652027c00d0be602f422180cf01a203e405185f30c32198411d80331fe60f1a006c5f30d2e0ccc11f800d02e6013c3598017017609e413880a500be186205dc00d0be60ccc34b804f0d660f2c11f80bb04ba111a05dc0170c7a0ccc43085f304ea0c1405282730c31013e199800d02e61b248fb80c9014e013c0ba80bb01a6122438680f50bee23c207ac33301761a9c00686c923ee03240b9823f01a6122438680a7009e13f42f9869701ea19dc38840f58d2e0ccc88f86c9017600348fb80c9014a05cc11f80d30b5e420401580a7009e06c42f983010b92110c34484031122402409d890e81d30bbc14740dd93263fc44ca40d3801a1ad205dc00d0d9247dc064833302e6029411a86b501c9013e19985090ca21b04150400d847e0ccc2f9869709fe106c00680bb009e1aca05dc3330c7a005c9058e632336127c05280ba809f106c11f8099009e14f4244404f801a107411f84ff01320ccc2f9804f235600d430d80a72285013e199827904c6029c11b8034801b08fc1c4841d083613fc04c86970666447c2f9802f003a0b342e2920b2336127c24480a504f2450c06e86a7022e003429a867b115604042c183a12406013c7d1400d859a482c00e802f0b8a045c36480d30019037634b83cb1d0d034e166920b003a00bc2e286970d4e045c0d790df0a6a19ec0a7858307420abc18e40c98be6111a05dc3330be609d413c9143046e186a05ac16723b61dd44a985210a4a0d9c1b5833b04a61bf2059c50f03b902a60af83371cc9028648885e5014217fc48585bb121e4b5c33286bb102a33943f0838d1206145c2888907120a12fc8a18c3904ce1032050c0a90a2e028448340a98bca157c3488e1d0e0a101c1c6874c81430fac16d8511084a2412042c1dd010a1a5c48489110bfe0f9c2f982e70fd6205438b92d711f2243c33d865d223e001c47688730de60c64112840711f6111c22182c500ae025616782e8810b24240ee8561122217fc1f3866b0be6021417387eb102a165496b83cd121e1b1430c93390bde3bfc1f89148810b0f9c2c58bad0112) (q (ReplayFast.packedGroup 6 0x162c0578a9b2342206c3f78a9d149a07742ff852d009a208c0fa8a39066e19ec00740b3866e245a057ca9d0b16171c05786750b822a540ee85ff016602dc67c88bf106d02de034833703fa1f52059ca5f10060f6453e40af9446293454e8969015b012c0ee40a38bce3682050c1dd013f1a4487f406b8b6a2a52034c069153601ac042c5bb152d01ae03580690b822a6a035c1dd152a4c9404290eb00d628e2042c9bb044a15c499286f30bfe2a72034ca9d0d1e26ec0ee80690bd201ac55f40699376077451c8225153a01a43328803190a021454a8c390d021ddc4aa8814810b26ec0348803190a124486d904080d741040028c8480d307742f486bb1539019e02b86d680cb0c242174063800a236a02fc06500be242400480a100c6017e03588ff00be243c2b885bb12160214473406580ca2444480809f0b8201a4033890a813f0194488806b11fe028c0ee4065813e24040358064813f0b3c487805f1212002405040658852019448380091212017c285890e80cb244447f842900ca242404f85c1121d027e33e890f11fe027c02f89090012241c5bd881d0fae2c6c05089008147243c02f89090012240c483868f014224042f3853e8143241c0ee80a112122444051890f0cca19fc40d88130fde454433285b51216239c2b085ff0a5a0e4c0fc859525a2147c47c83cd1ae22412050c91100d623fc051805f0142243c056848f096a447c92987f2815b017c48788ff0142241c481851303222412051c06b11fe027c48788e70b76242c2e0808500d623fc04f890f0b76242c2e089010a16019a04fc05f09b22424004890680d7171c487805f118d019648085150ae21a3c03280699212017c2dd890e80cf242402f890f0b8e23fc48185190231017e33e805e80cb181c485405f9222243c02f890b0cca10e41c685bd11fe0e64367890280bf07742af85e5121e00ac47e914f102a204c90291511222017c2ff806680bf243c332806911d9014e60c8ab1001a295498d8a40809f028c5dd404b8bfe1c5c41d90ae801f0b1417d400d83ba17fc5584009985217c432f86c9001e161c004914315661acc008804e8013003c2da85f10cbe1b240048619001a3aec0f292c1069a001c3e2400d8d9217c40048619001e170c05f85870b82075c05b8a0d11ae04e47ab804b001a20bc62986c2801b170c02f804a8013019400786c90a82161c2e180bf04ae184c2f885b50c7202b402983cb04c21b4c07f85c1066a0f2c1308855270e47fc30985b50b861d24506817907ca0024015800c80cb0b8c00786c90a82161c2e180bf04ae184c2f885b50c7202b402983cb04c221548fa405f8e4220ba029c697245a488c99d87910f961d443c3876f0ee643b421b87fb02d6023c076806508f9003e2e086c90aa2014c0d381a90b6a17c4364800f00d611b401c805f0a96031455480bd017602bc23b83cb066a14cc0598f8d013d02ee2da806b0a96017c05d40bd8b6a014c0d3800f0352017c035854b0179031606080bd88be02ee2f88314801f014c2f886c90c32003c06081a70a6e02ea007c6c90be2170c30c8053034e16d429b80bb001e469c58a83870b1102ee6e4848908bd003e36485f10c32014c0d381a90a6e12bc29985c321da48b41e5800706fe1b4c8ff80b3001a05e40c2800e801b17c430c91ff0b860cc4004864f0602202c00640b3867a05f41df83ad11d5028e47285e2813f29dc55880b31521014e1848053163e001c029865f0d9203fc2f885c3011205fc359406b81aa035c30640538d9217c430c85b50be20d3406f81aa8097264c7ab8b9713c22d7404f82ab192a0952007c01d00621d24321400d88e2299a002c00d000a1aac029800f003e0b1475280bb00961d32007c00d009617cc02980a3017a0014364804b00a6028c010801f0d8a00ac00686ab0836009c2a38ea50c9e003c0f5806b0d3e4c9c180903c8147028c8a1406b8b5e068c3ce400f8be616d4007858880a7012c00280530189012e00286c923ee012c1dd83a9001a1aac1dc83af00d613dc36286a7101a172204bc66b115101ae017884c80a7001436486ab0d4e0034074404b812e180c069800d000a17cc3648097017a0344223805701ee467c35581730c22185c02983cd10060e348fb86c50d4e1a5c28f80e5084e13dc2aa85c5092e05d40e581c51a36203433d802b1552012c03583b101ba1e3c841406b98320bb40358825261645443f88c150ce2304206ec9410bb22e02025c02b071a012c1d880dd02ca25045c0894511ba41bc4c940dd869215ac06e40d3801a17cc04b80bd00a60f340754097800a184402983cd0d92003436286ab0d4e1a5c20e809701d1012e40182ed0095025e00f83bd07661724013854707123a94322864f0b662f9c1c54053800a1b24401838d001a1b1435585f30c2e034c00f8021077a017402b8447004e151c75282c50056014c18093270f9e025c155909481a7034c013860301a7034c0028617001a1b2436285f301e2039600286c90d56003435380e502e61a5c2f980bd01a2109c0ba8497019e184436280330bee0dec1d183810b9220642a187f881e31aac35380e502e61a5c05e80d1084e05d424b880323ee13dc01a861f162a03c42aa88b7038a346c425867b00562aa44c789ab12ae269c4cf897d068a375a078c0bd01a22c54075c49725b2) (ReplayFast.packedGroup 6 0x298403289e2822b300c0328a0482271a14340866725ae19f45c085bd10a5043e5fd8476810302044a7410b81024b9a083c0812521040e5828b11045a2bfa074c5c7152103860f58022818f0024941409199be30ec0a28cb4811f170c00489308117468c85290988103022c04092d7114d022e0458815240a223c57d81dc811b0da4031408b8012205400787231399020643e808110d6227c2e0885901160384449874f111d020645381dd018e0204046808f10ee0c5c43e4081913e0244047808081c316ec44f40c78666227c62480c71a39035e08f805e81031da43fb85e10b76224a037cb2b16ca3be45ed40658bda01940ed805502de0e340eb805500461b3c43c8dcd0d261a544b3800512b901962f6830d00ab145c007404f8136266c5ec8b6713de19642ee403b984a00b4367857b00ca006c612803b0d9e123c0168041098e198c264851f0a5e46540d7814f0aae11c453086b100aa00ac2f5804e8077006c180803a80cb006c00386610ba2108201dcc25005a00ec2bd86ce807700ec7958c25005a006c82d905d08620154032905907de417a032d05d0082415c1fa905e80830dec020405580562e5a029c4c909e6131201dcc250d9e006c2ab828722e2034414886f9005a001c02092cf06f611bc33184210992147c247852f005a006c01592831bba246c027402d800e00b4210805500361b3c1da803b00562a8a01dc68900aa01940408bd300a606bc029801b060e354c03286cf076a001c4308557076e0e943448c2502520444087806f01c2391c82d803b09ea102c2c8914a80770d6c01d408180ca1b3c1da800710c2014c00d8307076e0e9461c83c3035e04a4083853d022201be08b8c570075019600d802a80ab1b3c247867307fa131a029c6cf00aa0e9424786d1000e02044528c250d1201bc0168007091e19841bc80530bea0192029c68901d2008c1da86630ce6014a040c3a5076a001c430882a80df01541d283b5091e1b44003806f1ab21552037c02d076a123c36886610dfe19dc33986630d1203a400d83b50056014e4238aa92506155c02940558d12006c1fe8c0500de0204230805481030ff40378c25076a001c4308125074a123c368802d0036189c27b82370dbe3f0c22681d480df30941da848f0da2006c037835b036a07ba037c6890036001c33080e9033e07142fa87371d75019e9078119006901568f583630e86127c137402d80361a6434486970d9e077c04e84610c7e123c1bc8b151e69006e24784b5091e006c60d802d00ce3092016c01b01ae015496d92cb08d200b402c83e100de1a8c350869723da396c91481a30e82216c040855880df4b6c1f0867b091e19848c28d6b1d0e187408a402da5964b6c234801b01ae015433d848f0cc21a241bc83db07421a8434b858523da040c25b401ba5b61b3c1fe806f0156035c566801b005901be05592db00aa19ec24786890bf61b3c25b83bb0216054403782f68217001c19c80d700aa19ec24784c717f20dec28f8469234e0f1408986a10d2e16148f6810b04e20a6c72d81a310b5044e2478661006207ea02dc05b00cd0196032817681af170c02a80d7030a347a06bd33100221a5c350848f184a12d41d681df013a035c96c83e317f21614081ce5b100e48c206bc48f10524b62055cc25091e4b243678067806204a2032c01f0ba901563678055058e0b240328093006a192c43287b307520b1400382f9015501960038055058e0b1464486d680ab0b1c162800700ba019a021c2c9005e19ec032935e806304e4014c055005219ec944856d003a26a40188e5302063a1c2db8308806300a402a812b01ae0074018867b251215b416490f9078a1e64115804281af007401783b903dd00a602a8031003a00a4017867b10de035c1fb9289022611a409886990d461a942c291ed24523f74135862a826319ec16486612512126c2d3818a8207126c164887102fe093206bc65f00aa00744378031005200bc33d812b2512044c0c5818502050156018801d005200bc33d8627026e04e48d68495026201540a880d70225015624d82c9005e360402a4131803a00a4017813100221d2209cc67b07fa4a2209bc02f005200c4313801d0cf6075c09b81512512044c1fe80d78cf64a24234849b059200c400e8029005e12542b689a9030a035c61a405580aa477209bc871003a00bc014867b2512044c234927c8263197c44387f4825f07742f489b2824715743b34119838e07141a791aa820f13f42ef41058b8225aa081c91d07c6123c0948029022246f406bc58d01ae161426191ec82030f041e38057072903e67438cb281eb314c40140f1861204ec02f40ed8a0e44242f58bd081d73e1c76940e989221d8409840e58bca2afa06fc11f12c9018e03187c681bb0bf415140d78706118c914883081ab196421d40d388060a12062c49906b102fe1728874817b17cc16540bb8d42222205bc00914c100463508010815f00f420288e2810b46a4582406b84562232007c085153600ac0578a5f03ba003c54b888b00d616d454a80b70cc2297c0078a9700d2137c6128907000e123c09392cb024a147c2a18841153902de2f286610d221a146e68815190a1f7c34b84911bee0e3425c88b31c1206bc184831280d7297c4018a7d07b201aa042c00f010902be00785bd152d003e0578a9b0056)))) (q (q (ReplayFast.packedGroup 6 0xf049ac837b158e10a465583f7087e343c66f80c100e23652071cff70131034e721809907e2395a060c5ab012901d6077807480e3093c03840bf802e37bc62880d91bd502e600b8390816b18d431d84c4812b025405a8c47042e35da05ac2190869025600b8c511afa08546d1404f843249aa024c0171afa03bc03b814519d500f601e8c5d0092311a01ec03f007a361a00bc04f002e1d8c32e83010cbe07ac6bf88e1012a45bc08d83451bf9013e3b1863d009e0a5414988f6809f005c42a91bf23fe320c6218017237e18ec02783790132197c0f582a50cba35046b4932711c20fec620811a809f013c32f86350cba18ec1ae85c881674c9c65f404f809e02cc00b82a50cbe19740f5830126d600047058d7f012a00f410a88e11ebe0824779811a809f02cc00b865f0c7a18ec47b81eb0da60a54991885510864b6458a91430cc2200c32f865d00464c9c61085d7009d02ce00b80b3052603f415c40b39a520a4c00b865f0cc2082c00f802f237e02cc096863301ce3502059c661052646fc93340a1867e25fa04cc099016a298a04cc1dd013225843f580b314d21c5c50d409981321704530865901720282059ca690cd602fc05c80990b822984489855d01a607742f2869b01821ccc11080b281a729a4064c5ff03b903064798732817f02642e080b91eae29844b08123136502e604c851b059e296a05bc69d19f2189421e883904261fb42cb40b58b7602665338099016a3d5c0ee80b701ca29a205aca671eae1a7405a8a610056010440a81dd01724aec52d40b99182010205ac00901331af453380990cae3d5c05a8041102a04bc3ec40b594ce3d5c50d8669025e371204cc0990022298204cca670cae3d5c0158041102e1af444c86d48127010440a8803011f195c441408b89a6022a042c341045d01f601181d7008220543ef86150b2501be2f481dc80af1a4c9434047a08a1522022cdbf1ad6099419c4019887e0402008c5c1003216d402280570012170400885c30b6a006c4018f8d10be3e148d08815103e1f643bf800f03ba011c2f3806f14f2291c2ff804c80af00642c081e503ce197c34c807d0b82006401585b5155200442c381e50666233418081170001011e51980b91461004602b80090032011c04280110b0e16040f281e70b6a197c00d8baf100614c405e80b5011e0aec16e809301321112047c041102a1d940ee811517ea17fc2e691d1147902160238011003216040f281e70cbe01f202bc047002200642c081e503ce197c02b807da2b622ba02bc5b50b82217a025ca5514822ac400688c2808f170400c85b5008b39fc1808001005604c2014c0050db2009a00cc5f900960ccc2da80290ad21f6c02385c30b820024042802b06022aa402280191d8201f44a04045801216d42e08047010a012c01585f9066600a42b487db06020004554804500ae141432780810ace190432680050022170c0478fcd20aa0b5c5868b110bfe040a047c65f01c620d472d84ca810b00a428285f900960ccc19c80470ace018c2da8445014e16fc2e1856c805317e4023804b0666015c19c85c30b8200242bf83ab07720ef406984f7010202141448029198a04aa042c04b0bf20ccc19c8047077a0eac27b83b90b82015c0048081010a0c24047905e810b0024023804b0bf20ccc02b8339077a0eac27b808101a615fc2e085b502aa0c044648237017e0752040c3330d3e1ef416181b111aa0d5c1954057856e4c72025c04700ae17e42da804b0102185c00880070795020613c826f0d5608cc30c89cf088d015e02580070dad012e02b804b008e029c04985050b7e170c2da856c80c306540404057800e011c1dc857f0096024c44385c31c46170400885b50bf20f2c30b82631a5a23dc7ee8c33033600bc144815701e1012e2e18e23008e00442fc865f081e16d42fc804b1a5a098c44a404b8b8200ac38380470b6a2aa41ad80090b86090c015801900ae2e044a089451d82012c5f840579dbe0d2487d90d3226601844b089ab12fa263c4d2827f01de11cc44d8527020d011e2e187cd008e006c8f8800700ae16d42fc865f010a069435940578b861f3402385f90c2e1aac13c801b23e24cbc350865f0afe015c3a182dd058a0be2042c0c90e85011e2e083010bf216d42e180c1026602149a08e23008d030669683a71d16098c30c40858b86002406085c10b6a0004042897100022aa40fc8ad915ce11d407541338b6a15a410685c10602030400081319552045e4b881f9145504567c1800f0a46292c0268a36816b010440f877f103a1f5c40a87bf0f561c8c40180bd15262a1c0078a571486228c26780b50e69044e14e91210c19042e3498afc81e703cc229810a81c3001407040d58cae3d5c36a40bd8082205432b87d90d761c72045c4d914f901a61628355040e23da020c0690d92468402085f30e1e1c9c05e8c29037e14dc23d860b040e186404582b50c0a110a020c11300824b5c8d080690d0a04cc08a8719022e2e645dc80d51741045e2698bc717e60c0c09e41158012006c36781f10045010603480090d0a4b5c53084d317da006c61286cf25b6117c02041138b7a4682034c6850226006c08a84d900d1045608a86810cce4b5c08b811525ae16e453441178b862ed208ac11300361a14340866725ae045426c81170b7a283c0328c0e822f) (q (ReplayFast.packedGroup 6 0xbc0198699058a1c0c19b8367015e15bc0448017017a04348278b7d127500ce017869f04161a7c90c802b01b2200c020881f0efe20743eb86e717f2147c00780df146a2a1c77c8a48805f1a7c071802b003e00bc01982c7008a07240e1808911ee019c90c404580560b1c019869f0f7a0114071800701b2200c020881f0efe20743eb80230bf6039c60f88f723da1ea404682a5092e0dac00b80bd14920434007852301bd039e0cd849d11a1011607180070089038e01580e30a3e390400b80e5154a148c00740e580ca003c29189c481c703640158041103a1f5c071800f00ca200c06f89b681c7200c020881d0fae003c53f80df899e1522023c8030116011c00740d9805619ec00d92cb091e067487e8d9d01b2163c410802281b7022c04c837907be0a6206cc697016901d603a81ee81a7001400b40cd8d1e374a065c59f0b5201b2062c9c512e628b452b821b155503062d18016817f037c47340bb83e61562001c003017502e60018918816b000c1a840b3800621ea057c0030189029600185a6812b000c4424091800608a2046c00325650226001860e80f3000c75d407780062c8a03ac003230901c600186b280db000c3294013800600bc5d781f7002645f2010c01f004215ba030c5e91389005600a8a248073195c538859307b9007626d8098802f005c525801d00722a444b3910b144216ec54980ad151901461cc8098807300e40308050803b007402f4061802e292c0308a9301b628da033c33300cd018600188850e49007600e8039802e0024545401d949600e400e8a93013204fc0158041102a207c391877f1df228dc036868909d60d0453d81830312135c0af806080db00e4028ca9303661a3c1b2873914d900e600e80e90131007602886f5003a2a440d984df0cfe207436e80390295018652581b30cfe207c3bf8367066e42ec7aa90d904a6288473289b880a3007409f84eb14962a441a081b309be19fc5498815103a05c486c87230dba060c0a4818d021222b40b6403f91a63a0200ec13f002e3cbc17f801707ce04fc4b38073001216ec545818b068229ec275839909aa1a3200bc03f003a005c09f86730d99005e01f8051007e005c1678a7a802f00fc2e08a8b003a2884549800f1496005c4b3401d807e1b1400e842300bd007601f8051027e06bc4b3800f07ce136c0398ea31c4621bc7048089003a03340bc8d3680a3171c04c403f807e2a42027c011011a46ca01fc5b1190a00ac0ee8d6f008220543ec803f0bca00445454049800618da01fc1dd0bd226e201ec5c3013100e60398966806f076c10f4017899a19b428d8399068a4af46f287790ef61f7c3d5875f096212ac08e81210c5a18c4243857905be0b840ec8060802b0b440154003807200f401b80170d5e1ab400a8147000500569748036800700dc7118037002a00fc0a88049009e000c05280490cbe19749934003802e32fc663824f0005013e32e89c2807f012400a8037002e197c357865d0cc21ab41158e5304f2032c01f80b28093005401b804902a61974184404982c6005401b86a70cc200f404c804902a2337c2ac808a809300dc356822b055a008a01fc0370cc205440954015802a00f601b84011e8d0056705803d1c0a0054707403d9c16026401e83e91c0500f601b865f0cc21ab402883c1078e0df47118446802b00dc00a84011c060fd404c4037806e3d1a01cc0170d4e1ab430c403780e202d428f80170cbe1abc353865d0d5a00dc2de86190bfa00e411e8d2d00ea311a01cc0170d4e1ab403886190b7a02d401c86350c7a0bec9b5803780e20f9c00b86a70d5a186497885bd07fa00dc71a8df31cae00fc01e8d950172013c06c86eb1c9e1d5c15881131bb100f600b8df300e216f41f3865f0d4e1ab40f587ff0486218c6de403780e20ff432f8661049600dc01f803d0fa2334a01bc24b00e2005c1fe85bd25e21a9c356865f0cc201243719247006e07ac74387ff048602bc70b80170122331c66d8347198100de01b8071002e1a9c35686190bfa16f405a851f0cbe1abc32e806d022601d613893271f06046a036c037049602d465f8ceb028a2af496f8d18809301c41f380170cbe198403b813f028a024467b80f9009e012201bc0170d4e1ab430c85fd00e20ff422180bf00ea092c00b807125e20f9c32f866100da1e94958803700ee01e409f809101f2025201bc037007902fe05a851f0cba1984401872717bd01d600b86a70d5a058430c406d802e01c497883e70cbe01b40f58243006e02bc03a807107ce005c6f78ce71bd502be03883e7002e02ba01bc6ad0886092c00b865f0d5e00dc01f841719a60a446af40af9bce218c6d6407590c636d46738db880db005c978803d012a01b405f80c100e20f9c04a80790dd61d5c371923b248e341c6c68db5028a2af405786b7129a34c41688dd11176386a036c07107ce005c978803d012a01e4371923b0caa379c6158dad1b0e340c13f8863129a05140368074818301c41f3801725e2025403c86ed0f4e1b8c91d865f0cba02fc6738db91b22342c13f8863129a02bc0a2807504862c84993407181a601c404c80c107e60fec71f40d380e2026406080170d4e1ab430c8015264103060388099002e1a9c356861918d20fbc1fa8c61002a3172038cc6d016a005c32f866101a611a40718df31c6a) (ReplayFast.packedGroup 6 0x19419b81dd00220184023404d806a019419b81d703ba00440308691007b002c7c68803007a1a2c026403580ea0ccc0088861000a3a1c3d9811900c600d4053805d088901d60ee8011001617941998005002e1a4c03280290e1a0a947c6880300e901be008800a809b01bc53e40478d22155c023804c80eb0cdc026d1650071000603a8000805307743488065066e00a404c804d0022002c2ab80610abe011c01e83970e090136032802901320cdc0028017009a0774348801100f6002c2ab85e50daa1eb4007855700164404037d2f5149100f64bf803c80530774192806506660044005806f000a00a402684e70e9901be2de806d0022155c005822100ca011c0ee85e5001a2272032c5f5066602cc00b86930d92012402b800900161a6421081dd00de157c032870480fb01ec01dc011007501ee00881dd00161b3c002804d09cd002e0058aa280eb002c08b404b8016012a037c00b018d0036005800c80db002c554406980164c9a033c00b174d019600584a680c3002c94140578016211a02ac00b04bd013e005809a809b002c75f404780163772022c00b114101060058a76807b002c5b3403980162952019c00b148100be0058a848057002c55840238016270a010c00b12e1005634c82c500d9004e19b832e8017002c0158041103e1dfc0108015002207742f48013135d00560108015001600440118ce10022001400b800f03ba00f40304023801600440158041103e1dfc40e87d7002a00bc01185c3000a013c04c80170116292453e92e3187e27e2011c00b00223384010c02b002a00848208041011e2052010c02b0082205432b8021017a1f640028f848043005402a401981a21a6408740158012002e00c800b002a0e3c35d400b8016145c2888017004218045e64021804211640074021804200cc28d80228067002c53f402380160902010c015001601bc4de4015802a00660058aa4802b077400580150bea00840118019001628ea00cc6c900160064527402380421b242fa92d7102e002c1998049016600e400b4021801e00ac96b881322a200cc19b91d50a3e00840118e41002d00ce0108023002e1a5c24b85170d7601f43cb8033011223dc0e780cb0add00ce2fa800710c20b1c35d80070d2e01f411880710d96029c3544023a09e00f4005801b0b59008696b881322a2205c332800b0e5a0ccc01582c50042005c96887c10b961c02010c02b00420cdc16283330d321c0c47b849701950086015800500460b1434c92d7102645448ea851f0cf6125c0448075185a0294010402f92e600cc008802e807b133c5bd881d0fae30fa017c68f005e195c01e802b008220542948948807b00cc01e92d7103a1f5c017804509b2001461f8016808b25cc0158041103e1dfc4ae8ef912bd00ce005896a805f003c005800912d5002e015802f0016008a017c1d70c42010200cc041103e1dfc966917b0099002e005802b008220543ef81dd0bca37dc1c6802f000a03d400c402f8082205c01780168017011401581dd0bca002c2fd80b3012a00ca022c007001500ce02088150cae006c042402f8cae042c007401f8a06005a009c9b11df22712005c0130a82019400589af0026150403289c50056004c2a080650082207c3bf8ef91361006632b87d90d76484a009c571001e0e3c009800b066a00ac0208815003e195c00c401f8d2e024200cc057002d004e0158041102a1f7c40b802303ae078c00985eb0afa0e7400c8f2d17ae26da00cc5eb0cae0062009c02b0046075c0f18041102a1f7c2b882d918be26d45398bd70cf20d942c78f2c8017007c0158041103e1dfc40e87d71026454440a82d10ae2019400586570026027c18588f513ae21b4500836706d613741e8854d0502065c07984091c7a0d4c96886bb002e00144f54013803e019400986be803f00ac00580ab003e005c28886930056010440a800b17ae00ac020881504da26dc3d58dab09ae017a00fc02b058a002c04492170ab6057c00f80050056010440a87230fbe15c401181d70aea1a742e7829f023e060a00fc459092215c4011902d0a3a12da00cc38d07ba314c00b400b8056010440a87df0016008c0eb86148017002c344809900261c9400b86930056010440e87d7102a15c432b80650d7e1f6443385e509b230fc50940138ae20382005c02b0082205c0058571107a035407083408017004c2b8800a802700ac020881d0fae019400784cf06c226d48ed80e501a5002e614800b0032153c29b802b0832069c33d801f002617cc003915900920244263807b24b9007e01181eb000e01e42fa807b01710066387800a8027002c0f5845f0045002e017802b0cf6002c0098fa300d207b410280190361004e005802f01b200ac33d869f24320bd41789243058e0de404c81cd185a147c023400b805e0364015814f001619ec3de8803008220743eb801307aa147c0ce80db0a92003a009c67b00261944419928c80270bac34f92190cf607843de91ed0026007c84b8019036206740e684c88033073442240138cf607842868013212e081401a400b80560364005880301c20e3c05e400b80560b14017867b03c20364003808101ee03fc42283df0032002c2ce85ab011223dc00b83370082207c3bf83670126043482780ec805f0364401802b0082207c3bf881322a219ec33e80e3000e))) (q (ReplayFast.packedGroup 6 0x1244b140098002002c004400f92e6001600780050022003454f400f801600040038013001e006400f800500222a940568a250006017c0198e19025600fa009c011000e162c0028aa5019200840018a25002a0d140094021800200142a08047003f00040028011154a29fc00f800300be002c017401f800e00145128345001a007454f8015002742bc16088390c5e11aa002c001001a002c0028a87155601442ae801f0026000c02f802f00421ebc3f185730d3a01fc346402180024a3c5434013803e004c2fa8005001a2aac00b8a2d03f200843ee87e70fd21cfc314917b0439008600080050016009c543401f800200140058a8700a20094000800d000a2aac005803300be000c5168013150e014400387dd0eb6498c0148868802700040058005150e01440068007138a031401080030066017a002c0010016003400380230006017c0198005003e26dc54080131d19007e002800b0046000c02f8033001a001c028802f004226fc2ae802b0ae61a7400f868c8057000c02f87e50f624a3a010cddb00271cf401b40058016003400280130002008454040058002002c0158021000900ae064866b000e00a419f80b68053000400b80790eb9008e00980010ae20074003800b001a008c857883710721f7c3f686291502009e02880259bee0772011c001143e00860288868800f002c0038011149d001e0068a5114ae00042ae895f1492014400389b10bda21fc2be87dd0fd203245038a190006006a003c0110002293c0ee895f001629240288df70fba1fa42af800d14a22fd45038a190006000402f85f5002e2924005802f000e01ac3f98070803f000400d826c803b00340648a9f003a226432c868f003e0d144bf80138002004a00fc0c914a10076064800d144d002602880048007000c004401b80be007c00e82430256006c008800b03d6008c0028973005e1a3c28d80211f2a094412790748043146c0104023848600440f5800b00be007c00e812b055600cc01181db14fe00bc38a92e280473e3c99c8e7480430dac3bc8bd712d5007e02f8a49003a04ac4af801f0032002c019802f007d007e0d78da5001d007600e800d0636004405f86e11c31007606b8a488037196c002400385fa000a00cc6c70005005e3628002802b13045124005800a004e401851100350016002801114fd00160098a7d002e000c885800300361a4c3638a4912ca00542e385bb136e2a04003800514d6024421680bb0031005e0098a7d150e231450f866d14920d1432c848d0bca005a00dc0c10005005e524870f0a3e4af45794013950e1a3c524801312ca26dc00acbd721dd004e32c8013002a005c2f2899c802f29243848978802b000c00986c50d1e292432c899d0846179405f80a100c2260a009c0030bea1b143478a490a82196400a8a1f0026179405080771469004e00186c50b8e001c21181af025601ac49f93050025005632c88990e11004e0198e7280231704001400d8b76000a005c5c7000500266c58002800b17ac00240038002000a002c04d0d05000e01c8f8d0009000616780010016015c01a86ce8003309400682cf0006123c00485b500da004436783010026014c00a80cf041e000200ad33f262e0572009c0d10f7a03ea008c009001a0b3c0018e09007900362e185bd059e01b4016805700d2002c2ae8689009e158c01540038006170438f8c25000619ec00d848f00220444018800d0aca1d24486400d8022003402140118252003661281250cf6123c0068003030a005496d92cb08d2006c09a80b10022005c2c28029096a02740438bfb267d00460068003030a123c33d8015008a0e6c008804b00d900362e18003984a0034367805b01ba108c96d83fd0005003602b801d184a007c05586cf25964b6c093838d0a3e0dec0098c25003607ac0a880690ee20114006401380aa155c022802b0026010200fc01d00aa002c367872b00da15741c6801b0d12013c02b803a803b123c010801d0d9e4b2c15492da803b155c00e872b259601b428f801b00ae008c015809703b9007634c8557091e0094022800f001a017c00e8057001e00ac066851f0a46009c00f4041801600943ac87e3091a188c2b9402988ca00a201ec05f035e0c1c39740218cf60052002c03d000a008c02b80090056002c3478bd7004100f601e868f005500f60028023001e009462c80218ef20082019c073013100be26a8098805313944d140178d2e005a008c67703c10016002803300ae00e401580250d1e00442ab80a080434b8c010402583ba17a42f2806f0045003605a8058800b077434883330d320044015800b0aae17942af80570fb21d643e987f7004a0884100800d00da001400b80a30082024403d800f187e16f45a9400580ae004400581dd0aae179434887590fc617d419980050166010403e8c37005d00962ab86910016179402b88270e521f6441b86d50abe00e401585f500520ccc196832902be0aec16280830cda0d1450a88010a3e00940318017167a0014059803d001e075c66c877480c700ac19986990e3612140078421005d018606180a925e9015e03380610e4e015a030c06100ce1164288801680c3146c017405d820a0082026c3970131011e09581af1c323e2a01dc069102100d627381dc805300a4032807b007600a619985f50052013413882a5006a) (q (ReplayFast.packedGroup 1 0x32463f4001801e0014003800100be000c4ad801100ba007400490af106e1f7c01240018002003c3478017000a04fc006805d12ca25b400d835f1292) (ReplayFast.packedGroup 0 0x4003800f000a2574006896d0cd6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41618 : (runProg 6 (evenMask 217) (s41618,get4 s41618 0) p41618).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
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
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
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
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [57] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h75 h78 h84 h90 h96 h104 h107 h108 h110 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s41618 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3823,(R Z7301 u16 16),(R u1 Z3 1)⟩,⟨Z943,(R Z5294 u117 117),Z943,Z943⟩,⟨(R u116 Z1854 116),(R Z5839 u117 117),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2839,(R Z6536 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R Z188 u84 84),(R (R Z4266 u26 26) u90 90),(R (R Z7480 u16 16) u104 104),(R Z188 u84 84)⟩,⟨(R u7 Z1137 7),(R (R Z5377 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2056 u56 56),(R Z6036 u75 75),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z6744 u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4788 u26 26) u90 90),(R Z7714 u108 108),(R Z386 u104 104)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R Z5487 u127 127),(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨Z2339,(R Z6200 u75 75),Z2339,Z2339⟩,⟨Z3388,(R Z6884 u75 75),Z3388,Z3388⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z5102 u84 84) u96 96),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u65 Z1695 65),(R Z5636 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2590 116),(R Z6364 u28 28),(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3620,(R Z7064 u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3866,(R Z7353 u28 28),(R u65 Z23 65)⟩,⟨Z1023,(R (R Z5319 u26 26) u90 90),Z1023,Z1023⟩,⟨(R Z1920 u117 117),Z5899,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2938 57),(R Z6586 u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z270,(R (R Z4308 u26 26) u90 90),(R (R Z7526 u28 28) u104 104),Z270⟩,⟨(R u71 Z1174 71),(R (R (R Z5404 u26 26) u90 90) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2136,Z6076,Z2136,Z2136⟩,⟨(R u126 Z3195 126),(R (R Z6788 u16 16) u104 104),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u14 Z458 14),Z4807,(R Z7758 u28 28),(R u14 Z458 14)⟩,⟨Z1479,Z5527,Z1479,Z1479⟩,⟨Z2403,Z6252,Z2403,Z2403⟩,⟨Z3451,(R Z6911 u75 75),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5168 u84 84) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1735,(R Z5671 u127 127),Z1735,Z1735⟩,⟨(R u116 Z2644 116),Z6404,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3689,(R Z7118 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3903 u84 84),(R Z7405 u16 16),(R u1 Z40 1)⟩,⟨(R Z1075 u117 117),(R (R Z5338 u26 26) u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1957,Z5968,Z1957,Z1957⟩,⟨(R u121 Z2955 121),(R Z6636 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4428 u96 96),(R Z7588 u28 28),(R u7 Z312 7)⟩,⟨(R u57 Z1251 57),Z5429,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6118,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R Z3234 u64 64),Z6823,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z548,Z4866,(R Z7826 u104 104),Z548⟩,⟨Z1558,(R Z5562 u117 117),Z1558,Z1558⟩,⟨Z2454,(R Z6294 u16 16),Z2454,Z2454⟩,⟨Z3517,Z6976,Z3517,Z3517⟩⟩,⟨⟨(R u1 Z830 1),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1759,Z5711,Z1759,Z1759⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6440,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3737,(R Z7169 u108 108),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4171 u84 84),(R Z7454 u16 16),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1113,(R (R Z5357 u26 26) u90 90),Z1113,Z1113⟩,⟨(R u7 Z1997 7),Z6002,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6692 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4646 u127 127),(R (R Z7623 u104 104) u108 108),(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),Z5458,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2264 u43 43),Z6168,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3341,Z6856,Z3341,Z3341⟩⟩,⟨⟨(R u14 Z602 14),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5600 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u57 Z2518 57),(R Z6322 u16 16),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3579,(R (R Z7027 u104 104) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R Z885 u26 26),Z5256,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u107 Z1805 107),(R Z5767 u127 127),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2745,(R Z6496 u28 28),Z2745,Z2745⟩,⟨Z3778,(R (R Z7234 u75 75) u108 108),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3833,Z7314,(R u1 Z7 1)⟩,⟨(R Z964 u84 84),Z5301,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1876,(R Z5848 u117 117),Z1876,Z1876⟩,⟨(R Z2850 u56 56),(R Z6548 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4286 u26 26) u90 90),Z7494,(R Z192 u84 84)⟩,⟨(R u7 Z1145 7),(R (R Z5390 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2093 57),(R Z6044 u16 16),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u116 Z3115 116),(R Z6758 u75 75),(R u116 Z3115 116),(R u116 Z3115 116)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4793 u26 26) u90 90),Z7722,(R u1 Z398 1)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),(R Z5499 u117 117),(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R Z2346 u110 110),(R Z6212 u75 75),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3422,Z6888,Z3422,Z3422⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),(R (R Z5111 u84 84) u117 117),(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨(R u65 Z1703 65),(R (R Z5648 u96 96) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2611,Z6374,Z2611,Z2611⟩,⟨Z3644,(R (R Z7077 u16 16) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R Z7365 u104 104),(R u65 Z28 65)⟩,⟨Z1041,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1041,Z1041⟩,⟨Z1924,Z5922,Z1924,Z1924⟩,⟨(R u57 Z2942 57),Z6602,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4312 u26 26) u90 90) u127 127),(R Z7547 u104 104),(R Z294 u78 78)⟩,⟨Z1187,(R (R Z5410 u26 26) u90 90),Z1187,Z1187⟩,⟨Z2151,(R Z6084 u104 104),Z2151,Z2151⟩,⟨(R u126 Z3201 126),Z6799,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4827 u96 96),(R Z7777 u104 104),(R (R Z487 u78 78) u90 90)⟩,⟨Z1495,Z5534,Z1495,Z1495⟩,⟨Z2417,Z6260,Z2417,Z2417⟩,⟨Z3456,(R Z6928 u108 108),Z3456,Z3456⟩⟩,⟨⟨Z802,(R (R (R Z5189 u84 84) u117 117) u127 127),Z802,Z802⟩,⟨Z1743,(R Z5686 u127 127),Z1743,Z1743⟩,⟨(R u116 Z2648 116),(R Z6412 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3707,(R Z7131 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4026,(R (R Z7419 u16 16) u108 108),(R u1 Z45 1)⟩,⟨Z1080,(R (R (R Z5342 u26 26) u90 90) u96 96),Z1080,Z1080⟩,⟨(R Z1975 u110 110),Z5976,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u121 Z2959 121),Z6652,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4468 u96 96) u127 127),(R (R Z7592 u28 28) u104 104),(R u71 Z318 71)⟩,⟨(R u121 Z1277 121),(R Z5436 u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R Z6130 u28 28),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6833,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R (R Z5057 u26 26) u84 84) u90 90),(R (R Z7845 u104 104) u108 108),(R (R Z569 u16 16) u28 28)⟩,⟨Z1563,(R Z5577 u117 117),Z1563,Z1563⟩,⟨(R (R Z2477 u16 16) u64 64),(R Z6302 u16 16),(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,⟨Z3524,(R Z6992 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u65 Z847 65),Z5214,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1763,Z5730,Z1763,Z1763⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6460,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3753,(R (R Z7184 u75 75) u108 108),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4190 u26 26) u90 90),(R (R Z7463 u16 16) u104 104),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1118,(R (R (R Z5362 u26 26) u90 90) u127 127),Z1118,Z1118⟩,⟨(R u71 Z2021 71),(R Z6010 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3022 57),Z6724,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4753 u84 84),(R Z7646 u28 28),(R u7 Z335 7)⟩,⟨Z1374,(R Z5463 u127 127),Z1374,Z1374⟩,⟨Z2299,(R (R Z6176 u16 16) u75 75),Z2299,Z2299⟩,⟨Z3355,(R Z6864 u104 104),Z3355,Z3355⟩⟩,⟨⟨Z612,(R (R (R Z5081 u26 26) u84 84) u90 90),Z612,Z612⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5609 u96 96),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R (R Z6330 u16 16) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3594,(R (R Z7043 u28 28) u75 75),Z3594,Z3594⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5261,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1819,(R Z5775 u117 117),Z1819,Z1819⟩,⟨(R u62 Z2781 62),Z6508,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3784,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3854,Z7326,(R u1 Z15 1)⟩,⟨Z969,(R Z5308 u117 117),Z969,Z969⟩,⟨Z1893,(R Z5858 u117 117),Z1893,Z1893⟩,⟨(R u120 (R u116 Z2909 116) 120),(R (R Z6556 u28 28) u108 108),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4294 u26 26) u90 90),Z7505,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R (R Z5395 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2115 121),Z6052,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6771,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4798 u26 26) u90 90) u127 127),(R (R Z7737 u28 28) u108 108),(R u65 Z421 65)⟩,⟨Z1464,(R Z5508 u127 127),Z1464,Z1464⟩,⟨(R u62 (R u14 Z2358 14) 62),(R Z6224 u75 75),(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3428,Z6892,Z3428,Z3428⟩⟩,⟨⟨(R u7 Z720 7),(R Z5130 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1714,Z5655,Z1714,Z1714⟩,⟨Z2632,(R Z6382 u104 104),Z2632,Z2632⟩,⟨Z3651,(R Z7085 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R Z7383 u104 104),(R u65 Z32 65)⟩,⟨Z1049,(R (R Z5328 u26 26) u90 90),Z1049,Z1049⟩,⟨Z1928,(R Z5934 u104 104),Z1928,Z1928⟩,⟨(R u57 Z2947 57),(R Z6610 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z298 u78 78),Z4350,(R (R Z7557 u104 104) u108 108),(R Z298 u78 78)⟩,⟨(R Z1205 u56 56),(R (R (R Z5417 u26 26) u90 90) u127 127),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2162,Z6098,Z2162,Z2162⟩,⟨(R u126 Z3208 126),(R Z6808 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4842,Z7784,(R (R Z492 u78 78) u90 90)⟩,⟨Z1499,(R Z5541 u127 127),Z1499,Z1499⟩,⟨(R Z2427 u43 43),Z6270,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3498,(R (R Z6942 u16 16) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R (R Z808 u78 78) u96 96),(R (R (R Z5195 u26 26) u90 90) u96 96),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1750,(R Z5697 u127 127),Z1750,Z1750⟩,⟨Z2659,Z6422,Z2659,Z2659⟩,⟨Z3713,(R Z7140 u104 104),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4122 u84 84),(R Z7438 u16 16),(R u65 Z65 65)⟩,⟨Z1089,(R (R (R Z5347 u26 26) u90 90) u96 96),Z1089,Z1089⟩,⟨(R u7 Z1984 7),Z5986,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2963 121),(R Z6660 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4500 u117 117),Z7599,(R u71 Z322 71)⟩,⟨Z1341,Z5443,Z1341,Z1341⟩,⟨Z2255,Z6136,Z2255,Z2255⟩,⟨Z3321,(R Z6842 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z586,(R Z5061 u84 84),Z586,Z586⟩,⟨Z1578,(R Z5586 u127 127),Z1578,Z1578⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R Z6310 u16 16) u28 28),(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,⟨Z3545,Z7003,Z3545,Z3545⟩⟩,⟨⟨(R u65 Z854 65),(R Z5231 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1768,(R Z5734 u117 117),Z1768,Z1768⟩,⟨Z2731,Z6470,Z2731,Z2731⟩,⟨Z3758,(R (R Z7196 u16 16) u75 75),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4253 u26 26) u90 90),(R (R Z7469 u16 16) u104 104),Z160⟩,⟨Z1124,(R (R Z5367 u26 26) u90 90),Z1124,Z1124⟩,⟨Z2031,Z6020,Z2031,Z2031⟩,⟨(R u121 Z3046 121),Z6732,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4773,(R (R Z7678 u104 104) u108 108),(R u7 Z341 7)⟩,⟨(R Z1388 u75 75),Z5468,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2313,(R Z6184 u75 75),Z2313,Z2313⟩,⟨Z3373,(R Z6870 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z638,(R (R (R Z5086 u26 26) u84 84) u90 90),Z638,Z638⟩,⟨(R u1 Z1666 1),(R (R Z5613 u96 96) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,(R Z6338 u16 16),Z2560,Z2560⟩,⟨Z3610,(R Z7053 u16 16),Z3610,Z3610⟩⟩,⟨⟨(R Z915 u90 90),Z5270,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1825,(R Z5784 u117 117),Z1825,Z1825⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6516 u104 104),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3801,(R Z7272 u75 75),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3861,Z7344,(R u65 Z19 65)⟩,⟨Z982,(R (R (R Z5314 u26 26) u90 90) u96 96),Z982,Z982⟩,⟨Z1898,(R (R Z5871 u117 117) u127 127),Z1898,Z1898⟩,⟨(R u120 (R Z2928 u104 104) 120),Z6576,(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4299 u26 26) u90 90) u117 117),Z7516,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6062 u28 28),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6775 u108 108),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z436 u75 75),Z4802,(R (R Z7749 u28 28) u104 104),(R Z436 u75 75)⟩,⟨(R Z1472 u30 30),(R (R Z5517 u96 96) u117 117),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2365 62),Z6238,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3439,(R Z6896 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z733 71),(R Z5140 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1726,(R Z5662 u127 127),Z1726,Z1726⟩,⟨(R Z2637 u52 52),Z6392,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3668,Z7101,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3883,(R (R Z7388 u104 104) u108 108),(R u1 Z36 1)⟩,⟨Z1070,(R (R Z5333 u26 26) u90 90),Z1070,Z1070⟩,⟨Z1940,Z5956,Z1940,Z1940⟩,⟨(R u121 Z2951 121),Z6626,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4392,(R Z7578 u28 28),(R u7 Z305 7)⟩,⟨(R (R Z1229 u84 84) u96 96),Z5423,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2187 u110 110),Z6108,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3230,(R Z6814 u108 108),Z3230,Z3230⟩⟩,⟨⟨(R Z517 u43 43),Z4852,(R (R Z7808 u104 104) u108 108),(R Z517 u43 43)⟩,⟨Z1554,(R Z5550 u127 127),Z1554,Z1554⟩,⟨(R u107 Z2434 107),(R Z6278 u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3505,(R Z6955 u108 108),Z3505,Z3505⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5200 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,(R (R Z5704 u117 117) u127 127),Z1755,Z1755⟩,⟨(R u116 Z2695 116),(R Z6430 u104 104),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3729,(R Z7154 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R (R Z7446 u16 16) u28 28),(R u65 Z69 65)⟩,⟨Z1104,(R (R Z5352 u26 26) u90 90),Z1104,Z1104⟩,⟨(R u7 Z1992 7),Z5994,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6676 u104 104) u108 108),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4562,(R Z7614 u108 108),(R u71 Z327 71)⟩,⟨Z1359,Z5452,Z1359,Z1359⟩,⟨Z2259,Z6148,Z2259,Z2259⟩,⟨Z3328,Z6849,Z3328,Z3328⟩⟩,⟨⟨(R (R Z595 u75 75) u108 108),(R (R Z5072 u84 84) u127 127),(R (R Z595 u75 75) u108 108),(R (R Z595 u75 75) u108 108)⟩,⟨(R Z1600 u96 96),(R Z5593 u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u110 110),(R Z6314 u16 16),(R (R (R Z2506 u104 104) u108 108) u110 110),(R (R (R Z2506 u104 104) u108 108) u110 110)⟩,⟨Z3559,(R Z7018 u108 108),Z3559,Z3559⟩⟩,⟨⟨Z868,Z5247,Z868,Z868⟩,⟨(R Z1791 u43 43),Z5741,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2740,(R Z6478 u108 108),Z2740,Z2740⟩,⟨Z3763,(R Z7209 u75 75),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4260 u26 26) u90 90),(R (R Z7475 u16 16) u108 108),Z164⟩,⟨Z1128,(R (R (R Z5372 u26 26) u90 90) u127 127),Z1128,Z1128⟩,⟨Z2052,Z6030,Z2052,Z2052⟩,⟨(R u121 Z3059 121),Z6739,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4784 u26 26) u90 90),Z7699,(R u71 Z363 71)⟩,⟨(R Z1392 u75 75),Z5482,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2320,(R Z6192 u75 75),Z2320,Z2320⟩,⟨Z3382,(R Z6875 u104 104),Z3382,Z3382⟩⟩,⟨⟨(R Z647 u78 78),(R Z5092 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u1 Z1678 1),(R Z5630 u96 96),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2584 u52 52),Z6354,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3615,Z7059,Z3615,Z3615⟩⟩,⟨⟨Z926,(R Z5276 u127 127),Z926,Z926⟩,⟨Z1833,(R Z5828 u117 117),Z1833,Z1833⟩,⟨(R u126 Z2816 126),Z6532,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3808,(R (R Z7279 u75 75) u108 108),Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3824,(R (R Z7303 u16 16) u108 108),(R u1 Z4 1)⟩,⟨Z954,Z5296,Z954,Z954⟩,⟨(R u116 Z1860 116),(R Z5842 u127 127),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2842,(R Z6538 u28 28),Z2842,Z2842⟩⟩,⟨⟨Z189,(R (R Z4269 u26 26) u90 90),(R (R Z7485 u16 16) u108 108),Z189⟩,⟨(R u7 Z1139 7),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2083,Z6040,Z2083,Z2083⟩,⟨(R (R Z3094 u28 28) u64 64),(R (R Z6749 u16 16) u75 75),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4789 u26 26) u90 90),(R Z7718 u104 104),Z387⟩,⟨(R (R Z1443 u90 90) u96 96),Z5488,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R Z2342 u110 110),(R Z6202 u75 75),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3390,Z6885,Z3390,Z3390⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R Z5105 u84 84),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨(R u65 Z1698 65),(R Z5641 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2596,Z6366,Z2596,Z2596⟩,⟨Z3632,(R (R Z7072 u16 16) u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3868,(R Z7356 u28 28),(R u65 Z25 65)⟩,⟨Z1030,(R (R Z5320 u26 26) u90 90),Z1030,Z1030⟩,⟨(R Z1921 u117 117),Z5906,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2939 57),(R Z6588 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z286,(R (R (R Z4309 u26 26) u90 90) u127 127),(R Z7530 u28 28),Z286⟩,⟨(R u71 Z1175 71),(R (R Z5406 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2140,Z6078,Z2140,Z2140⟩,⟨(R u126 Z3197 126),(R (R Z6789 u16 16) u108 108),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4812 u127 127),(R (R (R Z7759 u28 28) u104 104) u108 108),(R Z464 u26 26)⟩,⟨Z1481,(R Z5528 u117 117),Z1481,Z1481⟩,⟨Z2404,(R Z6254 u28 28),Z2404,Z2404⟩,⟨Z3452,(R (R Z6913 u75 75) u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5171 u84 84) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1739,Z5681,Z1739,Z1739⟩,⟨(R u116 Z2645 116),Z6406,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3690,Z7122,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z3978 u84 84),(R (R Z7413 u16 16) u28 28),(R u1 Z41 1)⟩,⟨Z1076,(R (R (R Z5339 u26 26) u90 90) u127 127),Z1076,Z1076⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5970 u16 16),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u121 Z2956 121),(R Z6638 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4430 u96 96),(R Z7589 u28 28),(R u7 Z314 7)⟩,⟨(R Z1256 u26 26),(R Z5430 u127 127),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z6122,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨(R Z3235 u64 64),(R Z6825 u108 108),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z550,(R Z4867 u127 127),(R Z7827 u108 108),Z550⟩,⟨Z1559,Z5564,Z1559,Z1559⟩,⟨Z2455,(R Z6296 u16 16),Z2455,Z2455⟩,⟨Z3519,(R Z6977 u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5206 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1760,(R Z5713 u117 117),Z1760,Z1760⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6448,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3738,(R Z7179 u75 75),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4172 u84 84),(R Z7455 u16 16),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,(R (R Z5358 u26 26) u90 90),Z1114,Z1114⟩,⟨(R u71 Z2016 71),Z6004,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3018,(R Z6700 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z332 71),(R Z4648 u127 127),(R Z7633 u28 28),(R u71 Z332 71)⟩,⟨Z1368,Z5459,Z1368,Z1368⟩,⟨(R Z2267 u43 43),(R Z6170 u75 75),(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3351,(R Z6858 u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u14 Z603 14),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R Z1605 u127 127),(R Z5601 u96 96),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u57 Z2525 57),(R Z6324 u16 16),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3589,(R Z7033 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z887,(R Z5257 u127 127),Z887,Z887⟩,⟨(R u107 Z1808 107),(R Z5770 u117 117),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2772,Z6498,Z2772,Z2772⟩,⟨Z3780,(R Z7242 u75 75),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3835,(R Z7322 u28 28),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R Z5302 u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1879,(R (R Z5849 u117 117) u127 127),Z1879,Z1879⟩,⟨(R u120 Z2858 120),(R (R Z6550 u28 28) u104 104),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4288 u26 26) u90 90),Z7495,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5391 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2100 57),Z6046,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3120 u108 108),(R (R Z6759 u75 75) u104 104),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4794 u26 26) u90 90),(R (R Z7723 u104 104) u108 108),(R u1 Z404 1)⟩,⟨Z1447,(R Z5502 u127 127),Z1447,Z1447⟩,⟨(R u62 Z2351 62),(R (R Z6214 u75 75) u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3424,Z6889,Z3424,Z3424⟩⟩,⟨⟨Z705,(R (R Z5114 u84 84) u127 127),Z705,Z705⟩,⟨(R u65 Z1704 65),(R (R (R Z5649 u96 96) u117 117) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6376,Z2613,Z2613⟩,⟨Z3645,(R (R Z7078 u16 16) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R Z7366 u108 108),(R u65 Z29 65)⟩,⟨Z1044,(R (R Z5325 u26 26) u90 90),Z1044,Z1044⟩,⟨Z1925,Z5923,Z1925,Z1925⟩,⟨(R u57 Z2943 57),Z6604,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R Z295 u78 78),Z4313,(R Z7548 u108 108),(R Z295 u78 78)⟩,⟨Z1193,(R (R (R Z5411 u26 26) u90 90) u127 127),Z1193,Z1193⟩,⟨Z2157,(R Z6086 u108 108),Z2157,Z2157⟩,⟨(R u126 Z3203 126),Z6800,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4828 u96 96),(R Z7778 u108 108),(R (R Z489 u78 78) u90 90)⟩,⟨Z1496,Z5537,Z1496,Z1496⟩,⟨(R Z2423 u43 43),Z6262,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3458,(R (R Z6936 u16 16) u28 28),Z3458,Z3458⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R Z5192 u84 84) u127 127),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1744,(R Z5689 u117 117),Z1744,Z1744⟩,⟨(R u116 Z2649 116),Z6416,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3708,(R (R Z7132 u28 28) u104 104),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4034 u117 117),(R Z7427 u16 16),(R u65 Z62 65)⟩,⟨Z1082,(R (R (R Z5344 u26 26) u90 90) u96 96),Z1082,Z1082⟩,⟨(R (R Z1976 u104 104) u110 110),Z5978,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u121 Z2960 121),(R Z6654 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4474,(R (R Z7593 u28 28) u108 108),(R u71 Z319 71)⟩,⟨(R u121 Z1279 121),(R Z5438 u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R Z6131 u28 28),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨Z3317,(R Z6835 u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z5058 u84 84),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1565,Z5579,Z1565,Z1565⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z6304 u16 16),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3525,(R Z6993 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u65 Z849 65),Z5223,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1764,(R Z5731 u127 127),Z1764,Z1764⟩,⟨Z2722,Z6462,Z2722,Z2722⟩,⟨Z3754,(R Z7185 u75 75),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4191 u26 26) u90 90),(R (R Z7464 u16 16) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1119,(R (R Z5363 u26 26) u90 90),Z1119,Z1119⟩,⟨(R u71 Z2022 71),(R Z6012 u104 104),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3029 57),Z6725,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4754 u84 84),Z7654,(R u7 Z337 7)⟩,⟨Z1376,Z5465,Z1376,Z1376⟩,⟨Z2304,(R Z6178 u75 75),Z2304,Z2304⟩,⟨Z3357,(R Z6865 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z615,(R (R (R Z5082 u26 26) u84 84) u90 90),Z615,Z615⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z5610 u96 96),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),(R (R Z6332 u16 16) u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3595,(R Z7044 u75 75),Z3595,Z3595⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5262,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1820,Z5777,Z1820,Z1820⟩,⟨(R u62 Z2789 62),Z6510,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3786,(R Z7259 u75 75),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3858,(R Z7328 u108 108),(R u1 Z16 1)⟩,⟨Z971,(R (R Z5309 u117 117) u127 127),Z971,Z971⟩,⟨Z1894,(R (R Z5859 u117 117) u127 127),Z1894,Z1894⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6560 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4295 u26 26) u90 90),Z7506,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5396 u26 26) u90 90) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2117 121),Z6056,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6772,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4799,(R Z7742 u28 28),(R u65 Z422 65)⟩,⟨(R Z1469 u30 30),(R Z5511 u96 96),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2360 62),(R Z6232 u75 75),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3430,Z6893,Z3430,Z3430⟩⟩,⟨⟨(R u7 Z722 7),(R Z5136 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1720,Z5656,Z1720,Z1720⟩,⟨Z2633,(R Z6384 u104 104),Z2633,Z2633⟩,⟨Z3661,Z7089,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3880,(R Z7384 u108 108),(R u65 Z33 65)⟩,⟨Z1050,(R (R Z5329 u26 26) u90 90),Z1050,Z1050⟩,⟨Z1931,Z5942,Z1931,Z1931⟩,⟨(R u57 Z2948 57),(R Z6612 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4372 u96 96),(R Z7568 u28 28),(R u7 Z302 7)⟩,⟨(R Z1207 u56 56),(R Z5418 u96 96),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2171,Z6100,Z2171,Z2171⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6811,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨Z499,(R Z4845 u117 117),(R (R Z7787 u104 104) u108 108),Z499⟩,⟨(R u126 Z1535 126),Z5544,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u107 Z2428 107),Z6272,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3500,(R Z6949 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R Z809 u96 96),(R (R Z5196 u26 26) u90 90),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1751,Z5700,Z1751,Z1751⟩,⟨Z2665,Z6424,Z2665,Z2665⟩,⟨Z3715,(R Z7141 u108 108),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4123 u84 84),(R (R Z7440 u16 16) u108 108),(R u65 Z66 65)⟩,⟨Z1092,(R (R (R (R Z5348 u26 26) u90 90) u96 96) u117 117),Z1092,Z1092⟩,⟨(R u7 Z1986 7),Z5988,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2964 121),Z6664,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4516,(R Z7601 u108 108),(R u71 Z324 71)⟩,⟨Z1352,Z5444,Z1352,Z1352⟩,⟨Z2256,Z6138,Z2256,Z2256⟩,⟨Z3322,(R (R Z6843 u28 28) u104 104),Z3322,Z3322⟩⟩,⟨⟨Z589,(R Z5065 u84 84),Z589,Z589⟩,⟨Z1579,(R Z5588 u96 96),Z1579,Z1579⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R Z6311 u16 16) u28 28),(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,⟨Z3546,(R Z7004 u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u65 Z856 65),(R Z5234 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1787 u43 43),Z5736,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2732,Z6472,Z2732,Z2732⟩,⟨Z3759,(R (R (R Z7198 u16 16) u75 75) u108 108),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4255 u26 26) u90 90),(R (R Z7470 u16 16) u108 108),Z161⟩,⟨Z1125,(R (R Z5368 u26 26) u90 90),Z1125,Z1125⟩,⟨Z2035,Z6026,Z2035,Z2035⟩,⟨(R u121 (R u107 Z3047 107) 121),(R Z6733 u16 16),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4778,(R Z7691 u28 28),(R u7 Z344 7)⟩,⟨Z1389,(R Z5469 u117 117),Z1389,Z1389⟩,⟨Z2316,(R Z6186 u75 75),Z2316,Z2316⟩,⟨Z3375,Z6871,Z3375,Z3375⟩⟩,⟨⟨Z641,(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),Z641,Z641⟩,⟨(R u1 Z1672 1),(R Z5615 u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2581 u52 52),(R Z6340 u16 16),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3611,Z7055,Z3611,Z3611⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5271,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1827,(R (R Z5785 u117 117) u127 127),Z1827,Z1827⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6518 u108 108),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3803,(R (R Z7273 u75 75) u104 104),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3862,Z7345,(R u65 Z20 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5315 u26 26) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1899,Z5878,Z1899,Z1899⟩,⟨(R u57 Z2933 57),Z6578,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z247,(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z7518 u108 108),Z247⟩,⟨(R u71 Z1169 71),(R (R Z5401 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6068,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 Z3181 62),(R (R Z6783 u16 16) u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z440,Z4803,(R (R Z7750 u28 28) u108 108),Z440⟩,⟨Z1475,(R Z5519 u96 96),Z1475,Z1475⟩,⟨(R u62 (R u14 Z2367 14) 62),Z6240,(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3443,(R Z6897 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z739 71),(R Z5146 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1727,Z5665,Z1727,Z1727⟩,⟨(R u116 Z2640 116),Z6398,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3670,(R Z7103 u108 108),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3884,(R Z7394 u108 108),(R u1 Z37 1)⟩,⟨(R Z1072 u117 117),(R (R Z5334 u26 26) u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1943,Z5958,Z1943,Z1943⟩,⟨(R u121 Z2952 121),Z6628,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4405 u117 117),Z7581,(R u7 Z306 7)⟩,⟨Z1235,Z5424,Z1235,Z1235⟩,⟨(R (R Z2188 u108 108) u110 110),(R Z6110 u16 16),(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨Z3231,Z6818,Z3231,Z3231⟩⟩,⟨⟨(R Z518 u43 43),Z4853,(R Z7809 u104 104),(R Z518 u43 43)⟩,⟨Z1555,Z5559,Z1555,Z1555⟩,⟨(R u107 Z2438 107),(R Z6280 u108 108),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3506,(R Z6961 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5201 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R Z5707 u127 127),Z1756,Z1756⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6432 u104 104),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3732,(R Z7158 u104 104),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4130 u84 84),(R (R Z7447 u16 16) u28 28),(R u65 Z70 65)⟩,⟨Z1105,(R (R Z5353 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z5996,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6680 u104 104),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4582,(R Z7618 u104 104),(R u71 Z328 71)⟩,⟨Z1360,(R Z5453 u127 127),Z1360,Z1360⟩,⟨Z2260,(R Z6150 u104 104),Z2260,Z2260⟩,⟨Z3333,Z6850,Z3333,Z3333⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R (R (R Z5073 u26 26) u84 84) u90 90),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R (R Z1601 u96 96) u127 127),(R (R Z5594 u96 96) u117 117),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2507,(R Z6315 u16 16),Z2507,Z2507⟩,⟨Z3572,(R Z7022 u104 104),Z3572,Z3572⟩⟩,⟨⟨Z877,Z5248,Z877,Z877⟩,⟨(R u107 Z1793 107),(R Z5746 u127 127),(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨Z2741,(R Z6480 u108 108),Z2741,Z2741⟩,⟨Z3764,(R (R Z7217 u28 28) u75 75),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z165,(R (R (R Z4262 u26 26) u90 90) u96 96),(R Z7476 u16 16),Z165⟩,⟨Z1129,(R (R Z5374 u26 26) u90 90),Z1129,Z1129⟩,⟨(R Z2053 u56 56),Z6031,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6741,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4785 u26 26) u90 90),(R Z7701 u108 108),(R u71 Z365 71)⟩,⟨(R Z1393 u75 75),Z5483,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2332,(R (R Z6194 u28 28) u75 75),Z2332,Z2332⟩,⟨Z3384,(R Z6877 u104 104),Z3384,Z3384⟩⟩,⟨⟨(R Z649 u78 78),(R Z5095 u84 84),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R u65 Z1689 65),(R (R Z5631 u96 96) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z6356,Z2585,Z2585⟩,⟨Z3616,Z7060,Z3616,Z3616⟩⟩,⟨⟨Z935,Z5285,Z935,Z935⟩,⟨Z1836,Z5830,Z1836,Z1836⟩,⟨(R u126 Z2818 126),(R Z6533 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3818,(R Z7280 u75 75),Z3818,Z3818⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R Z7310 u28 28),(R u1 Z5 1)⟩,⟨Z958,(R Z5297 u127 127),Z958,Z958⟩,⟨(R (R Z1866 u104 104) u108 108),Z5845,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2848 u56 56),(R Z6542 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4270 u26 26) u90 90),(R Z7487 u16 16),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z5380 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u57 Z2089 57),(R Z6041 u16 16),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z6754 u28 28) u75 75),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4791 u26 26) u90 90),(R Z7719 u108 108),(R u1 Z389 1)⟩,⟨(R (R Z1444 u84 84) u90 90),Z5492,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R Z2344 u110 110),(R Z6208 u75 75),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3412,(R Z6886 u16 16),Z3412,Z3412⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R Z5107 u84 84),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨(R u65 Z1700 65),(R (R Z5642 u96 96) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2598 116),Z6368,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3633,(R Z7075 u16 16),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3873,Z7362,(R u65 Z26 65)⟩,⟨Z1032,(R (R Z5321 u26 26) u90 90),Z1032,Z1032⟩,⟨(R Z1922 u117 117),Z5910,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2940 57),Z6592,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z289,(R (R (R Z4310 u26 26) u90 90) u127 127),Z7532,Z289⟩,⟨Z1182,(R (R (R Z5407 u26 26) u90 90) u127 127),Z1182,Z1182⟩,⟨Z2147,Z6080,Z2147,Z2147⟩,⟨(R u126 Z3199 126),(R Z6790 u16 16),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z470,(R Z4813 u96 96),(R (R Z7765 u28 28) u108 108),Z470⟩,⟨Z1484,Z5530,Z1484,Z1484⟩,⟨Z2405,(R Z6256 u28 28),Z2405,Z2405⟩,⟨Z3454,Z6920,Z3454,Z3454⟩⟩,⟨⟨(R Z754 u75 75),(R Z5176 u84 84),(R Z754 u75 75),(R Z754 u75 75)⟩,⟨Z1740,(R Z5683 u117 117),Z1740,Z1740⟩,⟨(R u116 Z2646 116),Z6408,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3691,(R Z7124 u108 108),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4006,(R Z7416 u16 16),(R u1 Z42 1)⟩,⟨Z1077,(R (R (R Z5340 u26 26) u90 90) u96 96),Z1077,Z1077⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5972 u16 16),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 Z2957 121),(R Z6640 u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4440 u96 96),(R Z7590 u28 28),(R u7 Z315 7)⟩,⟨(R u121 Z1274 121),(R Z5433 u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),Z6124,(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6829 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z555,Z4887,(R (R Z7833 u104 104) u108 108),Z555⟩,⟨Z1560,(R Z5565 u127 127),Z1560,Z1560⟩,⟨Z2459,(R Z6298 u16 16),Z2459,Z2459⟩,⟨Z3521,(R Z6978 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5207 u26 26) u90 90) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,Z5715,Z1761,Z1761⟩,⟨(R u116 Z2706 116),Z6452,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3739,(R Z7180 u75 75),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4176 u84 84) u117 117),(R Z7461 u16 16),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1115,(R (R (R Z5359 u26 26) u90 90) u117 117),Z1115,Z1115⟩,⟨(R u71 Z2018 71),Z6006,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3019 57),Z6708,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4707 u127 127),Z7637,(R u71 Z333 71)⟩,⟨Z1369,(R Z5460 u117 117),Z1369,Z1369⟩,⟨Z2295,(R Z6172 u75 75),Z2295,Z2295⟩,⟨Z3352,(R Z6859 u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u14 Z606 14),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5603 u96 96),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2535 121),(R Z6326 u16 16),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3591,(R Z7037 u75 75),Z3591,Z3591⟩⟩,⟨⟨Z897,Z5258,Z897,Z897⟩,⟨Z1814,Z5772,Z1814,Z1814⟩,⟨(R u62 Z2777 62),Z6500,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3782,(R (R Z7248 u28 28) u75 75),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3837,Z7323,(R u1 Z13 1)⟩,⟨(R Z967 u84 84),Z5305,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1885,(R Z5852 u127 127),Z1885,Z1885⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z6552 u28 28) u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4290 u26 26) u90 90),(R Z7497 u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),(R (R Z5392 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2102 57),Z6048,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3124,(R (R Z6760 u75 75) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z405 1),(R (R (R Z4795 u26 26) u90 90) u117 117),(R Z7735 u28 28),(R u1 Z405 1)⟩,⟨Z1459,(R Z5504 u117 117),Z1459,Z1459⟩,⟨(R u62 Z2354 62),(R (R Z6216 u75 75) u104 104),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3425,Z6890,Z3425,Z3425⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5119 u84 84) u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,(R (R Z5652 u96 96) u127 127),Z1712,Z1712⟩,⟨Z2626,Z6378,Z2626,Z2626⟩,⟨Z3647,(R Z7079 u16 16),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,Z7367,(R u65 Z30 65)⟩,⟨Z1046,(R (R (R Z5326 u26 26) u90 90) u127 127),Z1046,Z1046⟩,⟨Z1926,Z5926,Z1926,Z1926⟩,⟨(R u57 Z2945 57),Z6606,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z296,Z4316,(R Z7552 u104 104),Z296⟩,⟨Z1199,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1199,Z1199⟩,⟨Z2159,Z6090,Z2159,Z2159⟩,⟨(R u126 Z3204 126),(R Z6801 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z490 u90 90),(R (R Z4837 u96 96) u127 127),(R Z7782 u104 104),(R Z490 u90 90)⟩,⟨Z1497,(R Z5538 u117 117),Z1497,Z1497⟩,⟨Z2425,Z6264,Z2425,Z2425⟩,⟨Z3489,(R Z6939 u16 16),Z3489,Z3489⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z5193 u26 26) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1746,Z5691,Z1746,Z1746⟩,⟨Z2655,Z6418,Z2655,Z2655⟩,⟨Z3710,(R (R Z7133 u28 28) u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4042,(R Z7428 u16 16),(R u65 Z63 65)⟩,⟨Z1083,(R (R (R Z5345 u26 26) u90 90) u96 96),Z1083,Z1083⟩,⟨Z1977,Z5980,Z1977,Z1977⟩,⟨(R u121 Z2961 121),(R Z6656 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4490,(R Z7594 u28 28),(R u71 Z320 71)⟩,⟨(R u121 Z1280 121),(R (R Z5439 u96 96) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2253,(R Z6132 u28 28),Z2253,Z2253⟩,⟨Z3318,(R Z6839 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z583,(R Z5059 u84 84),Z583,Z583⟩,⟨Z1566,(R Z5582 u117 117),Z1566,Z1566⟩,⟨(R (R Z2480 u16 16) u64 64),(R Z6306 u16 16),(R (R Z2480 u16 16) u64 64),(R (R Z2480 u16 16) u64 64)⟩,⟨Z3531,(R Z6995 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z851 65),Z5224,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z5732,Z1765,Z1765⟩,⟨Z2723,Z6464,Z2723,Z2723⟩,⟨Z3756,(R (R (R Z7192 u16 16) u28 28) u75 75),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4237 u117 117),(R Z7465 u16 16),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1121,(R (R Z5365 u26 26) u90 90),Z1121,Z1121⟩,⟨(R u71 Z2023 71),(R Z6014 u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3031 57),(R Z6726 u104 104),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4768 u26 26) u90 90),(R Z7673 u104 104),(R u7 Z338 7)⟩,⟨Z1378,Z5466,Z1378,Z1378⟩,⟨Z2308,(R Z6180 u75 75),Z2308,Z2308⟩,⟨Z3359,Z6868,Z3359,Z3359⟩⟩,⟨⟨Z625,(R (R (R Z5083 u26 26) u84 84) u90 90),Z625,Z625⟩,⟨Z1659,(R Z5611 u96 96),Z1659,Z1659⟩,⟨(R u121 Z2548 121),(R (R Z6334 u16 16) u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3596,(R Z7047 u75 75),Z3596,Z3596⟩⟩,⟨⟨(R Z913 u84 84),(R Z5264 u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1822,(R Z5778 u127 127),Z1822,Z1822⟩,⟨(R u62 Z2790 62),Z6512,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3787,(R (R Z7261 u75 75) u108 108),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3859,Z7335,(R u1 Z17 1)⟩,⟨Z973,(R Z5312 u127 127),Z973,Z973⟩,⟨Z1895,(R Z5862 u127 127),Z1895,Z1895⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6568 u28 28),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4297 u26 26) u90 90) u117 117),(R Z7512 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),(R (R Z5397 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2119 121),Z6057,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6773,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4800 u96 96),(R (R Z7743 u28 28) u104 104),(R u65 Z430 65)⟩,⟨(R Z1470 u30 30),(R Z5513 u96 96),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2362 62),(R Z6233 u16 16),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3434,Z6894,Z3434,Z3434⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5137 u84 84) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1723,(R Z5659 u117 117),Z1723,Z1723⟩,⟨(R Z2634 u52 52),(R Z6386 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3663,(R Z7091 u108 108),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3881,Z7385,(R u65 Z34 65)⟩,⟨Z1051,(R (R Z5330 u26 26) u90 90),Z1051,Z1051⟩,⟨Z1934,Z5950,Z1934,Z1934⟩,⟨(R u121 Z2949 121),(R Z6614 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4382,Z7572,(R u7 Z303 7)⟩,⟨(R u120 Z1212 120),Z5420,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2183 u108 108) u110 110),(R Z6102 u75 75),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨Z3228,Z6812,Z3228,Z3228⟩⟩,⟨⟨Z514,Z4847,(R Z7798 u104 104),Z514⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),Z5545,(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨Z2429,(R Z6274 u104 104),Z2429,Z2429⟩,⟨Z3501,Z6953,Z3501,Z3501⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R (R Z5197 u26 26) u90 90),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1752,(R Z5701 u127 127),Z1752,Z1752⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6426,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3725,(R Z7148 u108 108),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4124 u84 84),(R (R Z7444 u16 16) u28 28),(R u65 Z67 65)⟩,⟨(R Z1102 u30 30),(R (R (R Z5350 u26 26) u90 90) u96 96),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1987 7),(R Z5990 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2965,Z6672,Z2965,Z2965⟩⟩,⟨⟨(R u71 Z325 71),Z4524,(R Z7608 u108 108),(R u71 Z325 71)⟩,⟨Z1353,Z5447,Z1353,Z1353⟩,⟨Z2257,Z6144,Z2257,Z2257⟩,⟨Z3323,(R (R Z6844 u28 28) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z593 u75 75),(R (R Z5069 u84 84) u117 117),(R Z593 u75 75),(R Z593 u75 75)⟩,⟨Z1590,(R Z5591 u96 96),Z1590,Z1590⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z6312 u16 16) u28 28),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3547,(R Z7005 u108 108),Z3547,Z3547⟩⟩,⟨⟨Z859,(R Z5236 u96 96),Z859,Z859⟩,⟨Z1788,(R Z5737 u127 127),Z1788,Z1788⟩,⟨Z2735,(R Z6474 u104 104),Z2735,Z2735⟩,⟨Z3760,(R (R Z7205 u28 28) u75 75),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4258 u26 26) u90 90),(R Z7471 u16 16),Z162⟩,⟨Z1126,(R (R (R Z5369 u26 26) u90 90) u117 117),Z1126,Z1126⟩,⟨Z2041,Z6028,Z2041,Z2041⟩,⟨(R u121 Z3048 121),Z6734,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4780 u117 117),(R (R Z7693 u28 28) u108 108),(R u71 Z361 71)⟩,⟨(R Z1390 u75 75),Z5471,(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2318,(R Z6188 u75 75),Z2318,Z2318⟩,⟨Z3378,Z6873,Z3378,Z3378⟩⟩,⟨⟨Z644,(R Z5088 u84 84),Z644,Z644⟩,⟨(R u1 Z1674 1),(R (R Z5616 u96 96) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2582 u52 52),(R Z6348 u16 16),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3613,Z7057,Z3613,Z3613⟩⟩,⟨⟨Z917,(R Z5273 u117 117),Z917,Z917⟩,⟨Z1829,(R Z5788 u127 127),Z1829,Z1829⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6520 u108 108),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3805,(R (R Z7274 u75 75) u108 108),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3863,Z7347,(R u65 Z21 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5316 u26 26) u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z1902,Z5890,Z1902,Z1902⟩,⟨(R u57 Z2936 57),Z6580,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z259,(R (R Z4306 u26 26) u90 90),(R Z7522 u28 28),Z259⟩,⟨(R u71 Z1171 71),(R (R (R Z5402 u26 26) u90 90) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z6070,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u62 Z3191 62),(R Z6786 u16 16),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u14 Z447 14),Z4805,(R (R Z7754 u28 28) u104 104),(R u14 Z447 14)⟩,⟨Z1476,Z5524,Z1476,Z1476⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6244,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3445,Z6898,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5153 u84 84) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1729,(R Z5668 u117 117),Z1729,Z1729⟩,⟨(R u116 Z2642 116),Z6400,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3675,Z7112,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3885,(R (R Z7401 u16 16) u28 28),(R u1 Z38 1)⟩,⟨(R Z1073 u117 117),(R (R Z5335 u26 26) u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1945,(R Z5962 u75 75),Z1945,Z1945⟩,⟨(R u121 Z2953 121),Z6632,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4408 u117 117),Z7582,(R u7 Z308 7)⟩,⟨(R u57 Z1248 57),Z5426,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u107 Z2226 107),(R Z6112 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3232 u64 64),(R Z6819 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R Z519 u43 43),Z4861,(R (R Z7823 u104 104) u108 108),(R Z519 u43 43)⟩,⟨Z1556,Z5560,Z1556,Z1556⟩,⟨(R u107 Z2440 107),Z6284,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3509,Z6965,Z3509,Z3509⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5202 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,Z5709,Z1757,Z1757⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z6434 u108 108),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3733,(R Z7159 u108 108),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4131 u84 84),(R (R (R Z7448 u16 16) u28 28) u104 104),(R u65 Z71 65)⟩,⟨Z1108,(R (R Z5355 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u7 Z1995 7),Z5998,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6686 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4586 u127 127),(R Z7619 u108 108),(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),Z5456,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2261,(R Z6152 u104 104),Z2261,Z2261⟩,⟨Z3337,(R Z6851 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R (R Z597 u75 75) u108 108),(R (R (R Z5074 u26 26) u84 84) u90 90),(R (R Z597 u75 75) u108 108),(R (R Z597 u75 75) u108 108)⟩,⟨(R (R Z1602 u96 96) u127 127),(R Z5596 u96 96),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u57 Z2509 57),(R Z6316 u16 16),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3574,(R Z7023 u108 108),Z3574,Z3574⟩⟩,⟨⟨Z880,Z5251,Z880,Z880⟩,⟨(R u107 Z1796 107),(R Z5748 u117 117),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨Z2743,Z6484,Z2743,Z2743⟩,⟨Z3775,(R Z7221 u75 75),Z3775,Z3775⟩⟩⟩,⟨⟨⟨Z166,(R (R (R Z4263 u26 26) u90 90) u96 96),(R Z7478 u16 16),Z166⟩,⟨(R u7 Z1132 7),(R (R Z5375 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2054 u56 56),Z6032,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3071,Z6742,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4786 u26 26) u90 90) u96 96),Z7712,(R u71 Z366 71)⟩,⟨Z1430,(R Z5484 u117 117),Z1430,Z1430⟩,⟨Z2334,(R (R Z6196 u28 28) u75 75),Z2334,Z2334⟩,⟨Z3385,(R Z6878 u108 108),Z3385,Z3385⟩⟩,⟨⟨(R Z650 u78 78),(R Z5100 u84 84),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R u65 Z1692 65),(R Z5633 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2586 u52 52),Z6358,(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3618,Z7062,Z3618,Z3618⟩⟩,⟨⟨Z938,(R Z5291 u127 127),Z938,Z938⟩,⟨(R u116 Z1847 116),(R (R Z5834 u117 117) u127 127),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2825,(R Z6534 u28 28),Z2825,Z2825⟩,⟨Z3820,(R (R (R Z7283 u75 75) u104 104) u108 108),Z3820,Z3820⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3830,Z7313,(R u1 Z6 1)⟩,⟨Z961,(R Z5299 u117 117),Z961,Z961⟩,⟨Z1871,(R Z5846 u127 127),Z1871,Z1871⟩,⟨(R Z2849 u56 56),(R Z6546 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4274 u26 26) u90 90),(R Z7491 u28 28),(R Z191 u84 84)⟩,⟨(R u7 Z1143 7),(R (R (R Z5381 u26 26) u90 90) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2091 57),(R Z6042 u16 16),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u116 Z3106 116),(R Z6757 u75 75),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4792 u26 26) u90 90),Z7720,(R u1 Z392 1)⟩,⟨(R (R Z1445 u84 84) u96 96),(R Z5498 u127 127),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R Z2345 u110 110),(R Z6210 u75 75),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3413,Z6887,Z3413,Z3413⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R Z5108 u84 84),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨(R u65 Z1701 65),(R Z5645 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2602 116),Z6370,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3642,(R Z7076 u16 16),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,Z7364,(R u65 Z27 65)⟩,⟨Z1038,(R (R Z5322 u26 26) u90 90),Z1038,Z1038⟩,⟨(R Z1923 u117 117),Z5918,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2941 57),Z6600,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z292,(R (R (R Z4311 u26 26) u90 90) u127 127),Z7533,Z292⟩,⟨Z1183,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1183,Z1183⟩,⟨Z2149,(R Z6082 u104 104),Z2149,Z2149⟩,⟨(R u126 Z3200 126),(R Z6796 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z481,(R Z4825 u127 127),(R Z7772 u108 108),Z481⟩,⟨Z1487,(R Z5531 u127 127),Z1487,Z1487⟩,⟨Z2411,Z6258,Z2411,Z2411⟩,⟨Z3455,Z6926,Z3455,Z3455⟩⟩,⟨⟨Z791,(R (R Z5188 u84 84) u117 117),Z791,Z791⟩,⟨Z1741,Z5685,Z1741,Z1741⟩,⟨(R u116 Z2647 116),(R Z6410 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3696,(R Z7128 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4010,(R Z7417 u16 16),(R u1 Z44 1)⟩,⟨Z1079,(R (R (R Z5341 u26 26) u90 90) u96 96),Z1079,Z1079⟩,⟨(R (R Z1974 u104 104) u110 110),Z5974,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 Z2958 121),Z6644,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4464 u96 96),(R Z7591 u28 28),(R u7 Z317 7)⟩,⟨(R u121 Z1276 121),(R Z5435 u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),Z6126,(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨(R u126 Z3302 126),Z6832,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z561,Z4892,(R Z7836 u104 104),Z561⟩,⟨Z1562,Z5575,Z1562,Z1562⟩,⟨(R Z2475 u64 64),(R Z6300 u16 16),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3522,Z6986,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z845 65),Z5211,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1762,(R Z5716 u127 127),Z1762,Z1762⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6456 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3741,(R Z7182 u75 75),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4189 u26 26) u90 90),(R Z7462 u16 16),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1116,(R (R Z5361 u26 26) u90 90),Z1116,Z1116⟩,⟨(R u71 Z2019 71),Z6008,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3020 57),Z6713,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z334,(R (R (R Z4752 u26 26) u84 84) u90 90),(R Z7639 u108 108),Z334⟩,⟨Z1372,Z5462,Z1372,Z1372⟩,⟨Z2297,(R (R Z6174 u16 16) u75 75),Z2297,Z2297⟩,⟨Z3353,Z6863,Z3353,Z3353⟩⟩,⟨⟨(R u14 Z609 14),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5606 u96 96),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2541 121),(R Z6328 u16 16),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3593,(R (R Z7038 u16 16) u75 75),Z3593,Z3593⟩⟩,⟨⟨Z909,Z5260,Z909,Z909⟩,⟨Z1818,(R Z5773 u127 127),Z1818,Z1818⟩,⟨(R u62 Z2780 62),Z6502,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3783,(R (R Z7251 u28 28) u75 75),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3840,Z7324,(R u1 Z14 1)⟩,⟨(R Z968 u84 84),(R Z5306 u127 127),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1888,(R Z5856 u127 127),Z1888,Z1888⟩,⟨(R u120 (R u116 Z2905 116) 120),(R (R Z6554 u28 28) u108 108),(R u120 (R u116 Z2905 116) 120),(R u120 (R u116 Z2905 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4291 u26 26) u90 90),(R Z7502 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z5393 u26 26) u90 90) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6050,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6770,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4797 u26 26) u90 90),(R (R Z7736 u28 28) u104 104),(R u65 Z418 65)⟩,⟨Z1461,(R (R Z5505 u117 117) u127 127),Z1461,Z1461⟩,⟨(R u62 Z2356 62),(R (R Z6218 u75 75) u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3427,(R Z6891 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5125 u84 84) u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1713,Z5653,Z1713,Z1713⟩,⟨Z2631,Z6380,Z2631,Z2631⟩,⟨Z3649,Z7084,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,Z7377,(R u65 Z31 65)⟩,⟨Z1047,(R (R (R Z5327 u26 26) u90 90) u96 96),Z1047,Z1047⟩,⟨Z1927,Z5930,Z1927,Z1927⟩,⟨(R u57 Z2946 57),Z6608,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z297 u78 78),(R Z4319 u96 96),Z7556,(R Z297 u78 78)⟩,⟨Z1203,(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),Z1203,Z1203⟩,⟨Z2161,Z6092,Z2161,Z2161⟩,⟨(R u126 Z3206 126),(R Z6802 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4839,(R Z7783 u108 108),(R (R Z491 u78 78) u90 90)⟩,⟨Z1498,Z5540,Z1498,Z1498⟩,⟨(R Z2426 u43 43),Z6268,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3491,(R Z6940 u16 16),Z3491,Z3491⟩⟩,⟨⟨(R (R Z807 u78 78) u96 96),(R (R Z5194 u26 26) u90 90),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1749,(R Z5692 u127 127),Z1749,Z1749⟩,⟨Z2658,Z6420,Z2658,Z2658⟩,⟨Z3712,Z7139,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4121 u84 84),(R Z7437 u16 16),(R u65 Z64 65)⟩,⟨Z1088,(R (R (R Z5346 u26 26) u90 90) u96 96),Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z5984,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2962 121),(R Z6658 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4498 u117 117),(R Z7596 u28 28),(R u71 Z321 71)⟩,⟨(R Z1282 u90 90),(R Z5441 u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2254,Z6134,Z2254,Z2254⟩,⟨Z3319,(R Z6841 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z584,(R (R Z5060 u84 84) u96 96),Z584,Z584⟩,⟨Z1574,(R (R Z5583 u117 117) u127 127),Z1574,Z1574⟩,⟨Z2490,(R Z6308 u16 16),Z2490,Z2490⟩,⟨Z3534,(R (R Z6996 u28 28) u104 104),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z853 65),Z5227,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1766,Z5733,Z1766,Z1766⟩,⟨Z2729,Z6468,Z2729,Z2729⟩,⟨Z3757,(R (R Z7195 u16 16) u75 75),Z3757,Z3757⟩⟩⟩,⟨⟨⟨Z141,(R Z4252 u127 127),(R Z7468 u16 16),Z141⟩,⟨Z1123,(R (R Z5366 u26 26) u90 90),Z1123,Z1123⟩,⟨(R Z2024 u104 104),(R Z6016 u108 108),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3033 57),(R Z6727 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4771 u96 96),(R Z7674 u108 108),(R u7 Z340 7)⟩,⟨Z1385,Z5467,Z1385,Z1385⟩,⟨Z2310,(R Z6182 u75 75),Z2310,Z2310⟩,⟨Z3372,(R Z6869 u104 104),Z3372,Z3372⟩⟩,⟨⟨Z637,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z637,Z637⟩,⟨(R u1 Z1663 1),(R Z5612 u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2556 u117 117),(R (R Z6336 u16 16) u108 108),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3609,(R (R Z7049 u75 75) u108 108),Z3609,Z3609⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5266,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1823,(R Z5782 u127 127),Z1823,Z1823⟩,⟨(R u62 Z2792 62),(R Z6514 u104 104),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3789,(R Z7262 u75 75),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3860,Z7337,(R u1 Z18 1)⟩,⟨Z976,(R (R Z5313 u26 26) u90 90),Z976,Z976⟩,⟨Z1897,(R (R Z5865 u117 117) u127 127),Z1897,Z1897⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6572,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4298 u26 26) u90 90) u117 117),Z7515,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),(R (R Z5398 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6060,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6774 u104 104),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4801,(R Z7748 u28 28),(R u65 Z431 65)⟩,⟨(R Z1471 u30 30),(R Z5514 u96 96),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6236 u16 16),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3437,Z6895,Z3437,Z3437⟩⟩,⟨⟨(R u7 Z725 7),(R Z5138 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1724,Z5661,Z1724,Z1724⟩,⟨(R Z2635 u52 52),Z6390,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3665,(R Z7097 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z35,Z3882,Z7387,Z35⟩,⟨Z1054,(R (R Z5332 u26 26) u90 90),Z1054,Z1054⟩,⟨Z1937,Z5954,Z1937,Z1937⟩,⟨(R u121 Z2950 121),Z6620,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4390,(R Z7574 u108 108),(R u7 Z304 7)⟩,⟨(R u120 Z1224 120),Z5421,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R (R Z2185 u108 108) u110 110),Z6106,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨Z3229,(R Z6813 u104 104),Z3229,Z3229⟩⟩,⟨⟨(R Z515 u43 43),Z4851,(R Z7799 u108 108),(R Z515 u43 43)⟩,⟨Z1553,Z5549,Z1553,Z1553⟩,⟨(R u107 Z2432 107),(R Z6276 u104 104),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3503,(R Z6954 u104 104),Z3503,Z3503⟩⟩,⟨⟨Z811,(R (R Z5198 u26 26) u90 90),Z811,Z811⟩,⟨Z1753,(R Z5703 u117 117),Z1753,Z1753⟩,⟨(R u116 Z2694 116),Z6428,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3727,(R Z7153 u104 104),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R (R Z7445 u16 16) u28 28),(R u65 Z68 65)⟩,⟨Z1103,(R (R (R (R Z5351 u26 26) u90 90) u96 96) u127 127),Z1103,Z1103⟩,⟨(R u7 Z1990 7),(R Z5992 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6674 u104 104) u108 108),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4558,(R Z7613 u104 104),(R u71 Z326 71)⟩,⟨Z1358,Z5448,Z1358,Z1358⟩,⟨Z2258,Z6146,Z2258,Z2258⟩,⟨Z3326,(R Z6847 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R (R Z594 u75 75) u108 108),(R Z5071 u84 84),(R (R Z594 u75 75) u108 108),(R (R Z594 u75 75) u108 108)⟩,⟨Z1591,(R Z5592 u96 96),Z1591,Z1591⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z6313 u16 16),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3550,(R Z7017 u104 104),Z3550,Z3550⟩⟩,⟨⟨Z864,(R (R Z5243 u96 96) u117 117),Z864,Z864⟩,⟨(R Z1790 u43 43),(R Z5739 u117 117),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2738,(R Z6476 u104 104),Z2738,Z2738⟩,⟨Z3762,(R Z7208 u75 75),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4259 u26 26) u90 90),(R (R Z7474 u16 16) u104 104),Z163⟩,⟨Z1127,(R (R Z5371 u26 26) u90 90),Z1127,Z1127⟩,⟨Z2048,Z6029,Z2048,Z2048⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6738 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4783 u127 127),(R Z7696 u28 28),(R u71 Z362 71)⟩,⟨(R Z1391 u75 75),(R Z5472 u127 127),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2319,(R Z6190 u75 75),Z2319,Z2319⟩,⟨Z3380,(R (R Z6874 u104 104) u108 108),Z3380,Z3380⟩⟩,⟨⟨(R Z646 u78 78),(R Z5091 u84 84),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u1 Z1677 1),(R (R Z5628 u96 96) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2583 u52 52),Z6350,(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3614,(R Z7058 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z921,Z5275,Z921,Z921⟩,⟨Z1831,Z5821,Z1831,Z1831⟩,⟨(R u126 Z2815 126),Z6524,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3806,(R (R Z7278 u75 75) u104 104),Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3864,(R Z7349 u108 108),(R u65 Z22 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5317 u26 26) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1919,Z5898,Z1919,Z1919⟩,⟨(R u57 Z2937 57),(R Z6584 u104 104),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u14 Z267 14),(R (R Z4307 u26 26) u90 90),(R Z7525 u28 28),(R u14 Z267 14)⟩,⟨(R u71 Z1172 71),(R (R Z5403 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z6074,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6787 u16 16),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u14 Z453 14),Z4806,(R (R Z7755 u28 28) u108 108),(R u14 Z453 14)⟩,⟨Z1478,Z5525,Z1478,Z1478⟩,⟨Z2401,Z6248,Z2401,Z2401⟩,⟨Z3449,Z6900,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z745 71),(R Z5155 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1734,Z5670,Z1734,Z1734⟩,⟨(R u116 Z2643 116),Z6402,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3677,(R Z7114 u108 108),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3886,(R Z7404 u16 16),(R u1 Z39 1)⟩,⟨(R Z1074 u117 117),(R (R (R Z5336 u26 26) u90 90) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1949,(R Z5964 u75 75),Z1949,Z1949⟩,⟨(R u121 Z2954 121),(R Z6634 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4420 u127 127),(R Z7584 u108 108),(R u7 Z309 7)⟩,⟨(R u57 Z1250 57),(R Z5427 u117 117),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u107 Z2232 107),Z6114,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3233 u64 64),Z6822,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z546,(R Z4864 u117 117),(R Z7824 u104 104),Z546⟩,⟨Z1557,Z5561,Z1557,Z1557⟩,⟨(R Z2451 u127 127),Z6292,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3515,(R Z6966 u104 104),Z3515,Z3515⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5203 u26 26) u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1758,Z5710,Z1758,Z1758⟩,⟨(R u116 Z2700 116),(R Z6436 u108 108),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3735,(R (R Z7163 u104 104) u108 108),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,(R Z4162 u84 84),(R (R (R Z7449 u16 16) u28 28) u108 108),Z88⟩,⟨Z1110,(R (R Z5356 u26 26) u90 90),Z1110,Z1110⟩,⟨(R u7 Z1996 7),Z6000,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6688 u104 104),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4636 u117 117),Z7622,(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),Z5457,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2262,(R Z6154 u108 108),Z2262,Z2262⟩,⟨Z3339,(R Z6852 u108 108),Z3339,Z3339⟩⟩,⟨⟨Z599,(R (R (R (R Z5075 u26 26) u84 84) u90 90) u96 96),Z599,Z599⟩,⟨(R (R Z1603 u96 96) u127 127),(R Z5598 u96 96),(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u57 Z2512 57),(R Z6318 u16 16),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3575,Z7026,Z3575,Z3575⟩⟩,⟨⟨Z883,(R Z5254 u117 117),Z883,Z883⟩,⟨(R u107 Z1799 107),Z5766,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2744,Z6492,Z2744,Z2744⟩,⟨Z3776,(R Z7232 u75 75),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z182,(R (R (R Z4264 u26 26) u90 90) u96 96),(R (R (R Z7479 u16 16) u104 104) u108 108),Z182⟩,⟨(R u7 Z1135 7),(R (R Z5376 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2055 u56 56),(R Z6034 u75 75),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3092 u52 52) u64 64),(R Z6743 u104 104),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4787 u26 26) u90 90),(R Z7713 u104 104),(R u71 Z368 71)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5486,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨Z2336,(R Z6198 u75 75),Z2336,Z2336⟩,⟨Z3386,(R Z6880 u108 108),Z3386,Z3386⟩⟩,⟨⟨Z651,(R (R Z5101 u84 84) u127 127),Z651,Z651⟩,⟨(R u65 Z1694 65),(R (R Z5634 u96 96) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2589 116),(R Z6362 u28 28),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3619,(R Z7063 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z940,Z5292,Z940,Z940⟩,⟨Z1848,(R Z5837 u127 127),Z1848,Z1848⟩,⟨Z2836,(R Z6535 u28 28),Z2836,Z2836⟩,⟨Z3821,(R Z7300 u16 16),Z3821,Z3821⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41618 ok41618)
