import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s26155 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9371765739143089799212) (lf 57349) (lf 57349)) (node (lf 1053937981860438154) (lf 134699570298892) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 1728659) (lf 101165002129428) (lf 1728659) (lf 1728659)) (lf 3227913)) (node (node (lf 7379382255801213173892) (lf 139651667968076) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11437512784544503578662) (lf 138001058578458) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12913288357382577569822) (lf 765702102512386084) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3522881)) (node (node (lf 5570256915) (lf 1008918479602548800) (lf 5570256915) (lf 5570256915)) (node (lf 1153027620231151800) (lf 137999850012710) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 61030076801099) (lf 122058139484240) (lf 61030076801099) (lf 61030076801099)) (lf 3416479)) (node (node (lf 6375858207) (lf 1144040764222718054) (lf 6375858207) (lf 6375858207)) (node (lf 110514274869385) (lf 134703462678598) (lf 110514274869385) (lf 110514274869385)) (lf 2089207) (lf 109961363914776))) (node (node (node (lf 1335429) (lf 9150503889449974857772) (lf 1335429) (lf 1335429)) (node (lf 103915460010125) (lf 1130496974890811412) (lf 103915460010125) (lf 103915460010125)) (node (lf 9003002017000365523092) (lf 108856349032470) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178773)) (node (node (lf 81000834017446539126980612) (lf 139653278580836) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105565532897432) (lf 134701583253536) (lf 105565532897432) (lf 105565532897432)) (node (lf 140752589668572) (lf 828759099599880230) (lf 140752589668572) (lf 140752589668572)) (lf 3244369)) (node (node (lf 10256632915856673923078) (lf 9371981922920320254016) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 14161633475) (lf 134701583630378) (lf 14161633475) (lf 14161633475)) (node (lf 69826438324327) (lf 122053173428312) (lf 69826438324327) (lf 69826438324327)) (lf 1116976279532273688)) (node (node (lf 15235063971) (lf 1103466580228128776) (lf 15235063971) (lf 15235063971)) (node (lf 129207314768067) (lf 7305541231908302716936) (lf 129207314768067) (lf 129207314768067)) (lf 2105595) (lf 1008916277894905880))) (node (node (node (lf 1409392645) (lf 9371999926323713490988) (lf 1409392645) (lf 1409392645)) (node (lf 11879702699) (lf 16844587030) (lf 11879702699) (lf 11879702699)) (node (lf 51133398212635) (lf 108857557303318) (lf 51133398212635) (lf 51133398212635)) (lf 3277089)) (node (node (lf 1302673) (lf 8633977046484216512566) (lf 1302673) (lf 1302673)) (node (lf 1548461) (lf 16845226016) (lf 1548461) (lf 1548461)) (node (lf 13134604257418382426180) (lf 101166478983210) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3514795)) (node (node (lf 12349284500) (lf 1144037464077221960) (lf 12349284500) (lf 12349284500)) (node (lf 125908377215173) (lf 134703463465030) (lf 125908377215173) (lf 125908377215173)) (lf 2023669) (lf 1835015)) (node (node (lf 1026915284114751620) (lf 1130511267736879112) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 120960038027460) (lf 855785093397463048) (lf 120960038027460) (lf 120960038027460)) (lf 1720444884563640382) (lf 1835048))) (node (node (node (lf 1105927) (lf 136352327729216) (lf 1105927) (lf 1105927)) (node (lf 11879702701) (lf 16442327062) (lf 11879702701) (lf 11879702701)) (node (lf 6241869901) (lf 891802890870751264) (lf 6241869901) (lf 6241869901)) (lf 3522861)) (node (node (lf 5435957261) (lf 9371927874227233570870) (lf 5435957261) (lf 5435957261)) (node (lf 864796144030826654) (lf 1103503965503078436) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007335) (lf 891817192172601406) (lf 15504007335) (lf 15504007335)) (lf 3359091)) (node (node (lf 14832279693) (lf 1008926177526235220) (lf 14832279693) (lf 14832279693)) (node (lf 13893181639) (lf 134702925807678) (lf 13893181639) (lf 13893181639)) (lf 958565) (lf 1053954472319729740)) (node (node (lf 26940786663433) (lf 1130488178260787212) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972619) (lf 74774173384712) (lf 14966972619) (lf 14966972619)) (lf 17248821441) (lf 136354475212840)))) (node (node (node (node (lf 548869) (lf 1008911881190506540) (lf 548869) (lf 548869)) (node (lf 26941055131685) (lf 1130525561656688652) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933972369429) (lf 828753600833699860) (lf 48933972369429) (lf 48933972369429)) (lf 3178765)) (node (node (lf 1138699) (lf 139652204838996) (lf 1138699) (lf 1138699)) (node (lf 135802505339063) (lf 1130511268944838682) (lf 135802505339063) (lf 135802505339063)) (node (lf 17114603743) (lf 891813892295540772) (lf 17114603743) (lf 17114603743)) (lf 3342661)) (node (node (lf 945853788618653843) (lf 8634031095177303195712) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 1597507) (lf 134701315375142) (lf 1597507) (lf 1597507)) (node (lf 13355938164705535475754) (lf 122058139615326) (lf 13355938164705535475754) (lf 13355938164705535475754)) (lf 3539325)) (node (node (lf 122058542669978) (lf 9372063010803357253738) (lf 122058542669978) (lf 122058542669978)) (node (lf 58829979623499) (lf 138002265931850) (lf 58829979623499) (lf 58829979623499)) (lf 2023607) (lf 15033630744))) (node (node (node (lf 1597575) (lf 1008926174841880620) (lf 1597575) (lf 1597575)) (node (lf 846773498580074636) (lf 1130507970007253012) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16510599378) (lf 891806189405683734) (lf 16510599378) (lf 16510599378)) (lf 3162391)) (node (node (lf 112711552868493) (lf 139653681234026) (lf 112711552868493) (lf 112711552868493)) (node (lf 1116998273120780440) (lf 16845832224) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 6913040483) (lf 891813892429758502) (lf 6913040483) (lf 6913040483)) (lf 3391829)) (node (node (lf 13745439023113) (lf 1008922878185996360) (lf 13745439023113) (lf 13745439023113)) (node (lf 42336097181763) (lf 138000118693930) (lf 42336097181763) (lf 42336097181763)) (lf 69826438291503) (lf 109960223064104)) (node (node (lf 12013887651) (lf 1103472077786349576) (lf 12013887651) (lf 12013887651)) (node (lf 8634058123378647646346) (lf 891787497707847688) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 2105565) (lf 8634031073187070640152))) (node (node (node (lf 4630683653) (lf 112162400469046) (lf 4630683653) (lf 4630683653)) (node (lf 12819226795) (lf 134701583253526) (lf 12819226795) (lf 12819226795)) (node (lf 12765570287955625001034) (lf 828753601236353050) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3162407)) (node (node (lf 1433739) (lf 1008918478931460150) (lf 1433739) (lf 1433739)) (node (lf 8523358271) (lf 1130500274499485732) (lf 8523358271) (lf 8523358271)) (node (lf 15369789637) (lf 855777393594843178) (lf 15369789637) (lf 15369789637)) (lf 3457381)) (node (node (lf 1269787) (lf 1008922878454431820) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 16443179088) (lf 125908377182341) (lf 125908377182341)) (lf 2056439) (lf 15704580202)) (node (node (lf 30239724216359) (lf 1130514566271811592) (lf 30239724216359) (lf 30239724216359)) (node (lf 1695823) (lf 101164197462024) (lf 1695823) (lf 1695823)) (lf 1153061709118619838) (lf 864791188308672552))) (node (node (node (lf 581639) (lf 119860189937736) (lf 581639) (lf 581639)) (node (lf 11879686289) (lf 138003608223766) (lf 11879686289) (lf 11879686289)) (node (lf 14832853197) (lf 93464394285088) (lf 14832853197) (lf 14832853197)) (lf 3359031)) (node (node (lf 3288604689) (lf 1144037462869262390) (lf 3288604689) (lf 3288604689)) (node (lf 9371810785588483047582) (lf 1103475378334548006) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892581) (lf 999903583229689918) (lf 1892581) (lf 1892581)) (lf 3252619)) (node (node (lf 120958896783500) (lf 9371999948313946046548) (lf 120958896783500) (lf 120958896783500)) (node (lf 1646665) (lf 1103490773510832196) (lf 1646665) (lf 1646665)) (lf 2007253) (lf 10200875032)) (node (node (lf 1333091880732491784) (lf 1130493675819008012) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 12396576851988690042896) (lf 7305649320498383061004) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3227907) (lf 105564659515436)))) (node (node (node (node (lf 548875) (lf 9371810775139363586092) (lf 548875) (lf 548875)) (node (lf 59926672416805) (lf 137998641578004) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933972254741) (lf 882786896194338836) (lf 48933972254741) (lf 48933972254741)) (lf 3293453)) (node (node (lf 614411) (lf 139652607492186) (lf 614411) (lf 614411)) (node (lf 1107989974287311026) (lf 134700509888538) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 14967070879) (lf 7305766427282834440228) (lf 14967070879) (lf 14967070879)) (lf 3260743)) (node (node (lf 14295408787) (lf 9371927879724791709760) (lf 14295408787) (lf 14295408787)) (node (lf 5570650179) (lf 138001058709546) (lf 5570650179) (lf 5570650179)) (node (lf 137454725709994) (lf 891820483728162884) (lf 137454725709994) (lf 137454725709994)) (lf 3441023)) (node (node (lf 10625612834976808763408) (lf 138003608412254) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 99740291233317385855918090) (lf 16442392656) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 1693419988264583256) (lf 136349643374616))) (node (node (node (lf 1597587) (lf 1035951071141085228) (lf 1597587) (lf 1597587)) (node (lf 4228259887) (lf 134700107169812) (lf 4228259887) (lf 4228259887)) (node (lf 66526426865737) (lf 111063023042582) (lf 66526426865737) (lf 66526426865737)) (lf 3326231)) (node (node (lf 7527046280383705464964) (lf 7822284278442500816950) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228210715) (lf 134703462531104) (lf 4228210715) (lf 4228210715)) (node (lf 15369789635) (lf 999900283486847014) (lf 15369789635) (lf 15369789635)) (lf 3359067)) (node (node (lf 48929945346057) (lf 9150539933640156676168) (lf 48929945346057) (lf 48929945346057)) (node (lf 55531042086981) (lf 1130514568956166192) (lf 55531042086981) (lf 55531042086981)) (lf 2105521) (lf 126450682626059)) (node (node (lf 55528357437477) (lf 1103475376321282056) (lf 55528357437477) (lf 55528357437477)) (node (lf 51132727140427) (lf 74772696530952) (lf 51132727140427) (lf 51132727140427)) (lf 1810621) (lf 123156845396008))) (node (node (node (lf 11074084997) (lf 128655075131446) (lf 11074084997) (lf 11074084997)) (node (lf 35737416622125) (lf 16845832214) (lf 35737416622125) (lf 35737416622125)) (node (lf 122610245066955) (lf 101165405241370) (lf 122610245066955) (lf 122610245066955)) (lf 3309863)) (node (node (lf 1695879) (lf 9371864823832450269238) (lf 1695879) (lf 1695879)) (node (lf 8523341879) (lf 1103489671851704356) (lf 8523341879) (lf 8523341879)) (node (lf 1892455) (lf 999900284157935664) (lf 1892455) (lf 1892455)) (lf 3424615)) (node (node (lf 14698143899) (lf 1053965471798083660) (lf 14698143899) (lf 14698143899)) (node (lf 8412670170696942895236) (lf 134705074077790) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2056419) (lf 900825487650652224)) (node (node (lf 88859811120685952352403462) (lf 137997836812296) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449747535) (lf 882780299124572168) (lf 7449747535) (lf 7449747535)) (lf 2105599) (lf 1053952271081603112))) (node (node (node (lf 1122313) (lf 128656283091016) (lf 1122313) (lf 1122313)) (node (lf 450611) (lf 1103472078994309146) (lf 450611) (lf 450611)) (node (lf 1843421) (lf 12348751904) (lf 1843421) (lf 1843421)) (lf 3440955)) (node (node (lf 11879456909) (lf 9150620988537844842550) (lf 11879456909) (lf 11879456909)) (node (lf 175926223028272) (lf 138001058676774) (lf 175926223028272) (lf 175926223028272)) (node (lf 2040037) (lf 999906881764573252) (lf 2040037) (lf 2040037)) (lf 3449251)) (node (node (lf 2214846487) (lf 1117015867520909402) (lf 2214846487) (lf 2214846487)) (node (lf 48933703852103) (lf 134703328395332) (lf 48933703852103) (lf 48933703852103)) (lf 8121147447) (lf 7379472332187444281368)) (node (node (lf 7181000739) (lf 1130496974353940492) (lf 7181000739) (lf 7181000739)) (node (lf 1728595) (lf 7305703363693911605260) (lf 1728595) (lf 1728595)) (lf 3318163) (lf 15033794604)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371846803936382615596) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 1103472078591655956) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510330671253) (lf 855768595756695574) (lf 121510330671253) (lf 121510330671253)) (lf 3244303)) (node (node (lf 1663115) (lf 16644833400) (lf 1663115) (lf 1663115)) (node (lf 106115288719513) (lf 134701180551200) (lf 106115288719513) (lf 106115288719513)) (node (lf 17114587295) (lf 90167336173604) (lf 17114587295) (lf 17114587295)) (lf 3260747)) (node (node (lf 954846693886673028) (lf 1117015865776078912) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 14161584323) (lf 1130512369530224682) (lf 14161584323) (lf 14161584323)) (node (lf 7315742765) (lf 108857557385286) (lf 7315742765) (lf 7315742765)) (lf 15033491467)) (node (node (lf 2886000675) (lf 1103463281693196296) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 134705073340504) (lf 120410282221763) (lf 120410282221763)) (lf 2056427) (lf 1008911879848329240))) (node (node (node (lf 872488965) (lf 8634103141776224976940) (lf 872488965) (lf 872488965)) (node (lf 7449468971) (lf 134700107415572) (lf 7449468971) (lf 7449468971)) (node (lf 1549287205720621080) (lf 104459510726678) (lf 1549287205720621080) (lf 1549287205720621080)) (lf 3326235)) (node (node (lf 647199) (lf 8633941017687197483062) (lf 647199) (lf 647199)) (node (lf 172627486654490) (lf 16844980256) (lf 172627486654490) (lf 172627486654490)) (node (lf 15504007331) (lf 999890383050309670) (lf 15504007331) (lf 15504007331)) (lf 3162463)) (node (node (lf 48930482233353) (lf 1026943873765376072) (lf 48930482233353) (lf 48930482233353)) (node (lf 125908377182403) (lf 138000521347120) (lf 125908377182403) (lf 125908377182403)) (lf 974899) (lf 123156846141484)) (node (node (lf 125905692565637) (lf 138001058430984) (lf 125905692565637) (lf 125905692565637)) (node (lf 42336231399437) (lf 747672310840082440) (lf 42336231399437) (lf 42336231399437)) (lf 69826975227967) (lf 12214255656))) (node (node (node (lf 13221601413) (lf 15033958464) (lf 13221601413) (lf 13221601413)) (node (lf 11215841098488869093392) (lf 138001863180310) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 9224371956933029609626) (lf 8191210137324945391642) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195179)) (node (node (lf 7600842271574581133446) (lf 9371900852629469298742) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 140200686117039) (lf 1103492970386636836) (lf 140200686117039) (lf 140200686117039)) (node (lf 13208400242012121219142) (lf 891809488611885104) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457387)) (node (node (lf 12684845205) (lf 9371981929517390020684) (lf 12684845205) (lf 12684845205)) (node (lf 12027628456416746422278) (lf 1130511271360757822) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 1859763) (lf 1117002667811340360)) (node (node (lf 1035927981061849222) (lf 137997836992520) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 6375989319) (lf 891787498916200456) (lf 6375989319) (lf 6375989319)) (lf 17249018081) (lf 1144034160575987752))) (node (node (node (lf 79791760605864921497911300) (lf 125358016593996) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 100067571941522) (lf 1103475377529241626) (lf 100067571941522) (lf 100067571941522)) (node (lf 1826911) (lf 108857020432416) (lf 1826911) (lf 1826911)) (lf 3350935)) (node (node (lf 1543675923) (lf 1008916280579260480) (lf 1543675923) (lf 1543675923)) (node (lf 106115557171377) (lf 1103490771497566246) (lf 106115557171377) (lf 106115557171377)) (node (lf 1925227) (lf 999907981276201030) (lf 1925227) (lf 1925227)) (lf 3187075)) (node (node (lf 4228112411) (lf 1053967672163516516) (lf 4228112411) (lf 4228112411)) (node (lf 44535120437257) (lf 138001863524420) (lf 44535120437257) (lf 44535120437257)) (lf 17114800375) (lf 8486276976612030644248)) (node (node (lf 129204227498147) (lf 1103490769752735756) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916739) (lf 76973196640268) (lf 14295916739) (lf 14295916739)) (lf 3514795) (lf 139649520484396))))) (node (node (node (node (node (lf 90117) (lf 7527136367765052981292) (lf 90117) (lf 90117)) (node (lf 1053936882281627786) (lf 137998105182220) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 14698569923) (lf 891794094777696276) (lf 14698569923) (lf 14698569923)) (lf 3260681)) (node (node (lf 900799099506311300) (lf 15034122324) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11437512784544503578646) (lf 1103486372645683226) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101321435) (lf 828759099465662500) (lf 15101321435) (lf 15101321435)) (lf 3547567)) (node (node (lf 10403094675) (lf 8486421113790339317824) (lf 10403094675) (lf 10403094675)) (node (lf 1153027620231151792) (lf 134701315194918) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 61030076604459) (lf 12348932176) (lf 61030076604459) (lf 61030076604459)) (lf 3441021)) (node (node (lf 12819095707) (lf 1117021365481701482) (lf 12819095707) (lf 12819095707)) (node (lf 13490512009) (lf 1130525565549002822) (lf 13490512009) (lf 13490512009)) (lf 17114783927) (lf 112160387203096))) (node (node (node (lf 1597573) (lf 9371864818334892130348) (lf 1597573) (lf 1597573)) (node (lf 846773498580123812) (lf 1130500273425743892) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 14967005383) (lf 101166075904022) (lf 14967005383) (lf 14967005383)) (lf 3195157)) (node (node (lf 9887797121270329483274) (lf 136354877866086) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 136352328261814) (lf 138000118136864) (lf 136352328261814) (lf 136352328261814)) (node (lf 140752589668572) (lf 7305703377987562766374) (lf 140752589668572) (lf 140752589668572)) (lf 3260753)) (node (node (lf 10256632915856606773254) (lf 9371999937318829768768) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235375299) (lf 138000118513706) (lf 15235375299) (lf 15235375299)) (lf 61030076833871) (lf 94560953106439)) (node (node (lf 11476983971) (lf 1130488177992351752) (lf 11476983971) (lf 11476983971)) (node (lf 8043708269824413548682) (lf 7305577260705321746440) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 2056413) (lf 8633977029991542095896))) (node (node (node (lf 2483134469) (lf 9372062976718496792620) (lf 2483134469) (lf 2483134469)) (node (lf 11879702695) (lf 137999715434518) (lf 11879702695) (lf 11879702695)) (node (lf 52232909905995) (lf 5906235414) (lf 52232909905995) (lf 52232909905995)) (lf 3326241)) (node (node (lf 1433745) (lf 9371846809433940754486) (lf 1433745) (lf 1433745)) (node (lf 1564735) (lf 1130494776941264932) (lf 1564735) (lf 1564735)) (node (lf 13134604257418382426148) (lf 999900283755282474) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375461)) (node (node (lf 101165338624136) (lf 8486529204579442917448) (lf 101165338624136) (lf 101165338624136)) (node (lf 125908377247941) (lf 138001998348358) (lf 125908377247941) (lf 125908377247941)) (lf 2007267) (lf 1835143)) (node (node (lf 125355869642884) (lf 1103490769484300296) (lf 125355869642884) (lf 125355869642884)) (node (lf 120960038027404) (lf 891813890416492552) (lf 120960038027404) (lf 120960038027404)) (lf 1720444884563509310) (lf 15704342568))) (node (node (node (lf 73735) (lf 139650862661696) (lf 73735) (lf 73735)) (node (lf 12953460911) (lf 16844980246) (lf 12953460911) (lf 12953460911)) (node (lf 6241820749) (lf 101166210138144) (lf 6241820749) (lf 6241820749)) (lf 3178801)) (node (node (lf 2214731785) (lf 1026943872557416502) (lf 2214731785) (lf 2214731785)) (node (lf 1144019871287656622) (lf 1130525563267301412) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 16577781959) (lf 909831590682116158) (lf 16577781959) (lf 16577781959)) (lf 3391859)) (node (node (lf 103364428988556) (lf 1026943874570682452) (lf 103364428988556) (lf 103364428988556)) (node (lf 15503794375) (lf 138001460691006) (lf 15503794375) (lf 15503794375)) (lf 958549) (lf 123159933182042)) (node (node (lf 26940786647049) (lf 134699569905676) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966972615) (lf 891789696731103244) (lf 14966972615) (lf 14966972615)) (lf 3187075) (lf 139653010145320)))) (node (node (node (node (lf 155655) (lf 8412580083304722071596) (lf 155655) (lf 155655)) (node (lf 26941055131661) (lf 134699570544652) (lf 26941055131661) (lf 26941055131661)) (node (lf 51132995625029) (lf 747678907372978196) (lf 51132995625029) (lf 51132995625029)) (lf 3195149)) (node (node (lf 106507) (lf 15034171482) (lf 106507) (lf 106507)) (node (lf 105015642841255) (lf 1130512368456482842) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321375) (lf 101166076330020) (lf 15101321375) (lf 15101321375)) (lf 3162439)) (node (node (lf 1220629) (lf 9150539929242110165056) (lf 1220629) (lf 1220629)) (node (lf 4765294659) (lf 137999850258470) (lf 4765294659) (lf 4765294659)) (node (lf 13355929156955920744490) (lf 7305793463174249873470) (lf 13355929156955920744490) (lf 13355929156955920744490)) (lf 3359103)) (node (node (lf 10625612834976808763408) (lf 137997837049864) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 58829979639883) (lf 138002265997386) (lf 58829979639883) (lf 58829979639883)) (lf 2039929) (lf 125354526933016))) (node (node (node (lf 1204363) (lf 8634058105779951190060) (lf 1204363) (lf 1204363)) (node (lf 1433647) (lf 1103489670777962516) (lf 1433647) (lf 1433647)) (node (lf 16510501062) (lf 909820588183601174) (lf 16510501062) (lf 16510501062)) (lf 3227927)) (node (node (lf 11610988677) (lf 139654620758136) (lf 11610988677) (lf 11610988677)) (node (lf 136352328261784) (lf 134702925594656) (lf 136352328261784) (lf 136352328261784)) (node (lf 7181475939) (lf 909828290939273254) (lf 7181475939) (lf 7181475939)) (lf 3473749)) (node (node (lf 48929945346069) (lf 8412670170690432434248) (lf 48929945346069) (lf 48929945346069)) (node (lf 46734412161093) (lf 138001058758704) (lf 46734412161093) (lf 46734412161093)) (lf 13503516619794991923246) (lf 15032713223)) (node (node (lf 15235113123) (lf 1130493675550572552) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478159274122) (lf 74772159578120) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 2105533) (lf 1117015863091724312))) (node (node (node (lf 4630814725) (lf 116560447045686) (lf 4630814725) (lf 4630814725)) (node (lf 12819226791) (lf 138000118136854) (lf 12819226791) (lf 12819226791)) (node (lf 12765570287955625000986) (lf 765696604954247194) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3211559)) (node (node (lf 1695883) (lf 8412634131997808754742) (lf 1695883) (lf 1695883)) (node (lf 35738356211759) (lf 134702523777060) (lf 35738356211759) (lf 35738356211759)) (node (lf 15369789605) (lf 891806190077001770) (lf 15369789605) (lf 15369789605)) (lf 3506533)) (node (node (lf 6107160603) (lf 8412670172889455689804) (lf 6107160603) (lf 6107160603)) (node (lf 8412670172896167502018) (lf 16845832272) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2023651) (lf 15704612970)) (node (node (lf 56628540153895) (lf 134699301863432) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436465227) (lf 7305766411889671651336) (lf 5436465227) (lf 5436465227)) (lf 9445881521099733975230) (lf 1053942375476805672))) (node (node (node (lf 1122439) (lf 15034024008) (lf 1122439) (lf 1122439)) (node (lf 12953460881) (lf 16845226006) (lf 12953460881) (lf 12953460881)) (node (lf 1810651) (lf 891809487940616224) (lf 1810651) (lf 1810651)) (lf 3408183)) (node (node (lf 5436088337) (lf 8486529194683838267446) (lf 5436088337) (lf 5436088337)) (node (lf 1144019320927797406) (lf 1130496976098770982) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15504023753) (lf 104465953570878) (lf 15504023753) (lf 15504023753)) (lf 3375481)) (node (node (lf 120958896734348) (lf 9372062998708729348180) (lf 120958896734348) (lf 120958896734348)) (node (lf 44535120453701) (lf 1130512371275055172) (lf 44535120453701) (lf 44535120453701)) (lf 2023543) (lf 864774695634141208)) (node (node (lf 1400875) (lf 1103473177566429196) (lf 1400875) (lf 1400875)) (node (lf 1513254010252525584) (lf 828753600296828940) (lf 1513254010252525584) (lf 1513254010252525584)) (lf 3252619) (lf 109962706092076)))) (node (node (node (node (lf 286739) (lf 7822320301741961707564) (lf 286739) (lf 286739)) (node (lf 11068532859376786292772) (lf 1130488178797658132) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726248130400632900) (lf 891794095449096212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3326221)) (node (node (lf 1155211) (lf 15302656100) (lf 1155211) (lf 1155211)) (node (lf 1107986675685277862) (lf 137999044771866) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 140202699612367) (lf 855774095059959844) (lf 140202699612367) (lf 140202699612367)) (lf 3293511)) (node (node (lf 10268876933) (lf 1026943873228505152) (lf 10268876933) (lf 10268876933)) (node (lf 6644392003) (lf 1130507971483648042) (lf 6644392003) (lf 6644392003)) (node (lf 1126029114627145898) (lf 891820484265033796) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3473791)) (node (node (lf 1335331) (lf 16845283438) (lf 1335331) (lf 1335331)) (node (lf 99740291233317385788735498) (lf 138003608223824) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 206716307144792) (lf 139648178307096))) (node (node (node (lf 1597603) (lf 1053965469650599980) (lf 1597603) (lf 1597603)) (node (lf 7449485359) (lf 137998642053140) (lf 7449485359) (lf 7449485359)) (node (lf 48933972287513) (lf 12348751894) (lf 48933972287513) (lf 48933972287513)) (lf 3195163)) (node (node (lf 253969) (lf 8043645207327418089526) (lf 253969) (lf 253969)) (node (lf 3422904347) (lf 138001997414432) (lf 3422904347) (lf 3422904347)) (node (lf 15369789603) (lf 101166210727974) (lf 15369789603) (lf 15369789603)) (lf 3391835)) (node (node (lf 18143619751945) (lf 1008926176720928840) (lf 18143619751945) (lf 18143619751945)) (node (lf 97926090784102505085681668) (lf 138000521101360) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 2097328) (lf 900814492534374444)) (node (node (lf 10773096719422698307588) (lf 1130496974085505032) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 59928820162635) (lf 828752500516749320) (lf 59928820162635) (lf 59928820162635)) (lf 1153058959936684220) (lf 1035922479140667432))) (node (node (node (lf 13221568645) (lf 139650191573046) (lf 13221568645) (lf 13221568645)) (node (lf 35737416605737) (lf 134702925594646) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610245001371) (lf 999900282681540634) (lf 122610245001371) (lf 122610245001371)) (lf 3408169)) (node (node (lf 1433759) (lf 8043735279319965663286) (lf 1433759) (lf 1433759)) (node (lf 96114251527134608588390430) (lf 1130511269615927332) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029808365607) (lf 101166881816624) (lf 61029808365607) (lf 61029808365607)) (lf 3457383)) (node (node (lf 14698111123) (lf 1117015866581385292) (lf 14698111123) (lf 14698111123)) (node (lf 8412670172895966150788) (lf 138003608961118) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2056403) (lf 1053947873035026439)) (node (node (lf 127005875298467) (lf 1103503963624030216) (lf 127005875298467) (lf 127005875298467)) (node (lf 5302214727) (lf 882780299661443080) (lf 5302214727) (lf 5302214727)) (lf 17249067233) (lf 123159530078248))) (node (node (node (lf 40134926082057) (lf 136352864600136) (lf 40134926082057) (lf 40134926082057)) (node (lf 417811) (lf 1130493676758532122) (lf 417811) (lf 417811)) (node (lf 14832804045) (lf 122058139484192) (lf 14832804045) (lf 14832804045)) (lf 3473723)) (node (node (lf 11879456905) (lf 9371981917422762115126) (lf 11879456905) (lf 11879456905)) (node (lf 175926223028256) (lf 1130507971215212582) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876169) (lf 107764488454212) (lf 1876169) (lf 1876169)) (lf 3473785)) (node (node (lf 4228128799) (lf 1144037465285181530) (lf 4228128799) (lf 4228128799)) (node (lf 44535120453641) (lf 138001863278660) (lf 44535120453641) (lf 44535120453641)) (lf 8523800679) (lf 7822194189957278826520)) (node (node (lf 90068884478223274941366282) (lf 134702523580428) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107603027) (lf 855785093665898508) (lf 6107603027) (lf 6107603027)) (lf 3350935) (lf 125355869110316)))) (node (node (node (node (lf 1106053) (lf 1008918478260371500) (lf 1106053) (lf 1106053)) (node (lf 103915728511141) (lf 1130493676355878932) (lf 103915728511141) (lf 103915728511141)) (node (lf 1098999269653364932) (lf 891797393312530454) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3260687)) (node (node (lf 1155085) (lf 17047486590) (lf 1155085) (lf 1155085)) (node (lf 136902151184567) (lf 137999715434528) (lf 136902151184567) (lf 136902151184567)) (node (lf 9371954918371161129118) (lf 828755801064947750) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3293515)) (node (node (lf 84022336846697872777953286) (lf 1144037463540351040) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15235326147) (lf 1130514568553513002) (lf 15235326147) (lf 15235326147)) (node (lf 7315693645) (lf 999907975236354118) (lf 7315693645) (lf 7315693645)) (lf 864774695634010119)) (node (node (lf 11208532131) (lf 1130484879457419272) (lf 11208532131) (lf 11208532131)) (node (lf 129206375243971) (lf 138003608223832) (lf 129206375243971) (lf 129206375243971)) (lf 2056411) (lf 8412580072309605793816))) (node (node (node (lf 1409359877) (lf 9150620983040286703660) (lf 1409359877) (lf 1409359877)) (node (lf 4228243495) (lf 137998642298900) (lf 4228243495) (lf 4228243495)) (node (lf 1794139) (lf 999903577189629974) (lf 1794139) (lf 1794139)) (lf 3178785)) (node (node (lf 81605370723245044590002182) (lf 7822320307239519846454) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 172626681348122) (lf 16442392608) (lf 172626681348122) (lf 172626681348122)) (node (lf 15772442819) (lf 91266847801382) (lf 15772442819) (lf 15772442819)) (lf 3277151)) (node (node (lf 101715094446217) (lf 1035951073020133448) (lf 101715094446217) (lf 101715094446217)) (node (lf 117111747322053) (lf 134702926594110) (lf 117111747322053) (lf 117111747322053)) (lf 811091) (lf 1026915282369413164)) (node (node (lf 94569074278532) (lf 1103486371437723656) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388872717) (lf 765686709349597192) (lf 44535388872717) (lf 44535388872717)) (lf 69826975096895) (lf 12885426216))) (node (node (node (lf 11074183301) (lf 125357211287616) (lf 11074183301) (lf 11074183301)) (node (lf 11215908654132681342992) (lf 134703462531094) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9224362949183415074970) (lf 891797393983979546) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244331)) (node (node (lf 1187857) (lf 8486484158687564480566) (lf 1187857) (lf 1187857)) (node (lf 140200686117023) (lf 1130514568150859812) (lf 140200686117023) (lf 140200686117023)) (node (lf 13208400242012121219110) (lf 999895880608448560) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3285391)) (node (node (lf 12684845197) (lf 9150639015030982262860) (lf 12684845197) (lf 12684845197)) (node (lf 98531217785703672605851654) (lf 1130512370872401982) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1728691) (lf 1144024265575612488)) (node (node (lf 1035927981531652230) (lf 1103463281961631756) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7449731143) (lf 909801897425715208) (lf 7449731143) (lf 7449731143)) (lf 17249018049) (lf 125359358771240))) (node (node (node (lf 79791760605869320014209030) (lf 126457528238156) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1499191) (lf 1130496975293464602) (lf 1499191) (lf 1499191)) (node (lf 69825364451359) (lf 828753601907441700) (lf 69825364451359) (lf 69825364451359)) (lf 3375425)) (node (node (lf 1812111379) (lf 8486403099391829803072) (lf 1812111379) (lf 1812111379)) (node (lf 141300197695665) (lf 1130512369261789222) (lf 141300197695665) (lf 141300197695665)) (node (lf 61030211084363) (lf 108864000081990) (lf 61030211084363) (lf 61030211084363)) (lf 3219847)) (node (node (lf 6375596059) (lf 1117018066946818148) (lf 6375596059) (lf 6375596059)) (node (lf 48933166948361) (lf 1130514570432561222) (lf 48933166948361) (lf 48933166948361)) (lf 2040055) (lf 9371720692151699734552)) (node (node (lf 129204361715875) (lf 1130512367516958732) (lf 129204361715875) (lf 129204361715875)) (node (lf 14295916691) (lf 101165002047508) (lf 14295916691) (lf 14295916691)) (lf 3383707) (lf 7527091331768779194412))))) (node (node (node (node (node (lf 155653) (lf 7822284272944942678060) (lf 155653) (lf 155653)) (node (lf 1053937981793255562) (lf 134699570364428) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 14698569875) (lf 81369229426708) (lf 14698569875) (lf 14698569875)) (lf 3293449)) (node (node (lf 900803497552822404) (lf 128657088397396) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 105015777091763) (lf 1130507970409906202) (lf 105015777091763) (lf 105015777091763)) (node (lf 140202833862875) (lf 7305703376888051138596) (lf 140202833862875) (lf 140202833862875)) (lf 3227973)) (node (node (lf 12013707411) (lf 8043735284817523802176) (lf 12013707411) (lf 12013707411)) (node (lf 1153027620231119024) (lf 137999850078246) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 58830516477995) (lf 122058139484248) (lf 58830516477995) (lf 58830516477995)) (lf 3473789)) (node (node (lf 14966579355) (lf 1144042963245973610) (lf 14966579355) (lf 14966579355)) (node (lf 13490495625) (lf 138001997742150) (lf 13490495625) (lf 13490495625)) (lf 2023655) (lf 116558433779736))) (node (node (node (lf 1204359) (lf 1008922876306948140) (lf 1204359) (lf 1204359)) (node (lf 846773498580123788) (lf 134702523645972) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 135254830104774) (lf 101166210138134) (lf 135254830104774) (lf 135254830104774)) (lf 3227925)) (node (node (lf 11611021453) (lf 139653412798566) (lf 11611021453) (lf 11611021453)) (node (lf 1116998273120780440) (lf 138000520839200) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 17181712606) (lf 855785095410728998) (lf 17181712606) (lf 17181712606)) (lf 3293521)) (node (node (lf 1253401) (lf 9372062987713613070400) (lf 1253401) (lf 1253401)) (node (lf 8338874188302428700867) (lf 1130525563669954602) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 69826438324303) (lf 94560953106443)) (node (node (lf 12013854883) (lf 134699301470216) (lf 12013854883) (lf 12013854883)) (node (lf 8634004080183119200394) (lf 666607517010395144) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2056381) (lf 9150485864056349065240))) (node (node (node (lf 4630618117) (lf 105565330604086) (lf 4630618117) (lf 4630618117)) (node (lf 12819243183) (lf 134701314785302) (lf 12819243183) (lf 12819243183)) (node (lf 52232909840411) (lf 7382695958) (lf 52232909840411) (lf 52232909840411)) (lf 3195173)) (node (node (lf 1695889) (lf 7822338321638029361206) (lf 1695889) (lf 1695889)) (node (lf 4362592311) (lf 1103475378200330276) (lf 4362592311) (lf 4362592311)) (node (lf 13134604253569890156580) (lf 101166479163434) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3391845)) (node (node (lf 12349284488) (lf 8634103157169387765832) (lf 12349284488) (lf 12349284488)) (node (lf 117111747289221) (lf 134703731900490) (lf 117111747289221) (lf 117111747289221)) (lf 2007251) (lf 1835019)) (node (node (lf 1368103) (lf 1130512367248523272) (lf 1368103) (lf 1368103)) (node (lf 990904631520952460) (lf 101164197281800) (lf 990904631520952460) (lf 990904631520952460)) (lf 1720444884026638398) (lf 16643981352))) (node (node (node (lf 188423) (lf 112163608428616) (lf 188423) (lf 188423)) (node (lf 106114751766673) (lf 16442392598) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101305051) (lf 891803990382395424) (lf 15101305051) (lf 15101305051)) (lf 3211569)) (node (node (lf 3288473609) (lf 1035951071812173878) (lf 3288473609) (lf 3288473609)) (node (lf 1144019871287656606) (lf 134701181157412) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 15503777959) (lf 104465953325118) (lf 15503777959) (lf 15503777959)) (lf 3424627)) (node (node (lf 120956615032972) (lf 1117015867118256212) (lf 120956615032972) (lf 120956615032972)) (node (lf 15503777987) (lf 1130525565012131902) (lf 15503777987) (lf 15503777987)) (lf 2040053) (lf 1144034161180262490)) (node (node (lf 1333091880732508196) (lf 137998104789004) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 122059683872966) (lf 891789696731185164) (lf 122059683872966) (lf 122059683872966)) (lf 3195139) (lf 1144042956669141032)))) (node (node (node (node (lf 548871) (lf 8486367059599694495788) (lf 548871) (lf 548871)) (node (lf 24741897609229) (lf 137998105427980) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133264076869) (lf 765693306419363860) (lf 51133264076869) (lf 51133264076869)) (lf 3244301)) (node (node (lf 221195) (lf 128657491050586) (lf 221195) (lf 221195)) (node (lf 855785096552530086) (lf 1130514567479771162) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14967070927) (lf 999900283352629284) (lf 14967070927) (lf 14967070927)) (lf 3211591)) (node (node (lf 10182981044251920580612) (lf 9371900858127027437632) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 5033730115) (lf 1130500274902138922) (lf 5033730115) (lf 5033730115)) (node (lf 137454725906634) (lf 891817185193279550) (lf 137454725906634) (lf 137454725906634)) (lf 3383707)) (node (node (lf 1297054836638023696) (lf 138000118751274) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 99739700883462732043010058) (lf 1130525565817438282) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 1693419988264583256) (lf 126454038577176))) (node (node (node (lf 1335435) (lf 9371927868729675431980) (lf 1335435) (lf 1335435)) (node (lf 3288719403) (lf 1130512368053829652) (lf 3288719403) (lf 3288719403)) (node (lf 16510599366) (lf 891809487940616214) (lf 16510599366) (lf 16510599366)) (lf 3277079)) (node (node (lf 13758472325) (lf 7379562420672666271798) (lf 13758472325) (lf 13758472325)) (node (lf 4228276267) (lf 138001460477984) (lf 4228276267) (lf 4228276267)) (node (lf 7181492323) (lf 101166210482214) (lf 7181492323) (lf 7181492323)) (lf 3490133)) (node (node (lf 18143619768329) (lf 8486457146985404858440) (lf 18143619768329) (lf 18143619768329)) (node (lf 55530505183301) (lf 1130507971886301232) (lf 55530505183301) (lf 55530505183301)) (lf 13503584176538449985582) (lf 15033491496)) (node (node (lf 8338730055520019054755) (lf 1103473177297993736) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 74772696449032) (lf 1679437) (lf 1679437)) (lf 2007261) (lf 1144037460855996440))) (node (node (node (lf 9463472261) (lf 15033876534) (lf 9463472261) (lf 9463472261)) (node (lf 855780697969082534) (lf 138000520839190) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 12765561280206010400794) (lf 828759098794573850) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3227943)) (node (node (lf 1302663) (lf 8486421108292781178934) (lf 1302663) (lf 1302663)) (node (lf 69823350956087) (lf 138001058660388) (lf 69823350956087) (lf 69823350956087)) (node (lf 15369543845) (lf 855785096081817648) (lf 15369543845) (lf 15369543845)) (lf 3539301)) (node (node (lf 6107127827) (lf 1008926176989364300) (lf 6107127827) (lf 6107127827)) (node (lf 7822338331541218279556) (lf 16443179096) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2023635) (lf 864791188308672523)) (node (node (lf 88858040197222780681601030) (lf 137997836746760) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436465223) (lf 855758701897170952) (lf 5436465223) (lf 5436465223)) (lf 1153061709118423230) (lf 1144014369366392872))) (node (node (node (lf 1368199) (lf 125357748158536) (lf 1368199) (lf 1368199)) (node (lf 864788446912544912) (lf 134700509429786) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101305045) (lf 104465953177632) (lf 15101305045) (lf 15101305045)) (lf 3359035)) (node (node (lf 5436219409) (lf 9371972910223507357750) (lf 5436219409) (lf 5436219409)) (node (lf 1581121) (lf 1130500274633703462) (lf 1581121) (lf 1581121)) (node (lf 2040039) (lf 891820490707484740) (lf 2040039) (lf 2040039)) (lf 3408249)) (node (node (lf 1302559) (lf 1026943874973335642) (lf 1302559) (lf 1302559)) (node (lf 48933166964805) (lf 1103492972534120516) (lf 48933166964805) (lf 48933166964805)) (lf 8523817079) (lf 94568200896536)) (node (node (lf 7181017131) (lf 1130494775330652172) (lf 7181017131) (lf 7181017131)) (node (lf 1513254010252492816) (lf 7305658327697637818380) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 3260675) (lf 112161729380396)))) (node (node (node (node (lf 548883) (lf 1008916279237083180) (lf 548883) (lf 548883)) (node (lf 97318390292645) (lf 134700106776596) (lf 97318390292645) (lf 97318390292645)) (node (lf 102762974726248130400632852) (lf 891794095985967124) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3162383)) (node (node (lf 1269899) (lf 15436873830) (lf 1269899) (lf 1269899)) (node (lf 1107989974287311014) (lf 1130525562596212762) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 140202699612319) (lf 891802891542118436) (lf 140202699612319) (lf 140202699612319)) (lf 3342663)) (node (node (lf 14295441557) (lf 1035951072483262528) (lf 14295441557) (lf 14295441557)) (node (lf 13356277955) (lf 1103489672254357546) (lf 13356277955) (lf 13356277955)) (node (lf 7315742821) (lf 891820485741428804) (lf 7315742821) (lf 7315742821)) (lf 3539327)) (node (node (lf 2617548835) (lf 1103458883646619656) (lf 2617548835) (lf 2617548835)) (node (lf 120410416455883) (lf 16442572880) (lf 120410416455883) (lf 120410416455883)) (lf 1153058410315284664) (lf 7084369463003828371480))) (node (node (node (lf 7158066364012550996100) (lf 1117015864433901612) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154468903) (lf 134700107235348) (lf 3154468903) (lf 3154468903)) (node (lf 66526426865689) (lf 122058139484182) (lf 66526426865689) (lf 66526426865689)) (lf 3244315)) (node (node (lf 385035) (lf 1008911881861595190) (lf 385035) (lf 385035)) (node (lf 172627486720042) (lf 138002265882656) (lf 172627486720042) (lf 172627486720042)) (node (lf 15772475619) (lf 7305793449980110340134) (lf 15772475619) (lf 15772475619)) (lf 3440987)) (node (node (lf 48930482233365) (lf 8412697192288196706376) (lf 48930482233365) (lf 48930482233365)) (node (lf 117111747289283) (lf 138000521166896) (lf 117111747289283) (lf 117111747289283)) (lf 974947) (lf 918828891312324652)) (node (node (lf 88255274378863047984037892) (lf 1130500272620437512) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921869) (lf 828753600028393480) (lf 44535388921869) (lf 44535388921869)) (lf 2089087) (lf 1053936877918584872))) (node (node (node (lf 10000375941) (lf 109964048269376) (lf 10000375941) (lf 10000375941)) (node (lf 35737416605713) (lf 138001460477974) (lf 35737416605713) (lf 35737416605713)) (node (lf 9224371956933029675210) (lf 101165405421594) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3522857)) (node (node (lf 1695903) (lf 1008922876978036790) (lf 1695903) (lf 1695903)) (node (lf 106115691372703) (lf 1103490771363348516) (lf 106115691372703) (lf 106115691372703)) (node (lf 65428391780391) (lf 855780692129726512) (lf 65428391780391) (lf 65428391780391)) (lf 3359083)) (node (node (lf 981871590588432522) (lf 1144037464345657420) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8412670172896167501956) (lf 16443179118) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 2056371) (lf 1144019866924613643)) (node (node (lf 819750800901554310) (lf 1130525561388253192) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 6375989323) (lf 7453376393276635529224) (lf 6375989323) (lf 6375989323)) (lf 17249067201) (lf 123159932780584))) (node (node (node (lf 79790579942186610048679940) (lf 139651399532616) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12282388643) (lf 1103473178505953306) (lf 12282388643) (lf 12282388643)) (node (lf 1810645) (lf 891820483057057824) (lf 1810645) (lf 1810645)) (lf 3522875)) (node (node (lf 96766755176584) (lf 9371999931821271629878) (lf 96766755176584) (lf 96766755176584)) (node (lf 106115691421881) (lf 1103489671985922086) (lf 106115691421881) (lf 106115691421881)) (node (lf 2040009) (lf 108863999836230) (lf 2040009) (lf 2040009)) (lf 3506553)) (node (node (lf 6375612447) (lf 9371999951612480929882) (lf 6375612447) (lf 6375612447)) (node (lf 48933166964745) (lf 134703328460868) (lf 48933166964745) (lf 48933166964745)) (lf 8523800631) (lf 1008900884731887640)) (node (node (lf 96218878664867) (lf 1130507969470382092) (lf 96218878664867) (lf 96218878664867)) (node (lf 1745107) (lf 101164465717260) (lf 1745107) (lf 1745107)) (lf 3416479) (lf 128654404042796)))) (node (node (node (node (lf 1138821) (lf 8412634126500250615852) (lf 1138821) (lf 1138821)) (node (lf 97318390243469) (lf 1103473178103300116) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098999269653364884) (lf 999883785980035094) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3293455)) (node (node (lf 9887652990688889487364) (lf 126459138850916) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 136901614297241) (lf 134701314785312) (lf 136901614297241) (lf 136901614297241)) (node (lf 140752589668572) (lf 7453250308979743342630) (lf 140752589668572) (lf 140752589668572)) (lf 3178833)) (node (node (lf 10256524826167014998022) (lf 8634103152771341254720) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 13624729795) (lf 134701583564842) (lf 13624729795) (lf 13624729795)) (node (lf 7315693613) (lf 999910174259609674) (lf 7315693613) (lf 7315693613)) (lf 954846692946640920)) (node (node (lf 11476967587) (lf 134699301388296) (lf 11476967587) (lf 11476967587)) (node (lf 129207314784459) (lf 16845226072) (lf 129207314784459) (lf 129207314784459)) (lf 893021) (lf 8633941001194523066392))) (node (node (node (lf 2483101701) (lf 9371981911925203976236) (lf 2483101701) (lf 2483101701)) (node (lf 7449468967) (lf 134700509380630) (lf 7449468967) (lf 7449468967)) (node (lf 52233044189259) (lf 891820483057057814) (lf 52233044189259) (lf 52233044189259)) (lf 3211553)) (node (node (lf 1187979) (lf 1008916279908171830) (lf 1187979) (lf 1187979)) (node (lf 12953559213) (lf 16845045792) (lf 12953559213) (lf 12953559213)) (node (lf 15772442787) (lf 828759099868315690) (lf 15772442787) (lf 15772442787)) (lf 3318163)) (node (node (lf 101165338624136) (lf 1053965471529648200) (lf 101165338624136) (lf 101165338624136)) (node (lf 125907840344261) (lf 138001461477438) (lf 125907840344261) (lf 125907840344261)) (lf 679987) (lf 1053936880133685292)) (node (node (lf 125355869642914) (lf 1130507969201946632) (lf 125355869642914) (lf 125355869642914)) (node (lf 121509793849541) (lf 828759097586614280) (lf 121509793849541) (lf 121509793849541)) (lf 69826438225983) (lf 13422362664))) (node (node (node (lf 13221666949) (lf 126456722931776) (lf 13221666949) (lf 13221666949)) (node (lf 11215908654132681310224) (lf 138001997414422) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1810525) (lf 84669778034714) (lf 1810525) (lf 1810525)) (lf 3309867)) (node (node (lf 1140957193) (lf 8634058111277509328950) (lf 1140957193) (lf 1140957193)) (node (lf 140200551833775) (lf 134701180911652) (lf 140200551833775) (lf 140200551833775)) (node (lf 13208400238163494748198) (lf 96764405940272) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3309935)) (node (node (lf 14832328845) (lf 9371999943915899535436) (lf 14832328845) (lf 14832328845)) (node (lf 12027736546106405347334) (lf 1130514569895690302) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 9224480056518695862450) (lf 123158993657932)) (node (node (lf 26940786663461) (lf 134699569823756) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 74772696924168) (lf 7449862223) (lf 7449862223)) (lf 2105569) (lf 126458870415400))) (node (node (node (lf 110511187435657) (lf 128656551526476) (lf 110511187435657) (lf 110511187435657)) (node (lf 34638307680295) (lf 1130500273828397082) (lf 34638307680295) (lf 34638307680295)) (node (lf 1576312102422429726) (lf 7305658340891777351716) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3408193)) (node (node (lf 1812127763) (lf 9371846814931498893376) (lf 1812127763) (lf 1812127763)) (node (lf 869299194305118384) (lf 1130514568285077542) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 59930565173291) (lf 111063023157322) (lf 59930565173291) (lf 59930565173291)) (lf 3375485)) (node (node (lf 4228112407) (lf 1144039664711090276) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852041) (lf 134703462613062) (lf 48933703852041) (lf 48933703852041)) (lf 16712130743) (lf 100065759117336)) (node (node (lf 783720904639398026) (lf 1103492968776024076) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1794259) (lf 81369229344788) (lf 1794259) (lf 1794259)) (lf 3178761) (lf 1008906383632285740))))) (node (node (node (node (node (lf 286725) (lf 8043645201829859950636) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 1103503963892465676) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 738671708118220820) (lf 1744981) (lf 1744981)) (lf 3326217)) (node (node (lf 900803498022609030) (lf 136353669906516) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 105015777091751) (lf 1103489671180615706) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321423) (lf 855785095276511268) (lf 15101321423) (lf 15101321423)) (lf 3260741)) (node (node (lf 12013756563) (lf 1008922877649125440) (lf 12013756563) (lf 12013756563)) (node (lf 1153027620096901296) (lf 1130525563401519142) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 13355938164705535475786) (lf 12348932184) (lf 13355938164705535475786) (lf 13355938164705535475786)) (lf 3506557)) (node (node (lf 14966841503) (lf 1144050659827368056) (lf 14966841503) (lf 14966841503)) (node (lf 1663051) (lf 134703731048522) (lf 1663051) (lf 1663051)) (lf 16577781943) (lf 119856968712216))) (node (node (node (lf 1335431) (lf 9371900847131911159852) (lf 1335431) (lf 1335431)) (node (lf 846771849111306380) (lf 138001058529300) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14899888326) (lf 891803990382395414) (lf 14899888326) (lf 14899888326)) (lf 3277077)) (node (node (lf 13758505101) (lf 136355146301546) (lf 13758505101) (lf 13758505101)) (node (lf 136351858475160) (lf 16443179040) (lf 136351858475160) (lf 136351858475160)) (node (lf 17181712604) (lf 882806693175001126) (lf 17181712604) (lf 17181712604)) (lf 3342673)) (node (node (lf 18143619768341) (lf 1008918480139419720) (lf 18143619768341) (lf 18143619768341)) (node (lf 1613893) (lf 134701583810602) (lf 1613893) (lf 1613893)) (lf 69826438291535) (lf 94567328481320)) (node (node (lf 15235080355) (lf 137997836353544) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478226456714) (lf 666607517547266056) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 2105589) (lf 1008922874964770840))) (node (node (node (lf 2483200005) (lf 109963377180726) (lf 2483200005) (lf 2483200005)) (node (lf 11745452199) (lf 137999849668630) (lf 11745452199) (lf 11745452199)) (node (lf 50033349713947) (lf 738675007189975066) (lf 50033349713947) (lf 50033349713947)) (lf 3227941)) (node (node (lf 1302667) (lf 8043699250522946633782) (lf 1302667) (lf 1302667)) (node (lf 4362592303) (lf 1130496975964553252) (lf 4362592303) (lf 4362592303)) (node (lf 13134604257418382180388) (lf 7453340383171314171946) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3424613)) (node (node (lf 101165338624136) (lf 8634112164368642523208) (lf 101165338624136) (lf 101165338624136)) (node (lf 125907840311429) (lf 138002266783818) (lf 125907840311429) (lf 125907840311429)) (lf 2007219) (lf 1835147)) (node (node (lf 30239321546787) (lf 1103492968507588616) (lf 30239321546787) (lf 30239321546787)) (node (lf 120960037978252) (lf 999900281473581064) (lf 120960037978252) (lf 120960037978252)) (lf 1153061709118619870) (lf 17046683688))) (node (node (node (lf 319495) (lf 116561655005256) (lf 319495) (lf 319495)) (node (lf 12953460909) (lf 16845045782) (lf 12953460909) (lf 12953460909)) (node (lf 14832853205) (lf 891806189405683744) (lf 14832853205) (lf 14832853205)) (lf 3260721)) (node (node (lf 5435957257) (lf 1117015865104990262) (lf 5435957257) (lf 5435957257)) (node (lf 1144019871287591070) (lf 137999716040740) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1108012517094375590) (lf 104465953390654) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3473779)) (node (node (lf 120958896783508) (lf 1144037464882528340) (lf 120958896783508) (lf 120958896783508)) (node (lf 8486430125394151096454) (lf 138001460871230) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 2007269) (lf 1144040757645852683)) (node (node (lf 1333088032240467976) (lf 1103472078054785036) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 12396576851988690042896) (lf 828752500785184780) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 3219847) (lf 100067101294636)))) (node (node (node (node (lf 286731) (lf 8633941012189639344172) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 134700106694676) (lf 26941055082509) (lf 26941055082509)) (node (lf 51133264076821) (lf 101165002588180) (lf 51133264076821) (lf 51133264076821)) (lf 3260685)) (node (node (lf 352267) (lf 136354072559706) (lf 352267) (lf 352267)) (node (lf 9076653869361651925158) (lf 137999044706330) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114587355) (lf 101166076510244) (lf 17114587355) (lf 17114587355)) (lf 3227975)) (node (node (lf 10268876947) (lf 1008926176184057920) (lf 10268876947) (lf 10268876947)) (node (lf 5033746499) (lf 134702523826218) (lf 5033746499) (lf 5033746499)) (node (lf 137454725906602) (lf 104459510874174) (lf 137454725906602) (lf 137454725906602)) (lf 3408255)) (node (node (lf 1297071879269629968) (lf 138001460928574) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 99740291179273090748661770) (lf 138002266177610) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 206716307161204) (lf 128653061865496))) (node (node (node (lf 1335443) (lf 1026943871886327852) (lf 1335443) (lf 1335443)) (node (lf 3288719399) (lf 1130514567077117972) (lf 3288719399) (lf 3288719399)) (node (lf 135254830104774) (lf 108863999754262) (lf 135254830104774) (lf 135254830104774)) (lf 3293463)) (node (node (lf 13758734477) (lf 7527136373262611120182) (lf 13758734477) (lf 13758734477)) (node (lf 4228276251) (lf 134703328296992) (lf 4228276251) (lf 4228276251)) (node (lf 15772459235) (lf 101166210547750) (lf 15772459235) (lf 15772459235)) (lf 3277145)) (node (node (lf 48930482233367) (lf 8634031099575349706824) (lf 48930482233367) (lf 48930482233367)) (node (lf 55531042054213) (lf 1130512369932877872) (lf 55531042054213) (lf 55531042054213)) (lf 13503584176538181550126) (lf 15032713227)) (node (node (lf 1351717) (lf 1130494775062216712) (lf 1351717) (lf 1351717)) (node (lf 44535388921925) (lf 891787497707929608) (lf 44535388921925) (lf 44535388921925)) (lf 2007229) (lf 981879282806915112))) (node (node (node (lf 10000343173) (lf 125356540198966) (lf 10000343173) (lf 10000343173)) (node (lf 1450033) (lf 16443179030) (lf 1450033) (lf 1450033)) (node (lf 122610379350219) (lf 855785094605422618) (lf 122610379350219) (lf 122610379350219)) (lf 3260711)) (node (node (lf 1433735) (lf 8633995060882726027318) (lf 1433735) (lf 1433735)) (node (lf 4228309039) (lf 1130507971080994852) (lf 4228309039) (lf 4228309039)) (node (lf 1099004218327990436) (lf 101166881636400) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3359079)) (node (node (lf 10404368998033136959498) (lf 1026943874033811532) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 8412634141899923931268) (lf 16845832280) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2023603) (lf 900825483422728199)) (node (node (lf 88859811084653856798556166) (lf 134699301928968) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 7305793433487435923464) (lf 6376005711) (lf 6376005711)) (lf 17249067257) (lf 123158187737128))) (node (node (node (lf 1630343) (lf 126457259802696) (lf 1630343) (lf 1630343)) (node (lf 1466419) (lf 137999044313114) (lf 1466419) (lf 1466419)) (node (lf 15101305037) (lf 108863999754272) (lf 15101305037) (lf 15101305037)) (lf 3391803)) (node (node (lf 9731940489) (lf 8634112154473037873206) (lf 9731940489) (lf 9731940489)) (node (lf 35738356162593) (lf 134702523793446) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892553) (lf 107764488273988) (lf 1892553) (lf 1892553)) (lf 3424633)) (node (node (lf 2214846491) (lf 1053965472737607770) (lf 2214846491) (lf 2214846491)) (node (lf 40136939708425) (lf 1130514570298343492) (lf 40136939708425) (lf 40136939708425)) (lf 8121147495) (lf 7084324427007554584600)) (node (node (lf 7181033515) (lf 1103475376589717516) (lf 7181033515) (lf 7181033515)) (node (lf 1513254010118275088) (lf 828755799320117260) (lf 1513254010118275088) (lf 1513254010118275088)) (lf 3285391) (lf 116559775957036)))) (node (node (node (node (lf 548899) (lf 9150485875051465343020) (lf 548899) (lf 548899)) (node (lf 97318390292621) (lf 137998641659924) (lf 97318390292621) (lf 97318390292621)) (node (lf 117112149942421) (lf 999880487445659668) (lf 117112149942421) (lf 117112149942421)) (lf 3211535)) (node (node (lf 1400971) (lf 15705309290) (lf 1400971) (lf 1400971)) (node (lf 1107989974220161190) (lf 137999044952090) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 17114587343) (lf 999889283538681892) (lf 17114587343) (lf 17114587343)) (lf 3195211)) (node (node (lf 14295408773) (lf 1053965470992777280) (lf 14295408773) (lf 14295408773)) (node (lf 13624713411) (lf 1130511270018580522) (lf 13624713411) (lf 13624713411)) (node (lf 7315742797) (lf 107758045757508) (lf 7315742797) (lf 7315742797)) (lf 83571943604235)) (node (node (lf 2885984291) (lf 1130480481410842632) (lf 2885984291) (lf 2885984291)) (node (lf 129206509478091) (lf 16845226064) (lf 129206509478091) (lf 129206509478091)) (lf 2089211) (lf 9371765728147973521432))) (node (node (node (lf 1089541) (lf 1144037462198173740) (lf 1089541) (lf 1089541)) (node (lf 4228243499) (lf 1130525562193559572) (lf 4228243499) (lf 4228243499)) (node (lf 66526426767385) (lf 12348932118) (lf 66526426767385) (lf 66526426767385)) (lf 3277083)) (node (node (lf 385055) (lf 8486367065097252634678) (lf 385055) (lf 385055)) (node (lf 172627486720026) (lf 16442327072) (lf 172627486720026) (lf 172627486720026)) (node (lf 15504007363) (lf 891803991053746214) (lf 15504007363) (lf 15504007363)) (lf 3490139)) (node (node (lf 48929945329673) (lf 8634058121173113978952) (lf 48929945329673) (lf 48929945329673)) (node (lf 125907840311491) (lf 1130525564072607792) (lf 125907840311491) (lf 125907840311491)) (lf 974931) (lf 981879282806915079)) (node (node (lf 125905692565667) (lf 134702523547656) (lf 125905692565667) (lf 125905692565667)) (node (lf 51132458688581) (lf 7305658325498614562824) (lf 51132458688581) (lf 51132458688581)) (lf 69826975227999) (lf 1144008871808172072))) (node (node (node (lf 11074117765) (lf 116561118134336) (lf 11074117765) (lf 11074117765)) (node (lf 91880723694654925561987088) (lf 134703328296982) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 9224371956933029675162) (lf 855768597501820954) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162411)) (node (node (lf 1695919) (lf 9150539923744552026166) (lf 1695919) (lf 1695919)) (node (lf 140200686117047) (lf 1130512369127571492) (lf 140200686117047) (lf 140200686117047)) (node (lf 61029808136231) (lf 7305793455477668479024) (lf 61029808136231) (lf 61029808136231)) (lf 3391851)) (node (node (lf 10403094669) (lf 8634103159368411021388) (lf 10403094669) (lf 10403094669)) (node (lf 1630279) (lf 16845832302) (lf 1630279) (lf 1630279)) (lf 1859795) (lf 123158725189704)) (node (node (lf 1035923583015338118) (lf 134699302109192) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 891787498379329544) (lf 7449731147) (lf 7449731147)) (lf 2105593) (lf 1053962166686400552))) (node (node (node (lf 79791760533807327459983364) (lf 15034056780) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12282388627) (lf 1130494776270176282) (lf 12282388627) (lf 12282388627)) (node (lf 1810637) (lf 107757508788256) (lf 1810637) (lf 1810637)) (lf 3277119)) (node (node (lf 1204243) (lf 9372062982216054931510) (lf 1204243) (lf 1204243)) (node (lf 106115691389105) (lf 1130511269750145062) (lf 106115691389105) (lf 106115691389105)) (node (lf 136354878750920) (lf 108863999901766) (lf 136354878750920) (lf 136354878750920)) (lf 3539321)) (node (node (lf 2080595991) (lf 9372063002007264231514) (lf 2080595991) (lf 2080595991)) (node (lf 48933703852101) (lf 134703328641092) (lf 48933703852101) (lf 48933703852101)) (lf 7986798647) (lf 8412490000317058220056)) (node (node (lf 129204361732267) (lf 1103489670241091596) (lf 129204361732267) (lf 129204361732267)) (node (lf 14698586323) (lf 891789697402585100) (lf 14698586323) (lf 14698586323)) (lf 3449251) (lf 136350985551916)))) (node (node (node (node (lf 1204357) (lf 8633995055385167888428) (lf 1204357) (lf 1204357)) (node (lf 103915728511117) (lf 1130494775867523092) (lf 103915728511117) (lf 103915728511117)) (node (lf 1098995421161226388) (lf 12348293142) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326223)) (node (node (lf 9887797105876965343236) (lf 128658162139236) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 136902151184537) (lf 137999849668640) (lf 136902151184537) (lf 136902151184537)) (node (lf 15101313244) (lf 765703202024013862) (lf 15101313244) (lf 15101313244)) (lf 3211601)) (node (node (lf 10256632912558071889926) (lf 8634112159970596012096) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 14161600707) (lf 138000118448170) (lf 14161600707) (lf 14161600707)) (node (lf 7315497005) (lf 122052099637328) (lf 7315497005) (lf 7315497005)) (lf 123155503964184)) (node (node (lf 12013838499) (lf 137997836271624) (lf 12013838499) (lf 12013838499)) (node (lf 120410416439491) (lf 138003608354910) (lf 120410416439491) (lf 120410416439491)) (lf 208914994790492) (lf 9371810764144247308312))) (node (node (node (lf 4630585349) (lf 9150638997438796218412) (lf 4630585349) (lf 4630585349)) (node (lf 7449600047) (lf 137999044263958) (lf 7449600047) (lf 7449600047)) (node (lf 52233044189211) (lf 108857020432406) (lf 52233044189211) (lf 52233044189211)) (lf 3244321)) (node (node (lf 1187975) (lf 8412616117599299239990) (lf 1187975) (lf 1187975)) (node (lf 1581245) (lf 138003608223776) (lf 1581245) (lf 1581245)) (node (lf 1876069) (lf 855785095679164458) (lf 1876069) (lf 1876069)) (lf 3342687)) (node (node (lf 10268868744) (lf 1117015866312949832) (lf 10268868744) (lf 10268868744)) (node (lf 112713432342661) (lf 134703329247300) (lf 112713432342661) (lf 112713432342661)) (lf 13651122103079349665842) (lf 13422878792)) (node (node (lf 125355399856260) (lf 1103489669972656136) (lf 125355399856260) (lf 125355399856260)) (node (lf 112713566560397) (lf 7305703361494888349704) (lf 112713566560397) (lf 112713566560397)) (lf 1720444884563640414) (lf 13690830888))) (node (node (node (lf 13221798021) (lf 128655746220096) (lf 13221798021) (lf 13221798021)) (node (lf 106114751783085) (lf 138002265882646) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241869909) (lf 101166075904032) (lf 6241869909) (lf 6241869909)) (lf 3391789)) (node (node (lf 2214731789) (lf 9150566945342316298294) (lf 2214731789) (lf 2214731789)) (node (lf 140200551833759) (lf 134701180977188) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007367) (lf 882809992917844030) (lf 15504007367) (lf 15504007367)) (lf 3482023)) (node (node (lf 12684796045) (lf 9372062994310682837068) (lf 12684796045) (lf 12684796045)) (node (lf 12027736546106338197510) (lf 138001460625470) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 991349) (lf 1026932874555457612)) (node (node (lf 22542605918217) (lf 137998104707084) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893198023) (lf 999873890375893000) (lf 13893198023) (lf 13893198023)) (lf 2105537) (lf 128657893703720))) (node (node (node (lf 684626317392527492) (lf 136353133035596) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 34638307581975) (lf 134702523695130) (lf 34638307581975) (lf 34638307581975)) (node (lf 1576329145188204574) (lf 828755800930730020) (lf 1576329145188204574) (lf 1576329145188204574)) (lf 3440961)) (node (node (lf 3422773267) (lf 8043699256020504772672) (lf 3422773267) (lf 3422773267)) (node (lf 9445602264933595545776) (lf 134701315129382) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 59930564976683) (lf 12348751952) (lf 59930564976683) (lf 59930564976683)) (lf 3391869)) (node (node (lf 6375596055) (lf 1117019166458445926) (lf 6375596055) (lf 6375596055)) (node (lf 13490512069) (lf 138001997496390) (lf 13490512069) (lf 13490512069)) (lf 17114783975) (lf 105563317338136)) (node (node (lf 8633859947400709554314) (lf 1130514566540247052) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1728707) (lf 693635711844433940) (lf 1728707) (lf 1728707)) (lf 3211529) (lf 8633895976193365557292))))))
set_option maxRecDepth 524288 in
private def p26155 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ec6c68dcb8bc618a408e4dc39bd207c410c8b291b92092c585821d167208b42cb8dc305c60bb46e54dc39bd207c410e8b3903c208645948199045a09ec6e18a6a9bdf37a402b80a900fd355612b8d55039937266f481f1043a2ce410c8b2900ae02a42d285a10b2e0bac1738307053237244ec8ded80d601fa6f4c5a50b4637a46f5c18302d137a60f88de5048a165c6d982e69bcf04940c54de58b4a16646f1c2250452025c1248da4815307c42d285990b2e02f406080c305ce09940548225045236960ce8204815307c4060859701860b9c1328b3905da364c06280bd040e16942d0859b0b3202a407783a7172e2b0418389d9171e36bc143806301222c2c11781e11b49378637c868a8d331bec30b400d829e18cc31b85e70bde185c34c80bb001a0e320f8c1f116ad377e31b86db0d3137762f18ddb8c7606326e9c0fd00ca374a3d7c7af0c3937662cb82e701b20bb41e48dc7831602ec6d3863a9b3715542a4806d0526366a0f8cdb11652165c0f8806b019a033c4ec82e705ee2b046e48b3883e3165c6e381f116720bdc1738dcf818209b20f8cdb1165207c41048ae7041628346e38ac11b9e27646e4c06301d236bc116808f1b92061c0c18b9f14d62a5c6cf812d1baf03f46eac0bb1ba718646e8c5eb0c5604726e4c22d0b2e0bac173828705da29ac585812d1b91373e02b85a50b4603bc0dd807f005e04ec0b38dcd8306362a6e3c1f11b622ca42d285a30b2e030c069822b049609145858b390412082c5738a0d00ae371c17182ed1582372c4ec807f037604ec0178d8b02cd372e6e4812d14d537260f080e91b5e062c32085ef0cce09726e3c0c31b622ca40f8824516720824573820b141a092c58581990456034c13d8dc714d5370e03381cd0c92178c2fe80e51b5e370c096800500e9371e02b81bb005e362c54b817701fa36fc5608dc313b2371609d807e9b87019c09681e1023607346e0c62d0db6193a6dfc5a50b46059a6d0c11b00ea1c9631487238df217f2311c63d09b31bec31141f18e4a2d5c17b8b390e4607c426c8597037a2b9c0ee8b0b1b420a1c17547258e46165c6d082e68e471c943914da183e21364125824516162ce40ee81bd15cd1c8e2cd8737038636c459485990aa615240c38183173e29ac54b80fd1b421c8a6dec70d0dc136ce17b8b569b6316646d1c0971b61363607b80fd1b19353604c8d4c8f5f0734393c5f10ca11c962cd85990aa6152439241f18b3616642a985490f5e07c4392c18703062e7c54b84450e472e3c2e2cd59085d07c62cc87b50e4e36cc59481ef03e213643f9851509561c8c392859b0f5e165c3db81c30586368c17182e704f6092c1228b0b1672073432685eb0c32171405d8dbb81d22b026dcc04d00fd17166cf838b0b8a141c6dbc70f0daf1c0436b4da396ae0bb42cc87b50e4e36cc59481ef03860bdc5608da3167136d632880bb0be218726d9c5991b63092410041c39b5e2b020dec1bd0042070a6d7c17114d536b60cc81cc9b57095c6d4c0bb0cc6369e37c86149b4b166c2cc80ed04ae198c2f1861501760f2c1e68d9c9b4703a412b86670bde19040c74da1952e2b046cf808d0b361664222882b03de053c31985e70c2e02ec0758b969b3f166c2cc83d907aa36765c28d59171d366e2cb80cd019e0baa6ccc59705d6061c6cbc5530a9210a26cac13b02cd364e2cb8d918182030c1754d8f83360752042c06b0109206618382e6902f15b46bc85c089b320642cc84f109b220fa368c06f062a36222fbc0330375136640c84f3173a165c40b884309d220ec2b984ad1b1e1c442fb86d109b20dc45cb4d8f8b2e210c16185c09b1b362c54b46fd8dfa167a6c5c59b132702540aa48198586264c2cc85970aa6152469488411b162064275883d095a15bc2c786eb0bf61b3c26c83570855362e2cb8b9d086e10c43bd8d71104d34a62b68d289b13154c2a4836707c610a26c3c28716ad0b962a9854908550b8e17280d305c536162e885c89b0715a419d8473083536060d281a70ab9359e15f84771acd17e62fc86f49af31c2c2fd8d789aff15bc2c64d7d8ada170a6b4cd690cd935ee37785f70cfe0bc26bcc6eb0b1935de2be85650bb60a6c2ca4d758bf619ea6b9c5750b8519a638686689ae315a41fa8475022a10726b7c4750b650d961b283249adb11a42d946e58dca14fa6b5c5970af21722358c70d0d6135a638686ea84c709ac13180d89acf029c0b44d398aa2150c69c4d65857e16ca6b1c24903f9358612381fe9abf15d416682809abb007c018834c9ab701ac079807e9a7f0c7469f4d5981320f7c18e83aa9aaf09646aac6490df2198a6a9c5970baa0af42d944e38db618b226fc36709be138c2ae4d518196034401a4d4f8b3e1b1c37887028343067c0d0855c884f1614213806f07be0d9a6a6c3e10755352e2a5855708511ae637c86b89a9311bc1e34d478aca15e42ca4d4580d603cc0414d4380d60e140414d418df21a7269fc09907be0e8a216c42d0a9a109a69ec477058216ca69dc5530a8a34e615f8d3788ee16ca69ac4490b3e1ac4699c70d0df934c60d181fc9a5f157c2c784c31a5b1bb4362c7010d8934ae23785b2889b11841c4844c9a53163c2e086eb1a4f1c3438545918abe15c42c843fb87f20fec01a4d2584e20b1415a4d23839607922c6c55f0b19) (q (ReplayFast.packedGroup 6 0x386c714c0650239389e096818a9c4b166c2cc83d707b6388e57e8d5915f5286e0328a1a9c3703dc07e8e1a9c4303b405d4e1f8e1a19b270ec317078d386e6e68a769c3303541754e178b36166470acd5916fd384e0b8817714dd384601d80749c1f2bf426b8b7a9c1b1bec3054da99b520962705c59b0b3229dc54684d71ab22a2a699c53f0b3e34cc37045fb8bf61c2c2e14dbd8a7e36f43614e098df619626abcafd139237ec0728d569c0f05bc05d809f1057185437c86088d1700e42f88079039e17f400b85e30d160d6a349c3d707b62dea2f9c695017617cc30f45f18c9219442f185f10bfa1a4c4154e058c3202ea701c0bb0c2a18642f185eb0bfa1a3c415c82b00f13806374868e9bff019c0348afa9bfb064c1024dfb8332073a6f5c30f06bd37a66c58249165700bc1024a2784920812335cd591705179e2f38de51b6219ac5138b1095a718ac08d4a2783e2179c335824b00da16942d08597011e2cac18382e305ce09ec060816d030e060c5288aa915a637a4092812700fe013c5134b5780ea001408d4b2b8bce19ac5954819809e01fa335c24b0b4a168c2cb82871bd60baa2f3c24b00da179c0cd866b0bce092c0f885a50b42165c3da881902da061c0c1830705c609ec5ab4df99bee02ea6efcddf017537d6374862a96af024c5ab87d7165637d402b806d00fe0494569c23314a22aa4540806501fa03a408d8ad31bef18ac37486189beb1f5c5288de99372019411980e515522a04569812d01fa377e30d8dc589c6046a40cc24b0b4a16842cb8818943702ec30c85eb0c56048a415c00906b51f5e046808f14f51f2e07680e51399179e12585a50b42165c2f387d68beb1be431445e78bce092c0498b5700da07c4060816d030e060c2fa808f0472286c41581d503ae0a1c3e5804d1b4f13bc0414a1b80da2b245218a7315362b8c07483dd1bae0494093812d143626ac02a807e905707c4125809316ae179c2fa8239011e060c0c3816d018220ac5528a7d149a2cdc1ee8da7136a01346e28dd701d62cca6ebc0651bad3716036812500fd369e032803d01c604b403a8d938176361e6d385fc905707c4125809316ae179c2fa818702da01b4104866b105603a40768ab8905708e4047882b0cc6178c30a8ad394a22d4c03283dd017520ae11c82588f6f092c036866b850e07522fac24b00da07541438b108bcf1694125809316ae088c0f885a30b361664010802f006637342fa8ad3018203540b6818701620eac0b383ad0cd600bc6e68193004216941258b57044601b404782390f6e01946c385e714fa2cdc59880fd07ba111428183911bbe053a31bc6db0c6d179e0f182090bce2d1c6e289c88bcf08e4047859b0b320f5c281882b03e619642f38617017603a45378445157d361e5648a7315362b8c56d80fd01d2361a569c5a5049616842cb87d785ce0bac14383068f972cac0f189b88f6f16941258b570446165c3db82eb050e29423dbc02f1b9a00cc2cd859901aa061c1d58a4d148628fc52f8a690412140c222882a8cd737a452545f58b4a092c0498b57044607c42fa828703a619ac3d981ed16211ed62d285a10b2e030440c47b38b321f0a39bcad313560dbc56b466b8b32165c3da87b70a421eca2fac02f1b9a00cc01085a50496024c5ab8223038a166c2cc859705860b8c6c982eb05da02c406a816d030e0eb41d585f5149a292c5208a69148628fc52f8233011e03a41ee844504121cdc6d545f58b4a088c2cc80651bd219ac28185f50f9519ae11c808f16622b6c55a8b8d041203a41ee8daa8beb166c2cc85970a061ed43eb87e504e215d4140866b0bea19bc15b844515c6082459b4de995462c3453d8b25163603a4119808d01fa361e1ee844500192d5e2cc8df483e316942cc81f11bd2024c6c380a904962d5c1118df5834608125abc0a903862d5a6ddc2ed0315070e2cb82f7050e0b8a054cd8715ce37a405485530a922c2c0e181df13b201ac6d9c04d0bdf020c1c1842a8387070c2f74d9b84f60bb46aa45ef9b0e2b9c585819500ce37a404980a903e2165c6dd8b39048a085c594808f046a17bc6d982eb05ce09ec17b81cd0c9a1ba46cd861901b20f2405d4db383e237a410b8b29046a023c0338597030e2e7c6cf80bb0c3217ac3268dad04f636ca2f7cb0b03e237a46dd8b39042e2ca411a8d8715822b9c0ca80a90b2e038c4ec804d1be2060c5358a9701fa17bc6d9cdb305c517be035806704f60734327807f0bde0494316811a9be309142cb85550a9237be17582e71b870bdc1494dbb9b0e2b9c58581951bd2024c0f882070b4a16641278223049208140178dcd152e02346e18dbb1b19370e12485991bd2024c102802701520f246cf80d9030e2e7a6c6c22f00ce165c05d8dab0c320bb42f582e30c9a09ec0e64d879bd202a40f882070b2e086410e805716522ce4047822d1b1a03340b6818703062e7c5358a971582367c03280e9017618642f5864d1b0e2c2c6e18dab1b5a3726176827b05c5370e0f089d900fe04946e947238e4619226c3c06d0496066c6c381d49b5f05dc08d4d8d958237a40f8821d167236bc0748dc9019e092c58580671b8627646f781251be209ec5358d8d023637ce6ee86289be33724067824b1616370c4ec8def024a019c6f481f1043a2ce40748daf0b2e0b8c176818b14d6) (ReplayFast.packedGroup 6 0x2b3c071812d1d522c4c3aacec50db619040c540b582921bbc0c2818302da018c3aa827f016a2ab45b281e103be0724071812d165a2b3c7548b13011e3b341768b6707ba371a766cea91626035406980c70b46166c2cc8e8f16ce140c5ae8e1d874e38741d547558306018c2d285970b42290452a80e304763b341818e6d03c20bbc76882d10ea93b46520818314aa0bbc0c28a691d8e05b4767c0bb0c2a1be4331825c9d9b06145348ec70306295411d8a4101c60524377816d01aa034c06380630b36166476480bb0c2a1be43048a1113be00e404f809d075a081c1d38e551d97297c6ddca4b0a0629aa508c18514d23b1c0c18a5504762904071816d00c6034c76480bb0c2a1be431d85fd02ae284401d813300ea077c6dd4ec9811e022c5258ebb13bd3b1e2cd859907aa0f6452f8d5914b902d60c180d300c609fc7298aad01c604b403a85fd0bfe1be437d86150c52182c76380b5045e08d45968b131caa3aec103809d13e93b1e0c18aad025a05b40318ec7145203e408e4ec783062ab4071818516ca05b4031815713ea022c05d83d5079e0f6470b8b5c9cdb2cb413f8a4c9b7705b45218a411b7639b2762c2350332023c30d864f017607442918d9f173d3b0e2cb82451cad3b066fa86349b4b04b45544ac98b322b2458680971b493aa60ce8ea89d7f0eac59846858dd21a1275ec1bd037e067411246958cf21a5275dc0930b32085c1004eb9905602ea75bc05704323ad60ce81ba9d67185c05d4d4181760fb46a086149d63038c54f4eaf81f2291a756cb0d05622cb2755c0971d0d3aa62cc8097042a080a6dfc1291b7d3a9e715818a8f6f066c3db4ea581fa3a7e0968e669d27018c06e8e929d3708740b44e93813a01dc739ce110c19390e07e811a9527165c0c1824505cd1bbe50986ef1cd239ac74d81bf0aaa152454980cd01a6060c14b84e903ad2a4e50986ef1cde38da3d9c55f1ce51bbe50986ef012a39ac03885a50aaa15245498e930f660a5c7438e97044d1ece2d281831c86092412282228ddf1bbc5098e6b0f6601c474f8a931d260a6475282870306390c561824503c22b22752c5550a92166414b8acf1cbe3a8c564825310bd3a8e2d285a3048609b406080f11d43362c081816a9d3f284c7358e6903763a6e2aa8549005e066c6e682969cd316942d1805b00ae05aa377ce691d36157c3d981e3142639ac03885991ce61bbc378867f15263a4c14c8e9910bd3a762d285990452089c12082049d37284c73580710b322a4c749829d114d3a6616482f09d0f16647434e9782ae04fa749c5550a9204f472382909d1b1af430e80bb079e0f541ec8e17156939d6387866f8e0219ba733c06301c605c40c5811b1bea18fa727cd8b0206393c5088dbf82662902549c5990f1e01c44e84a139c6e36fc5098e6b0b46166c2aa85490b2e16842a98a9300d6013c079808300fe04ec1488e7505aa399c54a842b06c239c2549c9a31526396c5498e6b0aaa15242cc8a3f05220a64537812d0f1d3a2e35386790c2539762fe86f90c520482549ca931cea3a2c72e4e758a92165c2a982451cea0b9a72eca931d1a397232ec65d0d7a1842746c06304863a4c7468e9700ee04c451f4e978c021ba43508a8f152e3a561e883ec9d2700e401e89e11d2329cc747c0f1043a09b2746c0e7151d3a2e1be8a8e9d13399433f4dbf821636fa743c1a3048e0812742c49b07c610aa741c24303a93a062c78e7f8b3e1bb438086fe9cfb062c6e8cdd10c7d39ee272842e9b0f02ec6c38076957b01340b549d193a2299e5338a410272267a533c131025e269a4e8ca67157a04b44e84e6b8b32214473585970b320b444544e798b4a168409d83009033030406688188bf317e43564e6d8b4a168c06980c11cda09b273bc59705ee0b8a73ac187085139ae2cc8e6b10a139ce2b6858e9ce3129c24d4e6f812a166c0aa85a50b4600bc00f8103037639b610e816a8113022457646b38e021aca735ce691cce35cc38787010cde3942734c5990b2e22a2733c5490aa611e42144e658de21bba71cce3902d5398e380866f056d1aa638086a89cc30bb447a4e5f8b2e166442082c9101d397654285550a920a5c47a4e5b85ee2a0247ac5970b3223d416282d1124523d62cb859911ea0b2445c4d7585e219b66ba866c9cb32d741eb8b669cab02542cc8e549caf060c1754e558406080401780d31b15394e01c803b13ea055c5144e5184e20b4415b4e4f825a04a450b470b8e1a1c2c6be4e4d94f6140c5464e4b829611ec54a4e49845a08bc5754e2387b20f547114e4782063732722c18302cd390e2cb82eb05320b9a720cab502e2297a709ce13147e05bc5204e3d954605c45254dc59b8a38f271fc24f1c6d38f6033861b0c9e02ec29381d09c7703a455c469983e602ec34c86588caf1be432b4e3981de01fa71bc5a10a6517ae2cd85991636356458c45e380ce08cc05d86190bd6193430a85e30cc638da6c6c097049216641008205040e064c6c64e378b2e36b413d82e305da097271ac19909ae0742719c6e90c9938c65258a21136638be094811a9c5718fc708c6e90c0137a603381e11c2102262f380891c5a291c7158171153d02262cc8089011a023c53b8aeb030637a2716c0e9153d38ae2f38a4700ca07c47128233017618642f5862b153e38ac0978b049c57))) (q (ReplayFast.packedGroup 6 0x165c13d82e304fe2a1407e812d01c605b40318dd103191cde1768597058e09ec17182c515e518d601c809c8bef04b4071800f02da077c302823d152d171609680e303c208bc30242cb96523aa457342c785da003c2d285a302d20b1c2e2808d0b4a168c007816900c604b40b685c51c8618a437c85fd0bee077c0f0862b0dd218d407e80d30596053c222873715922cdc0f581871d591cde0698ebb1d1e2b8c563818705622b3a2fbc12d01c605b406980630c0a01d41178235047a00f45648ebb1651171609680e3001e05b406985c50c0a08bc11a8a7d1d7629ea2e2c00f01a607840ef85f6859704b40b6806305961b6c3168120859704b407186030b8a0b2a2fbce9114f9171630d85a50b46003c0b480e302da035406980c700c6166c2cc803f0b8a35641d383bf015e2dac5b98201079a2c5c11a80ba8b8b00f40698adb0bee07842e245f7825a038c0b68605047608f40548b5c859716942d1800f02d2059c069806300e201d403b81e103be0b2c56d85c59d1e2cc2165c05501aa031c2cd85991ab20e9c1d583bf0e6e02bc2fb42c78b4a168c0078169025a038c0b680d5018e018c2cd859914ee023407e8e430c5218b431586f90db61ba42fe861b0c6a053c1638afd1ab20e9c1df8afb16022bdc1b9803f00ed0b1e046816d0aaa15242228b07030e0a5c5798e61058e0e2c05d400f82da035406980c70b3616640c18185001e1d3416585c51d622bcc5838a9f1cba388c5758e55040a081c01983ab15fa024450f82ef15da3b7c75d86db13da183c04e4a1f825a3974758818b1cce190475786db143e183c0ab8a37813a27b22e2c1851d5628dc2e28d9f153517162cd85490b32154c04780910b8a2c6a54dceab030605b40318a9b16262a8c0718dab1b4202ea6d5ceab1bf936863a68eab154604b46d04a9b8e9a060c0b680631db23b146df812d155a387411b80390176185437c8609013a081c1068dab15353b1e11b822d16593b160c1816d00c63b646d080bb1cd308dc713c23916cd3686165874d02da018c6d086189c3b27940ab8a169b57066c73481ba9b431ba43158120946f3aac165874d030a060c0b680c101a6018c5b28abf164a038c096808f046e368405d86150c321be437486090c7618ac713811b05da0bbc00280f9166e28dc1368157040e02745044da1830a166c2cc860b171a35645c183db173d182e1eb8b9e85970b2c0c2827b001e2c1c7558b2502921bbc06a80d3019a031c2cd859903aa00cc1d58b9f0a062e32165c74d001e060c0b680d501a6031c031859b0b3236847588af3153e04b470e8e5d1c462bac72a8205040e00cc0ce83ab15862bf404882cb0df6182c04e89ed1d762bb4177823103c636aa165c6170c7a02ec165818a9c47003c70e818315e63ac40a486ef02da018c047823701761864374868f1c463a3657e8e7b8a062c2a72ec039007627b40ab8a1e9c47003c70e80d5018e018c2cd85991ab20eac57d8309062e0d641b78af69c3b166c2cc8e229bfb08fc5944da184f6061406980cd0a92154c73d81da9b1f034c0668d8e8e9b06145348ec7030629540078a471d56292c11b8a4101c605b4031808f0176187435e86dd02921bbc06a80d3019a031c2cd859914d6140c52f83ab00661d34508c4d103ad1d362de852e816b02bc113400f82921bbc0c2818302da034c03180b5001e290452a8a6901c608ec763874d1d92284405d89df0c2a186401c86f90dd218243268b5703be290c7548a4b03da02725abc0d3018e16646d681cd1bfa292a3a6c183001e295411d8a4101c602d42aa8549038a0a5c03185a50b420c0c52681e105de1d34768400f80e2003c5ab80e30f962a925abc00f016a0524377818502da034c0318b5703c2077c5528ac91d8a1b6c76f4b57816a06140b680631cba08ec3028dbf025a285c55f815713ca022c3e68e8d0ca11f3606980c70b3236b40e68dfd1545181603186050d7a19440e68013000e3682007c0b5030a05b406980c700c6166470e8e5d04761f340078abf025a181435e86511b5a07346fe8b248c0b018c302862f16ad1f3670e8e5d047602d40b680d300c6038c06e89e502ae3aec50b8aa3025203e46d68dc10235003e70e8e5d047602d40b680630f9a1b6c30d864f039a003c05d8d9f87ba367a3e6ce1d1cba02d40c185550a92071414b85971dbe3b543e64e5d816a060c0b680631ca62ab4071812d1cba01d270ec1490dde060c0ef8ed31c3a3b345674e1d81a63b4c0ef8ed9016a060c2aa8549038a0a5c0a486ef030a05b40318ed7011e066476286db1dca140c70e8ee11d1e2b8a772cedf15813b8e2cd85970592238270ec06303be3b640a486ef01aa05b40c280b5030615542a481c5052e3b5c76286db0332023c06385a30b3616642818ee11c3a2e32770c23b016a05b4031859b0b320f7405d86190dd219340e884d71dbe2ad46ac8ab29dbf18b40b68edd80c604b40904ed78b46165c2d08edf0b46165c2d08ae31dba2b9a769c1df1db202d40c185550a92071414b82ed1da63b5c7708ac704ce3952770c1850b46165c2d08edf9d522c945948edd894616f44744edb95463aa454d4ed981c6039c55c4ed7847602d40a486ef030a05b40318ec50db6190433b82d31c4e2afc76ac5bd1581389e0b68e269da702d40a486ef030a060c0b68063155a) (q (ReplayFast.packedGroup 6 0x2247558ac69ba33aac5594dc99cd23aac6e58b129b3b003c0448eab0fae05b403180bb03122dac30c86e90c56061c0b6814d056237245564b6b8c321ba431586150df218ec0c380891d5637445894ac796320ac45ad45e98dd217a2559c5eb07ae2ca252ccdcb1c4d06263aa800f01123aac3eb816d00c6165c508860b031207c411c80bb0c2a186437c86e90c7618ac5598a6914b22afa559c0891d561d54508800f031207c411c860b0fae05b42cd8599088a2acc6ac8ab5158e297a559c755001e022475587d702da2acc52e8ac7825a375a305c59b0b32367c5c1860b158d2b9e2cd85991b392a262cd859916b62d946ac844516b928462f5844516491d5600780891d561f5c0b6806316d61d5454b8a7b151208e405d47559c3a2dac00780891d561f5c0b680630eaa284405d8e671b69284670e8e37001e022475587d702da185c37d8633029e03f45738a548eab38745b5800f01123aac3eb816d00c605343aa80bb1422399e0c38e279c4e2c4a508c0891d56003c0b680d5018e018c2cd8599031207c411c8aa314962c942228e1b163618b41d586db06120c5c348835906de2c5a3aace1d02da1864374862b1422061c3aa8dc99c362952508c6190dd218ac30a86f90c7638dc044800f02da018c2cb818903862aa45088a59825a062c6e48e4294232dac04480d501a60334063859b0b3229a42228a5f0756284418b8a589cbb0eac508831716b1388e70d8a50890316f42404e1d8112003c75587d716d605b40318dcb01763874544cb6b0112003c06a80d3019a031c2cd85991c060eac50883171511387600780891d561f5c5b5816d00c6372c05d86190dd218ac30a86f90c760ac46e8cdd11545386e031812d0239380e0448eab001e37f63778dd39c9a2a5a1c9c5030725374600780891d5629ec0b68063149604b472182c50315372e11b8dfc9b7f11e46dac3571b5715242a9842e94231864374868f061200cc031836f14220d6a6d0c5a50b4605a25b9c27b03a92dae0448eab001e0f6c54b8b2903e20ac45b34b5783862d4a573c1c314a12b4e70886a0959b018c7014ac98be60d72563cd5917192a6e3748ad2943f04b472146938d262e141e98b8e9223185405d48f59d8e08c458946e38fae29ec0cc825c8cd719ac11e823f15e519ae585823b16cd199e3358b8c8c93081c12c46118bfa199a163c2b1155902260448d9684bb36d40e74257802a053a044c089001e061c52a8a3f148e095c0f081df149a290c75487cc84af0224523818714aa29042aa8549052e095c73081c914d609740078a3f011a08ec071816d00c60b1c32886bd0c3a02ec1c583d107b6385c52f42c784760b140e642578112291c12e800f147e02340c38a550476290407185550a920a5c0b680630b36166412b81cf0c22293453584d714ba356452f83d70176185437c8609058d18460078a3f011a29540b685a50b42093c18188f514d6148c371425d81a6031c2cc819303320814525425780c602240c38a55001e28fc5238a4101c6095c11d86490df2198c308825d1cd91846044800f147e061c52a86510d7a1844163c2c70f9b0ac452542c7801e28fc0468a4101c6034c063859904023aec103863513bd095e046823b02da035406980c70b3616645ab86510d7a187405d82b11496081401983ab0247297c1eb8a6a8113022412b82c70112048c55646e3847a018c0728ece824702243aa8abf04ae003c53786e30246003c537808d02da2aa417b8aa501ca2b0455283dd1b1a178c55146e3801e29bc07e808d02da07840ef8aa9154a3b6c3718e768eab061c55646e384f63b6411a8ac107ba286a333c36706d201e2300c7010dc614fa091c2570112165c171827b024608f4560412380c603f40b687cd0ca21af43178122858f003c1638a6e8bef0ac459242c784fe08ec0b6806300e22744721862d0db6193c3e681e103be2a941588eda84af022454f41c9858a3b8a0e3c59b0b2e22cc168891081130b1c12b81c70112072413d8e7715e107261638257038e386c74f408984ae0b1c04481c7830e04b4071800f02da035406380630b3616642fb86670eaa18fc32086e90db617a4300862b0c36287c03a81e10392071c53e8b37011a03f405d801907aa0c2475f4a1f825a05b4031800502391d5609680e302da062a333c5f704f6061c09680e3001e05b40318e7715022d4c07e8667159a287c1674667801e2a04046812d01c605b40318ea91622374c11a80bb079e0f541ec8e17168d17de0c3812d01c6003c0b680630b8a3a9437785f714fa29cc754875514f50b3e03181df007a01d212bc2c7025a003c12b8667059e2a12333c2570cce0b1c09680e304762a6c167800f0b32034c06382010fae05b403186ef14f606645478a9707a2140c05d8e0b0c3238cc0e84a9b8cce05b4096825701c608ec30281df0b8a0b1c00785a50b463a9453e8e9b14e51cde13383028ccf095c00782c7025a29dc167c0fd1ccd095e163873715e62a6c4f6800f14ee0b1c09680e302da034c06385990316190416782b10db62bac333820504023aec0ce820715da2b0c0f182569537003c53b808d058e04b4071816d01a6031c2cc818b0c820ac436d8aeb0c1e08043a6c2070c691cde007812d01c605b4031827f150a03f473e42c785da0b1c3a68736943f372c2fe474d801e) (ReplayFast.packedGroup 6 0x29ac07e811d02622e721afc179011a134a184c3e3170909f6031864884b305e4108808d04fa0e1c12c830915ce0f4470b430987b60f345cb42598b360f8404c859907560c5c18480331ab20b0c031861d1d0e081433582410176185430c86f90dd217f43478e0306be096457d435f80c60d641af836f09ae2bda30ec59b07c202642cc83ab06120e1c03185eb0ca21a3c37486191b9602ea13ec211001e09f43d7869284fb187411f8179011a018c05d86190dd218ac13e8eab0e9b292c07e811d02622c8a331ceab061e1946031835906ea2c8a324c37306b109f630e823f02f2135431a827d042205e411f808d00c602ec30c86e90c561924326c063148e03f408e81311609192604b823f00c602ec30c86e90c56185437c86630586166432880cf04b21d340f0864d0c92080a326c6190dd2193430a86f90bfa018c0198193033a073c0e684d104fe362452183691c391d360318e6d166a2934098812084b3025c30c86e90c9a185437c8663047e018c2cc8b2f03c2096410382030326073413f8a5c84b308fc12c4651812e003c2d1859b0b2e16842cc8201040e1d3430a86f90cc608fc59781e104b109f611f808d02f2018c05d86190dd21934347835704fa2bf47078b3103c2073c00b835e84fb023403180bb0c321ba4347830f04fa0d641ba8b0484fb0c3c03180bb0c321ba4347827c8c6b025c046806301760844007859904823aa42f18201040a081c0c986350ca21ebe2d1859b0b2e16843a6c3e31ce1194630a86f90c12023456b89fb007a027231ac08d00c602ec30a86f90c1218d401e8a3700c6135c0ef825c8c6b185437c8609011a18d44f444d5847e02340bc84d515d5187616185550a922ca45c780971d0e2c2c30e838b052e29ac73080fd04fe3a7c560461d9652025c7438b0b058619ac0bc808d09a629aa308c6190dd2193459480971d0e2c2c161866b00c60b2c0ef8195039a09fc535460584fe1812305c23104762bb226aca4b09a703f413f8a1a8423166c2cc8611042235645c184d30c3a0ac45b287af173e182c11c83db011a018c0cc84d509ae1f9412e44d38c222e7c2cc859b042235645c183db013202345928e87160e08f426b874d09a62d940bc86508e9b184459280e51b3a090459b465181323a1c58386510b32166c6ac8b830e9a2b343f2c1e1166d19462cc859b1ab219445c1474d8b32166c6ac8b8301320904044865186e62e4a108c611042218760738b928bc7090475d42118c222e7c5c683d704222d942698b250a06178c305cb0716ae179a2f1c611173e134c592808d0292165c2cc84d5166e07843f28e4b0bc513560078597048a182c17344d3811a003c03185970b32025c7438249160e0814175823d0326067413d8ae303be073432886bd0c3a1ebc05d42118c22084475585f6842318442fb8611160e2e7c1eb808d02f2018c11f80bb0882111c3a68b3703c2084213ec4d706bd084604b823f01761864374864d132216646d482070406064c0ce825d039a2b8c26a84d304fa0844699474d812e185437c86090c2202342cc82411d7608043a68a089c4f02ec30a86f90d3a1864374868f0132166c2cc837307d20eb41ac83090751387601e807896872d6c17382f7168536ae18b80f1078d18462cc859b0c2235646d54b6783e22d9a701c06316162e1459c8b7903c200fc1b780789b3b039406e80e7163e2ccc75d8a0296d700e40504b5385622c6a559c0e3156918462228b8f1b3e05ec0468b8901ce18445598b1b05622d74125824515fa2cc4563c1e10bc52ace2d082410a6518462228b8901ce2e3c6cf817b011a003c03185971566184458d823901761864374862b05622d74175827b1b3a287c55a461180c6166404b8e87040a2bf401380330326067411e8adb0176077c01e861504ba1be426886111c1d2ace2228b8901ce2e3c6cf817b011a003c031859707ca0d5c5598b1b047202ec30c86e90c9a0ac454482eb05ce09ec5638afd050e2d1a563c0631b5a07845a382f716612ace0658445171e367c0bd808d001e018c2cb85991d0e081457e8193033a08f456d80bb03be1864374864d039a09ec1758d9d04fe2d723d7c16f157d1d561e58063061e0dcc1ad460b85ee2d4a044c0630b323a1c1028b07033a08ec0448ae2858f018c1b9835c83131ebc05d40898176077c01e86191c2201e2007c00f0312039c547818901ca038c0448aa5058e070c55442c78312038c0448eab058e2a8a0c4c00f0b3616643aa81891516356470141898312003c0448eab0fae05b4031859b0b32182c0c38dc9158e35645598b6b0c661bec30b8e1d01752dae0a780fd05622952559c0890eaa061c6e4800f1d561f5c0b6806315662dac05d460b81123aac3058dc903e208e471b8e2383862c42305c0891c6e1d543058189001e3aac3eb816d00c602ec71381c303e2003c0448eab0fae05b403180bb0c2e1bec34b81890b3616647338e691ab2388c00a80fd0726297a711caa9001e022475587d702da018c05d86190dd218ac7114e698eaa2d0a733c0891d562c42713c6170df61a5c31987d702da166c2cc814f002a389c1588b5b16ce35641c98b5c9c4f186c36d86bb16262c942408b288c3f187c05d4d9d94d2111452f41898eaa02242cd85990312061c6e48d9d1ba22b1c6ac8e1d85623962563c1870eaa)))) (q (q (ReplayFast.packedGroup 6 0x8040c982071aa9052e724823515d90226007808902960f240a683111ba2367c1588b6707ae070a188c14d07920f4c1ec81c38b36165c5c98b890c3a126a0a5ca0d029602241218eab011a003c031859703860b9c17582ed04f607c41888aa31d4a292a188c23901761864374862b00c62ae450f8a628387052c044808d00c6372405d86190dd218ac1888b5e829728340a58089001e165c12182eb04f6070c1618eab07262d9a0a5c089011a003c03183131b9202ec30c86e90c56052c1888b650f5e2d6a188ceab0562018c3a6414b811a018c04483131b9202ec30b86fb0d2e3aac0a5859b0b2e16641d8898f16262d9c5ad8d5906222d72189c31301123aac0a5808d001e018c2cd85970766296405d86170df61a5c2408b1316ce2d941c8849b0c3a2d72240c0891d56003c2cd85970bee126c30e82b10c990ece189808904863aac036814b011a018c2cd859914b202ec30b86fb0d2e0ec45898b6707222d7404c8e5c8763186c36d86bb0296120457b43138112090c755800f0b2e0c4c17581c3141a09ec0f88393811a018c588823901761864374862b14a236947214391861e0e4a189c663062605e429283e316b50c4e33180891d5629640a5808d00c6166c2cb85990176185c37d86970cce263c5898b5b16ce35641f18b5d16ca0c462818a0912ea0e441888313056616dc1d883b31a65199e0448eab14b2023403180bb0c361b6c35d866302962bdc24082b1164a0f8c58c46638cc605e40bb8a548cc702247558a590296023403180bb1b7e185c37d86970cc62d945b383e116ba0c3c504466381123aac52c808d00c602ec6df82b11d562c941f0864d8c321ba43478eab0cc62c6a292c17902f62d92044c00f0aaa15242cb8089048a37ba269c00f0b2e091417382f71551064611a8dac811302245af80890296166c2aa85490b2e16640bc81910c9a2dfc6ac8297024607242698e2504fe238429288dc89a701c42698b9d0c52299c56082118df20842326c3db172d06460bc808d00c619ac05d86190dd218ac3268179011a018c0a5866b0176185437c863b00e215542a4835f052e29044e881c9032118ce09c818c8c23099c1004089829a022404680630cd62b8a26ac6fb0d2d0226044814d879a0f441e58ae68113022400785a30b36165c2d0814d1ce10e3604b824101b1095e04c83a6829b05e4044808d00c60f8c1f0866b01761864374868f04ae2bec0a68afc84af02340bc80630176185c37d86970c2a1be430483e107c6035c065814b0b32095c1b9830916f62cbc1c8838d0a06002459a4257811a05e403180bb0c2e1bec34b86150df217f41f183e10296095c5bd8b2f16460e3212bc2b1011a05e403180bb0c321ba4347861109aa135c7548acd0eaa077c56d408982960234031859b0b322b24333808916ca2d6c0bd8d5916ba19ac5b380bb0c2e1bec319869704ae2822333c59b0b320f3c1e5866681130224564814b001e19ac3b2808d02f2018c05d8ad7056216642cd8d590c361b6c35d86170df61a5c0bc814b011a184424087d88ecb166c2cb8b83170a16f43b282b116322cde1208599012e08044fac26901b10226564814b011a018c2cd85970b32032c06b83c901122d944c78b5b02f635645ae866b16ce02ec30a86170df21bec30486590d2e2824004801706220c4c4fa8b130566140c4ba81f3072216dc28f83b11a6527d62cc85e3040227d410383b5014128261c9838d16260ed42f189f48fb32e34592838d0bc60ed450440899592018c0a583c9011a05e433580bb15ee1f6430d86db0d7602241be8179079212045cd408995ae16642cd8d590c361b6c35d86170df61a5c57b81790792035c065814b011a12040448b8d07262c9256bc6170df618cc0bc82578296023412b47d98296166c2cb8b8315f62e142de82b116323aa456b81df0fb12cd658c85e3040227ec10380a0965f0ed44fd85e305622c62591c06300120ac403c8b1903be3aa456b49ed95d6178c4f64af785621842564c373079a02340318af716ca2bcc0bd8b670cd6135c5644b0793ea178c5894af7879a023403181790cd602ec30c86e90d1e185c37d863302f20dcc1e6814b011a018c12b835882973b640a542118c7606420a5c211001e052c57b4b0581b2024c0b44af78b36165c24d85a30b42129a571ca5516c603f40bb81311ba9290e05d86150c321be437485fd0d1e01dc0048358946f0d5c1724a0d8292384a4f8c59b0b32264604c83aa84fb1be412cc69d07d9052e2d08533001e165c06b825904220f8c5a185a10a66003c2cb80d704b2052c5af82e705ee2d2a0a6c37300c626420a5c21107c2035c12c800f0b2e05340a58b5d05d60b9c13d82ed156a3a7c52f414b8792023412c8b6704fa08e4031814b01761864374868f06e62646187835884fb168413e85328c6b08cc11e8aec84fb096413e8eab1c462c4a13ec2590792035c046800f0b2e052c4c8827d0c6a178c58982e705ee2c4231ac25916ce0f244f8863513d9264612c821116ce0f841e48b1b15fa18d611e863484fb00e418783b5013e1834374868f04f9096612c80e301ca037455282b1132127a6036824301b1264655185e313c91f9650185e3163d194659485e31419096615882588c930de41f3461d8132166c2cc83ab062e00a41d3824301b203c46a444d380c6) (q (ReplayFast.packedGroup 6 0x47c76c80a9001e165c12582eb04f60b9c1768eab0132166c0a58155076603dc1f2823903e1052e00780d11db2071c054c11f0132003c2cd859909a6052c0aa80310756035c1e480a90b6d052e08f84d30b32166c6ac80d10112018c2a8854914ee2a2c53e81e1045e07c427383db09ae1b8c3988d8c823f034404486ef001e166c2cb811f1d56092c17382eb05da09ec0f78ab3029602540aa80f707ca140c0f841ef81a2047c1258eab0a46166c2928095001e055407b80d10b2e0bac13d82e705da022437781ef07c9149604486ef03de29ea291c0d1023e003c2cb824b05d60a1c17385a50b42148c18383b38b360254007815501ee00bc068859704960bac13d82e705da3aac03680630612393c1f280c50792023c6ec80bb07662902291c0d1023e003c0e3c59704960bac14380891501047e06885550a92047c0a581c707232a4c6e18ec28297038c0448a6e823f0344007859b0aaa15242cb8599023e08ac17382eb05da09ec1c8809502aa0a4c01780f705ee08140a583e487230344007859704560b9c0448a77045e396c53e411f81a2003c2cd85990a4a02540aa802f144e047c26980d101121bbc031807103e20e441ed83d71c4a148c2f581e103da355a08fc52501a216dc124811f011e024458d411f81121bbc26980d10a4a16dc124839103e2018c05d86150df217f408f8503158e2bf22dbc59b012a003c0aa80f7005e034403185970b320b9c175820505da09ec72783e5011e02ec30a86190df21ba431d862b0316046c520452589a60344161808914fa2a3453b852507ae2d9a292c1e101122a3404880d11b1a0b1a269c0d1001e37c2221cb13087b140c5b343b380c61864374862b16e6046a068c0d11c6d0e9e1f0842e87270bbc0c5439196622c342818b388627110c21e8d32823f166c04a800f02aa040c5868a211496047c57543119d8e23d4586411f825237a2068c0890dde003c031859b0b3203445428a5516ce02540aa8e530062040c5148129023e023c11c850316ba35641d58b5b07920f8476c8b5f16ca0dcc0bf8d86823f034418982411625034600785a30b361664068811f1d56090c18482c701320e9c1d58dab13d1047e0688089001e166c2cc8a37023e02646ac83ab151600c40aa411f946e19ac06880890dde003c031859b062202540aa8309004a00c407b810304820ecc1c8850315fa2dec52f8a2f033209fc01d81291716047c314862d0df21b6c310864f021a074420884d107262dba1c8cb1b149605f41c843b380c629ac51d8b2916162e140be827f007604a40cc85b7173a18a431686f90db61884327810d03a210442688b7907270dfc1b343918b3602540078155020603dc04486ef00c602441eb850315d62884525812904fe046c31686db0c3602ec0718aa2862302240078a8b058e01bc59b43098b4a168c2cd83b2858f02246fe40d1858e0c2418883911d56372c0688eab0726166c065800f02aa00bc07b83c91d0609ec76c8a63163e023c50d43e594963a7c551439381122a3a1c8c089058e0c2418880d70196003c2cd85990cd636d45478155005e03dc08182051c2a3b641c8430981ae032c04486ef001e166c2cc8b9707c22a3c5c481550a0600bc1028b1e858f0f2406b80d10196003c031859b0b32039c163830906220e4c7558dcb09a6055401780f70206075c1f283871ab217ac52e8a2d011e04a405d8e830c3209ec54d43e589ca0f921c9c2c706120c4433585248613035c06580890dde003c18487af07c20e4c2818b7a8a4b039c1e480d70196003c031859b0b32134c0aa802f01ee040c1028391070e35642f58afb14ba28b4047827f0252377a1c8c3c901121bbc0318391011e02ec30c86e90c5616dc2818afd14be149451745b780c629ac51d852516150e461e480d70196018c038839115d6292c048827f017637dc71844d381ce0f2406b80cb01121bbc031859b0b322a2c54b8d591c9a2a3475485e30402024453989e1040e02ec01e83b510560282163c0d701a2032c04486ef001e166c2cc82c702aa00bc08182051b96134c0eb84d11b6a0f842db837301ce0f2406b80cb00c607241c88a5f145e023c01d81291b0d134e06b85990196166c0078155005e081408180f701121bbc2aa8549052e36d41f084d30b6f05f476544d39b96039c1e480890dde018c2698481011e02ec30c86e90c563a3403184d714d628ec292c27f1c5d134e1ab85490aa2139c07383c901ae032c031859703922e3c57e839114be28bc0cc808f04fe04a46e288f289032ca426b8aea858f039c1e480890dde018c54b823f058e3aac3eb8e4d07c20c4471342c781122a5c11f837301ce0f243778a7709ae120472683e1058d120604480631d52178c53989e103be1a2a163c089152e29dc26b83570a921544273823f01ce0f24031859706222a542de876701761864374868f058d0ece04a8155004a040c06c80f102d50ec66f085fc86270224007859b0b322a14589809506250e4e044800f0b361664545831316310e46044800f0b3616645468b1b06272cac0aa431182fa060453441c980c602442f987548113022407180e5154a072404480e309a5072604480e501ba039c5998b5f05621f920e3c0e501c62a920e1c1c9038d053603181e1029902260448e36815319ac31a80a8829b035c0658599040a) (ReplayFast.packedGroup 6 0x1b42a485530bdd011e08f80d1001e27244ec800f1d5626cc28183d7046e267c03289a702e6024412189cd011202ec30b86fb0cb21a5c0238ea3040e07cc00b8197071e26ac1da8e8f132d011e30d86db0cee185c37d85e5046e003c4cf8065134e05cc048827b012a166c17682d30b7a27540c287af02aa39bc4e280f7020626ac187899b032e011c00c4193801e26e208fc0d1023e2d7400789bd0a0203cc03585a50b4601fc0c985e302d604ec59e4193829215542a48297088639aa08fc0d10aaa152414b811f0a0219ac079806b029239ac2d285a3010601fc1b48125062639542f1820702d639e409d8193168d0c4e06885550a920a5c08f85a50b42111c18083130aa215540d6806b01e6140403f8083012a15442a982cb070a050419281030069140602785008627047c07981491cd6168c0288d4307820c4c5a345018b4a168c55e4313838636ec1c485010625111e08f8447027603cc03585490aa636cc2d285a302d5140613f8e7b15d5064e048819286270c4c457444781e601ac2d285a300fe36e4027816a8327111c0e184fb07160e24528817d0176064c30a80050df2052c34e83e9140513ee0328067148d064e05d86150c321be4374869d0c560fa408d827f1601047e0a48e6b012a003c2cd85970b3226bc4e489a7133e019c11d809102e609fc4ec83d70a0626cc72a8ea90bc6090410282071356265c01780df0086052c6c58389030a23842de89d481a303447558193023d134e0cd81be86130f2c1eb8b96832738dc0c98b5d01a23aac5898b670a06003c4de80f300da168c2d0859916be36840268083070a129c1e08b59075e25420c9c19301a23aac5a9419381a2064c1588eab154603ac58f419381a23aac3eb819302f20ac47558a59048601b45948b1f07ae134c58c830909ca075a269c0f300d20c3c05d86190dd21a3c1ac8eab00da0da41b5808300a62c5a0c9ceab0325120637d8617011202ea223c447157203844f2444781d6037c50143e58b4a168c1d9cd951b710eae05d861b0db61aec23e436180d6014404143138b2e0b2446840d18b42034429942c78c3602ea156c3cb1c41071e1e580bb01da03ac55240d18b32034406380d302da071c5428a8d14ee0244033823b023e2a5c75485e304020f5c53989e1040e010c156814b01be29ba156c3b5151d071e06882c7038e003c15689bc858f16942d181f101a2071c0c982ad818203346d0804d0595071e06881c7001e26f42d285a3167a059c09d881883e3178c0b441c78a9203442a884e701a6031c2aa85970b32071c57e8b8f1c1e0a5c52f827f11e60ac41648b1b0c2222da0e3c5490aaa0a5c6d0809b0bc6071c0f882b113d907c613f87cc838f0ac40e34193801e0ac44d940d1801e16640688097048208140c989a3061203440c98a9714ee2a3454285e30b4615542a8854909ce2a2c26b8297147e09fc1e182c6832703442cc80970482081400781f1137a0c2406881eb03e22c1c7548acf00862bcc0338e5916ce2d740468599012e0904102819316b60c3c26b8a5501fa00642f286fb0d1a37aa0f8c08d01a2166404b82410402081c2f18ea902f20ab40f8430981e6009c01082cb8706020a0f8c00f03e22722156c0d1012e16641208205004e0ab401080f301b20d8404141f1801e27641eb89af00ce07c2156c66b01a2178c2aa85490d260a5c1568afd14be2e244ff80e106bd0ab62d185e30786025c75482410b3208041038205011a15242a884e70d2637fc0c981eb055a0b2c18489ed16022b0c1da80e10086381c54f43098b460f0c2cb827f14c6277c52e83b509ae0b444ac42cb8bc607ac2cb8599058e0c244f682cb16010b1e2cd8599058e236a184c5970b32135c5bf89fb05970ed4467852111a10b1e477838911990ab60468a6b172e19441658b8501fa0c3c02183b501c2028400c85e90c1907c600789af139a26ac4cb823b00860ed4070814b9d720282068c5a30b36165c2d0811f03e20b941588b5d16ce140c0688e7106ae2a240a540d187c603420f8c11f0aaa152414b8b1316362bac5258b2904fe071c1ab87af0b36165c5928a110b7a23820e3cb29131a166c2a885490b2e166458c84e70902236c47988ef055e111c22085b90a0213ec699414d8b760ab4189414b8b46166c2d08599094625ba08fcdd31425034606882b116b903462d085a3094603441588b6481a3166c2cc844505622d9c281896e81532d7c0758aac8113003c4d380eb1399003e2cb800f01a202a4044824b05ce0bac176827b023e0534709814b07c20c220a6c0890bce034208fc0d101123aac0e3408981a2003c2cd85970b32047c04c808902aa00c41d580d707c20b9c17582ed04f6052a044c11f0132134c05480b3016e0344044800f0b36165c2cc8a7714fa07c453d824905ce0bac10282ed04f600cc0a683aa83e3134c0448a7d14ee07842cc859b023e35645458387015202e405980b701a2018c0f88e0b1bf617c41b98a8e823f0344007859b0b32047c04a8155005e289c06881c7838e07c20f7c6db0c4d071e05480890dde38f42818e408297166c04a800f02aa03dc054814b1d3e05fc55f414b948205d4534411f89a602a405980b701a2022400780630b2e166453b8a7d03c20b1c04b8db10492081410382e705d6064c6cd40a981a23b6405485e701a2))) (q (q (ReplayFast.packedGroup 6 0x1a4e30185b703191a3e00483588d1b03ac344468b88220432344c6111bb504ee09d8dec8d0738a4760814e8d03009c0dd41c18342070233cc58108a919de0bb80fd1c5119d6020809c8cd70c541bf83508ccf13341a846638d621122330c0fd02de18343078df50b6e046c0c5827b05da0b8232fc16f0076071a32ec5f50c55196e18a83508cb3027432e81f286370c6c18c855c8cab01d439285048ca3173c6a3464f8ba6160424484548c2f185c32d464d8c961926706809c89bf04b428242958b120a5a146c28d0a9e0a52006c0910019052e045814a84bb019c12e43d380de137a0e4c3d3039117c603485f0884f109c214464781ce1922322c3cf07d90d7e11d835e8c8301a471a463581163a4a03fc17100fd18b60358da6859701bc165462b82e2386a2e2c1710b8918a60458b6a8c4f016c0dd462581861ed203cc06300f101d6031807480ef018c03b407b80c601ea262c5610989073603381cc8143022c05041f3811e07ca0a7c08d029d0d6e034835a813b022c04e438f81220e3a1acc06906b10d76034835c83a3019c0e841cf80ce073a090c0650241046e032811a813f022c04f40a38116028a20ac5630829163e2af858e8b27157c2c944138ac6104a263c561098d13062b084c089871584261411d8b2e047230ec6f10dc9186e37886c68a4b1c0429246198e02197a30bc6e90c8d185637486248c231be4488460b8d061a022fbc6830ce917ce34186608bdf1a0c32a45ed8d821ada2f5c6c10d5917a636f86d88bcf1b7c36945e58dbe1b22287c70d0a1d178e38686d48b9b1c3436745cb8cf21afa2e4c6790d4d171e33c86888b771af436e45b98db61aba2dbc6db0c81143637d850c8b3f1bec32245958e12167a29fc7070b3d149637f859e8a471c142cf45138e06167a288c6e70a7d143e370853e803317b400c450d8bca00620e3c0e300c6071a0c8c0670321141607e80651b5d1406077804d1bd913fe0368e8289f7165c6c244cf812e3582240c0971ac50e8e04c83a28163024c05841d580da07521d2c09907490ea604c83a888b7166428741d980da07620ebc06d03ad076e03681da840b025c10241fd812e07f20ffc09703fd080604b820088b3025c6984203812e080a22bc5970b9111562cb85c6888f165c2e5441d8ad21072221c59b08ad10f62cd84588843166c22d441f8b3611521b3c06f06cd02060358080810f01ac043441b8ace133a1f2c569083d0ece2b4841a872715a421043918b3214421c5c5990a250c4e2cc850c810701ac04143118aca1652044c38701110c260288d44801f003c4e44305801e271217ec00f13810b4e00789b4855b003c4d942a1801e26ba13ec00f1335084600789a283e3003c4de41c79d4e01d20e1c4bb006905960728de882c70af4111415582ca16c40b1414d81d20e4a091c17900ce09fc721411f89360ff422d411d8ba21732068c3050b560bf205dccab04fe30c2044c0470aaa15241c88089008e09146cc4089811215242aa8292815301446ad40898b4a168c0f88047048a165c17b82e7018203342d285a301120ecc6d040898112011c122859705ee0b9c0c380c11c2613ec048800f135e27544d983d5046a0664136820703e6120432c40898b4a168c0f880891b42011c122859705ee0b9c06080cd07c902260078088808f034402381930152048c6c540a98206050413e404781a2003c054811d137a047c52a8aad1452049c0238b2d16ba05c40328eab062202ea08ec04701a2003c08e89c916622ad408f80e905de297c51780f9001e272413e812500ca2ad47208e7c823b011c0548eab0b42169418180d1029a047c08e8123830a365a08ec0d1008e16842d283031d560c440a6827d024a048c0be8065012a166c0aa80f70612047431686db0c36071a091c091008e3aac18885a10b4a0c0c5208a4d05de070c09182a083873aac2cc8dbb0ea5053600789b50f96267c4d3817d05de05344cd80f9024e003c4cf80651cf9053600789b3136a262c2d2859b0b2e055c0818997044a362c1058e5f100e061440884ff0a0a05344ea40a9808e034400780a914aa26f45ae8b2d023e2ab4514812715e608bc0b884fb01772d7c0748091055a377430a40a981a213ec023800f0152272457e8b311c822ad452f811f04fe03a4177827d145e01fc09282110c5102a606885550a920a5c2d085a5008e0c0c0e1860b029239ac27d8091071602a408f827d024a0a840be82d30182036c18980ba85a7034402385550a920a5c2d085a50606070c0a48e6b071602a408f827d024a1404035838901060da427d860b01220a840be81c70c2a1be434e82d301f2288c51983e701d2285a189c4fb012a166c0aa80f705a5071e04881c7017638ec59942d382fa185430c86f90dd218ec315811b04fe2bb454f8e2d07250a865208a4d02e603a41778dc684fb140403585a50b4638e208fc103027620646c540a983860524735838b0122182c27d800f136a1f2c4cf89a702fa0bbc05d86150df218ec6f382a080ff03e4093811a808f047c068804716ba2cf40a48a55001e26f4280806d01e601fc09d8a2901f2020c1b48aad02e23aac5898b5f01520f2c13e843d1cd509f6092806504f6046c13e8628808f047c03680d10a92154c0238e83005e362c0c28428811326cc28189d8808f047c02380f30a02) (ReplayFast.packedGroup 6 0x17c43a18b11161a0dcc1b78375162e106468b4b1791ea1d0a17ac2f505c11a4e3498074961b17c43a18b110bba0da40378b1706f60df45868d10962f01bc1b48d1906f22c3468946e183be1b82589c24f03c22b1a588c7430be20da4037806b16262f645eb837716222f3a589c06b06d22c4c5ee836b16222f4a589c06b06d20dc41b68bd116231774586470b8e161eca586c4a7083300a400d8419161711bc1a641cf83ba073a4d5c3f513550b9603782e4811302240074b0798ea0dcc63b4b0188e61ad255ec27f1a1917c62f8806f00d62e8c609837d182917c65808abd0be12c160f0872c8be30dbc1b98c11160a17c46034b0580da302c0ef872c957b0da4580836f06ea0dcc60b8a5d00da120c5fe8c0b1822199c60386af180a2ffc0718abd01fa19741674b0180d62c041b88ba4960301ac5d34afd8a1e1baa57dc4ab0a2a130a57bc5570a9610aa579c4a90981181611d86048ccf00a400d86668be313342f84aed8ace16ca094c06f184204a46014aeb8ada16fa573c39d0625087e10f826c95c702bc1e34adb82ee375a357c0cd004a264a14bc2970ab610ba1adc5df1ac9005e04f86af0219001e00b800706b52b5e1668ce8959f0eb41a944c78a3a131a566c37306f233b2564c4f106a11bfe18586fe958f01bc036806b176e31f40f18ca295870fd42154ac1824e2ec255fcabf025a04cc5fd4abf980204a460f4715859a35cc178860b0e29270616089c0957b04b40998bfc957311d423b834c956b11ac2d94ab383c2077c641470580de01ac5e181df191117c600d8027037d09762d787048013180c348837306b2002403b41cf845e0972083c5f1039d0416083810502cd2ab6185836d06b12aa60ca823d039d2a9602680ef01012a8e6a88366953f174422a4a9b877e2a5e18b83a2952b160c22b469b871e14ac2dd869a952711a41ca86f8951f03bc04141cd8ba60732546c6ed0d8a1302545c57f08a92a261fa8a858b121572196c51b06592a061978a7d8956130253dc99b085d0cb619684c094ef0e741e24a73858202bc1124a6f993632ac2818cb294d715fc27d4a69841e2fba263c1b1098d299e2378a5494c717ac2094a5f88ee0f0a3afc51f0ebd1cf615f86e381260254371473b8132025c28d85170e761adc39e4a5d88da23ba52cc55f05a234a252ac09901260f0a528c4ab09851d7e04c80970a3214743af4a37857e28dc3a3441587e61052525c099012a119c5254a4d83da0e246638c2b04fe3272525c3f7084100b62eb8a2e803b0af4049801d012e00b46a987058e0a089a523c5230bca13023b0c227003a00b40df475f8ec21adc3af4a418132025c1c84a3f87fa108251dc03900ee39cc3144a378126025423881689467314466082b119cd28be2bd8310945b0af41338306931b26342094a298abe1d9a2edc57b0bb60c42513c2470346075a511c243142d288602c80b0943f14640f686fd1c3e0ad250dc1a90356157250bc19b03ad1b7e18a86de942704c40904a1181e2085c0584a0d8ae61702504ccef06f233fa501c241042a06740fe470b8e161baa4ffcd2d0b1d1bee37d835893f701bc21643b1879a0dcc1d8835c93eb00e41da809e93db016c08c468b80921a2a296c5030a59279604b824901b1278612581d493bf185408649d9820e264c24782e293ab091417046498c9217fa4e8c0651ba927362e9845493370f7c4cd49c982e237e409049c58306092417049c188ee02bc0b549bd848a0baa4dcc1cb194926d625484c2936711c425049af88da16ca4d5c46d0765269e1fb8d8293470fdc1d949978aca265a4cfc29f0621266e18e836686ab02bc114434b8696008c1aa49978bae16ca4c7c059077e0c5c1a6498d8bd614fa4c5c46707ee107229dc6a90d8a130429d841292eb0b2415c496f8b3223724acc589085d24462c4829091eb177425348ef87ea1072470c343083523762ee85b291b712bc18948cd88d20e7420f48af8b1210a2415c3f508ea0eca37ac5eb0dea16323f2c56d0b191f6608b83928faf12cc25880348f9b09844fa47b59d120bca3d7c11508391d9e73f858c8ecb12ac28547558bc216ca3a9c2491cad1d3604883d70c211cc600f81ba8e4b11dc6b382bf160900360b780fd088a0032386c469084106060c081770e1906060c08c1902fe31620c0c17d02f2060460e470d82f605e461d435b86b60ec61d880788e13010403280df013a01fc383c5f50c111c162b381be8e0712d4189470188e205aa37fc03f06de0d6c37dc3b100ed1be624684a587fa107a24fc4a50b52127a35dc09d0d760632378c0f300a6350a377c17d04fe046a050c0e1008a0eec0504189811a019c11d81790311070e25e81c28dd3087c2d946e78b0611520e6c4890939048e13f81231b82073205dc0bb19c51b9618d834c8dc711d40b446b587ea0eca30ec61d0d6a1122370c195059e1c8c0e646df86fe0d9a36ec3cf0c210be617c85b28db716042e98489088d1b6601c8379077601dc739809e8dab0df403b86070b920fb2369c5310b651b3e079813b809e04ea364c5d508ad1b1e23985b28c2f065c0f9861703691b061fa8d828d7f0b0411346bd89a20d9a35dce0d0c791ade257838a8d5f185430646598072037432c46ad8776027a110c2210b651a9e27881bc8cbb19742fe469780660d3a03dc37d00f6)) (q (ReplayFast.packedGroup 6 0x1c5e23b8ae28e0b177c51646e7859a35ca03fc06500fd0b2e07982ca8c530374314462581e21892270c5d50dcd106627084188df7147c39d46ef8ba22a2a2edc04d151d0a7e14f85da8b9f173c6b54459848e1162373c2d715291b260d8851d13691aee12181da8ca706c428e81e7136a1b1432946af805e007c0df40119486000c00886fa8d271604364468183360762083c01106b1001e00381068ccf16041fe848f0849198655f8bc48c4300e4310465d86fa0fb20a5c0e107a2052a325c4b9006908be2b6822e8c93177c29944cf8346133a310c0dd0c9201d22f8c177025a37cc26f45b185ce1b9c170450d87c2114c24d44d989760e6c189443f88e20b0446e44198a96150c2a885571b02090c0eb43c58b3e192a194c053070a0202182c51b09810bee2b784a9151a163a17cc4a900df2bf42c7401b803601bc17c837506e6310a17cc06b175a0dc45d542e988ee05aa13fc45f07e6104a117cd790b7d073e0ca81ce84430a24142855c831705c4110412b8376106a030c4770789006e1b4874300de006c1b9837506de345c58588f480371d0c037806106da0dc40358bd1083204ac0858369031608bc014801b14ba2b22117c06b021604fc390418b80c201ac20c812b021610c452e813f0e390186037806b00c20f345ee4061831601ac20c810b027e2ec40368bb900c209ec13f8bcd00d61064085813f00de0da45ee836b17a61c7c58582e9094d088607489d080c31c5c0b8806b01f201841108ddf01d62f72110c06d00d62ee411e8be0841b17442d9418b80d62b0420c416582ea0632094c43f029d01be117841900de01b40c58c6f18ca05946358129041a087463081df00de2ac4035830505f611c4396420d80de2ac40358305017e006c058847705f504a60378c2101f201b4632810b025200ec1b480610052006c5f2808b01ba0834306809d013e081c1d6868118c20b3c0ca85ff0a1a1364194810d18ea101c1a6420d80de2f9406e8c2101f201b4632810b025200ec1b48e110c2a0b3c0868c61080e199c63a837918f1059620c818b045e01bc61080f9021604a40368c6502ca17fc2cf84d9007604342038c7900da01bc63281e106d2033c014801b004e0de4583866706a2318425f8195036a081c10481fd18cd062e117806f031608340b88c3f06fa3102106c22f083204cc037806d041a32dc61f8cd901f20882106c22f083204cc071803b06d201bc0368379031a18fc708861500ea2b1c17c8165184e083465a42f980de335c616820d8cce03e4203810c8317083411780e3083200ec037806b060a042c067806d03162d046548c2f0d7605c434984710e021c143aa8e8e83170be4117837d06f2083420c813301c600ec0858369019e02fc03780290036197407c817103160bdc0c6863f04da18544e0810d080e0d34689418b841a08bc17c83790b6210641b4865d01f204cc071803b0216033c037818b05da17c42038475021a05ac31081ef1d1e17d430186ef059e32422f8c369083208bc17c8379041a16c432e80f903160bb40b8813301c601bc03583050216033c05f80610052006c136853113820d342f88d0b1a2a16cc11d827f07a211c438c8dde8b6301bc035830506d201b4014801b15f216c465a465d80de01ac18280290036296c61e85b195721b4a0c5c13301c600ec03781711d3e062c0e3827f0c7e077c685861519220434203866685f30834117841900de01b467a8cb7187e03e417c82ed05ee2af474f42f980de0be462d806f16fa01ac18280cd004a1b4c235899285f301bc61f813300760be40378c3f00da32dc07180cf019a02fc1678c9504da0874501820717ee332c04e82b10cc2343217cc0f90cb9088632e8164843f11a41e1420d845e1064099820d0b6216ac25180e3007601bc10f822100ea180c2db818d02e205bc60d4221857e0b0406780bf0e71087e24186ae84370b24385420d8d76083420c810b02aa16c42d785ab045e01bc035830504421cb456382f9043d0836117806f00da056c1068bed04362c145f8421b80da01bc5f685b10b5e01ac18280cf017e0be4396826d03be086c5f446bb845e1064099810b00d604f438f420d8832056c106822f026600ec0b880e3019e02fc35d8693040e0afc39cc26d0d022b1a106c06f185e2f8c067806f004e0b040fe87391852082c10685b10b5e01bc03583050d022c6c642421f819e02fc10f4ac7962601bc56381df19091a0600d86809637033c05f82f904d908be037806b08322f0c1178bd89633023c0cc850c85eb010406f809e845f0da458c84070052006c037806b08222f3c1a68ba9025603e423b822f00d601bc5d0810b175e05ac06f82f4845f0da4014801b069a11dc036806f00d62edc5d489c3060a263c5ea8bd701220f2c17d8bbf045e03b44e88171175d2c66035806f175204ac085813f0e3a2c5e23a88ee961700a400d846d16150bd6035806f175205c407c806d176e033c0668061031a18fc6fa807f0dde09ec17a8bca8443006c01382210375005e02080df002d2c4613f85c48d2704b434946f38de6164a374c60b05e10bee06780bf05f209b429886e885f30bec17c4aed85822bb2586c61f0b920faa4fdc1ed1a4910be03785570a9610ba2e9c54f085d106620c847913f50ba606780cd0bc2174c17445f196fa0de45b4441986d2) (ReplayFast.packedGroup 6 0x256446b82a3000f16f41ee8c8719c233946668ca5000e2f020c4cc0b05460ec4684852703112f7e6908c9719b6347468d8cb917be347c1eb800789ae07740034c138b2622aa003c0e5000d2f1e16085670b3212bc46d845b11ba07e46094b11986a32c46688bc719d22c4463946059966323c5e48c3719a633ac0ee80e50c09073e2de8c8719c2339466681cf194930560f181dd1769304e4c780590fb21d5e00d87568fb311d43ec4c118b12100413b855c92cf11d41fd80350222107246fc98711be259a605c8af085a0ffc1b34c07827e0aaa440c589052521d64408889065621d2602cc050b26261a602c6ed0d5225cc13f896694bf0b246734a59815e297a459c8d7116523c648c8907086223e246fc4311281235e40b88f10e1e19bc46f8d2511ad23c62ba85c10ae623c246fc66f0d5209fc69288de8b830b242e048178592205a459c919116322c43f286ed0d5209fc52c88b29807339c66782ef18e12ef616482b495af32845598bbc83132b5c0c44c0180ba04620c4cbc719d232c46298cd1191a0394559819503110ec66468bc7196233e4680803d15660ec2458ca5911612ffe4c9815497fb11ac20f4bfb84e2072c6af4bf78b1210aa575cce918a60ac466148dd88e22372066c0cd05ce0a32452c58f0f6622923d4ccbd199a0ac462647118e222baa3b9c56d0ac22d2c2068a2c8ee31dcc21884350ee11dce40984370ee51e8e3d48431086a1e8a3d4c92f086e1ea24d3c32f16850cee4d384710676360c1fc83c11a9a127a399c01b0e652fbe0f58bee800f0dcc0034bf186e600425f7c3870a152fb65d98c2318f6320c6438b1118bd231e22f8463118d1ba612986e897d30c9c17d4be589121bba5f1c471132d267e2ec899e8bf711e42fd4bd58abe28b25e5c5df06052f0e28c8a2c86cb0cd41b24bbf8bbe098c183464b87a208e416344b7896e192a5dcc57116692ede2e48642966b12ac28a8b348de71bcc2614a518a2a29425d8c6190cf91bce2f286f2975f125c22a4a958ba22a52528c58d1a5a2942331c6630d852cc65988966975b02b41744bab84a6084a5d4c52110192e9e255850886230a74188481f83621da226dc1cb09b5207640e881e961715845854ba59d0a10a25cdc021005e2e6a5d1c16702d22e8602a8118973f10cc43545cf8586173a5cec3e104ad2e6e08c8166972f11e455e4b9388d6265a12ac25504a20b1a5c7c2530e29254623b8996929b0f841d248cf903628b243ec94d12a11ffe23c86ee8ff71fec28f85170ffd1fee46785190ff51bd637a827e907320e443e87f4889b0fcc2264b89804200cc1a64951929211844b0481b92a2145c28c881a92a3254428f88328f572e243d54b8d88622e2e21a87a0971310cc49f497188be25c2452c56f11492e1612982f0970722645bfc86b0862220a5bdc8d5086222f25bcc45f121d2dce6198caf178a333c6388b1119cd23ce2b685710ade23ca095c033004612c40954b6f886e21aa43ec51f10f92dae0868623031925762b3820c92b70d0c18b83a49047256c28b85191045256e420851f12b920864ad85170a3220824adc83f0a3e256a5b3c56f14512d962c384b90ab92d8e43b846111152d7e2af89c09367177c4d94b5d9a5a1632405c51510152d6e23383f700b7017c02d8392950314842838db71419252e28b8515129507fe54081fe96b30ea4521832296af35ec2c74b538ade3a025a5c51513fe29f25a3c51d0a49298e197872114c61b2a5a1cd4f14f92ce60ea84e6950312cc540467f8c3619fa59bc3f3131914ee198853a966b06c46974b3388be222a4a6c45f08c62532598c45f12e5202e28c880a894711bc2514b2f8afa0a6c14745cd8b9a1baa596c4a90ade34ba595c5150a321fca4c6c56313192ca607c818a90c722ac29088a290bb21744314b258ade163a591c55f1d01250e27684f51285207628a881c864700cc011832292af035c0628b228a0f12b429085069073146428b87ec903f20e428e851b103d20e641c851f12ad207628c851710392c8e1368532963f2a34273432386460c5c0954b1b883613cc1a64b19849e088a42ec52110b9253e28b8515129d2c4e18e83df074901be1f9806e961712ac28a8b079a9e130a3ecc09907f60ecc20e8317022200d21a2c473068a1f6252ec2c514b91d6e00d875a8eb3006c3ac475180361d42582c18305cd2bf601880230231276629889d8867b0cf438b47658a2a1d9257cc2ab159515d62ba82cd0b812b8e3e685329593175422a4a5b8b0a139a037c4ad0ade01ba388ca5b0e212b1e376858e95831bb42c94abf8802157255ec579153d2ae62008958956310040844a0994122f12547c5dd09452a362a085b29513009c06782049503067420d41cf89ae03b40e74a7780be0f1a52ec7b50b21296e73287b2910f157c2b188869487099c3244a2d8a4a1bb43d949c980ca272239fc01b0e7d2766266822893a315b43b349c19cfe164a3aac2a316991cee2c28a1a8d370f5c34d407b81ce01ea32ec0e70cb917c607185f08013039c004473987fa22ba319c0e30c650ec607383b08477061c4ec41238476048a0e4c0e703911cb60338b188e431454540471f88d229da38ec56915111ab607086ac8db3038436c465f8266197a322c0eb0c89190611c86408c6b00e431a47198abe34a2286c1850a19))))) (q (q (q (ReplayFast.packedGroup 6 0xb8c15181cf0686288406181db019a1f1c1f8820984120b4416487c887e3001c0e78343040e288406188db0401073e05f82a305c61334003832707e21adc32a8209039e0c6e1648918839f2e0c0e784790b7a25fc18d4209997e321c1048ccc8cab0a8c26688df0f610fc605f82a30bb6289c1718b8316e50c6e40b88b0819b1eac5d98ab318f502fe066809300b2001c1038343144202fc2648339051e011c32a431987ee2ff2066c007040e033418c831b04960b9c06a818706ce10b218dc059000e081c0668319012601b40f184cd09920c9c023820708b21adc2b385890aba0fc41fe8b83040e116418d88270e5220043fe47298ece1ca2413ccd519260824664480192e2263428c88a68ffb0b244854767859222da394c5930dda1aa438c888304fe0b24487431b96621ca44c4831b12d51ca62af85930dda1aa420985250a3225a218cc033066e075c0618a20819b03340498059000e13242668207051e02c419b8e370ace236c10387571b461ca2147c0c301820b9a066c059063211dc19b80930b121d9c15580cd03c60a3a3b3c5db052a3a5c2ad8a3f107d0c6e28c898c8633159c02c834d008e0c642c4831a863301641a68319062a1d9a3d8cccf1916082466047678a9e10aa0d2c1ed114d06060f68988819f0b245ab40078bb6001c02c818101e202c41df826d0486022412086b7048a035c06980cf066e0d0c23b85670992133429885b302b6057c25381a48e53078c0d6803503eb162455f41a586ce0efc23b811f087a01642ed809303ea00d40d68275054606940a3872883eb2ae415181a503ea1ca64948954834b210c4208827105a20f4400827100df157c0374181800e132426681a5131e0c5c1df8a21018a27c454d83f71442030c06084750e3a0a8c0ed81810886120c17385db17da1eac3d8471d944202fc02c80930cab078c38e41cf8436073a267c8f30ecd078e13a8728819b01b406780cc834b14cc2d585dd000e133c46d84cd0992176c25f81a511c2078c41d85db1d2e195415189b911e2237c41a87b30dd619a43d8883117f61ff24dcc2e312aa1fe232ac12504f6302c06b80d50ff20b9c5c186548c2f0b2438c41e3855624a46608bc5199e322c67e8d07047200f40f185030c2d25566838ce705922c4232ac95516220b246498d0f179a335462b8c3901da00f432a4955993233745f08c5d188a00f4072865583c6195241dc4790ff220ec4dc483f8b122e9421580d506cd174e6668bc119c203b40318bf083eb043c20085d3021106960038733099e236c26684c900b2024c51080c30182031429986df0b4216a441f833903ea259c24d802f1326059c20b895503b6069438e483f9442030c06082e7018a01642ed834d1aba00cc18c81d7107e2ff44c98b8302f22564151483f8bb611e408f88371d2e24a241bc83715ae20ee588821b107e148441d4b119752203a56bc22f106926e63fb8719059220224aac5d30359133e46d84cd0992001c02c8201018602c447085330bba080406b86df0ace0804061824901ae034c10184cf00b202c423b8955085925fe1fe8bfc92ab011c2ed849b023e0ff40ab8a1b0b1204fc1518b7312531dc40e447ab982a2b5a003c4cd000d1ca613b80348037006c3944605971624a203dcc55198a0ac46754007815e2f1c003898f062e11d44ad83a907c20fdc22181570839001e16085db0ace001c03d88dd0556064a0fac47507ee10840c0c157131501ee03d87ab000e0b042ed84750ace0aac05dc1930da501ee5e382c104462a243d58339000e016404984c900f607d44b3407b8582088c29980bb0b4208140d48a2708ea176c38e82e3055223bc0ab895516e62c440c08bed11ae01ec2de8605179204c461b407b999a32946368bc103ba04e403d495588f2216410d82c911ce25fc4dc87e0817708142d081a9144e11d4057871d07ea0b8c154841d02ae108447483b101751eae0038bc700b202bc16085db0ace0d3401987ab17be088c4aa820511ba09240234bdf84c214c40eb80890b6525563d58059015e0d3401982c1044614cc10285a101a6035c1248059015e0d3418c83151aba25525bdc2ab16e52556160889b12aa055c4b9c11f085925560b3899305562ff423c8b83180622ca3d5c059015e0d3401985db0b5211ac238815d0a66093c13081d70f5522e66578c8b03be2f123d5c319062a0c9c4aa87ab08f2256421282e3055215ac0bc88f103922d5c1668b7a8f570c6418a8bf7117107263d5896482f333fc67e8caf19ce33dc5e28d0718a208f426b81790391255646f8c04800f35c4003401182a61082003c2c1000e088c1308059015e176c2b3834d0066075c29880890b66058400848b98e2a23c40e789188e2b086c38a88e6916f245c2908914800f2f1c02c80af000e035c10280331ae20d32459c1890e222182003cd71000d217628b8900876326144aa838912e5001e513821703d62f1c02c80af05820c9c2ed8567069a3574019831506320814069822b0492011c46e85330b52226c003842102ae00420e7c22f0e160b4445c8521116d062642e885e8023176c09f40079326126c00888f1031225641518007116506264788bde802304940c483b118160a8c0088c4f0b7a3152008c8d7079e02340bd81cf196633ec5e48cd300ce0dc4072801091af340c2de8ce48763) (q (ReplayFast.packedGroup 6 0x159c10c800f0b4611dc0d282670e0a0c0c265813f04420a9a104c6a910ea0822007ceb700ae177c15f82ed0ace16cc2cc859b05fa064c156827d00920a3c0dd8207015e099c5ac82d3008e003c11687b7061a0a840b387cb1b9a096c07b872d0cc90a3e15f8167051300cc017859b1326373406a824d93e2011a10cc0070bbe34ec52181a483ff1f8c4a083b10f5a01cc5ed41f586420e8a0d2c0570162067e078864882b7157c5b1889710ee145c4e84029895e116a003c007105600a2095c4751345006e399801b170a1d42014c3f100510396164839e80f72204488824b03ad00a65c183ff00f611ac2cd812b0052001c2748567033e015c0dd8eb703ea029c0d2839501ca14c413685b3048a056c1fe81a10b120a8c51940e580ae06ec75b87570bb603941fe819b08d6166c2ed80930342110c0a880d9049a1554144827b0b8903964cd859b08a2114c0d0819b0b120b8c1518c3319fe339c67b8c51178a333c65783cd01ca0d7a0fac0570376176c05880c501e20a3c1d283fd033611ac2108e9716f5067e00384e900520ffc03d812b083612cc0cf81f5034b11ac1e0419f833e152c2ab81a514f62ff20d2c46b08f2253421088370292069445941cf87c60d9a0d2c21b034a073c3e2419f8a96155c049875b033e02b401a81530e1a07d64cd8af6833f067c4cd83a70749067e235841f08f222ac34d891a83030604421407b83fe08641ff812b0052001c27481f500ae06ec0cd819f005e3adc05385db08ee0f044cd89911a9a035c06a826d05ce264c29985ab00f62e8a0fac0570376066c0cf802f1d6e029c59888df03ea0c9416184770782264406b80d504da264c14a82c305460c7c3d441ff8432015c1ff812b0052001c27485db0162030c06080c501e20a3c0ff8367093614cc2d485ab142e06ec017819f13262e6c212807b824a0a541518aeb00f6123446b442591be10ba10cc007083604ac01484e90b42086400383ff083604ac274854b0aae109210cc00709d200a4095841b0a96155c10c800709d200a4095841b0b4214cc2d585c08ba7061c24d80d705cd17062e0836715ed170606280d50162007c02a899302cd16862a585570b5214cc10cc0f1043209b2246c3cf0b7a31b466f8ca519c22f0407585d2884b0f044cd8d4d084910be598882316be22aa1ffc007095e0ffc20d441585920bca1ffceb708b50e7e3fb8b850f890c9646f8c130dee182c178831f8f8e094c3fc412b8052001c095422f8742236a0fac92310222494490851916cd02965e187a28053001c2b382c10052177446e8551083608742994029814a12bc2598029015602bc049822f03ea0c7a117c0a5099602bc01480a5095e0ea4259854b0aae02ac16084e90bb6159c117822317be05840ae85590aae024c1cf83ff0eb20c921ffc8590ab2155c10d8479085e0c921cfc0930eb60c960848034845f081410cc0d301ae126c1b3842483eb11ac19240a59706001c20d821908b608740db80290156029405784e90126159c11783ff073e0d9c55180d701aa0f8c29982e70b4207d415184019136339c68285bd1a0d0c962028153064a25342104189843606221ffc46b0b360ff42ae83250b12123439f8554873f087410c80ab015e0ea4049889b10b20e7c200831e873f024c1ff8759006a0e7c71b81f487ff176c10d847907fe152421243ff8aba162417182a30d02205c46b85bd178232fc6668ce3194a2b3428181e10fa108be003841b0432116c10e8029015e0b04274826f045e2c4c1b383e30a6625fc2d48414864b11ac5fe8443074a054c6a8431f8e7e00d2117c89b10b222642a7855b043611e4212402987e22e0c11784b1000e106c10e856700520c7c29985a10aba0c944c388590b120e7e17182a314bd0c962c986eb1a4e226c42c821b0ad6162417182a30b8216f467340298ace001c27484b10836086410e845b045e19b401480a501260ffc2cd84030aba0c941cf85890aab0b8c340824d01b2124423dc15108850ffe33680af0582176c2aa83ff00620c9412b80d701aa0f2429982e713262e8c2d081250aba11ec4c388590b120a8c1648c4f056632fa23dc5390b261bac693871d10b211ec10d45d389ae1bfa23dc5890546170446b87a9046616f42e9847b11151c762c4827110a5155616080af0cda1052117c4b1000e106c10c845b043a13a42b3855b0a9e15544cd842a83130624117469b8436226a336c5a90a651556160855511ba09bc2ad8029014a02bc2ed8093064a14cc2d4866d08422ff40ab815107c604fc06c82ab04562e0c6838c0f19fa333c6388c330cc202441eb8b288cdb2e0c20ac89b10b219b434d814902ce042c35b887d0f661bb43548883082a222a34dc69b0d6f218c453469b8f66086c37685bd1cc519b630b88988b8b30cc5e28ccf195e1714638400789d2001a32ac8f71312257c526897682f3161c0f1855c817f140c34d4007800e081c02c85db0ace02fc0788531016209b423b83bf06860cdc06b8243048a02242d9815b02be129c1b385db1706301c0bc40bf817e0fc62ee8471094d0826444827f112102fe26684c9000e081c2ed80bf131e0c5c1df8a210186031414789f107e20a8c0ed80cd0f8e08243e381eb0f8a1ecc376866f0f7634943dc43f1840e1c720e7c2c9170a19b415c40bf899a001c10385db017e) (ReplayFast.packedGroup 6 0x159c264853104423a742d941e199ba2f8465d8bf903c218820adc15b014a11c423585a9024a086418c88590a660c2451184cd07fe2204146855b0ba622ba1ffc0a5000e0b8c30b824f0e2a11e446b85bd07fe10621a4c4af0691086600d82c1000e0864156c8db05a6086e25982208433006c00382c1064211ac18b83a304320d320adc471170611ac238800700360b0415683210632086c258847108d60d240ad431991be0c6210dc0a508e2001c00d82c1055a0c8442c82a30996086a1d8cb050529086e1608321036e06e42d18567043611e46088aa308590d262d4849b08b50c8611382290836098425984af04090c661048ac0855b006c1608007055a00cc18b88db099a0b4a156c46b00360b0400382ac85ef220c13f888a85a7089c114826104090ab61a680210372089c1148261040a236c150c3a304330354169401b89d2006a107c1ed12e9006e29c801a833f07b410941478592039617b84a08037006c150821917060d0c35a401b91360a8410c801b01ca268c5c140e5803602941508219000e051c0cf88610fee03945c1419f828e006c05282a104322e0c0cf831908f21c443b3870a833f0ce41fb894d033e110a0a3c01b014a0a8410c8567095e051c52583f713160ce41a481150556021410781590842110c4cd8479055a1d6443083b105c60b246708bc118da04e41ba87a4855b1c2c136c2c910b1083e00d81470432236c19c83f7000e05a40cfc50d084d051e5c182a080370a8410c801b028e1ad40cf4147895e154c20d401b814a0a8400d826d041e067c2d285ab0432051c19c80a50432255c1b38533051e25ca136c5ab04d9051e0ac88ee803702941508219000e051c0cf855502d20d2419c80950f661bdc305801b12ce00bc4c980d5030a1b7c216419f90fa0c8444c4147895e00a42a988db055a051c110819e8aab208443082c9111e228c43f88a707122a02136c55304d90a861508539843223d2120c2410a65133e2ee848309410a86150889a86470d0c1e3420f86460ea2072c2c907ee083c18c842108f20524072867d0cf619bc69382b70a72170a107c4c9099a292c1a483390ace256c0e3820e85430a8444c420f8eb20b246b883b105560b8c10742ad8692133c2d582ac8aa7236c0148147033a067a150c7f105421f9437b860b059215465c287c0855b0ab413644cf8052051c06b80d503fa00bc4c981688937280c299448d822e05aa136c26d0a6510f61648b84885f13341e34425997a29a463f441999be33c42de8cf287ff2fcc36c8bc080371d44164801a85fb026417e427d84fa2c6a1d8c59b07610cde2b385310b66166c4f88257066e0f1a1d8c1e307fa2a121d3c5b31d4205a208fc11f08790e7e19183a4838f035c0e3435f873a236a150c0a510b1090625782a111b60c8c58d845b004209040fe432583da0ad2190c55f119e237a10cc2190cd9083e6668bf3041e321a147c0d31b9d086610c82a108ea11c42358477084a2e0c147421988ea0294238847708d61174136821885a7007c0898bfe855b3ad4014426d895e106c46d845b062e09041d181c7818a09b2052c0070ace0afc2ef80a508e223740b4816b038e391c39b40a58bbe0afc0038567014a11d42d982ad0bbe11d40e34289808a1ab20e3c567057e16cc2a882e50512106a052c5df057e001c2b380a5038e16cc14482ad84ce37941814289857e05a40b582890c4d071e5218b83038d0a86501802883ff060c4c941c788ee11740528887063e07fc4f681131d6a00a40e3428f910e11dc22e82ac83ff029418f847708d611742ef82bf000e05544c980c103060d841818a0300522d6414781ff140600a4169428f88d611dc05282bf0bbe001c0aa831f1326060c1818a0300522d64180888708ba0a646c784e9054211ac05282bf0bbe0c7c4c9818306060a3c44c431f805e1cc2147c477014a280c014888708ba0a3a052c5df057e001c2b380a50b66154420d82e585ca05a40b580950512040c723805d008e0bf618b803485ef11e4385427d862e106a10ccb83110e071e169827c814b2e0c0038219057e02942358477038e221c22e88db04fb208c4e08986844300840198b1a8433001c15f80a508d611dc0e3888708ba236c15641c796b20c8c257802916360e8c010819f81ae07f20c0c1df038d051e19183a2814b099c114400f92ca254c195893e800f001c2ef82bf0bb6159c05284750b6616642a8859b001e106c470805916b2011c0a387050c4a02c20a3c2f70431029600382bf001e0884238847702c205740528059131e0d34019814711b608b20a3c19f1441029622e88870bbe0bb42ed841b096612bc1168181060e10640a380a5181e31446578bc518e2096c645422d8bbe099c1118303049208120c0c45d0bb6080c0c082f70c91060644385df05da0c0c20c813f0302029646f8929014a07220c0c22d04fa221c169882313820602169c887055b0a3c44c42a18542195442142a19046133a147c81b13a109f66258bbb193e31a4606825b83be197a116cc81188e0ac4649422189d2177c15f85670b66154420d85490aa61b44215400f800e003c108c4710421086671f82d28423177c25341a58a0607ca007c4cd1d6e001c2ef82bf0bb6159c007816102ae16cc156859b0a92154c10882b1174a10a40c381f0801f001c2ef82bf0bb6))) (q (ReplayFast.packedGroup 6 0x159c35789a904ce09a400f8031004a00ac2b482610db2275c1e8827d0d3e0fa41d68353137e0ebc4e383e10b4909f64eb89990062150c2a38545040e3824706827d132a085c22d89b10472065c0f98503138e353422981088db32694075801f0da604944e986450d4605962db81648da737b435b46d19d160fa235fca271446089a35bc565055626da12ec03300460972310c0590c411ace2d685670ad20d2c02f83c3062e0d42356c3c713ee2da45898629076a2db2296c2390a591a6e35d82470b511a5e16487948cfb1b243de444f80a6020a043c0f3010d0ef61de844f0995047e2c88d691a49032e5338746818f1d742308762812f024c04b86be81330d0435a40958b36032c0638099012a047a11bc237044119ee31b814e819303240638a3705c119e604c8097071519d6113822915120e32336cb5d0519199624786788cc715bc3c6416b86e62b5209bc3970625042e09b810b02d604fa24ec7c1112606c43f8444b9bea18fc213416b8a821514215838302d5103e2a0854508550abe215822f8b5e0e0c16585db044905ae08585ad0b5e176c0b54137845e04dc09a810b0b5a16bc157816a88130aac55342af8a022692117c22f0aca1e42117c5670ad21e143c587890812103c21886630f021e4c24e856d08f2120c3c384ef0f1a1ecc385822f0dda1acc157844a893b16b42d3849c8cc716b40e644c19b7a130217ace0d05e9197e1df83528cb712a4523465981ce086232ac515168519262b881888c4f125c54f46258862258a310c5670ad2196a2d2c0d9030a1692190c0490641136e2bb84da8bcf0b1469282f103d62c622ecc569058235ba145c55d09ce3604145402180421a5a145c24b051607522dfc5bf11dd0d0e23983430765111e2c08499088d174e1f087028503072c14045c78ad2166c23385b28b8b03e40b88b6a80f7013403d424d849a0c5c02345c388be0fcc2558331060a0e2433145c18e4210c45ae45bf80ba0eca2dec2d104e20ad22d4c4b508b516962d785ad02cd16862bb81cb055915f669282c51ae9155601e80768aa70afc0b44539943607f2286c3e108a62a5a265c3e1152d132650d8480896700e403b441f870e107a250c46d094d126e00f849a856f09c415b449b80620d3a22cc5c70c2510be1608be2884f03ac0c642478346091c0ea4421809e046220cc37107cd10061ce870c87ff1194242844287f70f2c1f443b188da2a3a1d4c56f0a4216fa1d3c59b17250d862c08455091e0d261f083a2868f1dd421a8824866f179c3894201857a099c5e5404b891e25fa00cc30d009600620d5c20103fa06ac189432382ea18ca190c30b06da0c66208833286230bd4383807e861307b4285428184e20a0217cc4751ac90b9623983b2855b09c4162828080130f340044061815e0182150c4750f5d0a5e28a8ba6852b165c4ae428d8a2a29f213ec0df0ce9097e2be85d9062108be2b082f8844301946ef400d87aa003210cc379007e01da104c561168d0786132825f01b106e62308512836f11b40e641a98afe115a0c4c7b50b1d056e1ca841e82ab0b6c16c80d8820b014c04240cf80b201740aa40bb88b6116427340a5812a026421040898856073c214407b81de02c2007c46b001d006e22f8b36801f2ff421086f9030a0362003c007001e11d419184e90e7e006c00382c100f60c840db800f0dc606e423a83fb076501ee00d82c1001e001c23a83390ace13344ec8227045216cc51381890de2166c1d48088801f13a400d82c1014a001c00782ab019e11dc03d8567045209a404380ba819f003c00d82c1000e033c14680d382d605a408189ec819f029400782ab0036081c00385a908d611c40ad81b9010a06a429982151446041412780d311e2237c0e4856d019d04161d48257006227b408241a988d60d240adc2c1064235746008105152e0ab2082c0d517fd034e6608cfd195e2fd45e28d07046a06642818658801f001c0078477078e006c003800f099a041203dc477085d003e2b3800700360b04104815b035208a4112819d144e034c103800f040a030c1b0812517061adc0f0400f8412159c00d82c1000e06a411281f702b608a40ce8a2701a6029446d899b052e133410c807b001e261a03dc9590ab601ea007c2e3001d08662868168841306a4336400f8546003c20c41a980360b040038209043206a4190421981a611c444c4209899a006c1608007043211ac00d80070582132411082d311b609f418b82a0820b11dc160856704520c8429882e50b65034e0698477000e0f1c06984cd020906a600d80070611041623b801b058202940038567044e08a41908a2704d209841a3808303120b4c0d48105017506262b385990da5056e2ee88dd0e0205a41d385990b36043c0ff80d504ae011a082c2a3076205a2069c01b000e0b040ad828d036e02942b38309044a041410280d3031217741d3418985820894102824901a6289c1048b8303122e0c200420997060a8c0b4829504ee264c39c818988f2062444d41058036001c16080a502b60a341848225012e07ac0db81b90ace166446e873f020a2e0c1044105845e0ff401a8153021e0414084420990b2164c37682090cde05a40a48974852f0a8c0b48589160a143414b4309836e0b042b38215061214c40148bdf066e03541d3428d8642086611380970452) (q (ReplayFast.packedGroup 6 0x20c47a838116920f1c59f83bb1191017e02f8217004a15042a38267052601c436c405f80be085c07b80250aca099c15580b300e301c420740b3824a26744d889cb011e03ac03ac3d1139101c6026822e80bf085c01285410a8a275c02682ae804b1594133802500be085c03a82ab0546049413d8071050e02cc07180bf0dc203de11a823d164d02fe071806315d2291405f8aff1612023c0b884e30c9502fe522807f09be28740ab8a74816701d41338565054601c4143827b0556049402f8217004a2a8454e82350dc2039c55b407184ce159403a82a304f60aac02f821700e204fc0ab80b314f229242f88aa08167017c038856504ce01d4155813f02ae02cc55582b114d902ce02f80710aca099c03a82ab054604fc0ab827b0166294c2f88a828167017c038856504ce01d4155813f02ae02cc1588a908167017c038856504ce01d4155813f02ae02cc1588a3c816705cc2b2826700ea0a8c13d86330c7e37d4509409d811e08da046ca4f14fe2c3c2a0854705c20b9c13d82930b6a14144f4862f07922a7c2dd8b5507c214b45a2407580be00642b4826700ea2e8403cc6d302162d3203acaa701c6009402f8217161e065c031812500ea077c577806d16922d541e8808d0bfa155410c836906e601e459f408d8472023c10386570c2207cc0b681750a06007c5a883e1168901d60928aa701c6009402f8217161e065c01e820700ea17fc2cf81b280f318845a0405f804a00f413380b3017e039c02f80770bfa17d404689f30aca0a8c13d89dd00f2278a046c0b300be023203cc1710241017e05f80e7016616bc012803d0aca099c10381250556017c04e860d1c02384403c81df15de1afc2728b5509a22d041e8835c817f159413380bf024a0aac5a440bf8166081c31a8a00816716bc01281af044e00642d685670aca15a4103836909ee13440598a01172a02fc57f806d09ca068c1238b7d04f60dbc5b8834b075a0f0c17e805d146229841888ab6817f037401e81df0c9a2aa2059c5650ace0da427b802504ce039c1be8373016602fc07b812505562d3207bc5650ace13dc1678b0309ca2e0205fc37d06f20da42b38569040e17fc7068629075a0d2c5ba40b389a2017c50589f9024a13944f581df059e1c8c554402b8aca00aa046c2070c69017e2b282ab13e500ae1558b3e804f0ebc09185030d3e13541c7402584c2099c01280e301ba2a6474789e2804b159c2b28025004e0da427b802b043a2b4456e862102d500ae0158add06fa2b7a015c3690b5a150c10382150d66116c5b883c7162a2ddc1b9823916d21ab42728b130c122bd45b6865703320692013c0250032159c2b4826104ce081c0138add16e22adc747821500be02cc500825d159e28ea013c0250032099c103808d01ee009c55780bf13ed009e10a825d0ace15942b48267040e017c1a983ad004e278c0158a3a804f159c02f81bf0336009c10a801904ce02cc2b3856904ba0d4c1d685ad0b5e1594133820702d218d44f789eb02861a8471989f30cd60a8c50589f904f619020a1c64507d2281c099c3c9030a007a07bc9e701ee18d2046c0250ace15a410e8ad100b2023418b865e811b087410b8ac5011e099c54c80f700c62b641e5813300ee00ec50c815714e205bc046861f04722b92046c3cb011904ce1e58607011b172432e8ade804b09841338207064e00fc0468025043a2b741bc80f700ee384430386a10266048c56c413384ce087407b8add042e17243228ae107c204cc38b854308b6095a099c453026629c207bc56501ed04ce0b780770c0602862db8426804b081c1338261011a00fc19380190b5a0f1c0128a0113ce0de410a80b304ba01dc30385c90c8a02845034123875e0fea050c5431416116c1e8894d07d20ebc4fe40258032159c2b28267040e02841b4837906de13dc56e8b9516fa134410a8b1d0b5208e45898025170d028601f8565017e2b74050860d1c2201dc07bc12515f102fe31a80b38ad2049409989ed0da5023601f856515322adc747837913c602843068e1100ee00ae0928408804b0c341dc80be803f159c2d782690f9a0e3404987608033159413380b30032043c155401983a200640718aa68033009401580190f9a0f240598a4f020629fc0bb808d03a2159c3578acb01ee00bc2d685af04c2099c553812d024605a410b8b0f05c209ec5aa8239044100660e88a4f003204b4553401981aa02cc527810314fe05dc2b386af1596074403180f70062007c01785ad0a8a0984091818716a2110c53f808d0b5a159c2d7856902d2085c0578b0f06a60e8c0cb8b3f168a0064222867a8247293c2a0854705222cec0ea8aef03be065409140b384ce159405982ab0daa2d32059c1250daa074403885670d5e03dc1338adf007a1b7c13d814314ca02cc08d84e30c061b8c03b80e717211b8e0e88031003e159c2b4836906a22dd41bc8b90816709ec05b80b302fa1b845b0828716051b7e2b287548dab07440388267021604fc369c565055628922d2c0e70da9074600f81d10596103a13ec10b143907464e5826704d2007c36986d9133a09ec2b386af1352049407b80310aca15a44d2827d06d20d4427b8171023626fc26889d70c5e0dac39389c309ca26b411e819503a109f613382690b4a09f236cc565054626da2d2c01f021e1b4a13ec9a501d6) (ReplayFast.packedGroup 6 0xac018892f12620e2429f85ed16a624b43778479089214dc591403180621bbc23c85c302172f9449e403185fa17441f983310a36118401883890956170c14684790d86179422a86b10bc615ac226850b05661442018c65b128d00ae24f851b08c20bf401589310b2a17dc5a9892d0dde1c0c53585a908f20e1c16181eb1a6a14f415a402b893e17441a5859706621284268857f096a1bbc3818a6b0b520d2469f8489030e0924018828b13260b845bb802b14ae2da4543827b07b6049407e81770215128624f82fd0662146c23085130c362bcc327893a893f193c49c4491972e170a245c33108c6195222cc4590b8512262a681bf08a9121e32789268907152c23dc485139911a625d8348866b07ac01442e5866a0b92232c4791365116623c8ac888a311944b7444b879a0d62222c3f10e85100e64484d7191d07d60aa820282f717cc0bd41bf88a20f840fa408d9d2a02341e882330a5d046e20284030069042e085811a80af015c0df41f9897a07e422d44438ad21b1a1fdc3fb1a9510ce2188814885f2f5444c4425873a1c0a1a1c3430aae2382210c789173e220a209c1eb05710d9e2c08315175e0d9a179c2c905e6103e74487b2881307ac2d443fb839e2bda0cbc63f1bea19da0cac197032a327a033c56f00cd0ade16282b687df349c50641d582de07521aec51b06b9067e0b88edc80bf03ac02f417b8a32067a094c17b025108762ef821c87d3166421743d981ba12ca0b1c26702c50f262c08626878714543b9400f87fa003a1d2c2d90d250e3e23784a686eb09d45b241d581be063203cc1d500f20dd41b8836d17a107560ea838f06f60ddc5eb438f9a220df45e741d583aa344a1c6c117022212da1c1c449070e007a12fc25f112d0a062bb828086f3124c54f4373857e177c2e3436f8582265a1aac2c106a906b60e981ac86d7034c114435d88c614ea1a3c5610952146c6a7832c864712a4196425f84be127a10bc569042d098e2ee84a284bf097c453855f0bba1d243a5853304c621c4279889f068e22142418489090e122c44688a90f9a117c3fa851d1459098e131825f114e10c41a3888484c7121c245825f114e177419186f70c1614cc12787490e96098c42f84891d3222a21a3c5dd0941097e2ee825f0942221212fc4f1113e1f0c27a88710906223424584870bba1d243a583f308be0cbc12f878f0866104c35585e5098e0d1a12fc4790af6122445487c30916121c2ee87490e96097c4cf885110be2e3c1a3cae30fe90c8e3f28489115107560ea8d1883832d6c0e043118b0a10aa182c5150a3a203a17ec5610ac624aa173c4f3000d023e0478698859f166c55a412d98c630940968bb4859712a40f942b187ea23bc1d9805d069e0c5421542af864e20aa149c57116450a461388600850f123c39c427d891e09861fe88cc84bb01141998459013d066e0cd8557080108f614e8a2e8473098c2ef816a8387070c1c5423782e20632117c515134d082e04d820b0849089e16282d111f908861918e2b024504d609a84270c461a2a10ec2bd0b8d080e2c084fa810b00cc26c820280a3014404242198bba34aa10bc5dd135d08562cc85b283e70cc418241d580f20de45ec41d18ba219920e4c3f5068506ce07e8682834b07b42de41a3864e1c5a0cdc39d071501c64b8896480db01b4168807082d70afc181414b81d61b720a1c4af083504fe4c883a508d2110a07bc17501ed04ce1f383ad1a7e10ec23e412381c604e403b412184720692085c6310d2a0d7207cc3cd0d42380455640f7879e350205fc17304621842059c0ed07d902761ed835c811b16ec352407f8ba214ca03cc07917a60dcc68b407986d60dbc5ee4075839218145c684370f4d019e59285cd00cd01c603682c50f3d01b634b879680d70b4445a406789521372027c491004900de1a38834804b11ac23d401f88ee0f0200cc0250032269400f8019142a042c55d401f803209a409d8aa68033009400c85650ad209a4133803704f60a8c36c806b00ce013c2108083024a293c1b486df02e22d2407584270c861724322805f07da0fbc5a88b4107920f2c1d6801f168a124469f406784ce159401b827b0546289408586de806f0064133806d00ea00dc2b4842100cd00de0368075006e09a413082670282013c038809700f2085c0ab807f161e29fc1588b3a80ff05040ab804f010604941c1807f030e023203fca4f16922d045878a7f16a22d5407583d9011e08e456d40798b5e09a431686be80eb009413381450d6d01b601b80250a8216bc2b2854504ce0aac151828700da04fc4dd80750d7e13942154075842e26c40ab82b1134101b636782670aca01b4507817105560494518844b024101b6367856504ce0aac092803705460a1c03682070216299405f8b6102e203e403f82170bb618c459083690b920ac45488b9101d6191404e8133173101c62b384d2806f009401b89ad16062bbc367827c80cf15941558078806f00dc207405f879a0dc41f6403780be00942b2826700e20aac0928037133a265404580df1396275c11e8074806f017c03886cf040e02fc05980370216283a01bc067040e05c408589db0de20b2c51c8a2b006e08f41dd814a817f28145328709146902ce5008a310e122982038c0250b5a15042a3826904ce081c14986d913e6293c3848a25009e)))) (q (q (ReplayFast.packedGroup 6 0xa5210bc051086e162c232885903bb0cec2b48447087e0ec4171859b173a011a0edc09911f106861c78b4a80a3097c0d08051108a164c37b860b0f721f9c1298b851d320b0c42986db109906860d080510b16076c28b884903770b0423b81ba83b7162c02881a10552137c26c8b5f0582117425181bb867a0a520d0c0510342213c2c986ed0dae1b1428a84ab0de60a3442581af064e0d7426341a18b160aa402882c1042e2132043c46b081501462c582af00a2016e279864f000d01462b8858d0dda19bc157858b0552077442c8087063e02d402d89ed09e60144330405b8ace162c27980070b2e11d41fa85810342016c0dd408790b20abc2c582a909d213cc64587c1010e32bc35d81db0496300a0efc117022211320eec5710b1a1bdc30586ed0cde0abc2c582a903be138c3e084f300a207720efc58b055e136415481df04b601442748681099a13943dd425b89e60aba0efc2c109d213cc00382950356322c10d82d303b214040b0815d195e2f146078c7104b631420eec4e90d02133465781cb141221ba043c1df03ba2f140438cce89cb32bc0e58a0911f51376160840a89b30b0426bc475081713cc14a42af855e13742b8858d0dda19bc26b858b0552137c44942af8ae2163437686c5051a12ac28a84dd0abe0abc2728b5f09b2102c14844e589ba15c42c686ed0dee182c3628afb035e19bc271c2c10bcd0abe2b8858d0dda1b14157828c89bb162c15485710b1a1bb436284dd10b2137e36f8b4f087d137642d8afb0f7606c43f44217969e085a220c5190a2e200a20fcb79145109b6136889a87ff1b5c337880507fe07b4104876508ba11041c3841e89b315c42c686ed0cde27ec3f744d793f61fca26ac9fb0eed12664fd87ec82ab12640aa44d38a2a134a195c32b02f5134e52884ab0cda01860d7832700c113260758126898f018442444c18b3635b2076c0ed1d2911fe1e7847e883303ac20c418f81d6063a25bc581175d009e1e58026856315ec158422d857a08b2105c24f041502fe07480be829705d40a5447f82ea11fa20cc3cd0831063e0ba818e816b27ec3b64061816a2fbc030443388662092259c5c10a6e298a24fc55f09562d2c205850e888309c44fd81ed0576110448243ff893e24320fac5710ade23aa060c2bf079207d406083fe86c716141b18ac286b7159c1ad44a59106118c43b44a189421e52251c8c908c62352061c0c3018203141758238811b03b4046449f893e2012250c79d034a1dba24fc1a512110c16182880b1239125e0db8006852b0a540034491923e1464406448f91a61184462448b84be14643f7448983da047a243c82508be20a20ebca2703ad0b7616e8a94883f123c252424388e217846b242238a0e11e420f41d783ae090c11140898b12022220ec58b000d0fee25883fa809f0ff4027414582820514089808280af0b0402b422588ea155c1c6841c80af088c02b822489072cac12f447b886a10c43c041c187ee15a42cd81c0824f049c2e24465803621ca1c7c327135503962ee838e803721ac00d884701ca11ea113c1eb02c503961688464803721ac00d822708f611c42ee80e488f7006c1f8894088df02bc23b816888cb1194385422788de089c456446f858a0b2446142f98ad20be2223c5970ba21762220c4410ec9006e00d886a852f1b0c2f1829682ab125c06c40c985ae03240aa41ff83fe111c4c940b5858202d200dc1b7003511a613581f5879207d2222c6cd0bde348a08dc44502350e36222838c838711140e14459888a12da11cc445047107d622281f482f311140bc444d888a1f5a0f0c44503c105562228154801f11140074449888a259a0f1c44503c50ffe2228bbe87d311143ec4389888a27921c1c4450f990bf6222872481b3111406c4035888a00d200dc01b091e012c377899b0ccd0b8622282bf08d6174452082150a820de427d815504d614ca159c48508f6120c08e854d0b06116c4e283fe82f7263429b8a2880570afc4a8401b90ce006c2b2802b0ba20bf42cb8d3d10da21a422f87eb09da147443785130c3619f200dc86710d200ac159817b05fa2e0c436801b0a3a1faa00dc87308be0fcc00d86fd0a260c9c3588e651afe21bc3ff8382856706ac015428b840a092422b41ab8ba2165c69e80190a6505ee015810b88de073205dc17b15f500ae43288670056042c05d82fd035621a4198851b09220a2c6bb88c085170fcc14582b28357118c49a894507e60e244a181ab09c222fa0d5c4ad05c102ee2bc85650ba213ec55e80bb148606aa085c10b10c90d2e36481b104a605ee0bd86cc835709242cb81ab09121322085c10b10cd0b861388577172e1872085c02b05fa21b408582e1091624da170c3310a36118c248865b056713b44a3428b895209c42bb84c082170cc42318579006213ec55e818701760924170828b021621a2145c3310a362bcc437410b87e62af423c86c30d961ac42f5844904fe0e1c0d58651053a0fa421040bb872211a422d402b8056121a018c4450dde29ac0c3857f0ba212d438185a90ba634fc4f280bb04d214ca015c2fd0056127c27b857f0dde29ac27082d90062042c5f28932821729ac16184e108c2042c49788bb04e2287c5218812821715fc22c810a806312d438185d31a7e0e8c0198b38805700ac327893280570bf4230849f0a36) (q (ReplayFast.packedGroup 6 0x12a0a1c087083a050c25785830b2e159c2e882dd00520c4c22a83bd037e2bb429c41df964615bc44a41d98aae077c1f241c789e6071a044c3f5067202220e3c08709c210720d6c4750919058e13a81ac823b35c43c440d7854e064a043c27f0b16021c01b82bf09ad021e06b80370b16086c0438163040a0b9a043c0d7010e13a41f884a30ff6076206bc1c70b16035c08e41c78b1611ac26e811d8b160902043c58b038e0b0426b8087006e071c10d822c810f162c0e3808701af12bc22d81f70286035c08e82e6810f162c04381c7838e00dc14982bf0b16135a149c1c707e215c441c84a51645071e14980d7038e050a149c58b05cd0a4628f8bd4840b0e94102424184820b9a13fc58b095e050c17385d104fd035e2cc85df05f20afc2b385df09e60b3c52180d684ff0c4c18b8360823b047418b88da823b047446d41c78ba219940e340d782862e2406b41c791b614cc0e38a9683fb10c413f40d78052236c0fe80d7152d0a0e4198515105d08362cb820c84b7084c5d88b8484af0a5c57d424d9ace036210bc1b1161506a62ea82d90351076610b8b22834f076412381a708b509062e8824084971254012411d8ba20d241d1811d01aa16c2124c24908b5076e29a81da83370adc0cd8d24842f15bc2b888e480d7085c164806a833707ac0a4819a845f11cc10a41cd8526238a042c4bb010a073210bc91b058a23a20f9c9390c4a25ea0eec75f0df61cd20edc561160d07361cd838a823f168c2cd8599008e093408f41c982822a92098c131184906de27f89e10605068606f8dc6823f0f1c12b410181ae386205ac561045d01be3c184610f0d00de12f806f006e019e2c5805a806f00dc427806f01ca00dc0378067016a0404463848e8203117426740b5836e26ac19380b480cf00dc037810101ca019c2af8bd51646148c29a85e50c9e236446881f311d9040601b806f01ca019c2af85250dda1ecc0db8852813306c412980ba80c30184146406f806e2132033c5150a2e232a01bc25f023e00dc04c8067039215c4037858f0dd619a4376866f024a162c07281cd09e6076c2d580070cca06845918519086619bc16282b714ba05bc08041db823e026403381c901ca15c4037858f0dda19bc2c581cd09e616ac00386650342122c59141a193f6121a08fc0990342019a080c66f0ae209c415b811f050604041f986828343162c0dd406d8bb62ed2033c1db090600dc04c806f03b603946b885710b1e1bb433782930342019c4fd882e80cf15c40368066834300dc04c80e51ae201bc0ed85710b1e1bb433781a083b702642b880e5112614542c786ed0dae1b140d1c4ab1696018457d406f8132076c0e481a30b1613cc07281cd000e23c42d584e90cca09c42b88907083e1464248806f100d076e0d18305013215c401b8d7101ca163c1388b230dda1bac489849f07fd068e2c581a3037602620e6c4770815068e04c857101ca163c37689130d8a068c14641b9895a148426d409987e202642b880371ae207340ed858e834327ec4124099806e35c40d081dd037210c404c84f3124d06e62b8858f1cca162c2af89490a2e06e40438960839b00dc6b885710b1e241c376885d0399068601b8d71042e06842c881db8dda19bc24c851703b5085e0d082170582164437586690ae2162c279829508ba13a451485170f7e168443d4217806e35c40eec1dd0132076c28a887883bb252c0edc4a50525068601b8d71034211042b8858d120e073437641a1806e35c416081a10ae2162c2c686ed04e2241c27981cd0a2e0a5423584e911fe01bc48141cd8abe14942318900810f0b0404341a18342244c2b88515094a28a20d0cd71006d01b628a806d1695047e2b8855f023d04ae4b1845f12d9047e08f84fd0521031e52580c68133145c231829280db103459140678ae2163c37686d70dd6129426982710912127c3f740518396019a01bc25f006e1df4028843500da00dc425406d80a200dc21b847500da0264423406d80a211d401b843700da26ac19381b7109e02d65a5856d10a501b647188bd0a2a0d8c35a8be911c900de09580b500da15c402881a10b1e1bb4375866f1a4e00dc0e689fb0ee2193c3bd85750a4213ac3bc41cd80a201b405a812b034200dc2b8858f0dda19bc36281cd03b61464149840d051a13520edc7770c9e0f0c3bd41cd816a04ac3c240378ae2163c376866f0b1627ec01b41a182561e64327879f00da1ecc376866f094104ae1258051086a215c05ac0b5034201b42b8858b0abe1e242c78e65092e0d0419d812b0f0e20e40dc8782816b068403681cd0ae2163c376866f016907360d0806d0ede1e6c5dc876a8343014410b81a100a210dc0368571039a11b404c8854839b20240ed851908ba2c8a0d0c571039a163c3758d270dda1b140288437034226ac0db8327051a21b445083630aea148444e41cd90b215c42c786ed0d8a26ac193828d10b506860ee845d08e6253c149406d8ae20144036858f0dd6349c12d81a10f1211c43c281cd08f61e4c2ba852109de1e320d0c5710b161e240d084d90f15096e036824b80a2085e2b8858f0dd619a413882c5050604bc32441dd8ae2163c37686c507ea0ecc193828d112501b62c582a503ba1e6432782e300da2cec59e843e83bb014421a885700a210dc2c58475042e076c23a82c103ba) (ReplayFast.packedGroup 6 0x169c01a8299020202bc15f826508de034c0a88a59072a19d201ac0af057e032401a8a9303c100d66f182fe804b00f40a1401f828612940b087f0803b12943f88143003e058400e401f828612943f88117027a01c4006812a803b12943f8814308ba00d46a985d5003a15142a080250496078400f4035828612943f88117027a00d44be800d130d00d609e8143006a00344c1859d094a1fc4030813d028600344738e510292054a030c4ab0ce219cc30d85e900c22bea0a9c4a50fe2050c15f846e806b129401a87f08287129409e88990fe200d4057859d028602ac0d5891b0ada1ecc37686c50dae068c48b839d0e3e1c0c19382fb1229050e3f881ab0237226c16087b305921bb437b866f0c1611bc178824f0292104c5394035822e224a008c11b002200d209fc153080a100209ec5650bae04f409f845d06de166c03c413f859e121a09ec2c10fe104ee22e859d04460ea208fc40f0879045e27881ba822300ec2d2410588a60d2207ac5970bb6020c0628d91023d030e2c580c281970afc2b385970baa34da061c0c3170501d629085150285011e27882e6807b177c03a4021804200cc2c38b1708ea1ad420b8023097e045c277834f062a0c42019c00d006d008e01085690046166c1fb837314960d1401b803302f20e641b240338046292c0108373006e0fdc1a28459071a054c07a40238046032c112402387ea0d140108475097e2954035803d0ad20dd40e980231ab2139a011c04714b236c40de81048043008438181110066008c1f44111896a19e423a856907ea025e2df8096804316a42cc856907ea008439d8117022216a412384b50cf21c0c01a831d14b5008627784bf00d615a42cc84b507ea11d41c9849b0042161413c855c826f06f42798007833a120435381bd0406001a08ec42307a5044e1e583af0c8d043e129825a811f066411a808e82030b041b540f584ee2ac206bc7d308be1f5206ac81f0ed902b619f80ad0e3d032615f82d50601030e5b7811c81572de448340978b3204f2044c0ab035901ae00680370b3201ac25f8097015e0b041aa80891d79025e00c85311a7901ae07284bf001a025c171858b054606f424e806b190d025e2e88533051e2754101408988ee02b453b40799666220a01ec0f508910096249815a801b009400681630b161b046b882bf007a1cf42ef80c30886020406b403d822e2eb2012c00d0ad2058c15f84770419007e539819106a9003600685d502c60afc2c5803d060e0a9c00f82db05b201e425b80c9014e0ba4087802480f3175425b82fc809f124c545403d801a007c13583c90191007e00685d502c611dc15f801e804b07444c9401f805e115a006c163001a02bc23b855304ce08043a98a72801b058c006801b8bbe34e2006c01b02c6177c69d804f030e009415f847701aa162c1d6803d0112003404b84bf09de007c03c89e0803f0afc23b85df005e025c00f404f857e058c23b85df007a006c06a858b075a34ec044800d012e05ac0278477005e12fc277801f09fe01e6019899106a20f0200fc01f09cd00be2a48a8c8037058c2c583ad08ee00f42ef8d3b0112003425f8a370186006c4de853280370afc04b85df08ee05ac11c84ef0c5a006c549801f005e13fc019835100f100be0178b1e803f3564335801e805f152402383df09cd003615f82a706020c1c6d18101137a39140c3818315fa206409f8ba3032600bc2d981b7154e2c3c5a88a7f149e26dc5a28aef046a038c0064089832a00f425f80890a3a0a0a044c4bf11e627fc044409782262eb2028c789086a220a01ec163032a162c2ef8d39030206d40b5869b0cf2030c25f81bd08ee0afc04b85411a760bb41808137054e05b40c2812502ce04ec01e842b16fe0d5c27787c1109a014444a41378bbe34e433c8137047106060b185df1a7611dc15f80970a8210a201ecadf16062aec4e7803d030106d60c3824905d506560728162832306741454163948612fc0de808682c3177c15e84c10a862b9a0aec32f03f9050e4da83ef0d8504f625a81788213102412f41058972058a07bc569045d03d61fc82e4818303ac07b4027861a009a043c08709c2021c060826700fd030607a8087020a042409e8a370b1603041538d7104be1fc443e82170f8104f6025858b010e03d40828109146e207406082a71ae221f40e64109810e17543324105810e2904234807e81eb193c04340cf83a200c2043ca43010d031e0ed8b22810f08443e082111136012c1088087112615a42b680c7166a097c15f8475012d031e10887f0810f084444d804b0422129404384a5105e0a4443c40978bbe0852043c08717a9022624e89b51129021e28e851b0fd901f603e80f480eb0afc167406788c610c4195404b89d213cc0a18087083a165c03381c70b16174402585d915da086c03a841b0aae1564258809705820b4c055815d02c2042401a40758b2e17442ec808900ea165c2e885d904360b04103858304f612fc0eb8089020a0aac5e288b9191632bc01e828b032a33040da83c5032102262cb85d10bb2086c57682c10b06159c16980ab0bb60584372813d050a2a52025c0670096022420d81d9018e07740ef4089810e0224025c04b07f6106a025c04b083a021c2e8856706ce35742e885830b2e2fdc0ff855b019e1b92025c41d0286021c2c18379073e))) (q (q (ReplayFast.packedGroup 6 0x962017c381085900b66318c2502e232b400d84270c7a38341448beb02ae065c6244009801200b45c18cae803f017408181450231002600d8cad195e002400f81150f41007e000837706fa329c5da805d010500261b48caf195a101c00d800107ea007c65482a110560ca45da80090b7210e2012c6771849007e1bf882a803b0384368809e80070eec12e40018002007c5f54001800632c46318175195a0f3c00e80db011600941f3869f0d3a1a8c70685b7031e063404f81250002010c01c814b18f62ed40548ca104a2028a012ccad0776329c0128cad018a0eb41da8a971955009621d8c63195a000c65883cf01b605d4612847d0b96190c0c6812f195d007e6568c6301e23284077801d01b630940968237004a190a001ccad0006329c00d801f176a19642fe86030bea16dc6578c25005e32940be863318c5007e00d8003194e036c0778beb18c63094023860f0b6e08da00dcc63007a32ba001ccad003e32bc001801b176a04c401a401b8036153c2ad801d195a02f40798053194210ac18a838103c6073c6c884d10b6a0234659403580062ed46128cad005e18c42e4865c805f318c0b8801b003a036c0cf862b0cee09ec0028c4904760bb4017400398c6329401a8bb501e603446578035176a03cc65082ef046205cc0018beb003a00f404581a10e9e01f438d403582e6000c5f5801d007232bc008c1230c0616dc3194003803a32b406d80ef01e22ed46508c6305de05cc657802f00060042017c1391d4e048a00dccad0036007e1e88cb2803732bc0178bb518c604e465685a5196600140018caf005e2ed400d8beb18c604e40788ca10466062c612401180c602fc008401b98c600bc5da8039195e006c00e8cad024604e42ff86031c1a16dc0ea8c49009e329c01a83ad076a007a027c02f176a32bc01c801d024617fc7068047851232b2017c0ef17d632b40178ca7077632bc631801d01b60a2430786130b6e17241f380b9084e00f60978c24805f00bc654801b018a2bbc578831507020472017c0ef17d6318c657801b195a00bc653803d075a0ed465583170996041421d8c4902de011c0a780fd1849011e31c85c900bd00f665683cd18c632bc00e84190d421a7c7008e0d0d1e03bc5f5803581b6027a017cc6301de2fac65683bb01f21062015cc49003f1434655401b9962006c654801f17d632cc6318069003a32b401586450d421a7401786b90a5211fa017c01d1c020272015cc63011632b400e80c0803f006c654801f196100962e480ed1965007e65683cf003a036c1f68c6300d232b41e7801d0d421a747008025020e052a00dc01b003e2fac012c0f10049007e658801b003e2ed40798025804a328200fc01f195602dc65683cf003a036c01585fd0c0e1ae42e481328057318c01c801d0055007e65683cf003a007c3508e11004a328407880f317d6318c5da80390057048c6574025846632ca00fc01d195a036c1f383b517d603c40598ca0803732b465883cf00362fac077801f176a318c656801d01b6009409c8cae804b018c350869d1c22052c0018076803f007465680db07d9006e6318cb102ea006c0328c24803b32b4657837d176a03cc6508cb304660f4463180ef17d6022c06d8c2500ca04bc0b88688803732b41e7808b01b62c341d583ad076a10ec69f8caa80231a7432e400f801e009400e802b03da15f4129801109e2007a008c00f04f6006c00880370fc1007e007801d005627ec338861b0b3a224c255801f098500ae12f8011894a01e413e84a5001e00ac0178011008e25f2017c02b001e006c00e80ab0256035c12983350af900ae03c800f094a006c00e839d0e06004448d8981033619c430d86c90fc500461ce82d104c20e4423c81eb1ae639d42de400f909a00ac03c802f05ce00d4007803d009d003e01782e708ba0254252801d040e02141ce813f0e0613dc056821f0386004405381fb001d013e00d801d130a260c08f8916807b006c00e803d123602644be403d8036007401e804f0ada1ecc59a86f71226182c21e404f80360c6a01ec01d009e07b401e404f803600742b687b3166a1bdc3748912807b006c00e859d123225ec0d8810e806b129400e843b00361f8c3f087cf05921ecc179870b0e321bb437b847907ba05d4337860b0e5e1cac1308e990fbe09540f6820f0c6e2ef407f814e805f13b4278801f005e1f6c3ee87e30ae6129400d87cf059216744da807507fa1b0c3ef85fb119900be00d88591136007421e8895112619fc364402b850e01e2012c859003712940128079057e0074103801b0056177c16781bd003e2b2c14c805115bd007e00e82070939006e2ef8025001a007c00d8079003a162c2cd82bf005e238c4be842512f2069470f84ef0dd607cc3f2402f8ace34da00fc01b00f2007401280cb003e138451b800d11c625e42b8827103da2b1c2ea804f035219bc54582bb092a0524126401f8baa0e7469c8312803700ac03c82bf08ba177c0178d3b014a006c01a889b05ae007a01ac45d00f20294012801d001a238c0fa897d04e2163c170801f0dda25e4161866f0649006e2ef8d3b00f2006c0128ae70f661bb437586d71a4e097c09d8894805701e42cd845d06b5009644c84a500f2166c015401f86f2092c11c401d80f200740a184e1003e00740a184a50fe202bc22e8095004a) (ReplayFast.packedGroup 6 0x462c5804b09e60d0c5c1400d893a2cb2005c89909c2226c3d986ed1126002c2c3800d037a2f540438023001d00362ef88990b3213bc435800d1116058410e887711062e0c1ae400d8d5205742ec88828017147428d85150fe221dc12f85df09c213bc15e8161113621ac07b888b0f66220c2fc815c8013173c140400591c2012a001c78901ca0024001879109da1e342788783000a11b4158400380061e2c00d8788801313d43c8800309e61e2a002c78b00061e4427a87810f0a118c1a340038b1600142c5801100061e4c00484e1001900262c5801100061e4c3b6851d097e002c0048015018d0046009801103a21e4a009c0110f26002c3c1806f0a3600c43318b228023290c3bf82c90e1611e43c48263002e146c3c1400980de1e241598485157a001600287930c9e1e22002c791000a1e342b6801309de1e041978010800b097c3c880090efe00143c9801f8a42185a002c56f0026001400587830662111c3c240098f2200cc00484e10f2500263c88b250dda1b5c12f84ab0a2a15bc69781af00061484113850880071e442b6876d00121e4400f877f0f661bb4362876d004a000c3c640258eda12fc00687b30dda082425a8587004a1e0c03784630f0a070404340258b3200942b482430f1100963c2845f15ce1e1a00fc2ed0f221db428e877f002e1e2200ec52103720cdc2ba401b89e2016a00bcbd50bba11740a3401581aa1e2a009cb4b04bd004601087848003072c000400b82161e22004c25f166a1da2002c58f0dda1b5c12f84ab0a2a1db4184825f1696163c376876d041211741938387076e0f043c140038d921da2000cc63003600040ba8cad01d6063431f8009195a03ac0018beb0022329c009800b002a32ac0028c09062a00b42038c25024e00ec0364013800232b4075801519560f540ba801b07d62edc0c64009995a32a40048371195d002600a8cab061e380400440118016000c5f58cad002a32ac00d802500d9002e0008cad01d6005465583d5000a30241b4800b194e012418683af07ce1a843428319195d002e0088ca906d200040ba800518120e04657800b176900461b48001195a05d400a8cab00360c3c22580a10d21002e01d801080030054655800107ae32ca000ccb30002000c5f54001995e000401a8039176900060008ca5047e05cc6578015195602440028c0900162ed4031803b01c6364c091400b8016329c0008ca5047e00140098ca900d232b40b980151956024400d868c80270e040e4400b8002329411f8173195e00546558091000a302400d8411003a2ed4009800b002e2fac00f8027075e32b2013c01519560c340028c090092006c199868703de043200bc3b9002d004e00a8cab012232bc0008ca502e608fc00e8bb5000a3024009801f17d6037c1dc82f51d65007e1b485da802732bc0008ca5002603ac6564013802a32ac0488173047e00745da830d000a3024208804900363814759874d0c2a1a14704863b06660eb41dc8beb009a01ec103814d0d1632840098a110242326a00ec06306f6038c6c9801e800332bc0028c09003632b40008111176900060018beb195e32b40758cb1002a32ac0028c09007200046548027194e0ebc00e802a804f0e14013402b875e0c82013c0030055000600080931966061c00a8cab07c600bc06c83890456091464d8ca101da1a9401385bb194e14ac18a83810d7900e60028369039100be00a8001030e0e24537402b8bb62faa00ac02b194e318c0028c09195e005462480fb02de04d4656402b800600e45f54015995a32bc0018beb002a32c41f084531536329c0028c090822012461284c918c5007634286a1083100566568caf0036318c0ba80eb031a190c2e48015194e00bc322401581d6006c0ba818d0c8617241bb8644800732b407080051812010400d8caf003a329c1bb84110512000c306801513bd007600e802f195a00140008c6300562ed402983810282020200eccaf195a0014604804119520dc41e6801d076a32ac18b8c63079a0014604804106e200741da8cab075a038400d805f0d4616dc0c681d502ea31240828cb08073001458b8005007201641df831709e60d4a01ccb17131d00be1b48001089e00ba01ac37d195900b61d683b5069a01645f540258cb22b4c089401f807e048a002caf115de001400f8beb00020154012801f17d600140af8aef15e20862012c43f0161007e0168ca7003e2ed46318cad004a00ae06e801b07b200ac3018165196100be6568bb5004b0df4657401f98c632b4002802d194e00bc0008caf013611c400d84a70b5605a400f8ca906e20f346128171046e009431d401f80ba0e0400f8115010100b6016802f81be318a016ccaf184a011400d802f0d22183c016809f19520eb41dc8cab1a7e10ec01a8c4902ee06ca01acb131a7e0014577815908a100be00d85b7046e318a016c30b06da00261ac83db196500160168ca7195e32b400483690036318c0028381195230941e68171004a1a7402f40259bc217d41ac80151c5100165da8cad18c60014658802d194e00241b4801b00562fac0ab8c4902de109c31f8df5004900ae075801b00720f642ff86031c1a16dc04f89f503aa0eb40154005984a32b4657800906d2006c0bf802f176a00d42fa8e2918c60014110402f88f200b4653802f001100d61b480e7079e)) (q (ReplayFast.packedGroup 5 0x14a420a8e990a4a05d412780e9058e18dc00381eb177a0ae41398128800f000c0fc802900ad0016000889b09ea21ac2788893000a097c290800704da283438786c506460a3443b83271601001e435800f016a220a002c4f1112612a400284f510d6175c00185650b32001c441832f058208f421083a71a7a0bdc43b86ab0bca0cb2003c5990bae1764001400590b22134000889b0f82007412f8599000e13d443584f11126003c2eb80030aca34f4002400790b2000444d884d059a13d42eb800305821764171808901ea07c2002c34710ed000600085790ba2000c3a384fb157a061c25b83830a65000644c855f0ade001c00788830b1e1bb4362866f000a21dc16588930002002412f85170a4900262c185670ba2165c257802909f6236c22a81eb058606fc15a826f0ab9000644c84d1006e069c0004005913215bc2c786ed0d8a174400185970e8e045c1608d3d08ee02bc4498019045212a403581af0009001e2238002800b160c2628afb064e097c27d807f07820b7c1cb8382800700240038313000a22642788893001622543f887c10d921b342f781bd093a13d443580090ab212f40068011053e093c001807303ce07140e5884d05362cbc06684810bb60052006c007000a22642788893001622543f887c10d921b342f9851d093a002442c8253042607ac1c84007800a22642788893001622543f887c10d921b342f781bd093a13d4435899b001a21640038253109a07940f4840300e60a743c4400d8016001444c84f509e21f044358893112a1fc400b800d0ca5005e0058005113213d44cd84f1037a12743e088950396213414d8402802b082c5f34011800a22642788893001622543f887c10d921b342f7849d09ea21ac0f4800d80e60a7c3c4400980122254005c00509da2262004c005113213c412f80091125001e3f887c104a6001a004c7f103da12fc00288990f821274364834b04ae1b0c42c85210cd2226c00484e11099001e25f87f10f82127422286c8800321343e082a30001001600588950ade1fc4002851d0a3e1464449887704be00a41af84af026e222c470841b0022220c19386f4800b002c44a800d002e003c00a84af000a13cc0038028802b005c22e80150b2e002c44a856f0fe2163c37b860b06b6216401b8a950586154200bc00b03bd00563f8858b002a002c44a82e7001b003444940158a3a0b9c449400b89d2224c005884d0ae21fc428e8b230042003a005c4e911261fc43e0849d001614742708a6b10b20b0c129810f01760422005c4e9093a1f043f888930a3a162c44d856d0f662cd4376825f0c3216a400581eb17562162009cb8302f5) (ReplayFast.packedGroup 4 0x1f880011486000a000c001112a000c3a38005000e16a40fb86ef00fe09a40aa40078002225400384ed1132000c08d8858800f000444a800d0006000444a8005000e033c44d88770b5207ac2b0851b001221342de85f70b2a2d8c16083a700422262004c8770a36000444a8005019e226c0048b6309da10ba004c001112a1d1c00280070ad21c0c23383f70742025a003c87700022254007888309d2224c28d833109da13bc0098898800b097c002886b000e226400488770a2e002c03388828017000444a800b001b13a4449400b800e22640008021112900260038899000a097c000889510d6000c08b80c31126008400784b31105001e00084ed1129001600084ef1129000626888590006081c3a08001113615cc0028899114a1bb437586f70cde349c334860b000e213401b85750dce13e429384151d323494156817501d2023a003c0030012001c12f85150a2e224c08b8876800f134400280011132229437b860b0dd6349c376866f113615cc42c826d0e3235f40c482f10a4e14a412780e9000e226c42c81eb144e2ef4137874502ea1d04344812505562202004c4d1000a000444c88a50dee182c3758d270dda19bc2af889b10b21d043a2801f04be09b438c8d7d0a4e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26155 : (runProg 6 (evenMask 217) (s26155,get4 s26155 0) p26155).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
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
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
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
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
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
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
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
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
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
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h26 h28 h29 h30 h48 h64 h75 h78 h80 h84 h90 h93 h104 h107 h108 h116 h118 h119 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u57 (R u29 Z3131 29) 57) 62)
  have good : Claims4 f s26155 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5221,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1073 u93 93),(R Z6082 u104 104),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z7072 u28 28) u80 80),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3353⟩,⟨⟨Z189,(R (R Z5372 u26 26) u90 90),Z189,Z189⟩,⟨(R Z1363 u28 28),(R Z6256 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2427 u43 43),(R Z7508 u108 108),(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3619⟩,⟨⟨(R u1 Z405 1),(R Z5601 u48 48),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1655 u80 80),(R Z6432 u104 104),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2731,(R (R Z7760 u28 28) u104 104),Z2731,Z2731⟩,Z3875⟩,⟨⟨(R u7 Z725 7),(R Z5846 u48 48),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1848,(R Z6638 u108 108),Z1848,Z1848⟩,(R u121 (R u107 Z3056 107) 121),(R (R Z4787 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z22 65),Z5266,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1119,Z6124,Z1119,Z1119⟩,⟨Z2187,(R (R Z7195 u75 75) u80 80),Z2187,Z2187⟩,Z3412⟩,⟨⟨Z270,(R (R Z5407 u26 26) u90 90),Z270,Z270⟩,⟨(R (R Z1441 u84 84) u90 90),(R Z6302 u80 80),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z7578 u28 28),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,Z3691⟩,⟨⟨(R Z518 u43 43),Z5646,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1703 65),(R Z6478 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2836,(R (R Z7850 u108 108) u119 119),Z2836,Z2836⟩,Z4042⟩,⟨⟨(R u65 Z847 65),Z5966,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1914,Z6724,Z1914,Z1914⟩,(R u126 Z3195 126),(R Z4842 u48 48)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5309,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1158 71),(R (R Z6176 u75 75) u80 80),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2304,(R (R Z7274 u75 75) u108 108),Z2304,Z2304⟩,Z3472⟩,⟨⟨(R u71 Z320 71),Z5450,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z6348 u80 80) u119 119),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R Z2581 u52 52),(R (R Z7648 u28 28) u108 108),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3763⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R Z5692 u48 48),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨Z1752,(R Z6542 u28 28),Z1752,Z1752⟩,(R u121 Z2949 121),(R (R (R Z4285 u26 26) u48 48) u90 90)⟩,⟨⟨(R Z915 u90 90),Z6000,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z6839 u28 28),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R (R Z3233 u61 61) u64 64),(R (R (R (R Z5081 u26 26) u48 48) u84 84) u90 90)⟩⟩,⟨⟨⟨Z88,(R (R Z5350 u26 26) u90 90),Z88,Z88⟩,⟨(R u120 Z1212 120),(R (R Z6214 u75 75) u104 104),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u62 Z2356 62),(R Z7404 u80 80),(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3534⟩,⟨⟨(R u7 Z338 7),Z5487,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1600 u93 93),Z6390,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 Z2643 116),(R Z7734 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3833⟩,⟨⟨(R u78 Z696 78),(R Z5761 u48 48),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u107 Z1796 107),(R Z6586 u108 108),(R u107 Z1796 107),(R u107 Z1796 107)⟩,(R u62 (R u57 Z2970 57) 62),Z4540⟩,⟨⟨Z976,Z6040,Z976,Z976⟩,⟨(R u71 Z2018 71),(R (R Z6880 u108 108) u119 119),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3306 126),(R (R Z5176 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5240 u48 48),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1077,Z6092,Z1077,Z1077⟩,⟨Z2140,(R Z7097 u28 28),Z2140,Z2140⟩,Z3372⟩,⟨⟨Z194,(R (R Z5381 u26 26) u90 90),Z194,Z194⟩,⟨Z1374,Z6264,Z1374,Z1374⟩,⟨(R u107 Z2433 107),(R Z7524 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3641⟩,⟨⟨(R Z436 u75 75),Z5613,(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1659,(R Z6446 u119 119),Z1659,Z1659⟩,⟨(R Z2741 u61 61),(R (R Z7767 u28 28) u119 119),(R Z2741 u61 61),(R Z2741 u61 61)⟩,Z3879⟩,⟨⟨(R (R Z754 u75 75) u80 80),Z5871,(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1879,(R Z6656 u104 104),Z1879,Z1879⟩,(R u121 (R u107 Z3060 107) 121),(R (R (R Z4792 u26 26) u48 48) u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5285 u48 48),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1128 u118 118),Z6136,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z7231 u75 75),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,Z3422⟩,⟨⟨Z289,(R (R Z5414 u26 26) u90 90),Z289,Z289⟩,⟨(R Z1445 u84 84),(R (R Z6312 u28 28) u80 80),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u57 Z2509 57),(R Z7590 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩,⟨⟨Z548,(R Z5665 u48 48),Z548,Z548⟩,⟨Z1713,(R Z6492 u119 119),Z1713,Z1713⟩,Z2843,(R Z4142 u84 84)⟩,⟨⟨(R u65 Z854 65),Z5974,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1922,(R Z6757 u75 75),Z1922,Z1922⟩,(R u126 Z3202 126),Z4864⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5316 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1169 71),(R Z6186 u75 75),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2316 u61 61),(R Z7322 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3498⟩,⟨⟨(R u71 Z325 71),(R Z5457 u48 48),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u29 Z1557 29),Z6360,(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u116 Z2589 116),(R Z7656 u108 108),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3780⟩,⟨⟨Z599,(R Z5710 u48 48),Z599,Z599⟩,⟨Z1758,(R (R Z6550 u28 28) u104 104),Z1758,Z1758⟩,(R u121 Z2954 121),(R (R Z4298 u26 26) u90 90)⟩,⟨⟨Z922,Z6008,Z922,Z922⟩,⟨Z1977,(R (R Z6847 u28 28) u119 119),Z1977,Z1977⟩,(R Z3259 u119 119),(R Z5089 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5355 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1224 120),(R Z6224 u75 75),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u126 Z2382 126),(R (R Z7430 u80 80) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3572⟩,⟨⟨(R u7 Z342 7),(R Z5493 u48 48),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1604,Z6402,Z1604,Z1604⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7738 u28 28),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3854⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z5785,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1818,Z6602,Z1818,Z1818⟩,(R u126 (R u121 Z2997 121) 126),(R (R (R Z4752 u26 26) u84 84) u90 90)⟩,⟨⟨(R (R Z996 u28 28) u52 52),Z6048,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z2053 u56 56),Z6952,(R Z2053 u56 56),(R Z2053 u56 56)⟩,Z3321,(R (R Z5195 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z5246,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1089,(R Z6104 u75 75),Z1089,Z1089⟩,⟨Z2151,(R Z7147 u104 104),Z2151,Z2151⟩,Z3378⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5396 u26 26) u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1390 u75 75),(R Z6278 u108 108),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u107 Z2440 107),Z7532,(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3647⟩,⟨⟨(R u78 Z473 78),Z5631,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R u1 Z1677 1),(R Z6456 u28 28),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2769 u118 118) u119 119),(R Z7798 u104 104),(R (R Z2769 u118 118) u119 119),(R (R Z2769 u118 118) u119 119)⟩,Z3883⟩,⟨⟨(R Z783 u48 48),Z5942,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1895,(R (R Z6674 u104 104) u108 108),Z1895,Z1895⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4797 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5293 u48 48),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1137 7),(R Z6150 u104 104),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2256,(R (R Z7251 u28 28) u75 75),Z2256,Z2256⟩,Z3430⟩,⟨⟨Z296,Z5433,Z296,Z296⟩,⟨(R u29 Z1461 29),(R Z6322 u80 80),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u121 Z2541 121),(R Z7594 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3733⟩,⟨⟨Z555,Z5670,Z555,Z555⟩,⟨Z1729,Z6512,Z1729,Z1729⟩,(R u120 (R u116 Z2922 116) 120),(R Z4171 u84 84)⟩,⟨⟨Z877,Z5982,Z877,Z877⟩,⟨Z1926,(R (R Z6789 u80 80) u108 108),Z1926,Z1926⟩,(R u126 Z3209 126),(R (R Z5066 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5323 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1184,(R (R Z6196 u28 28) u75 75),Z1184,Z1184⟩,⟨Z2332,(R (R Z7358 u28 28) u108 108),Z2332,Z2332⟩,Z3505⟩,⟨⟨(R u71 Z329 71),Z5463,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u29 Z1566 29),Z6370,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨Z2613,(R Z7694 u28 28),Z2613,Z2613⟩,Z3787⟩,⟨⟨(R u78 Z629 78),(R Z5734 u48 48),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1762,(R Z6558 u28 28),Z1762,Z1762⟩,(R u121 Z2958 121),Z4422⟩,⟨⟨Z943,(R Z6016 u108 108),Z943,Z943⟩,⟨(R u7 Z1987 7),(R Z6858 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u120 Z3292 120) 126),(R Z5134 u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5359 u26 26) u90 90),Z141,Z141⟩,⟨(R u57 (R u29 Z1248 29) 57),Z6238,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R (R (R Z7449 u28 28) u80 80) u108 108),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3593⟩,⟨⟨(R u71 Z363 71),Z5501,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6412 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z7745 u28 28),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3861⟩,⟨⟨(R u7 Z710 7),(R Z5821 u48 48),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1823,(R Z6610 u104 104),Z1823,Z1823⟩,(R u57 Z3022 57),Z4772⟩,⟨⟨(R u29 Z1041 29),Z6056,(R u29 Z1041 29),(R u29 Z1041 29)⟩,⟨Z2083,Z6985,Z2083,Z2083⟩,Z3326,(R (R (R Z5201 u26 26) u48 48) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5257,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1108,Z6114,Z1108,Z1108⟩,⟨Z2180,(R Z7179 u75 75),Z2180,Z2180⟩,Z3385⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5401 u26 26) u48 48) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1426,(R Z6294 u80 80),Z1426,Z1426⟩,⟨(R u107 Z2446 107),(R (R Z7563 u108 108) u119 119),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3666⟩,⟨⟨(R Z490 u90 90),(R Z5636 u48 48),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u65 Z1694 65),Z6468,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2781 62),(R (R Z7823 u104 104) u108 108),(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z3947 u48 48)⟩,⟨⟨(R u1 Z823 1),Z5958,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,(R Z6690 u108 108),Z1902,Z1902⟩,(R u126 (R u121 Z3155 121) 126),(R Z4831 u48 48)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5299,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1145 7),(R Z6166 u119 119),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2264 u43 43) u48 48),(R (R Z7261 u75 75) u108 108),(R (R Z2264 u43 43) u48 48),(R (R Z2264 u43 43) u48 48)⟩,Z3449⟩,⟨⟨(R u7 Z315 7),Z5439,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R Z6332 u80 80) u104 104),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨(R u121 Z2548 121),(R Z7627 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3750⟩,⟨⟨Z564,(R Z5687 u48 48),Z564,Z564⟩,⟨Z1746,(R Z6532 u119 119),Z1746,Z1746⟩,(R u57 Z2941 57),(R Z4226 u48 48)⟩,⟨⟨Z909,(R Z5992 u28 28),Z909,Z909⟩,⟨Z1931,(R Z6814 u108 108),Z1931,Z1931⟩,Z3229,(R (R (R Z5073 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5345 u26 26) u48 48) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1205 u56 56),(R Z6204 u75 75),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2345,Z7367,Z2345,Z2345⟩,Z3519⟩,⟨⟨(R u71 Z333 71),Z5472,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1588,Z6378,Z1588,Z1588⟩,⟨(R Z2634 u52 52),(R Z7713 u104 104),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3806⟩,⟨⟨(R u78 Z684 78),Z5746,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R Z1787 u43 43),Z6572,(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R u121 Z2962 121),Z4506⟩,⟨⟨(R Z967 u84 84),(R Z6028 u119 119),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1995 7),(R Z6865 u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u126 Z3302 126),(R Z5171 u84 84)⟩⟩,⟨⟨⟨Z164,(R (R Z5367 u26 26) u90 90),Z164,Z164⟩,⟨(R (R Z1282 u90 90) u93 93),Z6246,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2401,(R (R Z7469 u80 80) u104 104),Z2401,Z2401⟩,Z3613⟩,⟨⟨(R u1 Z389 1),(R Z5591 u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1643,Z6422,Z1643,Z1643⟩,⟨Z2719,(R Z7751 u28 28),Z2719,Z2719⟩,Z3866⟩,⟨⟨(R u7 Z719 7),(R Z5839 u48 48),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1831,(R Z6628 u119 119),Z1831,Z1831⟩,(R u121 Z3045 121),Z4779⟩,⟨⟨Z1056,Z6074,Z1056,Z1056⟩,⟨(R u121 Z2117 121),(R (R Z7033 u108 108) u119 119),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3337,(R (R Z5207 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z5236,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1074 u93 93),(R Z6084 u104 104),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨(R u121 Z2126 121),(R Z7075 u80 80),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3355⟩,⟨⟨(R Z190 u84 84),(R (R (R Z5375 u26 26) u48 48) u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1364 u28 28),Z6258,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2428 107),(R Z7512 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3620⟩,⟨⟨(R u65 Z418 65),Z5603,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1656 u80 80),(R Z6434 u108 108),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2735,(R (R (R Z7762 u28 28) u104 104) u119 119),Z2735,Z2735⟩,Z3876⟩,⟨⟨(R u71 Z745 71),(R Z5848 u48 48),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u116 Z1854 116),Z6644,(R u116 Z1854 116),(R u116 Z1854 116)⟩,(R u121 Z3057 121),(R (R Z4788 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z5267,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1124 u118 118),Z6128,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u107 Z2226 107),(R (R Z7205 u28 28) u75 75),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3413⟩,⟨⟨(R Z271 u14 14),(R (R Z5410 u26 26) u90 90),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z6304 u80 80),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2504 u80 80) u104 104),Z7581,(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,Z3692⟩,⟨⟨(R Z519 u43 43),Z5649,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1704 65),(R Z6480 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2837,(R Z4121 u84 84)⟩,⟨⟨(R u65 Z849 65),Z5968,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1919,Z6741,Z1919,Z1919⟩,(R u126 Z3198 126),Z4845⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5312,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1161 71),(R Z6180 u75 75),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2306,(R (R (R Z7283 u75 75) u104 104) u108 108),Z2306,Z2306⟩,Z3475⟩,⟨⟨(R u71 Z321 71),Z5453,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1553,Z6352,Z1553,Z1553⟩,⟨(R Z2582 u52 52),(R Z7649 u28 28),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3775⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z5693,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨Z1755,(R Z6544 u28 28),Z1755,Z1755⟩,(R u121 Z2951 121),(R (R (R Z4286 u26 26) u48 48) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6002,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6841 u28 28),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R (R Z3234 u61 61) u64 64),(R (R (R Z5084 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5351 u26 26) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u120 Z1217 120),(R (R Z6216 u75 75) u104 104),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u62 Z2365 62),(R (R Z7413 u28 28) u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3545⟩,⟨⟨(R u7 Z339 7),(R Z5488 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1601 u93 93),Z6392,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨(R u116 Z2647 116),(R Z7735 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3835⟩,⟨⟨(R (R u78 Z699 78) u80 80),(R Z5768 u48 48),(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u107 Z1799 107),(R Z6588 u108 108),(R u107 Z1799 107),(R u107 Z1799 107)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4624 u48 48)⟩,⟨⟨Z982,(R Z6042 u80 80),Z982,Z982⟩,⟨(R u71 Z2021 71),(R Z6910 u75 75),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3318,(R (R Z5177 u48 48) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5241,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1079,(R Z6098 u119 119),Z1079,Z1079⟩,⟨Z2141,(R Z7102 u104 104),Z2141,Z2141⟩,Z3373⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z5390 u26 26) u48 48) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1378,Z6268,Z1378,Z1378⟩,⟨(R u107 Z2434 107),(R (R Z7527 u28 28) u108 108),(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3642⟩,⟨⟨Z440,Z5615,Z440,Z440⟩,⟨(R u1 Z1663 1),(R Z6448 u119 119),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2744 u61 61),Z7769,(R Z2744 u61 61),(R Z2744 u61 61)⟩,Z3880⟩,⟨⟨(R Z779 u14 14),Z5874,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1885,(R Z6660 u108 108),Z1885,Z1885⟩,Z3071,(R (R Z4793 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5288,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1129,Z6138,Z1129,Z1129⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R Z7232 u75 75),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,Z3425⟩,⟨⟨(R u78 Z290 78),(R (R Z5417 u26 26) u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z6314 u80 80),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u57 Z2512 57),(R Z7591 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3712⟩,⟨⟨Z550,Z5666,Z550,Z550⟩,⟨Z1723,(R Z6496 u28 28),Z1723,Z1723⟩,(R Z2848 u56 56),(R (R Z4161 u48 48) u84 84)⟩,⟨⟨(R u65 Z856 65),Z5976,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1923,(R (R Z6759 u75 75) u104 104),Z1923,Z1923⟩,(R u126 Z3203 126),(R Z4887 u48 48)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5317 u26 26) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1172 71),(R Z6188 u75 75),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2318 u61 61),(R Z7339 u108 108),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3500⟩,⟨⟨(R u71 Z326 71),Z5458,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1558,(R Z6362 u28 28),Z1558,Z1558⟩,⟨(R u116 Z2590 116),(R Z7668 u104 104),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3782⟩,⟨⟨(R u29 Z615 29),Z5711,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1759,(R (R Z6552 u28 28) u104 104),Z1759,Z1759⟩,(R u121 Z2955 121),(R (R Z4300 u26 26) u90 90)⟩,⟨⟨Z926,(R Z6010 u104 104),Z926,Z926⟩,⟨(R u7 Z1981 7),Z6849,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3260,(R Z5098 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5356 u26 26) u48 48) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u120 Z1228 120),(R (R Z6232 u75 75) u119 119),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z7437 u80 80),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3574⟩,⟨⟨(R u7 Z343 7),Z5494,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1605 u93 93),Z6404,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u116 Z2695 116),(R (R Z7740 u28 28) u119 119),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3858⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z5788,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1819,Z6604,Z1819,Z1819⟩,Z3018,(R Z4755 u84 84)⟩,⟨⟨Z1023,Z6050,Z1023,Z1023⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6961 u28 28),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,Z3322,(R (R Z5196 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5248,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1098 u30 30),Z6108,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2157,(R Z7153 u104 104),Z2157,Z2157⟩,Z3380⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5397 u26 26) u48 48) u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1391 u75 75),(R Z6280 u108 108),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2441,(R Z7535 u108 108),Z2441,Z2441⟩,Z3649⟩,⟨⟨(R u78 Z477 78),(R Z5632 u48 48),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R u1 Z1678 1),Z6460,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2771 u119 119),(R Z7799 u108 108),(R Z2771 u119 119),(R Z2771 u119 119)⟩,Z3884⟩,⟨⟨Z811,(R Z5950 u119 119),Z811,Z811⟩,⟨Z1897,(R Z6680 u104 104),Z1897,Z1897⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z4798 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5294 u48 48),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1139 7),(R Z6152 u104 104),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2257,(R (R (R Z7253 u28 28) u75 75) u108 108),Z2257,Z2257⟩,Z3443⟩,⟨⟨(R u7 Z304 7),Z5435,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u29 Z1464 29),(R Z6324 u80 80),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u121 Z2542 121),(R (R Z7596 u28 28) u119 119),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3735⟩,⟨⟨Z557,(R Z5680 u48 48),Z557,Z557⟩,⟨Z1734,(R Z6516 u104 104),Z1734,Z1734⟩,(R u120 (R (R (R Z2928 u104 104) u118 118) u119 119) 120),Z4206⟩,⟨⟨(R Z885 u26 26),Z5984,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1927,(R Z6796 u28 28),Z1927,Z1927⟩,(R u126 (R Z3210 u118 118) 126),(R Z5068 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5326 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1193,(R Z6198 u75 75),Z1193,Z1193⟩,⟨Z2336,(R Z7359 u28 28),Z2336,Z2336⟩,Z3509⟩,⟨⟨(R u71 Z330 71),Z5465,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1578,Z6372,Z1578,Z1578⟩,⟨Z2626,(R (R Z7696 u28 28) u119 119),Z2626,Z2626⟩,Z3789⟩,⟨⟨(R u78 Z632 78),(R Z5736 u48 48),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1763,(R Z6560 u28 28),Z1763,Z1763⟩,(R u121 Z2959 121),Z4453⟩,⟨⟨Z958,Z6018,Z958,Z958⟩,⟨(R u7 Z1990 7),(R Z6859 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 Z3293 126),(R (R Z5150 u48 48) u84 84)⟩⟩,⟨⟨⟨Z161,(R (R Z5361 u26 26) u90 90),Z161,Z161⟩,⟨(R u57 (R u29 Z1254 29) 57),Z6240,(R u57 (R u29 Z1254 29) 57),(R u57 (R u29 Z1254 29) 57)⟩,⟨(R u126 Z2391 126),(R (R Z7450 u28 28) u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3594⟩,⟨⟨(R u71 Z366 71),Z5502,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6416,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R (R Z7747 u28 28) u119 119),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3862⟩,⟨⟨(R u7 Z713 7),(R Z5822 u48 48),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1825,(R Z6612 u104 104),Z1825,Z1825⟩,(R u57 Z3029 57),Z4774⟩,⟨⟨Z1046,(R Z6062 u28 28),Z1046,Z1046⟩,⟨(R u57 Z2089 57),(R Z6992 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3328,(R (R Z5202 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5261 u48 48),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1113,Z6116,Z1113,Z1113⟩,⟨(R Z2183 u108 108),(R Z7181 u75 75),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3386⟩,⟨⟨Z247,(R (R (R Z5402 u26 26) u48 48) u90 90),Z247,Z247⟩,⟨Z1427,(R Z6296 u80 80),Z1427,Z1427⟩,⟨Z2451,(R Z7568 u28 28),Z2451,Z2451⟩,Z3668⟩,⟨⟨Z514,(R Z5637 u48 48),Z514,Z514⟩,⟨(R u65 Z1695 65),Z6472,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 Z2789 62),(R Z7827 u108 108),(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3997⟩,⟨⟨(R u65 Z840 65),Z5960,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1903,(R Z6692 u108 108),Z1903,Z1903⟩,(R u126 (R u121 Z3156 121) 126),Z4832⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5305,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1146 7),(R Z6168 u119 119),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2295,(R Z7262 u75 75),Z2295,Z2295⟩,Z3469⟩,⟨⟨(R u7 Z317 7),Z5444,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R Z6334 u80 80) u108 108),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R u121 Z2550 121),(R (R Z7629 u108 108) u119 119),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3754⟩,⟨⟨Z586,(R Z5688 u48 48),Z586,Z586⟩,⟨Z1749,(R Z6534 u28 28),Z1749,Z1749⟩,(R u57 Z2945 57),Z4232⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5994,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1937,(R Z6825 u108 108),Z1937,Z1937⟩,Z3230,(R (R (R Z5075 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5346 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1206 u56 56),(R Z6206 u75 75),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2346,(R Z7378 u104 104),Z2346,Z2346⟩,Z3521⟩,⟨⟨Z334,Z5483,Z334,Z334⟩,⟨Z1589,Z6380,Z1589,Z1589⟩,⟨(R Z2635 u52 52),(R Z7727 u108 108),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3823⟩,⟨⟨(R u78 Z686 78),Z5748,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1788,Z6576,Z1788,Z1788⟩,(R u121 Z2963 121),Z4510⟩,⟨⟨(R Z968 u84 84),Z6030,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1996 7),(R Z6870 u108 108),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u126 Z3303 126),(R (R Z5172 u48 48) u84 84)⟩⟩,⟨⟨⟨Z166,(R (R Z5368 u26 26) u90 90),Z166,Z166⟩,⟨Z1341,Z6248,Z1341,Z1341⟩,⟨Z2417,(R Z7491 u28 28),Z2417,Z2417⟩,Z3614⟩,⟨⟨(R u1 Z392 1),Z5593,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1650,Z6424,Z1650,Z1650⟩,⟨Z2722,(R (R Z7753 u28 28) u119 119),Z2722,Z2722⟩,Z3868⟩,⟨⟨(R u7 Z720 7),(R Z5841 u48 48),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1833,Z6632,Z1833,Z1833⟩,(R u121 (R u107 Z3047 107) 121),Z4783⟩,⟨⟨Z1062,Z6076,Z1062,Z1062⟩,⟨(R u121 Z2119 121),(R (R Z7043 u28 28) u75 75),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3341,Z5211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5237,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1075 u93 93),(R Z6086 u108 108),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R u121 Z2128 121),(R (R Z7077 u80 80) u104 104),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3357⟩,⟨⟨(R Z191 u84 84),(R (R Z5378 u26 26) u90 90),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1368,Z6260,Z1368,Z1368⟩,⟨Z2430,Z7515,Z2430,Z2430⟩,Z3635⟩,⟨⟨(R u65 Z421 65),Z5609,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1657 u80 80),(R Z6436 u108 108),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2738,(R (R Z7763 u28 28) u108 108),Z2738,Z2738⟩,Z3877⟩,⟨⟨(R u71 Z746 71),(R Z5849 u48 48),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u116 Z1860 116),(R Z6652 u119 119),(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u121 (R u107 Z3058 107) 121),(R (R Z4789 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5270 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1126 u118 118),(R Z6130 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R u107 Z2236 107) u108 108),(R (R Z7217 u28 28) u75 75),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,Z3415⟩,⟨⟨(R u78 Z287 78),(R (R Z5411 u26 26) u90 90),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1443 u90 90),(R Z6308 u80 80),(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u108 108),(R Z7588 u28 28),(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108)⟩,Z3694⟩,⟨⟨Z546,Z5652,Z546,Z546⟩,⟨Z1706,Z6484,Z1706,Z1706⟩,Z2839,(R Z4123 u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5970 u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1920,(R Z6743 u104 104),Z1920,Z1920⟩,(R u126 Z3199 126),Z4847⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5314 u26 26) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1163 71),(R Z6182 u75 75),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2310,(R (R (R Z7289 u75 75) u108 108) u119 119),Z2310,Z2310⟩,Z3489⟩,⟨⟨(R u71 Z322 71),Z5454,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u29 Z1554 29),Z6354,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R Z2584 u52 52),(R (R Z7651 u28 28) u119 119),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3776⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),Z5694,(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨Z1756,(R Z6546 u28 28),Z1756,Z1756⟩,(R u121 Z2952 121),(R (R (R Z4287 u26 26) u48 48) u90 90)⟩,⟨⟨Z917,Z6004,Z917,Z917⟩,⟨(R Z1975 u118 118),(R (R Z6844 u28 28) u108 108),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R (R Z3235 u61 61) u64 64),(R (R (R Z5086 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5352 u26 26) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1222,(R (R Z6218 u75 75) u108 108),Z1222,Z1222⟩,⟨(R u126 Z2377 126),(R Z7416 u80 80),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3546⟩,⟨⟨(R u7 Z340 7),(R Z5489 u48 48),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1602 u93 93),(R Z6398 u119 119),(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨(R u116 Z2649 116),(R (R Z7736 u28 28) u104 104),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3837⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z5772 u48 48),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u107 Z1805 107),Z6592,(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u126 (R u121 Z2992 121) 126),Z4646⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z6044 u80 80),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z6939 u80 80),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,Z3319,(R Z5189 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z5242,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1082,(R Z6100 u119 119),Z1082,Z1082⟩,⟨Z2147,(R Z7114 u108 108),Z2147,Z2147⟩,Z3375⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5393 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1388 u75 75),Z6272,(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u107 Z2438 107),(R Z7528 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3644⟩,⟨⟨(R Z462 u14 14),Z5616,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u1 Z1666 1),Z6452,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2766 u118 118) u119 119),(R Z7777 u104 104),(R (R Z2766 u118 118) u119 119),(R (R Z2766 u118 118) u119 119)⟩,Z3881⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z5906,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1893,Z6664,Z1893,Z1893⟩,(R (R Z3092 u52 52) u64 64),(R (R Z4794 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5291,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1132 7),Z6144,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),(R Z7241 u75 75),(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,Z3427⟩,⟨⟨(R u78 Z291 78),Z5431,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u29 Z1458 29),(R Z6316 u80 80),(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R u57 Z2518 57),(R (R Z7592 u28 28) u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3713⟩,⟨⟨Z551,Z5667,Z551,Z551⟩,⟨Z1724,Z6500,Z1724,Z1724⟩,(R Z2849 u56 56),(R (R Z4162 u48 48) u84 84)⟩,⟨⟨Z859,Z5978,Z859,Z859⟩,⟨Z1924,(R (R Z6760 u75 75) u108 108),Z1924,Z1924⟩,(R u126 Z3205 126),(R Z4888 u48 48)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5320 u26 26) u48 48) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1177 u119 119),(R Z6192 u75 75),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R Z2320 u61 61),(R Z7343 u28 28),(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3501⟩,⟨⟨(R u71 Z327 71),Z5459,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1560,(R Z6364 u28 28),Z1560,Z1560⟩,⟨(R u116 Z2602 116),(R Z7688 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3783⟩,⟨⟨(R u29 Z618 29),(R Z5725 u48 48),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨Z1760,(R (R Z6554 u28 28) u108 108),Z1760,Z1760⟩,(R u121 Z2956 121),Z4319⟩,⟨⟨Z938,(R Z6012 u104 104),Z938,Z938⟩,⟨(R u7 Z1984 7),(R Z6852 u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R Z3261 u119 119),(R Z5101 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5357 u26 26) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1229 u84 84),(R Z6234 u80 80),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u126 Z2386 126),(R (R Z7444 u28 28) u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3589⟩,⟨⟨(R u7 Z344 7),Z5498,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1606,Z6408,Z1606,Z1606⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7741 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3859⟩,⟨⟨Z705,(R Z5817 u48 48),Z705,Z705⟩,⟨Z1820,Z6606,Z1820,Z1820⟩,(R u57 Z3019 57),(R (R Z4768 u26 26) u90 90)⟩,⟨⟨(R u29 Z1032 29),Z6052,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6964,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,Z3323,(R (R Z5197 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5251 u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1103,(R Z6110 u80 80),Z1103,Z1103⟩,⟨Z2159,(R Z7154 u108 108),Z2159,Z2159⟩,Z3382⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5398 u26 26) u48 48) u90 90),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1392 u75 75),Z6284,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2443,(R Z7547 u104 104),Z2443,Z2443⟩,Z3651⟩,⟨⟨(R u78 Z479 78),(R Z5633 u48 48),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u65 Z1689 65),Z6462,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2777 62),(R Z7802 u119 119),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3886⟩,⟨⟨(R u1 Z814 1),Z5954,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1899,(R (R Z6686 u104 104) u119 119),Z1899,Z1899⟩,(R Z3120 u108 108),Z4800⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5296 u48 48),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1141 7),(R Z6154 u108 108),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2258,(R (R Z7254 u28 28) u75 75),Z2258,Z2258⟩,Z3445⟩,⟨⟨(R u7 Z309 7),(R Z5436 u48 48),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R Z6328 u80 80),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨(R u121 Z2544 121),Z7605,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3737⟩,⟨⟨Z559,Z5681,Z559,Z559⟩,⟨Z1743,(R Z6520 u108 108),Z1743,Z1743⟩,(R u57 Z2939 57),Z4212⟩,⟨⟨Z887,Z5988,Z887,Z887⟩,⟨Z1928,(R Z6808 u28 28),Z1928,Z1928⟩,Z3211,(R Z5069 u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5340 u26 26) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1196,(R Z6200 u75 75),Z1196,Z1196⟩,⟨Z2342,(R (R Z7361 u28 28) u119 119),Z2342,Z2342⟩,Z3515⟩,⟨⟨(R u71 Z331 71),(R Z5466 u48 48),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1585,Z6374,Z1585,Z1585⟩,⟨Z2631,(R Z7701 u108 108),Z2631,Z2631⟩,Z3801⟩,⟨⟨(R Z651 u93 93),(R Z5737 u48 48),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1764,(R (R Z6566 u28 28) u119 119),Z1764,Z1764⟩,(R u121 Z2960 121),Z4467⟩,⟨⟨(R Z964 u84 84),Z6020,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1992 7),Z6863,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3294 126),(R (R Z5165 u48 48) u84 84)⟩⟩,⟨⟨⟨Z162,(R (R Z5362 u26 26) u90 90),Z162,Z162⟩,⟨(R u121 Z1276 121),Z6242,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 (R u78 Z2393 78) 126),(R Z7461 u80 80),(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3596⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z5505,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1633,Z6418,Z1633,Z1633⟩,⟨(R u120 (R u116 Z2709 116) 120),(R (R Z7749 u28 28) u104 104),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3863⟩,⟨⟨(R u7 Z714 7),Z5834,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1827,(R Z6614 u108 108),Z1827,Z1827⟩,(R u57 Z3031 57),(R Z4777 u48 48)⟩,⟨⟨Z1050,Z6068,Z1050,Z1050⟩,⟨(R u121 (R u107 Z2112 107) 121),(R (R Z6997 u28 28) u108 108),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3331,(R (R Z5204 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5262,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1114,Z6118,Z1114,Z1114⟩,⟨(R Z2185 u108 108),(R Z7185 u75 75),(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3388⟩,⟨⟨(R Z268 u14 14),(R (R Z5403 u26 26) u90 90),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1430,(R Z6298 u80 80),Z1430,Z1430⟩,⟨(R (R Z2501 u104 104) u108 108),Z7572,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3689⟩,⟨⟨(R Z515 u43 43),Z5639,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1698 65),(R Z6474 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 Z2790 62),(R Z7837 u108 108),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z4010⟩,⟨⟨(R u65 Z843 65),(R Z5962 u75 75),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1905,(R (R Z6700 u108 108) u119 119),Z1905,Z1905⟩,(R u62 Z3191 62),Z4834⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5306,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1148 7),(R Z6170 u75 75),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2297,(R Z7265 u75 75),Z2297,Z2297⟩,Z3470⟩,⟨⟨(R u71 Z318 71),(R Z5447 u48 48),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u126 Z1541 126),(R (R Z6336 u80 80) u108 108),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2551 121),(R Z7633 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3756⟩,⟨⟨(R (R Z593 u75 75) u80 80),(R Z5689 u48 48),(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨Z1750,(R Z6536 u28 28),Z1750,Z1750⟩,(R u57 Z2947 57),Z4240⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5996,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1955,(R Z6829 u28 28),Z1955,Z1955⟩,Z3231,(R (R (R Z5076 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5347 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1207 u56 56),(R Z6208 u75 75),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2348,(R (R Z7394 u108 108) u119 119),Z2348,Z2348⟩,Z3524⟩,⟨⟨(R u7 Z335 7),Z5484,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1597,(R Z6382 u104 104),Z1597,Z1597⟩,⟨(R Z2637 u52 52),(R (R Z7729 u108 108) u119 119),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3824⟩,⟨⟨(R u78 Z687 78),Z5749,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R Z1790 u43 43),Z6580,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R u121 Z2964 121),(R Z4528 u48 48)⟩,⟨⟨Z971,(R Z6034 u75 75),Z971,Z971⟩,⟨(R u7 Z1997 7),(R (R Z6874 u104 104) u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u120 Z3304 120) 126),(R (R Z5173 u48 48) u84 84)⟩⟩,⟨⟨⟨Z185,(R (R Z5369 u26 26) u90 90),Z185,Z185⟩,⟨Z1352,Z6252,Z1352,Z1352⟩,⟨(R (R Z2423 u43 43) u48 48),Z7494,(R (R Z2423 u43 43) u48 48),(R (R Z2423 u43 43) u48 48)⟩,Z3615⟩,⟨⟨(R u1 Z398 1),Z5597,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1653 u80 80),Z6428,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2726,(R (R Z7755 u28 28) u108 108),Z2726,Z2726⟩,Z3873⟩,⟨⟨(R u7 Z722 7),(R Z5842 u48 48),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1836,(R Z6634 u104 104),Z1836,Z1836⟩,(R u121 Z3048 121),(R (R Z4784 u26 26) u90 90)⟩,⟨⟨(R Z1070 u93 93),Z6078,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z7048 u75 75) u104 104),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3351,(R Z5215 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5239,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,Z6090,Z1076,Z1076⟩,⟨Z2136,(R Z7090 u104 104),Z2136,Z2136⟩,Z3359⟩,⟨⟨(R Z192 u84 84),(R (R Z5380 u26 26) u90 90),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1372,Z6262,Z1372,Z1372⟩,⟨(R u107 Z2432 107),(R Z7522 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3637⟩,⟨⟨(R u65 Z430 65),(R Z5610 u48 48),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1658 u80 80),Z6440,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R Z2740 u61 61),(R (R (R Z7765 u28 28) u108 108) u119 119),(R Z2740 u61 61),(R Z2740 u61 61)⟩,Z3878⟩,⟨⟨(R u71 Z751 71),(R Z5852 u48 48),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1871,(R Z6654 u104 104),Z1871,Z1871⟩,(R u121 Z3059 121),(R (R Z4791 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5276,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1127 u118 118),(R Z6132 u28 28),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),(R Z7220 u75 75),(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,Z3417⟩,⟨⟨(R u78 Z288 78),(R (R Z5413 u26 26) u90 90),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z6310 u28 28) u80 80),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R (R (R Z2506 u80 80) u104 104) u108 108),(R Z7589 u28 28),(R (R (R Z2506 u80 80) u104 104) u108 108),(R (R (R Z2506 u80 80) u104 104) u108 108)⟩,Z3696⟩,⟨⟨Z547,(R Z5656 u48 48),Z547,Z547⟩,⟨Z1712,(R Z6490 u119 119),Z1712,Z1712⟩,Z2842,(R Z4124 u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5972 u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1921,(R Z6744 u108 108),Z1921,Z1921⟩,(R u126 Z3200 126),(R Z4861 u48 48)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5315 u26 26) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1167 71),(R Z6184 u75 75),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2313,(R Z7316 u108 108),Z2313,Z2313⟩,Z3491⟩,⟨⟨(R u71 Z324 71),Z5456,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u29 Z1555 29),Z6356,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R Z2586 u52 52),Z7654,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3778⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z5698,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨Z1757,(R Z6548 u28 28),Z1757,Z1757⟩,(R u121 Z2953 121),(R (R (R Z4288 u26 26) u48 48) u90 90)⟩,⟨⟨Z919,Z6006,Z919,Z919⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6845 u28 28),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R Z3258 u119 119),(R (R (R Z5087 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5353 u26 26) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1223 120),(R (R Z6220 u75 75) u108 108),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u126 Z2380 126),(R Z7427 u80 80),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3548⟩,⟨⟨(R u7 Z341 7),(R Z5492 u48 48),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1603 u93 93),(R Z6400 u119 119),(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨(R Z2665 u119 119),(R (R Z7737 u28 28) u108 108),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3839⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z5773 u48 48),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1814,(R Z6600 u119 119),Z1814,Z1814⟩,(R u126 (R u121 Z2996 121) 126),Z4707⟩,⟨⟨(R (R Z994 u28 28) u52 52),Z6046,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R Z2052 u48 48),(R Z6949 u28 28),(R Z2052 u48 48),(R Z2052 u48 48)⟩,Z3320,(R (R Z5193 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5243,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,(R Z6102 u75 75),Z1088,Z1088⟩,⟨Z2149,(R (R Z7133 u28 28) u108 108),Z2149,Z2149⟩,Z3376⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5395 u26 26) u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1389,(R Z6276 u104 104),Z1389,Z1389⟩,⟨(R u107 Z2439 107),(R (R Z7530 u28 28) u119 119),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3645⟩,⟨⟨(R u78 Z467 78),(R Z5625 u48 48),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u1 Z1672 1),(R Z6454 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2767 u118 118) u119 119),(R (R Z7787 u104 104) u108 108),(R (R Z2767 u118 118) u119 119),(R (R Z2767 u118 118) u119 119)⟩,Z3882⟩,⟨⟨(R (R Z782 u14 14) u48 48),Z5918,(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1894,(R Z6672 u119 119),Z1894,Z1894⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4795 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5292 u48 48),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1135 7),Z6148,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 (R Z2241 u75 75) 107),(R (R Z7250 u28 28) u75 75),(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3428⟩,⟨⟨(R u78 Z293 78),Z5432,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u29 Z1459 29),(R Z6318 u80 80),(R u29 Z1459 29),(R u29 Z1459 29)⟩,⟨(R u121 Z2538 121),(R (R Z7593 u28 28) u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3729⟩,⟨⟨Z553,Z5668,Z553,Z553⟩,⟨Z1726,Z6508,Z1726,Z1726⟩,(R Z2850 u56 56),(R (R Z4163 u48 48) u84 84)⟩,⟨⟨Z864,Z5980,Z864,Z864⟩,⟨Z1925,(R Z6786 u80 80),Z1925,Z1925⟩,(R u126 Z3206 126),(R Z5065 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5321 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1182,(R (R Z6194 u28 28) u75 75),Z1182,Z1182⟩,⟨Z2323,(R Z7353 u28 28),Z2323,Z2323⟩,Z3503⟩,⟨⟨(R u71 Z328 71),Z5460,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u29 Z1564 29),Z6368,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R Z2611 u118 118),(R (R Z7693 u28 28) u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3784⟩,⟨⟨(R Z621 u14 14),(R Z5732 u48 48),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1761,(R (R Z6556 u28 28) u108 108),Z1761,Z1761⟩,(R u121 Z2957 121),Z4421⟩,⟨⟨Z940,(R Z6014 u108 108),Z940,Z940⟩,⟨(R u7 Z1986 7),Z6856,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3291 126),(R (R Z5120 u48 48) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5358 u26 26) u90 90),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1235,(R Z6236 u80 80),Z1235,Z1235⟩,⟨(R u126 Z2388 126),(R (R Z7446 u28 28) u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3591⟩,⟨⟨(R u71 Z361 71),Z5499,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1614,(R Z6410 u28 28),Z1614,Z1614⟩,⟨(R u120 (R u116 Z2698 116) 120),(R (R Z7744 u28 28) u108 108),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3860⟩,⟨⟨(R u7 Z707 7),(R Z5819 u48 48),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1822,Z6608,Z1822,Z1822⟩,(R u57 Z3020 57),Z4771⟩,⟨⟨(R u29 Z1038 29),Z6054,(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6972 u28 28),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,Z3324,(R (R Z5198 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5256,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1105,(R Z6112 u80 80),Z1105,Z1105⟩,⟨Z2171,(R Z7167 u108 108),Z2171,Z2171⟩,Z3384⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5399 u26 26) u48 48) u90 90),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1393 u75 75),(R Z6292 u119 119),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u107 Z2444 107),(R Z7561 u108 108),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3663⟩,⟨⟨(R u78 Z484 78),(R Z5634 u48 48),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u65 Z1692 65),Z6464,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2780 62),(R (R Z7808 u104 104) u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3895⟩,⟨⟨(R u1 Z817 1),Z5956,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1900,(R (R Z6688 u104 104) u119 119),Z1900,Z1900⟩,(R u126 (R u121 Z3151 121) 126),Z4812⟩⟩,⟨⟨⟨Z35,(R Z5297 u48 48),Z35,Z35⟩,⟨(R u7 Z1143 7),Z6160,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2262,(R (R (R Z7256 u28 28) u75 75) u119 119),Z2262,Z2262⟩,Z3446⟩,⟨⟨(R u7 Z314 7),Z5438,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R Z6330 u80 80) u104 104),(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨(R u121 Z2547 121),(R Z7613 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3739⟩,⟨⟨Z561,Z5683,Z561,Z561⟩,⟨Z1744,Z6524,Z1744,Z1744⟩,(R u57 Z2940 57),Z4221⟩,⟨⟨Z897,(R Z5990 u28 28),Z897,Z897⟩,⟨Z1929,Z6811,Z1929,Z1929⟩,Z3228,(R Z5072 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5342 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1203,(R Z6202 u75 75),Z1203,Z1203⟩,⟨Z2344,(R Z7366 u108 108),Z2344,Z2344⟩,Z3517⟩,⟨⟨(R u71 Z332 71),Z5471,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1586,Z6376,Z1586,Z1586⟩,⟨Z2632,Z7705,Z2632,Z2632⟩,Z3803⟩,⟨⟨(R u78 Z683 78),Z5739,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1765,(R (R Z6568 u28 28) u119 119),Z1765,Z1765⟩,(R u121 Z2961 121),(R Z4486 u48 48)⟩,⟨⟨(R Z966 u84 84),(R Z6026 u119 119),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),(R Z6864 u104 104),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R u120 Z3301 120) 126),(R Z5168 u84 84)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5366 u26 26) u48 48) u90 90),Z163,Z163⟩,⟨(R u121 Z1277 121),Z6244,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z7463 u80 80) u104 104),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3610⟩,⟨⟨Z387,Z5508,Z387,Z387⟩,⟨Z1637,Z6420,Z1637,Z1637⟩,⟨(R u116 (R Z2716 u84 84) 116),(R (R Z7750 u28 28) u108 108),(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3864⟩,⟨⟨(R u7 Z716 7),Z5837,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1829,(R Z6626 u119 119),Z1829,Z1829⟩,(R u57 Z3033 57),Z4778⟩,⟨⟨Z1053,Z6070,Z1053,Z1053⟩,⟨(R u121 Z2115 121),(R Z7017 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3333,(R (R Z5206 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5264,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1116,Z6120,Z1116,Z1116⟩,⟨(R Z2186 u108 108),(R (R (R Z7192 u28 28) u75 75) u80 80),(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3390⟩,⟨⟨(R Z269 u14 14),(R (R Z5404 u26 26) u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1439,(R Z6300 u80 80),Z1439,Z1439⟩,⟨(R (R (R Z2502 u80 80) u104 104) u108 108),(R Z7574 u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108)⟩,Z3690⟩,⟨⟨(R Z517 u43 43),Z5643,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R u65 Z1700 65),(R Z6476 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2792 62),(R (R Z7843 u104 104) u108 108),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R Z4022 u48 48)⟩,⟨⟨(R u65 Z845 65),(R Z5964 u75 75),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1908,(R Z6708 u119 119),Z1908,Z1908⟩,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z4837⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5308,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1149 7),(R Z6172 u75 75),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2299,(R (R Z7273 u75 75) u104 104),Z2299,Z2299⟩,Z3471⟩,⟨⟨(R u71 Z319 71),Z5448,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z6340 u80 80),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2560,(R Z7643 u28 28),Z2560,Z2560⟩,Z3757⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),(R Z5691 u48 48),(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨Z1751,(R Z6538 u28 28),Z1751,Z1751⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4266 u26 26) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5998,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1957,Z6832,Z1957,Z1957⟩,(R (R Z3232 u61 61) u64 64),(R (R (R Z5077 u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5348 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1210,(R Z6212 u75 75),Z1210,Z1210⟩,⟨(R u62 Z2354 62),(R (R Z7401 u28 28) u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3528⟩,⟨⟨(R u7 Z336 7),Z5486,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1598,(R Z6386 u108 108),Z1598,Z1598⟩,⟨(R u116 Z2642 116),(R Z7733 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3830⟩,⟨⟨(R u78 Z695 78),Z5752,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R Z1791 u43 43),(R Z6584 u104 104),(R Z1791 u43 43),(R Z1791 u43 43)⟩,(R u62 (R u57 Z2966 57) 62),Z4532⟩,⟨⟨Z973,(R Z6036 u75 75),Z973,Z973⟩,⟨(R u71 Z2016 71),(R Z6878 u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u126 (R u120 Z3305 120) 126),(R (R Z5174 u48 48) u84 84)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z5371 u26 26) u90 90),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1358,(R Z6254 u28 28),Z1358,Z1358⟩,⟨(R (R Z2426 u43 43) u48 48),(R Z7502 u28 28),(R (R Z2426 u43 43) u48 48),(R (R Z2426 u43 43) u48 48)⟩,Z3616⟩,⟨⟨(R u1 Z404 1),Z5600,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1654,(R Z6430 u104 104),Z1654,Z1654⟩,⟨Z2729,(R (R (R Z7759 u28 28) u104 104) u108 108),Z2729,Z2729⟩,Z3874⟩,⟨⟨(R u7 Z723 7),(R Z5845 u48 48),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u116 Z1847 116),(R Z6636 u104 104),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u121 Z3055 121),(R (R Z4786 u26 26) u90 90)⟩,⟨⟨Z1072,Z6080,Z1072,Z1072⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z7063 u104 104),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3352,Z5218⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26155 ok26155)
