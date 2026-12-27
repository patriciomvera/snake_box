import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s27074 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 963856087936040988) (lf 90117) (lf 90117)) (node (lf 94569476931722) (lf 117654858416180) (lf 94569476931722) (lf 94569476931722)) (node (lf 103367511432038939215151174) (lf 134705073340448) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293467) (lf 855785095410728998) (lf 3293467) (lf 3293467))) (node (node (lf 79174032212100) (lf 918828887084204072) (lf 79174032212100) (lf 79174032212100)) (node (lf 105015777091751) (lf 105561572507706) (lf 105015777091751) (lf 105015777091751)) (node (lf 1576312652513853518) (lf 7305577260705321746440) (lf 1576312652513853518) (lf 1576312652513853518)) (lf 3277151)) (node (node (lf 10182836931262867980292) (lf 1080990361923141672) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 13624729795) (lf 9150539929242110165056) (lf 13624729795) (lf 13624729795)) (node (lf 1630361895557480490) (lf 6124985642184786214924) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 963856091224653852)) (node (node (lf 53328528777233) (lf 864791188308672564) (lf 53328528777233) (lf 53328528777233)) (node (lf 15906480331) (lf 1117009264277127252) (lf 15906480331) (lf 15906480331)) (node (lf 16577781975) (lf 8191246162823429537812) (lf 16577781975) (lf 16577781975)) (lf 131948912001035))) (node (node (node (lf 1597573) (lf 8855256896282189807644) (lf 1597573) (lf 1597573)) (node (lf 385067) (lf 1117019159478976564) (lf 385067) (lf 385067)) (node (lf 9076798002144061472918) (lf 1103503965637296166) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3326251) (lf 7969876238833885413418) (lf 3326251) (lf 3326251))) (node (node (lf 112710479093893) (lf 125351036878888) (lf 112710479093893) (lf 112710479093893)) (node (lf 16711622839) (lf 963886874261880890) (lf 16711622839) (lf 16711622839)) (node (lf 6778806339) (lf 882780298318970888) (lf 6778806339) (lf 6778806339)) (lf 3424615)) (node (node (lf 12282224791) (lf 1116987273641361452) (lf 12282224791) (lf 12282224791)) (node (lf 125908377247941) (lf 1008922871206674504) (lf 125908377247941) (lf 125908377247941)) (node (lf 69826438324303) (lf 882782497342226444) (lf 69826438324303) (lf 69826438324303)) (lf 116553870016523)) (node (node (lf 12013854883) (lf 117653516009524) (lf 12013854883) (lf 12013854883)) (node (lf 6375989319) (lf 1103473177297993736) (lf 6375989319) (lf 6375989319)) (node (lf 69826438225983) (lf 999900282413105174) (lf 69826438225983) (lf 69826438225983)) (lf 954875280248963148))) (node (node (node (lf 1409392645) (lf 7822284264148849655836) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664260774) (lf 8265006136212335362102) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 136903762043093) (lf 1103492972534120516) (lf 136903762043093) (lf 136903762043093)) (node (lf 3547567) (lf 7453376426261984362564) (lf 3547567) (lf 3547567))) (node (node (lf 1302663) (lf 8456192040) (lf 1302663) (lf 1302663)) (node (lf 35738356244535) (lf 123153758814266) (lf 35738356244535) (lf 35738356244535)) (node (lf 15906676933) (lf 7453232278088559411208) (lf 15906676933) (lf 15906676933)) (lf 3506545)) (node (node (lf 101165137297544) (lf 94565114003500) (lf 101165137297544) (lf 101165137297544)) (node (lf 98531217785703672605851654) (lf 126450951569480) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811091) (lf 7305793435686459179020) (lf 811091) (lf 811091)) (lf 94565113888779)) (node (node (lf 1026915284114751620) (lf 1080969471201902644) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295916739) (lf 1103489670241091596) (lf 14295916739) (lf 14295916739)) (node (lf 3383707) (lf 891803990382395424) (lf 3383707) (lf 3383707)) (lf 1035953267681312868))) (node (node (node (lf 1105927) (lf 954848890023739420) (lf 1105927) (lf 1105927)) (node (lf 3959873587) (lf 1008906379203444790) (lf 3959873587) (lf 3959873587)) (node (lf 122060556288154) (lf 630578716770140168) (lf 122060556288154) (lf 122060556288154)) (lf 3375437)) (node (node (lf 1812111379) (lf 954875276826345512) (lf 1812111379) (lf 1812111379)) (node (lf 4362592289) (lf 963875879145504832) (lf 4362592289) (lf 4362592289)) (node (lf 16577781927) (lf 7969849198544423469064) (lf 16577781927) (lf 16577781927)) (lf 3383707)) (node (node (lf 2214830101) (lf 8486457131592242069548) (lf 2214830101) (lf 2214830101)) (node (lf 1477229061188665352) (lf 8855401042256591503444) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 2007269) (lf 7305658332095684329492) (lf 2007269) (lf 2007269)) (lf 136347495333895)) (node (node (lf 1035923583015338118) (lf 1035940071326974004) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510599237829) (lf 1103473178237517846) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293455) (lf 891813892295540772) (lf 3293455) (lf 3293455)) (lf 774704902646890524)))) (node (node (node (node (lf 155655) (lf 85769020932124) (lf 155655) (lf 155655)) (node (lf 3020251149) (lf 1026943867054456884) (lf 3020251149) (lf 3020251149)) (node (lf 122610110881943) (lf 134702523777060) (lf 122610110881943) (lf 122610110881943)) (node (lf 3277089) (lf 972878685722574886) (lf 3277089) (lf 3277089))) (node (node (lf 614411) (lf 1035922479140667432) (lf 614411) (lf 614411)) (node (lf 135802102669463) (lf 123151745351738) (lf 135802102669463) (lf 135802102669463)) (node (lf 123160269340830) (lf 8781316786604770230280) (lf 123160269340830) (lf 123160269340830)) (lf 3440993)) (node (node (lf 10537312389) (lf 819749693805723692) (lf 10537312389) (lf 10537312389)) (node (lf 46734143692867) (lf 8855401031261475225664) (lf 46734143692867) (lf 46734143692867)) (node (lf 15906676941) (lf 7231790286609372577804) (lf 15906676941) (lf 15906676941)) (lf 94567060045864)) (node (node (lf 1297089473536073744) (lf 963870381587218484) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 112713566560397) (lf 1117010363385987158) (lf 112713566560397) (lf 112713566560397)) (node (lf 206716307161176) (lf 882787994900365334) (lf 206716307161176) (lf 206716307161176)) (lf 105557948628999))) (node (node (node (lf 1204363) (lf 918820090991296540) (lf 1204363) (lf 1204363)) (node (lf 3154468903) (lf 8456585268) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603593) (lf 1103500667370799146) (lf 48934106603593) (lf 48934106603593)) (node (lf 3309873) (lf 891820490707484740) (lf 3309873) (lf 3309873))) (node (node (lf 7526974222789667537028) (lf 8456142888) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11584834533905444192282) (lf 1117009263874179130) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 15369789603) (lf 6125057697579801018376) (lf 15369789603) (lf 15369789603)) (lf 3391851)) (node (node (lf 118209782145171) (lf 8412535047308448284716) (lf 118209782145171) (lf 118209782145171)) (node (lf 1026937276964839618) (lf 1117009263874179144) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 110621361574202983892762670) (lf 6272640659568023879692) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 9329000488)) (node (node (lf 8338730055520019054755) (lf 7114014772) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 16174915729) (lf 1103492968507588616) (lf 16174915729) (lf 16174915729)) (node (lf 3162371) (lf 101165404782618) (lf 3162371) (lf 3162371)) (lf 1008922873824018516))) (node (node (node (lf 4630683653) (lf 8486367050803601473564) (lf 4630683653) (lf 4630683653)) (node (lf 7583686697) (lf 954863182198407222) (lf 7583686697) (lf 7583686697)) (node (lf 16711885015) (lf 1103492972668338246) (lf 16711885015) (lf 16711885015)) (node (lf 3227975) (lf 8191327254005001420868) (lf 3227975) (lf 3227975))) (node (node (lf 1187857) (lf 963875879145439272) (lf 1187857) (lf 1187857)) (node (lf 69823216705591) (lf 126450951569466) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 828755799051681800) (lf 1892455) (lf 1892455)) (lf 3252619)) (node (node (lf 118759605043336) (lf 7527136367765052981292) (lf 118759605043336) (lf 118759605043336)) (node (lf 127008023044291) (lf 136347495776328) (lf 127008023044291) (lf 127008023044291)) (node (lf 2023669) (lf 828747003763834900) (lf 2023669) (lf 2023669)) (lf 4832264203)) (node (node (lf 1368103) (lf 116553870278708) (lf 1368103) (lf 1368103)) (node (lf 14430134419) (lf 1103503963892465676) (lf 14430134419) (lf 14430134419)) (node (lf 3260681) (lf 108863999754272) (lf 3260681) (lf 3260681)) (lf 85765396955164))) (node (node (node (lf 581639) (lf 8412724189696705167388) (lf 581639) (lf 581639)) (node (lf 12282388627) (lf 1035927978309894198) (lf 12282388627) (lf 12282388627)) (node (lf 1810637) (lf 7231754255613330292744) (lf 1810637) (lf 1810637)) (lf 3375445)) (node (node (lf 10134659219) (lf 1008922871206674472) (lf 10134659219) (lf 10134659219)) (node (lf 12953567416) (lf 1080969471201968192) (lf 12953567416) (lf 12953567416)) (node (lf 16175128805) (lf 8191237149027105013768) (lf 16175128805) (lf 16175128805)) (lf 3506559)) (node (node (lf 121506572230805) (lf 8412724198492798189612) (lf 121506572230805) (lf 121506572230805)) (node (lf 99740291179273090748661770) (lf 1008922871877861460) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147495) (lf 855785094202769428) (lf 8121147495) (lf 8121147495)) (lf 8456142859)) (node (node (lf 2751782949) (lf 112158642372660) (lf 2751782949) (lf 2751782949)) (node (lf 9003002018649834406036) (lf 1103500666028621846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227925) (lf 7305766427282834440228) (lf 3227925) (lf 3227925)) (lf 8412490002516081475612)))) (node (node (node (node (lf 286739) (lf 819740897981153308) (lf 286739) (lf 286739)) (node (lf 130303739125925) (lf 1117015860944044084) (lf 130303739125925) (lf 130303739125925)) (node (lf 118211661586583) (lf 1103500666968145956) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211559) (lf 7969876236634862157862) (lf 3211559) (lf 3211559))) (node (node (lf 1663115) (lf 94566456066088) (lf 1663115) (lf 1663115)) (node (lf 135802505322647) (lf 136347495497786) (lf 135802505322647) (lf 135802505322647)) (node (lf 193520556769312) (lf 7231799291609604079624) (lf 193520556769312) (lf 193520556769312)) (lf 3375461)) (node (node (lf 954848892909928580) (lf 918828887084269612) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 42336097181701) (lf 9150593972437638709312) (lf 42336097181701) (lf 42336097181701)) (node (lf 69826572574827) (lf 8191020978444014092300) (lf 69826572574827) (lf 69826572574827)) (lf 100059182333963)) (node (node (lf 2886000675) (lf 100062672109620) (lf 2886000675) (lf 2886000675)) (node (lf 15906480325) (lf 1117015860944126048) (lf 15906480325) (lf 15906480325)) (node (lf 16712130777) (lf 7231862349700968775702) (lf 16712130777) (lf 16712130777)) (lf 954868679756480519))) (node (node (node (lf 1597587) (lf 1026906483658801180) (lf 1597587) (lf 1597587)) (node (lf 7449468967) (lf 864791188308705334) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882121) (lf 134703463465030) (lf 66526426882121) (lf 66526426882121)) (node (lf 3522869) (lf 972886383511928902) (lf 3522869) (lf 3522869))) (node (node (lf 647215) (lf 105557411708968) (lf 647215) (lf 647215)) (node (lf 483357) (lf 117654858416186) (lf 483357) (lf 483357)) (node (lf 1876069) (lf 7305649318299359805448) (lf 1876069) (lf 1876069)) (lf 3244399)) (node (node (lf 14563860629) (lf 819749698637578284) (lf 14563860629) (lf 14563860629)) (node (lf 8412670172895966150788) (lf 117654858416200) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040902830) (lf 7453232280287582666764) (lf 16040902830) (lf 16040902830)) (lf 94561490010123)) (node (node (lf 55528357437477) (lf 105557948629044) (lf 55528357437477) (lf 55528357437477)) (node (lf 16107798672) (lf 1103463281961631756) (lf 16107798672) (lf 16107798672)) (node (lf 3260675) (lf 855785094605422618) (lf 3260675) (lf 3260675)) (lf 1117009264881107028))) (node (node (node (lf 11074084997) (lf 864776898818342940) (lf 11074084997) (lf 11074084997)) (node (lf 7583834153) (lf 918834387998048310) (lf 7583834153) (lf 7583834153)) (node (lf 16711950553) (lf 1103500669518282826) (lf 16711950553) (lf 16711950553)) (lf 3408201)) (node (node (lf 2214731785) (lf 1116998268757737512) (lf 2214731785) (lf 2214731785)) (node (lf 106115691372703) (lf 131948912394298) (lf 106115691372703) (lf 106115691372703)) (node (lf 13208400238163494748198) (lf 882806691161735176) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3449251)) (node (node (lf 1270046982567772170) (lf 8486367059599694495788) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1035945575395639430) (lf 8265096220299510841420) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2023651) (lf 882786895388737556) (lf 2023651) (lf 2023651)) (lf 125351036878855)) (node (node (lf 30239724199971) (lf 7114129460) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933972369429) (lf 1103473178103300116) (lf 48933972369429) (lf 48933972369429)) (node (lf 3244301) (lf 972886377069330464) (lf 3244301) (lf 3244301)) (lf 918820090991149084))) (node (node (node (lf 1630343) (lf 1026906485403975708) (lf 1630343) (lf 1630343)) (node (lf 1499191) (lf 954868679756480570) (lf 1499191) (lf 1499191)) (node (lf 15101304989) (lf 8190984947447971807240) (lf 15101304989) (lf 15101304989)) (lf 3490133)) (node (node (lf 10403111059) (lf 1008923970718318632) (lf 10403111059) (lf 10403111059)) (node (lf 4765294659) (lf 8265060184905422045248) (lf 4765294659) (lf 4765294659)) (node (lf 16108011748) (lf 8191246156226359771144) (lf 16108011748) (lf 16108011748)) (lf 116557292929035)) (node (node (lf 120956816408716) (lf 1026915281496997932) (lf 120956816408716) (lf 120956816408716)) (node (lf 1679437) (lf 1026937271729553492) (lf 1679437) (lf 1679437)) (node (lf 8523800663) (lf 1071957876316946452) (lf 8523800663) (lf 8523800663)) (lf 100064014286855)) (node (node (lf 1333088032240467976) (lf 1035944469373550644) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 1761367) (lf 1103472078994309146) (lf 1761367) (lf 1761367)) (node (lf 3227927) (lf 8781532974780047196196) (lf 3227927) (lf 3227927)) (lf 9150359765465805717532)))) (node (node (node (node (lf 1106053) (lf 8264961085922410414108) (lf 1106053) (lf 1106053)) (node (lf 129753983303820) (lf 1117018059967332404) (lf 129753983303820) (lf 129753983303820)) (node (lf 9076798002144061571270) (lf 1103489671985922086) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3522857) (lf 8191246172719034187814) (lf 3522857) (lf 3522857))) (node (node (lf 81000833945388945089052676) (lf 112155286732840) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076626847213796245654) (lf 112157300195386) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709958095064) (lf 7305604282303086018568) (lf 123709958095064) (lf 123709958095064)) (lf 3506533)) (node (node (lf 1252047979033059334) (lf 1026915279751774252) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 97926681079912863791333380) (lf 1035933475868033088) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 69826572574799) (lf 7231817308207136849932) (lf 69826572574799) (lf 69826572574799)) (lf 9060286504)) (node (node (lf 11476967587) (lf 105557411708980) (lf 11476967587) (lf 11476967587)) (node (lf 8707854107422429315212) (lf 1103463281693196296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007277) (lf 855785094336987158) (lf 2007277) (lf 2007277)) (lf 112159246352456))) (node (node (node (lf 872488965) (lf 1116978477548388380) (lf 872488965) (lf 872488965)) (node (lf 16040452267) (lf 1026920777309962294) (lf 16040452267) (lf 16040452267)) (node (lf 66526963769417) (lf 134706147819630) (lf 66526963769417) (lf 66526963769417)) (node (lf 3391803) (lf 1071978769453793374) (lf 3391803) (lf 3391803))) (node (node (lf 1302673) (lf 125351036928040) (lf 1302673) (lf 1302673)) (node (lf 434221) (lf 1026943867054456890) (lf 434221) (lf 434221)) (node (lf 1603336999258325028) (lf 6272640657369000624136) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3408241)) (node (node (lf 12416360585) (lf 954857684640153644) (lf 12416360585) (lf 12416360585)) (node (lf 47834058006599) (lf 123152416637000) (lf 47834058006599) (lf 47834058006599)) (node (lf 1974509) (lf 882806691430170636) (lf 1974509) (lf 1974509)) (lf 864785690750451719)) (node (node (lf 125905692565667) (lf 1008911876090232884) (lf 125905692565667) (lf 125905692565667)) (node (lf 5704933443) (lf 1103472078054785036) (lf 5704933443) (lf 5704933443)) (node (lf 3449251) (lf 891802890870751264) (lf 3449251) (lf 3449251)) (lf 1117010364392734806))) (node (node (node (lf 13221601413) (lf 8412634117704157593628) (lf 13221601413) (lf 13221601413)) (node (lf 11216124835161132335120) (lf 9150539923744552026166) (lf 11216124835161132335120) (lf 11216124835161132335120)) (node (lf 14967005339) (lf 1103512765085892696) (lf 14967005339) (lf 14967005339)) (lf 3195211)) (node (node (lf 1187981) (lf 117653516124200) (lf 1187981) (lf 1187981)) (node (lf 105565935485086) (lf 131949851967546) (lf 105565935485086) (lf 105565935485086)) (node (lf 16577847527) (lf 999900281473581064) (lf 16577847527) (lf 16577847527)) (lf 3187075)) (node (node (lf 18143888236565) (lf 1008900880974020652) (lf 18143888236565) (lf 18143888236565)) (node (lf 48933166948361) (lf 1026932873683042380) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859763) (lf 7231862348601457147924) (lf 1859763) (lf 1859763)) (lf 7113965579)) (node (node (lf 88859811120685952352403462) (lf 954875276826345524) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1531270608053633044) (lf 1103500665894404116) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162383) (lf 7969741127546529169444) (lf 3162383) (lf 3162383)) (lf 774704901304713244))) (node (node (node (lf 9740061023700435124228) (lf 94561490010152) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11437512784544503578646) (lf 1035933474257109050) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1826911) (lf 666607513789169672) (lf 1826911) (lf 1826911)) (lf 3178841)) (node (node (lf 7748434236364146507923) (lf 123152416636968) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 13356277955) (lf 7896161332227578953792) (lf 13356277955) (lf 13356277955)) (node (lf 61030076604459) (lf 5534689831825006821388) (lf 61030076604459) (lf 61030076604459)) (lf 85771235524636)) (node (node (lf 14966579355) (lf 1080958476085968940) (lf 14966579355) (lf 14966579355)) (node (lf 1495237412451287052) (lf 1080980466318524500) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7986667575) (lf 8191237155624174780436) (lf 7986667575) (lf 7986667575)) (lf 126450682773511)) (node (node (lf 90068884532267570048622602) (lf 116556688949300) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 52232641470535) (lf 16443179040) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162395) (lf 8781541981979301953572) (lf 3162395) (lf 3162395)) (lf 864776894657495068))))) (node (node (node (node (node (lf 155653) (lf 1008892084880834588) (lf 155653) (lf 155653)) (node (lf 95668988559498) (lf 1080981565829988404) (lf 95668988559498) (lf 95668988559498)) (node (lf 103367511405016791359471638) (lf 134706147213344) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178785) (lf 882806693175001126) (lf 3178785) (lf 3178785))) (node (node (lf 106507) (lf 954857684640038952) (lf 106507) (lf 106507)) (node (lf 105015777091735) (lf 112155286896698) (lf 105015777091735) (lf 105015777091735)) (node (lf 1576329145188270158) (lf 7453151213295266594824) (lf 1576329145188270158) (lf 1576329145188270158)) (lf 3318163)) (node (node (lf 10182981046450943836164) (lf 126452293746728) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 14161600707) (lf 954868682575216704) (lf 14161600707) (lf 14161600707)) (node (lf 16175177957) (lf 6272559594774731063308) (lf 16175177957) (lf 16175177957)) (lf 1008892087498440732)) (node (node (lf 53330676293661) (lf 100060390408244) (lf 53330676293661) (lf 53330676293661)) (node (lf 13758980237) (lf 8412724221582542372950) (lf 13758980237) (lf 13758980237)) (node (lf 16577781943) (lf 8781541973183208931348) (lf 16577781943) (lf 16577781943)) (lf 136347495383047))) (node (node (node (lf 1204359) (lf 819740902544556060) (lf 1204359) (lf 1204359)) (node (lf 385063) (lf 126452293746740) (lf 385063) (lf 385063)) (node (lf 9076798001593970114710) (lf 1103512761730449446) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3178801) (lf 882809992917844030) (lf 3178801) (lf 3178801))) (node (node (lf 112711552835717) (lf 7113965608) (lf 112711552835717) (lf 112711552835717)) (node (lf 16711688377) (lf 1008922871206674490) (lf 16711688377) (lf 16711688377)) (node (lf 7181492323) (lf 891787497707929608) (lf 7181492323) (lf 7181492323)) (lf 3457383)) (node (node (lf 14429708439) (lf 94566456131628) (lf 14429708439) (lf 14429708439)) (node (lf 117111747289221) (lf 1026937269984591944) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438291503) (lf 891789696731185164) (lf 69826438291503) (lf 69826438291503)) (lf 117656804573224)) (node (node (lf 15235080355) (lf 123151745237044) (lf 15235080355) (lf 15235080355)) (node (lf 7449731143) (lf 134702523547656) (lf 7449731143) (lf 7449731143)) (node (lf 1720444884563640414) (lf 7305793441184017317910) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 1026932874287022156))) (node (node (node (lf 2483134469) (lf 7896071240443822080028) (lf 2483134469) (lf 2483134469)) (node (lf 3154485289) (lf 8486367065097252634678) (lf 3154485289) (lf 3154485289)) (node (lf 14564384981) (lf 1103500669115629636) (lf 14564384981) (lf 14564384981)) (node (lf 3195205) (lf 8191246189211708604484) (lf 3195205) (lf 3195205))) (node (node (lf 1433735) (lf 105557948629032) (lf 1433735) (lf 1433735)) (node (lf 69823350956091) (lf 125351439925306) (lf 69823350956091) (lf 69823350956091)) (node (lf 15369543845) (lf 7969741112153366380552) (lf 15369543845) (lf 15369543845)) (lf 3359091)) (node (node (lf 118757323341960) (lf 1080958476085575724) (lf 118757323341960) (lf 118757323341960)) (node (lf 98531217821732469624815622) (lf 1080990361923141704) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 811059) (lf 7969876222341210996748) (lf 811059) (lf 811059)) (lf 3892740107)) (node (node (lf 125355399856260) (lf 1116998268757737524) (lf 125355399856260) (lf 125355399856260)) (node (lf 14295916691) (lf 1103490769752735756) (lf 14295916691) (lf 14295916691)) (node (lf 3178761) (lf 891806189405683744) (lf 3178761) (lf 3178761)) (lf 1117019160485757030))) (node (node (node (lf 73735) (lf 8855392004271011168284) (lf 73735) (lf 73735)) (node (lf 3691405347) (lf 9150593966940080570422) (lf 3691405347) (lf 3691405347)) (node (lf 120960373571738) (lf 6051162634893771505672) (lf 120960373571738) (lf 120960373571738)) (lf 3391821)) (node (node (lf 1812127763) (lf 1026932871938015272) (lf 1812127763) (lf 1812127763)) (node (lf 532513) (lf 1008911876090298432) (lf 532513) (lf 532513)) (node (lf 15503777959) (lf 7305793433487435923464) (lf 15503777959) (lf 15503777959)) (lf 3408255)) (node (node (lf 2214830093) (lf 9150539918246993887276) (lf 2214830093) (lf 2214830093)) (node (lf 1477229061188648968) (lf 9150548947436481200212) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 2007253) (lf 8191102047635353419796) (lf 2007253) (lf 2007253)) (lf 136348502523956)) (node (node (lf 1035927981061849222) (lf 112157300195380) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119311307415701) (lf 134702523662358) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326223) (lf 972878685588357156) (lf 3326223) (lf 3326223)) (lf 7527046286976412385308)))) (node (node (node (node (lf 155659) (lf 1080949679992504348) (lf 155659) (lf 155659)) (node (lf 3020201997) (lf 1035951066443415604) (lf 3020201997) (lf 3020201997)) (node (lf 135804250415303) (lf 1103489671851704356) (lf 135804250415303) (lf 135804250415303)) (node (lf 3293473) (lf 999900283486847014) (lf 3293473) (lf 3293473))) (node (node (lf 1155211) (lf 94565113888808) (lf 1155211) (lf 1155211)) (node (lf 105015642841239) (lf 125351037042746) (lf 105015642841239) (lf 105015642841239)) (node (lf 1843297) (lf 6051207670890045292552) (lf 1843297) (lf 1843297)) (lf 3473761)) (node (node (lf 14295474325) (lf 94561892728876) (lf 14295474325) (lf 14295474325)) (node (lf 55531042021443) (lf 9150548936441364922432) (lf 55531042021443) (lf 55531042021443)) (node (lf 15906676909) (lf 7305577262904345001996) (lf 15906676909) (lf 15906676909)) (lf 94560953106443)) (node (node (lf 1335331) (lf 1008906378532012084) (lf 1335331) (lf 1335331)) (node (lf 121509793849485) (lf 1117010363788755030) (lf 121509793849485) (lf 121509793849485)) (node (lf 25233924214) (lf 891795194289324054) (lf 25233924214) (lf 25233924214)) (lf 105557948629003))) (node (node (node (lf 1335435) (lf 954848888547131420) (lf 1335435) (lf 1335435)) (node (lf 4228243499) (lf 1117024657037197364) (lf 4228243499) (lf 4228243499)) (node (lf 66526426882133) (lf 1103512761998884906) (lf 66526426882133) (lf 66526426882133)) (node (lf 3391797) (lf 999906881764573252) (lf 3391797) (lf 3391797))) (node (node (lf 7527046280383705464964) (lf 100059450884136) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 532539) (lf 116556688949306) (lf 532539) (lf 532539)) (node (lf 15504007363) (lf 6272631650169745866760) (lf 15504007363) (lf 15504007363)) (lf 3441003)) (node (node (lf 7896026205551422750854) (lf 8486322023603420708908) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 954875284410613892) (lf 116556688949320) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16108085478) (lf 828753600296828940) (lf 16108085478) (lf 16108085478)) (lf 136348502523944)) (node (node (lf 1351717) (lf 131948912001076) (lf 1351717) (lf 1351717)) (node (lf 16175079569) (lf 1103500665089097736) (lf 16175079569) (lf 16175079569)) (node (lf 3187075) (lf 882790193923620890) (lf 3187075) (lf 3187075)) (lf 1026937272333533268))) (node (node (node (lf 4630814725) (lf 864776897476165660) (lf 4630814725) (lf 4630814725)) (node (lf 4362444841) (lf 1008906378532159542) (lf 4362444841) (lf 4362444841)) (node (lf 136904298930389) (lf 1103500669249847366) (lf 136904298930389) (lf 136904298930389)) (node (lf 3260743) (lf 8781623064364780814404) (lf 3260743) (lf 3260743))) (node (node (lf 1140957193) (lf 1026926274868150312) (lf 1140957193) (lf 1140957193)) (node (lf 11732417495893935570990) (lf 1080990361923141690) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 61029808136231) (lf 7305676339897124077576) (lf 61029808136231) (lf 61029808136231)) (lf 3375481)) (node (node (lf 1269787) (lf 7896071249239915102252) (lf 1269787) (lf 1269787)) (node (lf 117661100425350) (lf 8456585288) (lf 117661100425350) (lf 117661100425350)) (node (lf 2007267) (lf 7231817312605183361044) (lf 2007267) (lf 2007267)) (lf 112155286732811)) (node (node (lf 30239321546787) (lf 117653516124212) (lf 30239321546787) (lf 30239321546787)) (node (lf 1728707) (lf 1103464382010146836) (lf 1728707) (lf 1728707)) (node (lf 3293449) (lf 891820483057057824) (lf 3293449) (lf 3293449)) (lf 85765799608348))) (node (node (node (lf 1122439) (lf 8486511165991677591580) (lf 1122439) (lf 1122439)) (node (lf 100067571941522) (lf 100064014712886) (lf 100067571941522) (lf 100067571941522)) (node (lf 1810589) (lf 7305541231908302716936) (lf 1810589) (lf 1810589)) (lf 3391829)) (node (node (lf 10403094675) (lf 1026937269984591912) (lf 10403094675) (lf 10403094675)) (node (lf 1581246) (lf 1116998268757803072) (lf 1581246) (lf 1581246)) (node (lf 16711999717) (lf 8781532959386884407304) (lf 16711999717) (lf 16711999717)) (lf 85770966892555)) (node (node (lf 121506572181645) (lf 9150593961442522431532) (lf 121506572181645) (lf 121506572181645)) (node (lf 12175328513094792527882) (lf 9150593983432754987092) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147479) (lf 882806691967041556) (lf 8121147479) (lf 8121147479)) (lf 100064618414134)) (node (node (lf 22542605918217) (lf 963886874261880884) (lf 22542605918217) (lf 22542605918217)) (node (lf 9002984002601856041108) (lf 1103503964563554326) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277077) (lf 7969849213937586257956) (lf 3277077) (lf 3277077)) (lf 8486276978811053899804)))) (node (node (node (node (lf 548883) (lf 7527091322972686172188) (lf 548883) (lf 548883)) (node (lf 130303739076749) (lf 123153758814260) (lf 130303739076749) (lf 130303739076749)) (node (lf 135804653068487) (lf 1103503965503078436) (lf 135804653068487) (lf 135804653068487)) (node (lf 3227943) (lf 8191237165519779430438) (lf 3227943) (lf 3227943))) (node (node (lf 1155085) (lf 3892740136) (lf 1155085) (lf 1155085)) (node (lf 7010591510958326464662) (lf 8456306746) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101321437) (lf 7305586267904576503816) (lf 15101321437) (lf 15101321437)) (lf 3391845)) (node (node (lf 1237015) (lf 954857684640104492) (lf 1237015) (lf 1237015)) (node (lf 55531042054213) (lf 1008911878103760960) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856929871) (lf 8781316788803793485836) (lf 62129856929871) (lf 62129856929871)) (lf 3892641799)) (node (node (lf 3422871587) (lf 1080963973643681844) (lf 3422871587) (lf 3422871587)) (node (lf 13758931085) (lf 1117015861346893920) (lf 13758931085) (lf 13758931085)) (node (lf 16712130745) (lf 828753600967917590) (lf 16712130745) (lf 16712130745)) (lf 954868679756480523))) (node (node (node (lf 1597603) (lf 1035913683047759900) (lf 1597603) (lf 1597603)) (node (lf 7449600047) (lf 100060390441014) (lf 7449600047) (lf 7449600047)) (node (lf 53332287332425) (lf 134703731900490) (lf 53332287332425) (lf 53332287332425)) (node (lf 3359031) (lf 999907981276201030) (lf 3359031) (lf 3359031))) (node (node (lf 9961593105863934033926) (lf 4832313384) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 532533) (lf 1080981565829988410) (lf 532533) (lf 532533)) (node (lf 195719848542276) (lf 7453223270889304653832) (lf 195719848542276) (lf 195719848542276)) (lf 3285391)) (node (node (lf 12416376969) (lf 864785690750566444) (lf 12416376969) (lf 12416376969)) (node (lf 1026937276964839556) (lf 1080981565829988424) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1974385) (lf 8191102043237306908684) (lf 1974385) (lf 1974385)) (lf 94567328546860)) (node (node (lf 55528894308389) (lf 918839882200645684) (lf 55528894308389) (lf 55528894308389)) (node (lf 16107962512) (lf 1103464381473275916) (lf 16107962512) (lf 16107962512)) (node (lf 3285391) (lf 747687700647411744) (lf 3285391) (lf 3285391)) (lf 1008923973335646294))) (node (node (node (lf 13221568645) (lf 954848888547246108) (lf 13221568645) (lf 13221568645)) (node (lf 7583637521) (lf 8265096208204882935862) (lf 7583637521) (lf 7583637521)) (node (lf 1117015867454570708) (lf 1103503968053215306) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3457353)) (node (node (lf 139273) (lf 105561572507688) (lf 139273) (lf 139273)) (node (lf 864796144030826654) (lf 136347495776314) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16040911075) (lf 891813890416492552) (lf 16040911075) (lf 16040911075)) (lf 3473785)) (node (node (lf 10537361555) (lf 8855301941074556616748) (lf 10537361555) (lf 10537361555)) (node (lf 48933166964805) (lf 9150539935839179931724) (lf 48933166964805) (lf 48933166964805)) (node (lf 2023635) (lf 891794094777696276) (lf 2023635) (lf 2023635)) (lf 125351036878859)) (node (node (lf 88858040197222780681601030) (lf 131948912115764) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933972254741) (lf 134702523645972) (lf 48933972254741) (lf 48933972254741)) (node (lf 3260685) (lf 828753601907441700) (lf 3260685) (lf 3260685)) (lf 1008892084880736284))) (node (node (node (lf 1122313) (lf 1080949679992946716) (lf 1122313) (lf 1122313)) (node (lf 30239992635415) (lf 963875879145439290) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832804045) (lf 8781280757807751200776) (lf 14832804045) (lf 14832804045)) (lf 3539285)) (node (node (lf 12013723795) (lf 1035945568885194792) (lf 12013723795) (lf 12013723795)) (node (lf 5033730115) (lf 8412634137495366893632) (lf 5033730115) (lf 5033730115)) (node (lf 16644882660) (lf 7969903241739952013320) (lf 16644882660) (lf 16644882660)) (lf 123154362793995)) (node (node (lf 120956816359564) (lf 1035922479409578028) (lf 120956816359564) (lf 120956816359564)) (node (lf 42336231399437) (lf 1035944469642133588) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523800631) (lf 7305793440084505690132) (lf 8523800631) (lf 8523800631)) (lf 9060286522)) (node (node (lf 1400875) (lf 116555346772020) (lf 1400875) (lf 1400875)) (node (lf 52232775721031) (lf 1103489671180615706) (lf 52232775721031) (lf 52232775721031)) (node (lf 3277079) (lf 7453376408669798318116) (lf 3277079) (lf 3277079)) (lf 774704906270769180)))) (node (node (node (node (lf 1138821) (lf 8412535038512355262492) (lf 1138821) (lf 1138821)) (node (lf 1062944631225090188) (lf 125352782102580) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8191327264458147414166) (lf 1103490771497566246) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3162411) (lf 8191327237512327004198) (lf 3162411) (lf 3162411))) (node (node (lf 81000834017446539126980612) (lf 116553870114856) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651826838) (lf 1080976068271767610) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1859683) (lf 747672307484590088) (lf 1859683) (lf 1859683)) (lf 3539301)) (node (node (lf 10256777044238822162438) (lf 1035922479140732972) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 117111747289283) (lf 1117004865827602504) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826572574767) (lf 7305604284502109274124) (lf 69826572574767) (lf 69826572574767)) (lf 9328721960)) (node (node (lf 12013838499) (lf 4832313396) (lf 12013838499) (lf 12013838499)) (node (lf 5302214727) (lf 1103464381204840456) (lf 5302214727) (lf 5302214727)) (node (lf 2007261) (lf 882806692101259286) (lf 2007261) (lf 2007261)) (lf 116553870278663))) (node (node (node (lf 1409359877) (lf 85770363158556) (lf 1409359877) (lf 1409359877)) (node (lf 12819226791) (lf 1035927976698921014) (lf 12819226791) (lf 12819226791)) (node (lf 12691792317210438565960) (lf 1103490773108179006) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3162431) (lf 7305793463174249873470) (lf 3162431) (lf 3162431))) (node (node (lf 1433745) (lf 7114014760) (lf 1433745) (lf 1433745)) (node (lf 434205) (lf 1035951066443415610) (lf 434205) (lf 434205)) (node (lf 195719848296484) (lf 828753600028393480) (lf 195719848296484) (lf 195719848296484)) (lf 3441009)) (node (node (lf 14563844233) (lf 1008900880973905964) (lf 14563844233) (lf 14563844233)) (node (lf 56630151028807) (lf 1117015860944044104) (lf 56630151028807) (lf 56630151028807)) (node (lf 974947) (lf 891813890684928012) (lf 974947) (lf 974947)) (lf 864785690750451723)) (node (node (lf 125905692565637) (lf 1026926274868150324) (lf 125905692565637) (lf 125905692565637)) (node (lf 5704933395) (lf 1103473177566429196) (lf 5704933395) (lf 5704933395)) (node (lf 3482023) (lf 972867685371379744) (lf 3482023) (lf 3482023)) (lf 1026943869403299936))) (node (node (node (lf 11074183301) (lf 7896161312436369653788) (lf 11074183301) (lf 11074183301)) (node (lf 11216124835161132302352) (lf 954863185017077814) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 14966939803) (lf 1103512765488545886) (lf 14966939803) (lf 14966939803)) (lf 3244363)) (node (node (lf 1187977) (lf 125351037042728) (lf 1187977) (lf 1187977)) (node (lf 864796144030826654) (lf 136347898544186) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16040911047) (lf 1071957875511640072) (lf 16040911047) (lf 16040911047)) (lf 3219847)) (node (node (lf 18143888236557) (lf 1116987273641525292) (lf 18143888236557) (lf 18143888236557)) (node (lf 1477229061188665412) (lf 8265105231896812109908) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 1728691) (lf 8191093040436098662420) (lf 1728691) (lf 1728691)) (lf 9329000500)) (node (node (lf 127005338427555) (lf 963882476215304244) (lf 127005338427555) (lf 127005338427555)) (node (lf 1531272257522401300) (lf 1103512760522489876) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211535) (lf 828755800930730020) (lf 3211535) (lf 3211535)) (lf 6715389547731715719196))) (node (node (node (lf 9740205138888510980100) (lf 94561892663336) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11437512780695877238806) (lf 105560230330426) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332690001999) (lf 6124985639985762959368) (lf 53332690001999) (lf 53332690001999)) (lf 3227993)) (node (node (lf 1220629) (lf 1117018059967332392) (lf 1220629) (lf 1220629)) (node (lf 13624713411) (lf 8265096213702441074752) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098570) (lf 5682263784414951669772) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 85765799510027)) (node (node (lf 12819095703) (lf 94566456573996) (lf 12819095703) (lf 12819095703)) (node (lf 182524098150412) (lf 1117009263874359380) (lf 182524098150412) (lf 182524098150412)) (node (lf 16712130791) (lf 8781532965983954173972) (lf 16712130791) (lf 16712130791)) (lf 7114014727)) (node (node (lf 783720904639398026) (lf 1008923970718318644) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 47834326425623) (lf 134703328296992) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195163) (lf 7969903257133114802212) (lf 3195163) (lf 3195163)) (lf 85766739230748))))) (node (node (node (node (node (lf 286725) (lf 1026906483658752028) (lf 286725) (lf 286725)) (node (lf 1417261) (lf 1117010363385823284) (lf 1417261) (lf 1417261)) (node (lf 119311441748167) (lf 1103473179177041956) (lf 119311441748167) (lf 119311441748167)) (node (lf 3211553) (lf 891813892429758502) (lf 3211553) (lf 3211553))) (node (node (lf 221195) (lf 1008900880973791272) (lf 221195) (lf 221195)) (node (lf 101717107859607) (lf 116553870278714) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321431) (lf 7969660047360073564168) (lf 15101321431) (lf 15101321431)) (lf 3342687)) (node (node (lf 14295408787) (lf 131948912394280) (lf 14295408787) (lf 14295408787)) (node (lf 15235342531) (lf 8265105220901695832128) (lf 15235342531) (lf 15235342531)) (node (lf 16175177933) (lf 828743704692031500) (lf 16175177933) (lf 16175177933)) (lf 1026906486007955484)) (node (node (lf 1297071879269613584) (lf 918834384642424884) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 121509793849541) (lf 9150593984532266614870) (lf 121509793849541) (lf 121509793849541)) (node (lf 16577650871) (lf 8191264177221939052564) (lf 16577650871) (lf 16577650871)) (lf 136347495383051))) (node (node (node (lf 1335431) (lf 864776894657544220) (lf 1335431) (lf 1335431)) (node (lf 516143) (lf 131948912394292) (lf 516143) (lf 516143)) (node (lf 1777753) (lf 134702523826218) (lf 1777753) (lf 1777753)) (node (lf 3211569) (lf 891817192172601406) (lf 3211569) (lf 3211569))) (node (node (lf 112711552966797) (lf 131948911951912) (lf 112711552966797) (lf 112711552966797)) (node (lf 136352328261814) (lf 116555346772026) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504023779) (lf 909801896485847048) (lf 15504023779) (lf 15504023779)) (lf 3539303)) (node (node (lf 14429905047) (lf 819749694074175532) (lf 14429905047) (lf 14429905047)) (node (lf 125907840311429) (lf 116555346772040) (lf 125907840311429) (lf 125907840311429)) (node (lf 110620845065368920025317422) (lf 828752500785184780) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 123154362794024)) (node (node (lf 12013887651) (lf 125351036928052) (lf 12013887651) (lf 12013887651)) (node (lf 7449862223) (lf 1103489669972656136) (lf 7449862223) (lf 7449862223)) (node (lf 1720444884563640382) (lf 7969885235038023893014) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1026932871938015243))) (node (node (node (lf 4630618117) (lf 8265006121918684200988) (lf 4630618117) (lf 4630618117)) (node (lf 4362461229) (lf 864791191127326774) (lf 4362461229) (lf 4362461229)) (node (lf 136904298930391) (lf 1103503967650562116) (lf 136904298930391) (lf 136904298930391)) (node (lf 3162439) (lf 8781541999571487998020) (lf 3162439) (lf 3162439))) (node (node (lf 1433759) (lf 918839882200645672) (lf 1433759) (lf 1433759)) (node (lf 35738356211759) (lf 1117018059967332410) (lf 35738356211759) (lf 35738356211759)) (node (lf 130307497435301) (lf 8191102041038283653128) (lf 130307497435301) (lf 130307497435301)) (lf 3391859)) (node (node (lf 118759605059732) (lf 1116987273641410604) (lf 118759605059732) (lf 118759605059732)) (node (lf 98531217821735768226848774) (lf 126452293746760) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 679987) (lf 7969885229540465754124) (lf 679987) (lf 679987)) (lf 9328607284)) (node (node (lf 1026915284114751620) (lf 105561572507700) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1761491) (lf 1103492968776024076) (lf 1761491) (lf 1761491)) (node (lf 3211529) (lf 104465953177632) (lf 3211529) (lf 3211529)) (lf 8456585223))) (node (node (node (lf 188423) (lf 954848891365916700) (lf 188423) (lf 188423)) (node (lf 3691405331) (lf 1008906380545622070) (lf 3691405331) (lf 3691405331)) (node (lf 1843421) (lf 6124949611188743929864) (lf 1843421) (lf 1843421)) (lf 3457357)) (node (node (lf 3422740499) (lf 112157300195368) (lf 3422740499) (lf 3422740499)) (node (lf 12953567416) (lf 1026926274868215872) (lf 12953567416) (lf 12953567416)) (node (lf 131407143297191) (lf 7453367386077380771848) (lf 131407143297191) (lf 131407143297191)) (lf 3441023)) (node (node (lf 1946329101) (lf 8412679162496524402732) (lf 1946329101) (lf 1946329101)) (node (lf 1663051) (lf 963886876946251860) (lf 1663051) (lf 1663051)) (node (lf 2023543) (lf 8781397857995132813332) (lf 2023543) (lf 2023543)) (lf 136347495333899)) (node (node (lf 1035927981531652230) (lf 1080976068271767604) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121510330671253) (lf 1103489670912180246) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178773) (lf 999900283352629284) (lf 3178773) (lf 3178773)) (lf 7822194192156302082076)))) (node (node (node (node (lf 286731) (lf 1116978477548339228) (lf 286731) (lf 286731)) (node (lf 368653) (lf 123152416636980) (lf 368653) (lf 368653)) (node (lf 119311441649815) (lf 1103490771363348516) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195173) (lf 1071957877524906022) (lf 3195173) (lf 3195173))) (node (node (lf 1269899) (lf 1080958476085461032) (lf 1269899) (lf 1269899)) (node (lf 100617327796375) (lf 7114129466) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690018337) (lf 6124994647185017716744) (lf 53332690018337) (lf 53332690018337)) (lf 3490145)) (node (node (lf 14295408773) (lf 864785690750517292) (lf 14295408773) (lf 14295408773)) (node (lf 46734412161093) (lf 8412724209487914467392) (lf 46734412161093) (lf 46734412161093)) (node (lf 15906480301) (lf 7453151215494289850380) (lf 15906480301) (lf 15906480301)) (lf 3489988615)) (node (node (lf 2617548835) (lf 1026920777309929524) (lf 2617548835) (lf 2617548835)) (node (lf 130305886871693) (lf 9150612004428334268512) (lf 130305886871693) (lf 130305886871693)) (node (lf 206716307161176) (lf 6125057705276382412822) (lf 206716307161176) (lf 206716307161176)) (lf 918839882200645639))) (node (node (node (lf 1597579) (lf 963856087936090140) (lf 1597579) (lf 1597579)) (node (lf 7449468971) (lf 131949851967540) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348809) (lf 134702926594110) (lf 53332287348809) (lf 53332287348809)) (node (lf 3473717) (lf 1071964475802632260) (lf 3473717) (lf 3473717))) (node (node (lf 385041) (lf 864791188308672552) (lf 385041) (lf 385041)) (node (lf 483381) (lf 1008923970718318650) (lf 483381) (lf 483381)) (node (lf 15504007331) (lf 828752500516749320) (lf 15504007331) (lf 15504007331)) (lf 3457387)) (node (node (lf 10134659209) (lf 819749697295401004) (lf 10134659209) (lf 10134659209)) (node (lf 1026932878448541828) (lf 1008923970718318664) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131957436235950) (lf 7231871351402665394188) (lf 131957436235950) (lf 131957436235950)) (lf 9060728872)) (node (node (lf 29139809902627) (lf 136347495383092) (lf 29139809902627) (lf 29139809902627)) (node (lf 16107962572) (lf 1103503963624030216) (lf 16107962572) (lf 16107962572)) (node (lf 3195139) (lf 891797393312579610) (lf 3195139) (lf 3195139)) (lf 1035944471588290644))) (node (node (node (lf 9463472261) (lf 8855301932278463594524) (lf 9463472261) (lf 9463472261)) (node (lf 7583670313) (lf 1116992771199664182) (lf 7583670313) (lf 7583670313)) (node (lf 15101272277) (lf 1103503967784779846) (lf 15101272277) (lf 15101272277)) (node (lf 3293511) (lf 8191327255104513048646) (lf 3293511) (lf 3293511))) (node (node (lf 2214731789) (lf 1035933474257109032) (lf 2214731789) (lf 2214731789)) (node (lf 11732696719620923932718) (lf 1117019159478976570) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 13208400242012121219142) (lf 7453250292487068925960) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3408249)) (node (node (lf 10404224881745549475850) (lf 8265006130714777223212) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 126457193447558) (lf 131949851967560) (lf 126457193447558) (lf 126457193447558)) (node (lf 2007251) (lf 7305604288900155785236) (lf 2007251) (lf 2007251)) (lf 117656804573236)) (node (node (lf 30239724216359) (lf 123151745351732) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728659) (lf 134700106776596) (lf 1728659) (lf 1728659)) (node (lf 3178765) (lf 999906875724562464) (lf 3178765) (lf 3178765)) (lf 864776894657396764))) (node (node (node (lf 1237127) (lf 1008892085552283676) (lf 1237127) (lf 1237127)) (node (lf 3557072917) (lf 105557948629050) (lf 3557072917) (lf 3557072917)) (node (lf 15101305045) (lf 7453115184498247565320) (lf 15101305045) (lf 15101305045)) (lf 3424597)) (node (node (lf 12013707411) (lf 1035944469373550632) (lf 12013707411) (lf 12013707411)) (node (lf 1581240) (lf 7822338327135587500096) (lf 1581240) (lf 1581240)) (node (lf 16712081639) (lf 7453376393276635529224) (lf 16712081639) (lf 16712081639)) (lf 9060024331)) (node (node (lf 86321998758028) (lf 8486529189186280128556) (lf 86321998758028) (lf 86321998758028)) (node (lf 13758980291) (lf 1008922873220038740) (lf 13758980291) (lf 13758980291)) (node (lf 8121147447) (lf 891813891221798932) (lf 8121147447) (lf 8121147447)) (lf 963870384875814966)) (node (node (lf 2751782921) (lf 1008922871206674484) (lf 2751782921) (lf 2751782921)) (node (lf 9003002017000365523092) (lf 1103512760656707606) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162391) (lf 7305793448880598712356) (lf 3162391) (lf 3162391)) (lf 774704904928591900)))) (node (node (node (node (lf 548899) (lf 7822239228152575868956) (lf 548899) (lf 548899)) (node (lf 95119165653132) (lf 125351439925300) (lf 95119165653132) (lf 95119165653132)) (node (lf 122609976533143) (lf 1103475378334548006) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260711) (lf 8781532975879558823974) (lf 3260711) (lf 3260711))) (node (node (lf 42334217805837) (lf 105557411659816) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925158) (lf 954875276826345530) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101321433) (lf 8191029983444245594120) (lf 15101321433) (lf 15101321433)) (lf 3424613)) (node (node (lf 1252030384766599174) (lf 963864884029063212) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 55531042086981) (lf 1026926276613275712) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129856929839) (lf 7231799293808627335180) (lf 62129856929839) (lf 62129856929839)) (lf 3892641803)) (node (node (lf 6644097059) (lf 1116992771199516724) (lf 6644097059) (lf 6644097059)) (node (lf 14832738445) (lf 125352782151780) (lf 14832738445) (lf 14832738445)) (node (lf 16711884985) (lf 7305658333195195957270) (lf 16711884985) (lf 16711884985)) (lf 963875882433953856))) (node (node (node (lf 7158066364012550996100) (lf 85769020981276) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11745452199) (lf 954863182198292534) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769429) (lf 134704671424600) (lf 66526963769429) (lf 66526963769429)) (node (lf 3424567) (lf 1071965575314260038) (lf 3424567) (lf 3424567))) (node (node (lf 1187979) (lf 117653516009512) (lf 1187979) (lf 1187979)) (node (lf 532525) (lf 1117010363385823290) (lf 532525) (lf 532525)) (node (lf 195719848542244) (lf 7969732104954111623176) (lf 195719848542244) (lf 195719848542244)) (lf 3309935)) (node (node (lf 14563860617) (lf 94562832302124) (lf 14563860617) (lf 14563860617)) (node (lf 1630279) (lf 1117010363385823304) (lf 1630279) (lf 1630279)) (node (lf 24696987758) (lf 828755799320117260) (lf 24696987758) (lf 24696987758)) (lf 94561892663307)) (node (node (lf 55528894341157) (lf 954868679756480564) (lf 55528894341157) (lf 55528894341157)) (node (lf 1728595) (lf 1103466580496564236) (lf 1728595) (lf 1728595)) (node (lf 3318163) (lf 101166075904032) (lf 3318163) (lf 3318163)) (lf 1035945571099918422))) (node (node (node (lf 10000375941) (lf 1008892084880998428) (lf 10000375941) (lf 10000375941)) (node (lf 11215908652483279650832) (lf 8412670160794827784246) (lf 11215908652483279650832) (lf 11215908652483279650832)) (node (lf 14967087259) (lf 1103512764146368586) (lf 14967087259) (lf 14967087259)) (lf 3490121)) (node (node (lf 270353) (lf 112155286896680) (lf 270353) (lf 270353)) (node (lf 105565935550638) (lf 8456585274) (lf 105565935550638) (lf 105565935550638)) (node (lf 15504007367) (lf 909828288926007304) (lf 15504007367) (lf 15504007367)) (lf 3506553)) (node (node (lf 711654513434574986) (lf 864785694911365164) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 40136939708425) (lf 8412724216084984234060) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023603) (lf 999880487445200916) (lf 2023603) (lf 2023603)) (lf 7113965575)) (node (node (lf 88859811084653856798556166) (lf 136347495497780) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1531272257522516036) (lf 1103489670777962516) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3293453) (lf 7231871364596804927524) (lf 3293453) (lf 3293453)) (lf 1026906483658653724))) (node (node (node (lf 40134925950981) (lf 85770363551772) (lf 40134925950981) (lf 40134925950981)) (node (lf 34638307581975) (lf 1008911876090232890) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832803997) (lf 5534689829625983565832) (lf 14832803997) (lf 14832803997)) (lf 3359063)) (node (node (lf 14161207443) (lf 1026943867054456872) (lf 14161207443) (lf 14161207443)) (node (lf 5033746499) (lf 8486421113790339317824) (lf 5033746499) (lf 5033746499)) (node (lf 16644964582) (lf 8191327221019652587528) (lf 16644964582) (lf 16644964582)) (lf 85765396856839)) (node (node (lf 10671579287) (lf 8855473077860397006892) (lf 10671579287) (lf 10671579287)) (node (lf 182524098199620) (lf 8855473099850629562452) (lf 182524098199620) (lf 182524098199620)) (node (lf 7986798679) (lf 7453367392674450538516) (lf 7986798679) (lf 7986798679)) (lf 112155286781963)) (node (node (lf 90067113590792198824411146) (lf 1080980466318344244) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 52232775720983) (lf 134701180551200) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293463) (lf 7969885242734605287460) (lf 3293463) (lf 3293463)) (lf 819740897712701468)))) (node (node (node (node (lf 1204357) (lf 8486322014807327686684) (lf 1204357) (lf 1204357)) (node (lf 129753983254668) (lf 126450951569460) (lf 129753983254668) (lf 129753983254668)) (node (lf 9076798002144061571222) (lf 1103492970520854566) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3195179) (lf 891813892698193962) (lf 3195179) (lf 3195179))) (node (node (lf 95118293082253) (lf 117653515960360) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953526455) (lf 1117004865827602490) (lf 12953526455) (lf 12953526455)) (node (lf 6913040483) (lf 101164196823048) (lf 6913040483) (lf 6913040483)) (lf 3359079)) (node (node (lf 12282159251) (lf 94565113954348) (lf 12282159251) (lf 12282159251)) (node (lf 125907840311491) (lf 112158642372680) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826438324327) (lf 747674506507845644) (lf 69826438324327) (lf 69826438324327)) (lf 112155286634507)) (node (node (lf 15235063971) (lf 112155286782004) (lf 15235063971) (lf 15235063971)) (node (lf 6375989323) (lf 134699301470216) (lf 6375989323) (lf 6375989323)) (node (lf 1941725) (lf 891813891356016662) (lf 1941725) (lf 1941725)) (lf 125353386082376))) (node (node (node (lf 2483101701) (lf 864776895194464284) (lf 2483101701) (lf 2483101701)) (node (lf 16040452263) (lf 1080963973643714614) (lf 16040452263) (lf 16040452263)) (node (lf 12691900407449987498056) (lf 1103500668712976446) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3309887) (lf 7969876249829001691198) (lf 3309887) (lf 3309887))) (node (node (lf 1302667) (lf 131948912001064) (lf 1302667) (lf 1302667)) (node (lf 368669) (lf 1080987063388209210) (lf 368669) (lf 368669)) (node (lf 15369789637) (lf 7231871349203642138632) (lf 15369789637) (lf 15369789637)) (lf 3457393)) (node (node (lf 14564139157) (lf 1026915279751823404) (lf 14564139157) (lf 14564139157)) (node (lf 56630687899719) (lf 123153758814280) (lf 56630687899719) (lf 56630687899719)) (node (lf 974931) (lf 909828289194442764) (lf 974931) (lf 974931)) (lf 918828887084204043)) (node (node (lf 94569074278532) (lf 1035933474257109044) (lf 94569074278532) (lf 94569074278532)) (node (lf 14430150867) (lf 1103475376589717516) (lf 14430150867) (lf 14430150867)) (node (lf 3514795) (lf 101166210138144) (lf 3514795) (lf 3514795)) (lf 1035951068658057312))) (node (node (node (lf 13221666949) (lf 8412670146501176623132) (lf 13221666949) (lf 13221666949)) (node (lf 1466419) (lf 963870384271835190) (lf 1466419) (lf 1466419)) (node (lf 122060556353738) (lf 5460866824533992112136) (lf 122060556353738) (lf 122060556353738)) (lf 3293515)) (node (node (lf 1204243) (lf 126450682888232) (lf 1204243) (lf 1204243)) (node (lf 105015575691422) (lf 918839882200711232) (lf 105015575691422) (lf 105015575691422)) (node (lf 16040911015) (lf 7231979435594699227144) (lf 16040911015) (lf 16040911015)) (lf 3416479)) (node (node (lf 15944730714125) (lf 8265096202707324796972) (lf 15944730714125) (lf 15944730714125)) (node (lf 1477220814650114056) (lf 8412679184486756958292) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1108019663920054450) (lf 828753600833699860) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 131948911951883)) (node (node (lf 127005875298467) (lf 1008918473160097844) (lf 127005875298467) (lf 127005875298467)) (node (lf 119311307530437) (lf 134700240994326) (lf 119311307530437) (lf 119311307530437)) (node (lf 3244303) (lf 855785095276511268) (lf 3244303) (lf 3244303)) (lf 774704901707366428))) (node (node (node (lf 79791760605864921497911300) (lf 864785690750451752) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 101717107957927) (lf 1080969471201902650) (lf 101717107957927) (lf 101717107957927)) (node (lf 69825498701911) (lf 828743704423596040) (lf 69825498701911) (lf 69825498701911)) (lf 3277145)) (node (node (lf 46732801187861) (lf 125352782102568) (lf 46732801187861) (lf 46732801187861)) (node (lf 14161584323) (lf 8412670166292385923136) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098538) (lf 666609712812425228) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 85771235573788)) (node (node (lf 14966579351) (lf 1080958477025542188) (lf 14966579351) (lf 14966579351)) (node (lf 13758980293) (lf 116556689129556) (lf 13758980293) (lf 13758980293)) (node (lf 16712130775) (lf 7453376399873705295892) (lf 16712130775) (lf 16712130775)) (lf 7114014731)) (node (node (lf 783720904639398026) (lf 1026938369496236084) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 52232641372183) (lf 134703462531104) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244315) (lf 8781623046772594769956) (lf 3244315) (lf 3244315)) (lf 918820090991247388))))) (node (node (node (node (node (lf 548869) (lf 1035913683047710748) (lf 548869) (lf 548869)) (node (lf 3020251173) (lf 117656200593460) (lf 3020251173) (lf 3020251173)) (node (lf 122610110881991) (lf 1103475378200330276) (lf 122610110881991) (lf 122610110881991)) (node (lf 3244321) (lf 909828290939273254) (lf 3244321) (lf 3244321))) (node (node (lf 352267) (lf 1026915279751708712) (lf 352267) (lf 352267)) (node (lf 135802102669479) (lf 117653516124218) (lf 135802102669479) (lf 135802102669479)) (node (lf 123710025162911) (lf 8191020976244990836744) (lf 123710025162911) (lf 123710025162911)) (lf 3408225)) (node (node (lf 117108525670547) (lf 131949851967528) (lf 117108525670547) (lf 117108525670547)) (node (lf 1613893) (lf 8412679173491640680512) (lf 1613893) (lf 1613893)) (node (lf 16175177901) (lf 7010429357724455305228) (lf 16175177901) (lf 16175177901)) (lf 1116978478555529244)) (node (node (lf 1297089471455658000) (lf 954863182198259764) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 130305886871749) (lf 9150611998930776129622) (lf 130305886871749) (lf 130305886871749)) (node (lf 2039929) (lf 8191327227616722354196) (lf 2039929) (lf 2039929)) (lf 8456192011))) (node (node (node (lf 1597575) (lf 85766739279900) (lf 1597575) (lf 1597575)) (node (lf 909359) (lf 136347495776308) (lf 909359) (lf 909359)) (node (lf 53332287348821) (lf 1103489672254357546) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244337) (lf 1071961177267748926) (lf 3244337) (lf 3244337))) (node (node (lf 6346382602072256233604) (lf 136347495333928) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 34638576050203) (lf 1080980466318344250) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 972852292208558088) (lf 15369789635) (lf 15369789635)) (lf 3359083)) (node (node (lf 100615985488019) (lf 7084369473998944649260) (lf 100615985488019) (lf 100615985488019)) (node (lf 125908377182341) (lf 1080980466318344264) (lf 125908377182341) (lf 125908377182341)) (node (lf 110621361578709332299202606) (lf 7231862344203410636812) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 126452897726504)) (node (node (lf 15235113123) (lf 126450682773556) (lf 15235113123) (lf 15235113123)) (node (lf 16175079629) (lf 1103490769484300296) (lf 16175079629) (lf 16175079629)) (node (lf 1720444884563509310) (lf 8191246163922941165590) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 112157300195339))) (node (node (node (lf 2483200005) (lf 8412580074508629049372) (lf 2483200005) (lf 2483200005)) (node (lf 4362461225) (lf 8855301946572114755638) (lf 4362461225) (lf 4362461225)) (node (lf 15101272279) (lf 1103512763743715396) (lf 15101272279) (lf 15101272279)) (node (lf 3211591) (lf 7969903274725300846660) (lf 3211591) (lf 3211591))) (node (node (lf 783713206245867654) (lf 954868679756480552) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 69823350956087) (lf 125352782102586) (lf 69823350956087) (lf 69823350956087)) (node (lf 9003074083391570215076) (lf 8781397851398063046664) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3506547)) (node (node (lf 118759605059720) (lf 94566456180780) (lf 118759605059720) (lf 118759605059720)) (node (lf 98531217821735768159698950) (lf 131948912394312) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1666396739890462770) (lf 7231799298206673846292) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 9060286516)) (node (node (lf 125355869642884) (lf 112155286896692) (lf 125355869642884) (lf 125355869642884)) (node (lf 14430134467) (lf 1103500665357533196) (lf 14430134467) (lf 14430134467)) (node (lf 3227913) (lf 107764488110112) (lf 3227913) (lf 3227913)) (lf 774704900767809564))) (node (node (node (lf 319495) (lf 8412679153700431380508) (lf 319495) (lf 319495)) (node (lf 12282388643) (lf 1026920777712959542) (lf 12282388643) (lf 12282388643)) (node (lf 1810645) (lf 828739306377019400) (lf 1810645) (lf 1810645)) (lf 3490125)) (node (node (lf 5570224147) (lf 963886874261880872) (lf 5570224147) (lf 5570224147)) (node (lf 12953567416) (lf 1035933474257174592) (lf 12953567416) (lf 12953567416)) (node (lf 9076870067985174806694) (lf 7969876220142187741192) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473791)) (node (node (lf 86322065875085) (lf 963864885371519020) (lf 86322065875085) (lf 86322065875085)) (node (lf 12175202411205714526218) (lf 8412724220483030745172) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8523817079) (lf 7231889370199221420052) (lf 8523817079) (lf 8523817079)) (lf 8456142855)) (node (node (lf 8486322024707295297670) (lf 1117004865827602484) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9003002018649834406084) (lf 1103490770423824406) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195157) (lf 1071957877390688292) (lf 3195157) (lf 3195157)) (lf 8264916049926136627228)))) (node (node (node (node (lf 548875) (lf 85770363109404) (lf 548875) (lf 548875)) (node (lf 95119232770189) (lf 1080987063388209204) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609976631495) (lf 1103492970386636836) (lf 122609976631495) (lf 122609976631495)) (node (lf 3162407) (lf 7305793449980110340134) (lf 3162407) (lf 3162407))) (node (node (lf 1400971) (lf 1116987273641295912) (lf 1400971) (lf 1400971)) (node (lf 105015642742935) (lf 131948912115770) (lf 105015642742935) (lf 105015642742935)) (node (lf 193520556818520) (lf 828744803935240200) (lf 193520556818520) (lf 193520556818520)) (lf 3514795)) (node (node (lf 117108525670533) (lf 94562832252972) (lf 117108525670533) (lf 117108525670533)) (node (lf 55530505183301) (lf 8855446067257749012544) (lf 55530505183301) (lf 55530505183301)) (node (lf 62129856929895) (lf 7969660049559096819724) (lf 62129856929895) (lf 62129856929895)) (lf 3489988619)) (node (node (lf 2885984291) (lf 1035927976698888244) (lf 2885984291) (lf 2885984291)) (node (lf 14832738501) (lf 1035951068054077536) (lf 14832738501) (lf 14832738501)) (node (lf 25233924184) (lf 828752501456273430) (lf 25233924184) (lf 25233924184)) (lf 918839882200645643))) (node (node (node (lf 1335443) (lf 1008892084880883740) (lf 1335443) (lf 1335443)) (node (lf 4228243495) (lf 136347898544180) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769431) (lf 134703329247300) (lf 66526963769431) (lf 66526963769431)) (node (lf 3506485) (lf 909835988728627270) (lf 3506485) (lf 3506485))) (node (node (lf 647185) (lf 100064014286888) (lf 647185) (lf 647185)) (node (lf 483373) (lf 1035945568885194810) (lf 483373) (lf 483373)) (node (lf 1035953273856082082) (lf 7231862342004387381256) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3506539)) (node (node (lf 12416376981) (lf 8855256905078282829868) (lf 12416376981) (lf 12416376981)) (node (lf 1026937276495052932) (lf 1026938369496236104) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131957436235950) (lf 7305658327697637818380) (lf 131957436235950) (lf 131957436235950)) (lf 8456044555)) (node (node (lf 29140078370853) (lf 8456192052) (lf 29140078370853) (lf 29140078370853)) (node (lf 15034056848) (lf 1103512759717183496) (lf 15034056848) (lf 15034056848)) (node (lf 3227907) (lf 828753601236353050) (lf 3227907) (lf 3227907)) (lf 116555346771979))) (node (node (node (lf 10000343173) (lf 9150449837458353291292) (lf 10000343173) (lf 10000343173)) (node (lf 7583834157) (lf 918834386655871030) (lf 7583834157) (lf 7583834157)) (node (lf 16711885013) (lf 1103512763877933126) (lf 16711885013) (lf 16711885013)) (lf 3342663)) (node (node (lf 139277) (lf 105560230330408) (lf 139277) (lf 139277)) (node (lf 106115691372719) (lf 126452293746746) (lf 106115691372719) (lf 106115691372719)) (node (lf 13208400242012121219110) (lf 855785093397463048) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3424633)) (node (node (lf 1270030489893355530) (lf 8412580083304722071596) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 126458200121478) (lf 136347898544200) (lf 126458200121478) (lf 126458200121478)) (node (lf 2007219) (lf 101165002129428) (lf 2007219) (lf 2007219)) (lf 123154362794036)) (node (node (lf 56628540153895) (lf 125351037042740) (lf 56628540153895) (lf 56628540153895)) (node (lf 1744981) (lf 1103472078591655956) (lf 1744981) (lf 1744981)) (node (lf 3195149) (lf 909835981346619424) (lf 3195149) (lf 3195149)) (lf 85766739132444))) (node (node (node (lf 1368199) (lf 9150593952646429409308) (lf 1368199) (lf 1368199)) (node (lf 1387137825643986964) (lf 918839882200645690) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101305037) (lf 7969624018563054534664) (lf 15101305037) (lf 15101305037)) (lf 3473749)) (node (node (lf 14161191059) (lf 116555346772008) (lf 14161191059) (lf 14161191059)) (node (lf 1597507) (lf 7896125303430559924288) (lf 1597507) (lf 1597507)) (node (lf 16712081637) (lf 7969885227341442498568) (lf 16712081637) (lf 16712081637)) (lf 112159246352395)) (node (node (lf 120956816408724) (lf 9150611975841031946284) (lf 120956816408724) (lf 120956816408724)) (node (lf 112163810721930) (lf 9150611997831264501844) (lf 112163810721930) (lf 112163810721930)) (node (lf 8523800679) (lf 999900282278887444) (lf 8523800679) (lf 8523800679)) (lf 1116992772206690358)) (node (node (lf 2751766537) (lf 1026937269984591924) (lf 2751766537) (lf 2751766537)) (node (lf 9003002018649834291348) (lf 134700509429786) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211543) (lf 7969876235535350530084) (lf 3211543) (lf 3211543)) (lf 8855211860285916020764)))) (node (node (node (node (lf 77978150488493595035746308) (lf 7896026204447548293148) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129753983303844) (lf 1080989262411497524) (lf 129753983303844) (lf 129753983303844)) (node (lf 135804116066455) (lf 134702523793446) (lf 135804116066455) (lf 135804116066455)) (node (lf 3309863) (lf 7969885243834116915238) (lf 3309863) (lf 3309863))) (node (node (lf 80999653353768227677749252) (lf 4832264232) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076653869361651925142) (lf 1008918473160097850) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305049) (lf 693629111553441800) (lf 15101305049) (lf 15101305049)) (lf 3457381)) (node (node (lf 1252047976952643590) (lf 1008900880973856812) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 97926090784102505085681668) (lf 8855473088855513284672) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 69826572574823) (lf 828747003226963980) (lf 69826572574823) (lf 69826572574823)) (lf 9328607272)) (node (node (lf 11208532131) (lf 100064014286900) (lf 11208532131) (lf 11208532131)) (node (lf 15906480269) (lf 1103458883646619656) (lf 15906480269) (lf 15906480269)) (node (lf 1121531563521802424) (lf 8191102048734865047574) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 963875879145439243))) (node (node (node (lf 1089541) (lf 1080949679992553500) (lf 1089541) (lf 1089541)) (node (lf 12819226795) (lf 1008906378532044854) (lf 12819226795) (lf 12819226795)) (node (lf 66526426865737) (lf 134705074077790) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522871) (lf 999917876880851032) (lf 3522871) (lf 3522871))) (node (node (lf 1187975) (lf 123151745237032) (lf 1187975) (lf 1187975)) (node (lf 532509) (lf 117656200593466) (lf 532509) (lf 532509)) (node (lf 1603336999258325028) (lf 8191093033839028895752) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3375473)) (node (node (lf 14564139159) (lf 918828887084318764) (lf 14564139159) (lf 14564139159)) (node (lf 47833655337027) (lf 117656200593480) (lf 47833655337027) (lf 47833655337027)) (node (lf 1974511) (lf 855785093665898508) (lf 1974511) (lf 1974511)) (lf 94567328596012)) (node (node (lf 88253503491431971867082756) (lf 963875879145439284) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 5839167571) (lf 134699569905676) (lf 5839167571) (lf 5839167571)) (node (lf 3350935) (lf 882795691481792544) (lf 3350935) (lf 3350935)) (lf 1080981567373705302))) (node (node (node (lf 11074117765) (lf 1116978477548503068) (lf 11074117765) (lf 11074117765)) (node (lf 11216124825265393434640) (lf 954863183674900534) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 14832722075) (lf 1103503968992739416) (lf 14832722075) (lf 14832722075)) (lf 3162443)) (node (node (lf 9731940489) (lf 116553870278696) (lf 9731940489) (lf 9731940489)) (node (lf 105565935550622) (lf 1117024657037197370) (lf 105565935550622) (lf 105565935550622)) (node (lf 15504007335) (lf 972878683709308936) (lf 15504007335) (lf 15504007335)) (lf 3539321)) (node (node (lf 1286173) (lf 954857684640268332) (lf 1286173) (lf 1286173)) (node (lf 48933166964745) (lf 9150611993433217990732) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859795) (lf 828752501322055700) (lf 1859795) (lf 1859795)) (lf 9060565044)) (node (node (lf 88859811120685952419553286) (lf 8456306740) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1531272257522515988) (lf 1103490770289606676) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326221) (lf 7305658340891777351716) (lf 3326221) (lf 3326221)) (lf 85769020833820))) (node (node (node (lf 40134926016521) (lf 1116978477951549468) (lf 40134926016521) (lf 40134926016521)) (node (lf 11437512784544503578662) (lf 1026926274868150330) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832738461) (lf 5682263782215928414216) (lf 14832738461) (lf 14832738461)) (lf 3408215)) (node (node (lf 14161240211) (lf 1035951066443415592) (lf 14161240211) (lf 14161240211)) (node (lf 5570617411) (lf 8855355995265201438784) (lf 5570617411) (lf 5570617411)) (node (lf 16644964580) (lf 8781623031379431981064) (lf 16644964580) (lf 16644964580)) (lf 85765396856843)) (node (node (lf 12819095707) (lf 1035922480751755308) (lf 12819095707) (lf 12819095707)) (node (lf 182524098199564) (lf 1035944470984310868) (lf 182524098199564) (lf 182524098199564)) (node (lf 7986798647) (lf 7969876226739257507860) (lf 7986798647) (lf 7986798647)) (lf 125351036928011)) (node (node (lf 90068884478223274941366282) (lf 1117009263874179124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 48934106488855) (lf 134701314785312) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326231) (lf 8191246171619522560036) (lf 3326231) (lf 3326231)) (lf 85765799706652)))) (node (node (node (node (lf 1335429) (lf 819740901202378780) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 1080990361923141684) (lf 1433647) (lf 1433647)) (node (lf 9076770979996205891734) (lf 1103500667102363686) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3309867) (lf 7305793452179133595690) (lf 3309867) (lf 3309867))) (node (node (lf 95118293049477) (lf 123151745187880) (lf 95118293049477) (lf 95118293049477)) (node (lf 136902151184567) (lf 112158642372666) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181475939) (lf 855758700152094728) (lf 7181475939) (lf 7181475939)) (lf 3408231)) (node (node (lf 14429642899) (lf 1080958476085526572) (lf 14429642899) (lf 14429642899)) (node (lf 125908377182403) (lf 963886874261880904) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076833839) (lf 101164465258508) (lf 61030076833839) (lf 61030076833839)) (lf 116557292929064)) (node (node (lf 11476983971) (lf 116553870164020) (lf 11476983971) (lf 11476983971)) (node (lf 7449731147) (lf 1103472077786349576) (lf 7449731147) (lf 7449731147)) (node (lf 16376496348) (lf 972878684648833046) (lf 16376496348) (lf 16376496348)) (lf 126452897726536))) (node (node (node (lf 4630585349) (lf 7527136358968959959068) (lf 4630585349) (lf 4630585349)) (node (lf 16040583343) (lf 1116992771199549494) (lf 16040583343) (lf 16040583343)) (node (lf 123709622509781) (lf 1103490773510832196) (lf 123709622509781) (lf 123709622509781)) (node (lf 3350935) (lf 7969885257028256448574) (lf 3350935) (lf 3350935))) (node (node (lf 1433739) (lf 136347495383080) (lf 1433739) (lf 1433739)) (node (lf 1564735) (lf 1117015860944044090) (lf 1564735) (lf 1564735)) (node (lf 15369789605) (lf 7305658325498614562824) (lf 15369789605) (lf 15369789605)) (lf 3482023)) (node (node (lf 14564139145) (lf 1035922479140782124) (lf 14564139145) (lf 14564139145)) (node (lf 98530627489893313900199942) (lf 1117018059967332424) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 974899) (lf 1071957875780075532) (lf 974899) (lf 974899)) (lf 1026915279751708683)) (node (node (lf 125355869642914) (lf 105560230330420) (lf 125355869642914) (lf 125355869642914)) (node (lf 1745107) (lf 134702523580428) (lf 1745107) (lf 1745107)) (node (lf 3547567) (lf 882796790993436704) (lf 3547567) (lf 3547567)) (lf 1117015861950873696))) (node (node (node (lf 13221798021) (lf 8486457122796149047324) (lf 13221798021) (lf 13221798021)) (node (lf 3691421747) (lf 8412724203990356328502) (lf 3691421747) (lf 3691421747)) (node (lf 122060556353690) (lf 5682227753418909384712) (lf 122060556353690) (lf 122060556353690)) (lf 3342667)) (node (node (lf 1543675923) (lf 7114129448) (lf 1543675923) (lf 1543675923)) (node (lf 1581121) (lf 954868679756546112) (lf 1581121) (lf 1581121)) (node (lf 16577781959) (lf 7305766411889671651336) (lf 16577781959) (lf 16577781959)) (lf 3359103)) (node (node (lf 18143888187405) (lf 8412670155297269645356) (lf 18143888187405) (lf 18143888187405)) (node (lf 12101460469257547055112) (lf 963886875604074580) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 2040053) (lf 7231871355800711905300) (lf 2040053) (lf 2040053)) (lf 131950724382772)) (node (node (lf 819750800901554310) (lf 1026932871938015284) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117112149942421) (lf 1103472078725873686) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260687) (lf 882806693040783396) (lf 3260687) (lf 3260687)) (lf 7084324429206577840156))) (node (node (node (lf 9740205152083120300038) (lf 94562832187432) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 101717107957911) (lf 1116998268757737530) (lf 101717107957911) (lf 101717107957911)) (node (lf 69825498701903) (lf 7231790284410349322248) (lf 69825498701903) (lf 69825498701903)) (lf 3211615)) (node (node (lf 46732801122309) (lf 126450951569448) (lf 46732801122309) (lf 46732801122309)) (node (lf 15235326147) (lf 8855392024062220468288) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545428901930) (lf 6051198665889813790732) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 954848891969896476)) (node (node (lf 14966841503) (lf 100059450884148) (lf 14966841503) (lf 14966841503)) (node (lf 14832738507) (lf 1080980467258097748) (lf 14832738507) (lf 14832738507)) (node (lf 16712130743) (lf 7969885233938512265236) (lf 16712130743) (lf 16712130743)) (lf 131948912001031)) (node (node (lf 95669055742090) (lf 1035945568885194804) (lf 95669055742090) (lf 95669055742090)) (node (lf 65426780905495) (lf 134704670638112) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277083) (lf 828755801064947750) (lf 3277083) (lf 3277083)) (lf 954848888547082268))))))
set_option maxRecDepth 524288 in
private def p27074 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b6c30645478d8e151a2d8c6c30a8d005e2d880168b5f16bc00b45ad8b5a005a2d4c5a9002d3cce06880631e653dde11b82029eeb038c08ac06502293ab62be8eac83f7023c0fd4f7380be10827b8c0db076502ae04580aa83bf01bc0ef436f81220dba0f3c06f03cd078e03781e283c301bc0f041e580de0792101c08f040507f604781fc8403023c10043e98ac60fa21a6c071069904ae036812a8153022c05440a78116029a263c561098d0fbe2b183ee87d7158c1f543e78ac60f9a1f6c56307d9165e2af859682ab02340aa434f80e20d3a7b7c3011cd93db606d8ef29ca301bc7284f6b847e031a30dc61b03ed3cce79980789df7034c77d4f698a12167a7b3c50d042d3d9611280d505c20952796c06704ea3cb21a8c07106a118f6341863c8cbf18fc32f45f98db217e27b1c083019e082c02180969ec3037c08a4f5f8366397a7aec23d1eb301bc7ac45df832e070a059c5df01650206012801f010116de2db809a8bd71acc2f54f5b85c206127acc4dd03c13d5e32285c29e3301bc78c4eb9840a3ae27aac37107613d0e362869e9ddb0bd47a1460f8c1e02ca483c6470cb31b6c32c490581663bb408b49019202241428e89069ea70b840c44f51836e0acc12a4f4f84ea185a298c4db0a613d3613a8efc9e9703240634f498072026a7a3c48b075d178e2f180b29e8b018c08b4f4389f20daa2ecc5d9016507fe0ff81d48d8b1b7436285469e83066410e48ab858622aa79fc06303d600f403c42cb84560a9c1654f3d8b8e189a77ac0d103da088c30b4ecb85c2096a30bc0631dea1a0c30b81d3002200147654ef580c6172c2fa8ef48c1f183c0eb4f3b8be217f230fc6830c3d3b6e0478eda9e73066410c464f8c7e193a79bc2ad104d16de2db80b29e6b015c10781990379176e2ed80b29daf0a9c0598ed702993c560478f149e673c040c24f3180c6032c04b807b1e5f171c2e84f2d81c604520fac2a703e93cae4eb82ad15253ca604381f49e233c44793c2b3055626a2792ca25055a2b42788cf1114f52b561568ad49e3f3c7c4d44f23855e26a2790c2ad12813c7e15589be9e3b0ab41598a7a8c731b7431c4f1b80c603440c281150be2181a2eac61f0d06175278cc4e3069d3c5e2718e68906b0ab441a4f15833e08d41014f13857e0baa174c2a305d13c4615689be8d9f1b4436745e18bc202ca335c6dd0cd539ce45d82ad1145186e30d8e7304a93c3e2b8847d0b4d3c360bb82dc8dbf1b8436f8ea08bcf179c36d85c49e171f64784c2ad0fb93b564a082ad123918760fb80b31daa1872783c6d90c353c1615689229e0705fc06346138d92184a780c6070b8f1b242e34eff82b2061277dc06703da3bea77ec06501663bb408d4efb807601e22e7c6db0b9d3ae675c82569df3395c3484ec18a8e3b043484eeb8db61872307ceeb0c2516de2ec86d90b9916d6067820b04ad16ae32780b30b6e178a003c60f0c2e16ac2da85c30c9a001a2eec5dd0165001e003807c8c931b243244ef785ea0ff41a34ef580f2000c08a4ef380a21082774cee9016518962e786db0c493bc604880c69ddf3bb405945b38b6602ca2f8c6c90be13bb62f88eeb8d9217722d9c5b30bbd3ba62f082590c5316d43144007800e0d022f6c6d90bd93b9e032803d01a23b9603c8eb781663adc2e14ee3847601bc14081de8bff1acc2ff4b8383662e0a2f9c04d1ccd16ce2d985f302293b1e763860e9dc31b643074edf853a0bb22fdc6db0bf53b7610c821d011e08dc76dc1990405191636c86449db302cc76bc5fb1dab1b6c2ed4ed38c06061a768c0d51d9f06140598eb70c053b362f986b30c293b2e08a80791d9317b4763c6d90b853b163028ec38db6179a760c6e10d85071e04781c69d7f16d430b4ebd8dc61aa636e86a883ff185c05985b50bc1071e11b81fe837f06fc00f81c69d77095475cc0b30c463ade36c85d88d7b01bc11d819703bd16ee2dd86bc9d6b0bb416c4eb38b1216e636785b90d7614d22e0c5670b821692758c021006606f2757c0531ccd39662b38e5885af159c2c542d585ae031416a463788723a122dfc5bf0c6d3ab62b184410b2d068e0d081a30ab93aae1eb85bd8ce216342de86d49d533a5c2e0c5c10dbd3a9e09282989d4b15a42c44ea381f6050a750c5670b4d3a7e366862b8dba18aa2e0c5c10d96163214fc57f0abe0a7c2cb4e9d927a0ab448c4e9b8ace163274cc19b00693a5e2b985a68c671b843194e95891e19ac36e86869d27158c1de844308ea042c1f44e9185662462747c4690b3d19b6368866c9d1b16e431a82789d17100433486758dc219d2744c54b1cc107ee11b81fa9d0f168c29a86df0dc21ada742c5891d07123c740c6cf0da21a2273fc573058e09da73ec4291cf70edc1ea4e79803a00c41954e77882a103c07c4e7584ae183c739c6d90c4518ee36c863a869701c41a68581069539c63258e6f8d6617ca26ac071069a067626a84df0ab9066e0cd819d0ab939b6038834a884301ac040441b8842154c20d4e6b8926167a734c07105f20d32733c06b01b60202732c06b0699398e286854d1cc311dc2cf4e5f8b1612d472ec6cd0d271b743494e5b88de167a72cc58b0b4a1b2c72bc6e10dbd395621c858e9ca721341588a7c87870f041e180349ca3067c11a81e69c9f393c217843115c5393e57084391609) (q (ReplayFast.packedGroup 6 0xb24754466988ee02940b945658cd219b415582ad2046409481082ad05620aac2bf857d0af615942a989bd136e1fe44c089b908e20b24130845109320fa423c89b51d2e0edc4df86e309461b12812c57f0cda0aac15882ad055e408c2be857b0aca152481089bd136e1fe44c0890d08fa0b2478786e90d1a40942cf85072065409623a90251369408e81089c48cdb40842bd90230afe15f42b28549207e19b415a82b70566242c3fb89a112fe0b1c81889a308fa3c3c374868d2072167c23a9025133d40c633682b3056e1fdc15a890b207e15ec81185650a9211c4814859f08f240e2336d03f133240c43368a74a0630ae449982bb104a15f4539857b204615942a4847d208a168c374868d206a167c283903114f9411628e8a7aa06b11d45389025884e123a336c999057224cc15d8825207e15ec811854908e2167c28390488cd315f42b280fb204a40d4810903f0cda411415d82b3104a29cc53e810b0a2e29c4334904b14e919a6815847d0cd2395c2d1504ba04a40d4810903f0cda4114159904994fa145c15d88250aca40a4823c4791d0d41163369035204240fc81280fb0afe15f42b28549134225fc4d58999058e145c15a82b70b4a242c3fb86e3021619ac4cf902b076e268c1ec84710b3e1434285899d062a2692336d035204240fc07d857f0afa152482289a112fe266416382b5056e242c3fb85070216167c4cf84710cda268a822d0352042152415d82b90566209449990438a0e4106235859ea07f2a0415989aea07b26bc15c8946a0770ae449d50398a0e40c44d5503789de0eb281ad02520420abc15682b1055603ec2bf857d0aca152448689810ff227144db82c9021626d433689b908a211c42cf84990a0e11e4819c9c12063145c743502f893a12d2815c3b7084e0f5a336c3b70cd940962bd902b204940b634686e8a0570ab41559021137919b62138f0f07ae19b4372502988a2409e2388498a04b15ec811c9a7056629e4810c2a305d9407e23683e6a03b0f1422f501b81d6055280cc5110b49405e1df83e6a02b112c80750138546165a199c30106990ca619480210665404606c80aaa01f119c1df83e8a01b1b3474d500b8cd61a4c259854107a940261db866b07a9401e2b0859ea00b0efc1f650038cc61a1a800c1250b0a108a7ffc3bd07d53ff623c85a29ff70ef41f44ff98642131a27fc51109fd3fde335847d1feb1a1c2474ff38d9a16327f8c5611ed11a2634386890cd61b3c1eb853d0b193fbe25484a700693fb621a83d701f605ca7f5c10b07d13fa609e816e9fcf06640fe4fe58112020c1bb4fdf8112021c7ef4fe38d9e1aaa7f0c3ab018d3f7e24f85009e1b08dc7864fdd80ce19343248ebf1fb7177400681d49fb302241cf85d89faf00740de4fd585f239b27a1cf43099d3e560c28f95012d3f4e02c80a89fa3016c0e1407d86823d5c03e4f61808201940668fcf1ec217b42e64fcf82be025a7e6c56103853f2e0678373008a16da7e4c47102e53f1e01f835506823d5c03d4fc5809a02a27e1c17501e205527e0c50d07313efe04b8f95030d3ef602984209f7709d408a4fb989860cb27dbc3c508ca121422e4fb585f23ece20a8e6c9f63125c2cf44af895e15727d7c4731f5b158c2cf4fab88ea167a7d4c3050606157276bc08704563b5a7d3c205037d3e962b081be9f473cbc04c4ed38bda3b4a0a6c2a702993e86283821a9f3f14147304f9d82fe3daa7cdc2f1067d3e660bd806d1ed53e5e0c380991f2b173c3024f93812e04047c8c5e90ba13e3e76681d685ff171c2f485f105fe01ea2eac0d502be01042ea4f8d88e60fa22eac2090ba93e2e01c80789f13045c76681d8802f39bc00b4f878a72167a7c2c0d902d60e540544f8384e20a927c0c03306593dfe2af859e82370ff408d4f7d8bb23b4a7bdc3d302053cee08b8f3b029d17ae2f580169ef3084c2cf4f4988e6167a798c23f05b53bde261832e9ddb0b7c1524ecb872a167a370c2df05a51b7604b86c78d8e174236dc5c700fd1b6606c839301551b4617c832e8bab025c2ea81f68c37021c103818f0c350bfe0818429022d0bf617f82fd0ab91b2603c8ec91ee91b1e2e380788d871a34247429b855a0402149c2930aaa0a6a30dc2210c3516de04185b683ff019c0ff460f80ce183a003c069000d07d604381f48d7f089476546b581123bb2359c39d1ded1ab60418f308d43020c7a4469580b606f203ec06300f901e6031807880f7018c03d407f80c601fa0a6c0850299074e03381d28137020c04d41f7810e07da0a7c085029d05460428150868701a41a1434180d20d0204bc083012d0da60448368867f01a419f434780d20d1a1a2c0690689076603381d883ab019c0ea41d780ce075a08dc0650235045e03281168233019408c436781120d9a04cc08301310dae044836a83f3021c0fc468f8da21a8231ac6d10c6919ee36886948cc71b7433145af8d9216ba32bc6c90cf517a636485e88bb31b642ec45a98db216a2320c6d90cad18c632086308c33190430c468d8d1e1a32338c68f0ce1199e34786668cab1a3c32a46a78d7e1ab2351c6bf0d45199635f86648ca71afc32946978d7e1a5a2d8c6e10b611a7637086a68d0b1b8434e463f8c7e1a12341c6830d691a0635986808cfb1acc33e46098d6618222d6c6db0b59190e36d86428c1b) (ReplayFast.packedGroup 6 0x1294263471f8e3e35d409e8eb906ae35ec72550d1845e3d3a725c0b707663ae41ab83551aea1d34037802521da1f0c8688e4b21d643be2618fd09c97423472550ed80de00942748fd121d71cac874c1ef03da3762868c35706aa02dc03784cb183e43447084eb99aea1d3475c8763887210cc3d8810b0ec60aec3834eb98e9a01c40378eb91c2d439e21c8433085a1ee43d885810f2943963d6859ea1a30ebc3d690d0a1b735ec3e14d758e9a02dc6ba83af21b6109421c8433085a1ec43dc90e388e63fea870c3831a15436e03780711ac23ae60f68eb89aeb0d546b3cd751acd3ae63958d7b9d06163a6bac0270032158c2b0832f17a9359e05b83af0766423403790db1abe35ec06981ed1ace437c6ba4d6780de357c2658231074602dc1d78371076614cc0618061004a022417a865d09f2359c75c81fca1bf0dfc7c350dd80723b9238fc0b700e21c7c6b68bd307660ebc1aa8d6b21b70e3c7c3471f80da01ac0a3871f0e9a114c1f1806f21b643341aa90d8a1b701ac038908d212e02dc1d98533075e030486784891c55433e1b8807100de01841aa803f1c0a372411880d100f2170c2e285cb1fb2173c3148e2f04b60e0c0c180991a751c7e21284431f8e0d54037871f219e3bdc86cc1ed1c053bde01380191ded433e0f690ce8e3f1d34344c72b0d121c7a863d0c7001e0d1a866c07100de432c7024fc780e230c43e04dad8986428a6d3c15f1b4d346e68d8dad02ba348a68dc15f02b2346a7c8c275045e3aa271cc5ab068d38de1ee84529c370bd41b34e1988ce167a63bcc9718f231740ad8c76992f3864630815d192d38660af815918bd375e01380190a0a13041964da781323e440814da18a0a0dba6cbc015000a01f23dbc49d09651dce15687728edb1edc276876c9b1b142c2cf47b584be1ed264ac3f71b191e7e1788fc68ed707bc6eb474d8f3e1d343b58c9499ef01c40358cf7099633ba64ac0c100e201b486c84888f6b127481785771d811e56038806d077a107a3b5c0c10afa1222393c4cb03d21c9a3a6c79f0ed601bc70d874d0f2a07b43cf80710ed639343a68da109da1c6419e87268ed71e7c3a687950f6a01c4037806d192a365c6d383570542368438c876b09da433264ac74d07ee1e7c3ca8c950e4a10b438c4c9580de01c40f68e188f2b01c4036806b19ea32541fb8cf08e9b1ed4151806d0f3e01c420d879505661d323dac79f1c721ed26d0c0b707651ed60368071083601bc71b8e331b42382c1fb85970af615fc3b6c7b50eda073c39150d9878a107a71cc0c120d212223e0c0b7075e3a3c3d6c0b7076614141d7479f88921654060806f0912382c3cf80c109121654038908d1c66132c71c479f8b2a03042278449091202dc0138019076613b4277879f0f5a1f0419783131c55435e2d386c30dd1435600c80250a1214340e250d38cd60f6a868c38f0b3d433e037806b197607bc6e950cd839e1e7a865c07100d607b466950a3803200940e14ff5a1463fd2846c0b721193d262828f48a19316147d450c784463f72862c22303fd001e00381d4a18711ac0b950c185e20d4c19f50bf831a42f611881d4a1770084013802d00660f0c1f550b989c6418a85bc227019e177285ac1a303bd19761b485250d061972859c0b7016a0bec02e80349e77038c0ac8f3aa1630acc4d5402b80de078401580c6a15f0ef42c2855ca15b0f0419650ab8a8609ba854c313214f127c25950a5861e12ca74fd0a50d2e12d429d85430b163a7c13750a58c5a1b4c137853f0b15428e21990a18626402a84fc6670d3142762c28418a137143c25184faa13314340528218a12f38b466d83551c69425665d8e0306aa38123a2cdff1c0e13e470646bb8cf61aea39bc44f0b2d1cce39987450e6d424e1058d34a12306c425d508f812202342358460a11b14dc1d9508b888a41a2399c2af0e65422672b85a48a8f151c843c67107a9353e281859e9a93353c6a4815b1a091cce1568732a10b022c841c01b011e00ac0e1821a8e8b0ae43a250818ada162a83fc46d087e3fea83ec5270d06178283dc2c91cb141e60d89077893e12d283ac50b038541ce048808d08ce0efc23150718b3a05c2269c4d30ab941ae00d802b03851b5e36b858a8dfb15b437e4e8d9d1a1b9237ec2790b1a1b5e2df86d68df341ac37e82b1055a1be2837c091011a41b61e284629d9300e403d8f2f0d411bf676486fd20d7022c046846b02e141a62be8596a0cf15f422485969d930aec3a248eb846a067c0f048e19d92045246bc0590155069e47588e1061e235a0d2c1a5034e1572832c08704421782831c19703c141861cd82f5068e241c1b545a980ce06342d4505f873e0bd42658346a0bb038c482505b86de11a480e505981120e742ec5057819e0354630505582ee0552829c56f0b491b7e36f86caa09f12ec3d1ce5d0b151e76036904e8f331e743cc83130f451e7618a830d0f393f8e7f184fca0a316ec369504f80e2106a6b2c223044e3592826c4f906d1412e2ff85d301313dee0248f7aa093023c11b80c68bcf0d641e985e700f5411606f80e319f5179e2f38102920b0194482503f80be130c0e1503980be00d281ac4ab2067160c2ae50318442063c10381f6a04b02040f0502382ea03c40954eef880e0d3a754ceef02310b4e0bb823705a51a26344848e8cdb))) (q (ReplayFast.packedGroup 6 0x414416b4689816e0ecc3d9853308721ee4150876c892701b4035814287bb324c65183f5091a1eca0cac19507ba1c0c384868906aa0d5c34a87ab0926392234ac7090d121c0c34a47bb832207fa34ac35506ae1a543ccc7bd18851a561ab8355018602dc0378061004a167c6438e111f0e1d3c06982230762391c1b8850d072e0e6c0fe8d4318de3882344c7090e0601c43dd83dd032a1e646e880d1189601bc70b84930d1200946448f3f1bea1a546c68fd0991301b40388da51ba203440378e17018603042e4860903120b7c77a82e104e20b6c71f4c87816e0e446eb83b08f771c241ac83dd032a1c0c3cc84930f7601c46438c3f1f0d321e3de8f868f771c241ac83dd032a1c0c3cc84930d1201c43dd8dcb00e201b46d180d1187e01bc70780b707623bd40f6827104ea38ec64382df0312167c30383970b8e3e2c6a04c8780e201bc7078223187e02dc1d883710186030403080251e6239142cf874f0a1a0e5c72081fd1a820e7c70f8c6f80721e823ddc0b707620f740ca87030e12321c3cc46c784161b1c3504799816e01c47268c4d06b2390c3dd879898c71b7c16b47ab804e00641f2872788de0caa384c70300da01ac0a383dd032a1c0c3d586890e12322405b83b1092601c40358c910e4e31bc6418c6b06a631a2393c0b7076201c4037806b004e006401287bd065a320c6358c650a6e43bc2748c730e4e318a648cc89016e0ec4299807100de01b40358061004e00640128083192232fc6468c9b06a614dc1fb80cd197a331c19690ef044e0e8c2778ca91d52082c1388eed1dd1324664480b7076232443de80b70762375c7354c9180e201ac29b8c911932338c2658cea992314dc049808300e201b403580610446415c64c8ce3192233ac1fb83a3120a1dbc0098346993301ac049905700e200941a98045194632647df820504161a546584c9980e201ac011801902ae056c0888c9908b2407a644c0b70762124c0358bab1f0d320e00c901118f7141c2cf470987ba065438187ab19121c24637c07100d62eac5d3835317491c2665583710926030c038806b00c200943848cef194e32d4673804b0b3e1d3c286839719e607f4637839b1906033463d85b68e1332ac1d38493194239ac0358071196201bc65f80c3004a14341cb81fd18d631ec0f48708994301bc0358353197a3284657818d0b3e1d3c284839719ca13c46348089073613240668cb983d24312655c019004a43547e68e6a99130f740ca87030f56321e1c887bd1cd5320e037806b0446088465c4c7b8412082c65547bd804e00642b18561065d1eae038806b19ea33c41a98ce90f561eee0138019071e0f9419547ab80d601c46788cf506a633a45d680b70f333e1c2cf839107611c0e1ee819500d61c0c24a87988f4308242db4799827a3362392c7990f420c3c3d5470387ba065439287028f53167c3a7c0b70a720e041d8472586aa01c424a87248e070f740ca84950e051c9609e8e328e07125c2268703027a38aa38fc3b10a1213da381c02700320cbc7f8832a87bb1a243a687bf0e9e0f7421287030f7a0cf42b487b30b121b34335872506aa1094221871e8e4b0f740ca813d0d121c0c3de874f00de01ac65d84cb211a336a38fc3db0f511c0e34481950e9e0f7438180b700de01ac38f8cbb076613a439281e9214632b238fc195027a0f72381c0b7004e006438183e3065e13a41d9470386aa01bc392813d21b10f7638186890e9a1efc05b806f00d61ea421b871f19860f74673831318f61eea1eec6890e9a1efc3d48437060e0f742c74c7b876642342748cf70f791c7e344874d0f7e1ea421b874f18f63bdc037871e98f70d5403787b11c211d3e344874d0f7e0654038806f00d61c0c3d484370e9e33bc3d88e168e9f04f47e3471fa1d21c92381c689032a042c38182bb0e9d0f7686986cc832b01ac03881951b0201b438f8689032a01ac0388c8100de1ec46b04195832a0d541ee8d668f6307b439243dd832a0d541ab87b100de361c6b18d79092e35540688c7b06e20df46c2839b05ea11741b383dd0cb63bdc2e38f3f1ab531ee01380190f87113419547b180d601b438fc4950285065638f819500da01ac2238142832b0fc4035879518f1064e0ca81930b611d8e2d886ca8e3f01ac643806d028612540358c8701821222344c0b700e201bc035806109161c7c3a687630d12320464283af06e231e43d8845308e60efc1f6837d0726320c62e808907360bd41b380cd211a197c6b285e28f63122c1f8879580da01ac63a806f18f601c46408061211a32246b280d50746132c3b78347001e004c482476f8c96192473785dd0016045a344c76309161c7c038806b0d12334c09e8cee8ec7122c3a6871f00e201bc0358425087210cc21690e70f621ee43e187950b0a403c3b78689197e073c39546898e9a1d8c3a6871f0d1202dc037806b21d632ec65683b3211a336c26590db09d2428a875c13d0d121c7c0358cb5016e0ecc0378cc30e9a0064012908d038633dc27490da8d131c7c3a686890ec601ac64e813d194d392e011801908e611dc08846ed8aae154420f46898e3e4234344813d00de01ac65d8cdb031a0e8c26581e901aa1bb486246898e3e1d347258689087210cc3d8468980de01ac66181e90d113ae632a86d49c9702dc1d784730f5a3eb26bac4f709ea) (q (ReplayFast.packedGroup 6 0x2dc1c983af0d12167a2d4c7c3075d0c261fe811684530df4807832a83270654038819304520304011830902ae16a40aa8d1a8b530654114819300e20c240ab806f1b823bec2e58629044607b406980b70032029c10282b704a90c26038806d1b16037c0378dc11df6170c2e28ec30b9e034c01d806102060f3c3838dcb061a0c2404c87b11a46370c79a8db90b52022437783831b9d1c1e038802700320cac1b883930132348a382c19501f601b403581408dd711a47c3419384520654068803b016e064c1d787ad06e21bac3838e8f01f601c403685610b361ef45f38c3f178605cc06f815f1b4e0c4c3824707816e0ecc3d683af00e201b4030839307060e542cf85630abe2f9c61f8c4906b2022462584530a6e0fc4627839f0f551c061ca8f868dd701c40378c1b0f81064e114819518d6181c0c987230b8e034401d807100de01b43758d951836037c17f86ff1c2d1bae068806b01f601b479f86eb02861bfe24b8c828dd701c400c80251f9a30320c9c229032a00ec30285cf01f601c4037806d00d601847e487bf0dd6050c212844d088e114437f87010e0e0edc2b585890da61b2c329867506b6100c186830901be1c9c2d681931a5d31ae245822901a2061c3dfc071032a08a4391846502be34ec3df8c871a820d646378d448f7f01c45e1859e8e47055c03880b7003202a423783930e4630fc6414723816e0064054838308de01c41ac87230a9a312c24a845c8e4702dc00c80a908de320a114c07100d606540368ba71926037c114872319de328c08b85f10c0e1efc24b8c6b019a3242635c497091601ac0388ba7030e057c64847bf80d601c40368c93032a08a406f81170bea18a42f7806b00e2328c05b83af076614cc3df8c7500820124635839319c531d61b885cf00d601c40368c9301be01bc65f80610e4e31ac1c98ce3070631d46768ccb05e61ec263ac0b70032029c102806f00e201ac65f8c75196207a411180d504ad1c9e0af872698eb02dc00c820f014d1efe0358071174e3e7a3d8c087032216b23cac0410e4f033404c472380d601b42128ea28e3f17a42fe4689804e0064236872687bb057c7cb4229832a01ac038806d07ba328c07d86890452050a379c041019a369a114c19500d601c424a8cf1016e0ec4237806f197e2e9c06a8c830b3e31ac02082288d130654035807107ba2e9c07d8493092e3e1a1eec3f100d601c40368c9319a62e9c05b83dd19de0ebc1d985951e92114a1eec3f5085a10c43a687be832b01c4035819507ba1bcc38f86890e4604f4640472380da01ac09e8c7518f20ff43ca46898e3e02dc1d986f30d120654038806f00da01ac0308019174631f46698cbb191e33441d083fd05e2423484b84cb068e193c3918c671f0a3e1a38fc6f307ba1c7c2ca849719121c22391c0830446033c2f1471f8e3e1bcc0358c9c8e3f1c8c379868907ba0654038806b0e3e2e8c6698cd107420bc424b87b11942320c6334ca180c2020c06682230bc51ec6035807119a601b464783fd0742030c32783470992132c3d88cda992331ac641cc830b3d08a606180b700e201ac030802507620dc4286838103fa33b4665839d0451320e05b839719060ec238fc3dd092e3244228871e993302dc1d885030e4932461ee86f30b3e3226035813d17311ec629b852e8f4301b40358b9b092e165438447238de60f74037806b1976125c2ca806b00de2e8438446f387ba01c403787230de6381409e8d608e131c7c2cf46f38e460f7403887a10de6125c3848c310b3d1c2624b8071027a2f5c2cf46f38e460f74379870900e204f46a947098e4601c46e446f3816e0ecc29983af0f6200fc39183dd032a01c403080d10e12433484680791c6a433c2e183a504621bcc2ec470981a202dc1d7807100c204f4384908d1b060e940f680790b8641642ec8d7d01064382642c2751de931fe2c084228f430f743d08c6f8b2a1c7a3d0c7b1007e1c8c0ca80c3016e01c403080250a721d3c1d88e2f1b920dc42868397073a03440fe8d3b1c3a08a611487a08e3f02dc29c871e8f73082c04d47b18e461a241ee80711c5204f46b9472386aa06541d0868907ba01c4037806b00c21ec41fe87b91c061c8c84690970996034c0f690c70f551c8e03787231c051ee60ca83dd0d120d543d8806f027a357c6b38723888e1c8a3d9c4810c7e17da3d8c06d1b3604f46a3479d831a074a384c06f00e2088c6b046898d12321c381c7bd0b3d1a261ee802700320f841c7832a87bb0f74013802300321a24237847108da0cac38481110e051e662b5858c8e13008c00c811100e201ac3848c8106b235ca384c35706a631fa344c06d00d61a240a1470380e201ac6428d7f06aa35da344c3dd016e392c1d743dd87ba0654384870308f21e7405b807107661a243cc8c4b1f0d1e6623c879d0d1202dc1d983550f323e1a3d5c0d303da088c2ec89050b86000c03c476d8b8601e2344c3570d120d5c038806f00da0fd421687b11b291a26038806f0f661a242468dc08e130f74038819508f21e74037806d0e1238c46cf8e090e470ff40f687228e1301c40ca84790f3a01bc03683571b3a381486583f50e450f76036806b028e065423c879d00de01ac384876d07ba0fcc3d98689091a326a1eec07100da01ac1ee476d80d62eac8724709832a1c0e23c84988d2b) (ReplayFast.packedGroup 6 0x17c7dc47a5819a3efa013c0cd004d1e8604190b68ebb03440c345d584421752201c56b08051bae04586ea8e97010c3dc47498ac642ba3a0c0411f9d07d611581f48d7f035435f46b587361ad2359c0690d651ab601c86ac834306843d0472780821c9a39fc2c71d2d1a8606586a08e7b0a8c83347318996001a38ec239018d1c2e2038fd48d5f042c1f6467b86f219ec156877c8cf70ab415c867b0a161cd2355c6ab0d9e162a33dc2ad0cf6022404180870e161404357866706ed1c2e24f87768d3b065c0ef467b8cf6142c284869c8cf719ec3d2850d05721cfa34ec2b90e7919ee15c869d0a1a1e9c7ef849f0d5619ec330871c8d3b1d047ef849f0d5619ec3858661836612d21bcc3790eba19843a5850d0e6119863a487530112020c1bb86610d3a3f7c3ac474986f21d7428587318e62093438743798112020c28285030eb21d2c3a98fdf0d5e199c1bc830f0e911ea6017801d03851e8613e81e28f2b065c0f1476b8ab60a623b1c2071ec9001e6cb80068e9f016c088440388560edc201474d85760af4490470588da0fa2381c6ff168a143c5a546ff8a2e14445a046f1862a0c4c46a44238072108a375c06b01ae3daa36ececd02311a260c6822f03a5179606b8fc48b5b06640e045a982f2406a256c4ad0069124e50c82ad1589115e26d834c8423130c02f81c104223ec42cf838f0759108e06586dc87bb07b43b54387870e0f743ec81b30fd10f760d781b110090e1e3e387d5036a1f221c2c47118f50ce601d80d300f1065628b85a50dca18d434782770a86133a0c9c7630b1502de26590bc8033124c0ca8019032602dc1aa83390f8102de0ca80b7075e00640ca87ad08d201ac0368b9b0b3d0cde23b8172832b00640c98195066e0d5419c803b092e122c03680b70b3e1bfc6438d891a2a034429c8f5507b90ce603687bd17c90cde00c87a10e09074623983ec80c315342a48422804f01041ee4025831a32e200cc493032a064c2d48025004e0cdc00c8371008201bc0358061193632046604061812601ac03081d1194a415c111839b00c2074402080930106037c03580230b661efc13a85cf193e02640ab9055192d0746020808301be03340e88726866f037c037806b00c21a2400c8c6d18c231941b8808907360bd406a822318ea1efa013c02706de00941c28387067107462e885cf0be21efc08b80b1066e074219cc703004b16a4249819501be064c05b806f00d6018422b80250dd61bc41d7837107060ce465e8c69044603540af87950b9e1efa19cc0b7075e0e0c1b880df00d601841788049067211e43a685ad016202bc1d187bf0b9e1c9c8468c728b5b02dc1d7838300d617945cb85ac8bcb02dc1d7837100de01ac030815f019a07442f28227211a331a19cc04905e201bc03580610e9e0ff419c8c7103a233123a7c0df00de01ac08b85ef0b9e1c9c6328c7104460e8438447258846114a378c4570dd6037c2458495089a1d3c02486f10e4a158464c8fb08de301ac1b883830de202bc1d083dd18e11bc606f806f00d603541ee8c650de231c23a7c06f00d632f4674822301aa0ff41d089048dd701ac5ce85ad8e9e02dc7d883af21be0eca012c193092616a422b819501be030c037806b00c200943758ca519823394178804901aa088c3df85cf0b5a1ec40c68ccd196607f4102820f1f9e31b2384c0d512091bae0c984930b52115c0ca80b70dd61c241d787ad08d20e62384c497089a1144384806b0b3215845d283990e491bae1cd80df00de01ac37584950dfe2eb45ce8ba10de30ff406a822312091bae05b83af07660e5437587a901aa1bc23d4c06f00d63e1c1118ba08dd701ac5ce86ea8de302dc1d783b3073624141f883fd0e9a114c377c5630dd5115e22b808900d61bbc1ca8383072e2ea42cf46ef816e01ac1d786ef089a1bfc378830d1749115e0428089010601ac5cb8c5f18da115c3d447bf8bde1efc2ed472384e20b4a2f2c0df120a17641f885e50e451efe19c81168e5b057c395c0cd1f291b1e73883468b53124c0c9819506aa1efc2d4806f0d1236fc5fd80df016e3bec2e185ed0612373424a83af0e020eca2d4c7bf03260d540ca803b092601bc3958dbf1a3a36b400c80cb1b660dc40f786c6803302dc01380190b511cae0c9819509261c1406f85951df607b42e185ed0e560c247dd8c630e591efe0c98355032a00ec24980b700c203443e18497075e0e3c1ca87bf18d51f0e0c9819500c21efc3e146898f7a1a223e1c0d103260d540ca803b0926037c03787c3092a11342288c8319120c2461086891c25322624580d1016e01bc00c85f10c0e061c0ab80a9014e0e9c1cb839318323de46ba4c8389261254245819501be064c0378c831a5a384c0af8ed30611320e24984950916065406f819300de009c00c832b06e20df41ee8d311a660e6c17a83090bde31d632c83668f87034401d87c318ea31aa640c72707360bd463cc5cd0c820d9a63ac0b70f7a3e1c1d94c6f810602246984c6b816e0ebc1b8806f00c234b484680830e4e38542e683a3044e17623e1c0b707660ebc037839318323e1a391c72302051efe06880df1df607b411185c30b8e17b47708f45067a0ce47ed4723879e114a383c097056a0612249c19501f6124a0e8c0410106037c39380cd0ba217342f885af0bb2074408a4689990e)))) (q (q (ReplayFast.packedGroup 6 0x230259ed05111292a4654882ad13a929fe59e8a7f16c52e4e15987c096b733dc4fb4b118b0a3a9a14ac55b05292c06800845294b32d6c52c4aeb965a2bac580843316212cb65968437086a2b8a59ecb4f170210cc5c94a7f886e10d459e49c393860acc15589ac938729fc4e14a8195022712846c6350dc9422607680ef0ab9421e23a81729f8311dc7e0505788d6117259ac58b05ae2cd256bc2ad15ad414615688b0a06726041648998a01b0acc57c45c1858e17027fbc4710b3d3fd604e82189fdb280c21889d296bf3a4c5034b3196be10dc2158b3096bf2c942188b5e9fc72b7c2188af887030e042cf4fdb93623f3e24f90a48a0307cc1b285009f8f02ec05c82da9eab127c27d4e419c823d5258dc31516353ee607d8fb899c71a4c6714fc593b20c3c4e44fbf88a2404a58dc31316353eee18790909f73024c0b944ad8b021574255c4ab095916362b3858c8d9f1b3c7874e5d8c8217324dcc5891cba41da35bd0890d6d1a060598681090125364a689b88143028419b4f95a122228a6e7c4331fe9248e2208ffa9123224415c8dce912322444914e41856639027aacf5513813e161598a1a9ed7042c22783e889fb127c27e4f658a1e288a7aac2b912a53d2625185770a1e133e0e784ce9d2304bc0b74d7d9d2235f44dd4f3f8626271a748c2b51d2125264a482b913653cc67d483509def33ac25d4eed860e35d2762c3c70ab939f62198ff71cf93af623e8c829d53144467745eb861a39f2132ce1720a23a92131c26504c617ac0804ea38e560dea738c25f04f13936020872a9c97007c019832a9c9315842529032970b3f8c2c54b6d8ae616925b1cb6d08722caa0cac57303292d6e531843314992cee12f856d04ed2cb65968afa966b15a451147c18f822754508843313ed1f0659a87c10872272259ac9cd086e27b2596c43915bd2c86529843714952c7e5908b35163e2d8a590cb21165a2cea590cb5b16d610c45904b2d885610dc5964b3b967610a45c24b6396c610b45944e478ace15b42b48a689c8b10bc4e54e43922a0ad44db4e41923e0ad44e04e3182e6035c0a14e2f85c236ea715c1031d8a061a6a7c5611a9d38a617d836e9c4316e474d4e1f8a2214d270ec3bd08820f9a70bc5170a6906f60cd81bc929b0ae4159894c94d7159c2b68a6a9c2b01540534e138a0a3dfa708c2c71e1d383e0da81b3110937d60da81b3111d1abe23a86ae9baf06cc4444dcf836222a26e6ce5d0b11372e02e832c9b8716042ae48f5835e23d26e0c467077e017c02d83ec9b7f14746b98ebd20a536ce7418e9a9b5b1e8c8534da7862642a43fcd0870d311f7e3ef87f89acf06d40d9887c8ff3359c3fc47df85660aec3ef4d6f857635ba6d2c2bb0fd5368e02f832e9b3f14742b785a29b3b0c548054d779aee19bc1ea4d9b9b360acc15c89549b37248c15a89c49b2f15f42ae4d9592260af43ff4891836622426c6c2bd0fe9362e15e88049b131a143654d87893a15a472f4d8584be15dc2d84d83886a282a652c4a30a3a32926c0c68d1aff11f42474d7d8572253a6bcc585024a10723efc2b90fbd1fe63ec82b50ff135de34b90a69ae7128c28e84fa9ae30af44884d67856e359a3f2c2b90fc935be15c87e89acf0af44864d658656131a6b1c05701511b3e36786e49ac30acc4014d5f857626e26add00b201935563fe82b71365351e0d987cc9a8b0c5473d4d4386020dba6a0c7431a670aec15686fa8e871bdc15887429a6311cc1be90169a5f160427347b18f620aec79b4a6d85621fea3dcc7b905660ab45364d2d855a2a32691c2ad14f9347615589a69a2b268c15589b899ef0ab45544cf585660ab453a4a7f855a29fa540c2ad150133ce12f826e99e30acc57e4ced886a33b42c74cef8ae60b1c2d24ced88ee1b343358fec8327128c2b4819299d719c434c4b39886a10dc59c46cf8d9e3a6a674c307098d339e15d88628d571b342c544ff89fe159c3554ccb8d9a163a64fcccb193d33963548ce38d7214d2666c5951939320e2b785170b452de615d887096e72dcc5bc4b45968a320a5b9c51716e5332e15d82b310a12d0e288851d16852dd6288851d16e9219615d8864963f10bc21c8b1e9903320421489fa998f0f242ae4cc58576211a660c2a5028132f601081c28b7b16f41ed4ad3855a2b4a65cc05b043932ce65982ad056629c2659c99f055626d2655c4911d02163a654c2ab135d1b7e2878b768b1b1b7c2c64ca5867a133262fc3131cf92d1e62f87be8dff1bfc5a340c3818600d2651c5110b81328640582b71381327e40782b713890c961928c9b8376131a64ccd691ae216846b74c9780ca3aa23a3c0190e8d218615d8860992710cc21a8b3e91ab2e5c46a4c9185621fe2644c9bb056e2012643cc8705760acc4204c878ffe0adc4da4c8390120adc4df4c818866109c4e54c7593560ac44054c7381d6044259ac433086a109c59a4c7198e20aec156882e98e3268c636c2b1100531ae6328c69855a0aec4154c658ffe0ac44cf4c61943e14745164c5f857620d25cbc2b305760ab44124b4585660aec4254b418ace15b44cb4ac5934a0ac440248d58f861ef23eac435084e28123e1c2b705561fda3e0c433086a27523dfc9a9056220223dec7f9056226623dcc9b10556266a3d8c7fb0562266a32ec39f0cb919b62b9866c8f5b) (q (ReplayFast.packedGroup 6 0x4cc12c8bbe808f03ec2cd85f302e615842af84f309ee158c58f81ab084a15242cc854d083e10742718047176609660af821d070d011e29985f311d2011c035855f0ac6037c86985ef0bea3b0c3148103176a06040c1815f02f22bac5dd82eb01b6088c8248258a2db45b47b68c0902662f7c06f90d30bde3b0c2f98bb90082057c08140518ac201440e18199037e16642f982189927191433c495f8916257c649916d9eda2fd2649c0db1de617cc2108c09177200dc09980cd02be38ac5ef495f884a166c757849912be06ac07d859b0ac2158c2cc85f302e608741c38bb502be116c5e08399034e324c24281b316b9257e0d58eaf0ac2157c2b1859917f613dc2f983a7176e08740d38c93041606cc4af48e98ac2158c5b388e9036627b28b5c05f038645a6019832e8d57159c74b86aa9eaf3d5c8865167870603641d84ec19d8212ca8b2c22303a9458e2e787269fa70e4c7e94fc585662c12649c5610ac63f144f74b8d8abe158c3e0856112b606d45b78c93171945862cd906ea2bf014c368515d8ac2158c368515b8ac62be44db80fd1085133e2bb84ce970b128c2878b84a2b3143c29a4fab8ac63eaa8abc4071edd45568058ff29f03007c7c051538a1608728a8c47306420f9a6adc30d1ab51d1e0e78746a29f018c0698221016544ce89681ef226545361de8585024a107a70cc5631c31452e22683ee9c57037c71540d7809a035a8a4c93d121606cc43d5147825e3fea745d0a9086e37326d4c05d07cd345e73d83b71d152c6658c8da91a2d3d4630886130c1a189c7a8514588ea0fb26d5c5170ade3a1a690c59b02dd2c660af8d16852b154c14a4a43963229e41648a428e630e8c3984bef8472080a5dacd2117de057c5da4d2182ba05645db4d199a3205740ac8d209a3334640af8daa9a3f347c68551439cda00842104d4d882a04ac0188e6c9a53352c0ad8d509a3f354c0ad8d4c9a2f347c0ac8d1684b3096412d820703d234a26d4c15d1b51223e47d88a7036a223a50cc1af03622862494d143131a06bc4945143836606c4484512d807a44b28a0c1ed220d0cee034833b0bb144fe016832ca27b00e404b513b81c6045a79bcf370ff544e60cd8fd09f5b11b47d6513781c6053a0fec1a503f944d60cf8f58a2673cf412a51318b0e13da897c4d70ab944b60f78078a25700e403d5129a0fe11b422681490932050c1f4829d02fa449e07a812aa24700748914943855a250a892c17902a9186e67f861b1a05448e018832c90d720643e981cf10d544860cf823503bd447e1808350a23b003c00a81fea2370e94247511980ca019c13d45a38a0e085a00bc27b2232019400b45198a3211fc2d141c580be0712367c42f0d9d446608b827aa22f11ac7bf50e78902053c2fd867ea0f7145c83d46bb861e14d435d84b28dcf1a8c3734e178792107a353c2d70da616ec70b44fd893e1a5c35384fd0969339628890e705d513ee67284faa01310ac8044e978d2619ac25d826d07b13a362b98e8d1d2d445601d80e102b203440a78a5900f5444e1fa90d2a2230e848604f0381b601ac781510f811e08d4063510d87360bd419f508d81c2053a7f5c48d0eb9179e01d85e69d07036c24a83ae8f331e6423e8e829c4f389c2658e248ee711d47f5474784c209da00cc74700321dca73fccef211a39fa885c3fd1c15442665d84cb19a513f627e81ab03e6085a804ce9b20121b327e0c0a51f813dae23a8f6a864b14341924ff98a123fe2375c17f0dd51f0e15987c28e97033c3a54741819a1d02878c46521e1405e2339016a20315fc15091009f23019c7c845b380ca16ca3b7c0650edd441e30a85c900f200140ea505d810a4172882c6930975440e2388b46a20311442cb50ff80ba0caa382c44d0e092da6226849896732cc42428b2596722c9421c8b68a1fb027410e50fb811602441cc4b8b82522e061a6841e969f04a414c411d823a0a6206bc0d70155030e5c58b4f08522e0205fc0bf018529662fd85c49493292452c4d658952359287cc2ab058e25fa87bd0db040543d687a87c09d8b161476250f5855a425a879c2ab12153f8e7f1842b086e2b82878c485203943be2108142953f0ab454f50ed8b423772663c581198d35962818d64a127424c6ed50d981224362875c2c705862492458c2ad14e521f645882af10f94276160899696032c0484e50e7857e3962872c1990401438616e90df81720eba86dc0bb075d3f5e0178fd6a1b30bec01a5097a12e2a2421b8aa2a12f10d484b493b857224ea782c2af1e09359600f80331ac943560f58f32a1a7037c08b50cf81a206127bbc2171eee0baa866ce69083d07de27c81f69643015c8084a8195020acc6544a49964210e452450cb861a0dea66bccd703da3822863c23b03c142f628190b78ac24102526c0d9075d292e23583cd02a60dbc2314a499492292c21a8a4ca15f160c4b5855ca0032afc23e8ab4915f037c48248ad915e230416088d29157400445588ac9d4f3a9c65681ed1ba5428e4da82ad14e1425e21c8a84a0a327b41568aa285b302ec05c82d892af256421a895692d7099c82846d980b21b624adc95b12d610cc4b1493b855a24ea848c3c520ad41461348034a0030b1c16488b08e33006438c47ab80ce1eaa522ca450a3a290a753c1ef03d232ea59ecb3d05560acc4494b63855a) (ReplayFast.packedGroup 6 0x39bc08c811704ea000c8228d071de605dc8248cff036e340a85fd0bf20bf3bcc67f464d87e2036c11884cb0746193482f84d9068e343468482ef06fa014c195907f075d1936325864d1cde3afc08b9185802207528c1c0db1de607a467f518189c60d328bfc01b016a10828bec357092a343a8bdc15702a945e611285d891a3021c11585dc80db01b44688ec7826e3412036c13500d90a4624a848880db04945d8806d1a0e0a2c14891771a160e8c806823f1a2523460a482831a0e01b667e81251a1e01b406d8c5d02920b84142829d054234040f688d1119210c4461406d824a048403682711a1e2ec46a48c5d02920a14144827f1a023b1c68591779f5239b2763c0af01620d5c1cd83a31a1a344c04880c70472340c0c881ed03a63b1c03f50399a0a0a1468042fd85fa40e28bac06f176244b403c8cff006e065c01f803505fa342289ac21f0442088c1138d031a0244d46895173840e340a806c3a1201a3442860d0c11d5e34228b8c2851a0945be34e8cfea2db3cc46855169850234123ddc0870f75183e0eb860f1dc200043b6515b83d207b467f8f6d18b9449626583a30c92184c1a08015016d43ae687909f827e3412842c37d1c5140361cd8d0d01223c0a803c37d1a113d3e7a78cf89f8b07bc67f4fa19a0a3d06099813718ba0d5c6874f2f8042399a6a4c1331a09136626582f107460d1a0dbc18f040e06da269c4d909a52c6604e817294d30fa43b9901a94873a8415782b5133128ee58c8d4892ab290c56782c114d124ce52182c7058628ea493cf2f124e24cc16489549e5f43ac49882c1128d3ca620784130345290652082c914e93b2615689369d430acc15c82ad12653a462b085de9d1b0fdc08c4e0f80420d326e6c0df0b6506de79482ad036d35361d285d89a5f032c7644d2180aa044268fc05d0221346e02c915c99ef24143b78c9b80260cfa613c2c3058e28da465c8951ace232a600c2a105250716197803303892fde00f916897e3141c8424bb78116023c10c440188fa10021ebc3b708560f5a5dac50908e60c8487d4b878116023c7d04095812a0dea5c1cd1b1a3d2dae0ad818696170f8c1974a63806600c41354a5fa24a1172529cdcd214d29262868e60947f042c3344a35814a14340a980351e8242624b4c50b200d23d628583271935239e27184f28e430c5485346a19e5e1a8237cc5610abe13da1e8c89f141206c448b404787a21c8407d8425008e050c37c855f024a2814437c43713951be621280fb008e050c0a4859b0df221bc24c817d1a9a166c5db849890df157c1e885630f811aae0f68bf687a31c841e9842501f6011c0a181490b3615842af856301fa03fc51a82a50df20b7c1e881731a42408c43788e711ea19a404e809f0d5625a417c833092d315846058bfb174a070c0cb8f3303da3062355c06d084a15842a4854d083225a46058bfb174a30fc79a81c301a2309c175819706ae08847ce8c190d56311a4b4c5610ac60ca247ac561037e1b6460548e7884a050c690855f02920a9417581ab02ea01b4473856110ee10d45c648e78b3243f4824821690ef383c47a896890df408c2cd86d7890a12621e8ca3507a2011c390855f01fa1b5c21a82ad10711b5e07e842501f6050c0a486d704be157c089859b10de126447384791d1a21da36bc42501f6050c12f8149022615b436b8279057e239a51ac0fb084a011c0a48143024a0a7451a82b322b528d607d8425008e052414e8143024a1c842af8a35086a0acc5854a3581f610940238149053a050c092872107a609b451a48f1970623c251ac59b02e6024c2b0855f1f8a28d41d384f6946b15842af8a35170e10dc5974a3591d20acc57748e986f6427c25d43d18e4203f421280fb008e050c0a4859b07a2408c748881691cf157c5da43d18abe0f4421a82ad147d0f4607d84250292050c37c859b07a2126420a8bb68d5707b439843d187a20f4c2b0855f14be298c3558a648e43109407d80470286052439088e711d2158c1568a3491d3158c0928d2e91cf158c4f58125130d1c8621287210a92157c2b1854d11ce27ac4fb84190ada11e42c586cb1cae27e475082c9133d239e473855f0ac633da473c25f084a03ec0238143022615b42c586cb0c6609e415f855f029209c45da472191d2109407d80470286044c0a4855f0ac6239c5f88125054a1c845b589ed14a615b412f86d71e2609e2390c5610abe158c5248b9d1802018c27b84f30a6e138c6018bf7074a08c40698efb03da170c39085d89493157c2b1848d14921f0412f82eb14fe3a3615f8e8c97e3157c2b18b1e91cf109407d8047028605242cd85610ac605f420a88e7201a408c0958e910f52216c5fa815917e140362b189eb1a5f0a7480648e991d2158c4f582ad15412ede0be806d0ac2152c2a4855f09ee13cc7f0853709ce0a1411d8bb585d60a92474c42501f6011c0a1859b093205f403681490ac2152c2af8125082a0a9437c84f709e614dc1758d2f04763f8212cc0d100f5011e02383d311d20f4c07d859b0ac216642f9805102e63abc60582591781257e0af838691d33abc5fd4047884a15842a4855f0a9a45b4473804717f204cc20f85f309e6138c5fb8bb70356158c2cc821d041607a444148e78ac2158c4738b5d036627aa023c95f22da06ac07d859b0ac216642f98173008e))) (q (q (ReplayFast.packedGroup 6 0x53626984e11a2608f4680814d01e233ec11f8d070472340c153812701ba34140998c5d1e8201fc2e185f902a105360f6814c8a5b138468980f501e62e42270c52d1a0200bc07980f51762341414281e309c244ba296d15b024e134c0788cfb010a00c435f8d11074a33dc62e86c71a1614b409380bb004a417a363c127099600943634cf780ce03c467d8085033e178475f8cf71a161db405b4cf78062047c73646bf80621afc1d18fb31a151afe093806701e233ec042819f0bba00c47d98d0b1f424492296c4c90699134e2698d0701020b741418d0489a733dc07a80f31762134c0188cf71d1a03c467d8085033e1afc68080670052008c04080c70a5a178430f80dd005e080c68181911dae0af40fa452d8a5a34441d0839d1a163434775d05b06a114b67668d0b0a5a0e6c686452d8a5a0ea41b74ecd882a0d42746c023005202047a54cf7804600a40408f4b19ed39de1018d0299ef344c0788cfb0d7e34040338085033e037401782031a060a9c73b8cf7016539de07980f100620e941d18d111a1639dc7364cf78bfe054235fd171005e077a0cfc6bf043e00bc0ef86bf19ee344c119819e99ef1afc10f802f1eb12e465d884d2916b0374001904522f63cca363cf6d19fd1a268428d0c83ef08b40fb406ba1d63abc7b680db0c46342c03580811a120bc41a986c71a1a02440638d05226a33f406a8cff026633e41fb88b50746344c11e82391a02340c10a81e90d1122d63b7833e8d8f188c6858d0906a644d467e80d501120e6c682813319f20fdc67b4689840e21fa311cf2f069a188c2718d008c4739b420a81b708ae344a0dbccf9230606da0a6cd4918b9020667e80811a02088c06a80811a021a2468884870c4602140058cfb02ea05dc67c8d070d8e09d40a646898d1205f467c468982f233ec0bf8d070102340413a8f2d029b3b340a644878742121c685414d9a0e0204680814d18ba3db467f81e90d11188e0a68c5d0102340403380b31cde352467c86231a2205fc0bc8d071e5a33ea311c14d18ba020468086c7208a05dc68386231f211b1e0a68c5d022e188e1fa90ea829b02046808067029a341c0bd817702fe33f467c8cfb208a344406880850c46342c24386c71cde3d141f88fd51a12088c0f686c9807e3b92363c14d1a0e05fc688817719fa03443118d0b090e33ec04280811a02019c36380b2890f0e941ce8d13090e3432363c0810d7f088c6804623829a341c0bb8cfb010a05fc688817b19f2020468083a107fa1eaa243c30108ad05362438cf919fa03440ba8cfb010a05f468880811a0202e40f682e1029a062424583b30102340411780670a6614dc35f8d131a9a188a0a6c48719f233f4068817519f602140be8d110102340411780670c0618242ec9107074213240a68d0a890f020468081ed0102340406990d0851b0694101414d815e02c40408d0108f20e746868301223e3d3c0ba905a824f035467e40c181a644b2040c14d018231748b88080818303040a68cfd01a205ec6839025018a01e42e58629024e077c89081971a061d8c67f4127a2e20532060c14d018a030405e8bb1007a00fc67f8d09032e07840ef8583051a049c17e419fa2d2341a0a6c19f213e05320cfccfd19f2050c62e902501a2121c6899187032e067c67f8d03007a01e42e185cb0bda18a436387631a0d1b1e0bb8b91208a045a243cc5d22fe121c01e8f8f19fd121e8128eeb01a2121c03c800b11c1121e031902501a23bac3648ee519f608cc0bb8d06829b02045d8814504fa0a1c0a68fa9230105360a28d0f19f202041388d0b07ee3a342f785f50bee17ec31e864f029a34441d090c0829b342c040828104e233f48128179208a05340cf91870d8e344a0a6c17919f6341c68182a70596053445a8183090e22da040c0c503be02e40405025a04a33e46a490e2a04b42fc81290e2a17f03140ef801f017210848715025a04a13742718d131a161b1e1d1827119fa1b1c68380d5217d409605c80c5204946261d18d12a1c7438c67e5187818a3d628bfc3a3074a0e7c6858d1122ae3432775c2712242340c1168087018a077c0cb8cff003e079405c842118ba3b9c1d18eeaa1c731747c78fc4a18b137429650bf84660e8c83283fd1a2205e467d9045010a16ca832c76f192e021c007c00f1a060d1c26488ea9f1f317406880c5032e42e48318d0b0992137468983a30f3e40fc6844f89a242021c6814f0384e2077a0ffc1ff0edb1764002876c9dd7138c6854e65a13e31725c8c4dd07e200cc1a88d0b07fa0fdc6888d0f02fe0a4259cc17b02551b1e11d80db22fe3abc2108f031a12007c68882f103c20ff426486c702311b867c781188a53132411a8d03010e08f46898065043e02ec83288d10bb21a0c32486030dc2149c294853309f234342718d0b068e0bc480383b08dc303142d08d110912122c7a98cfc83b3019413a86e10bba3bf4309801103b11b86005800d1f1119360438191004a431467f81ed1de63172290cd1301760e8c1d2839f1a16344468684071a1e101c6a190e3090a0ecc2768a7f0a422ce45a48b9108662dea30ac215040e07bc43f461185c2176430185e10c7a09c414282cb19f233ec2d990cf01ba45ea118c221040e1b8489941b787e208c406d864d1a1606dc85f84c90c1b3cbc73241b780d6184430a8eeb0c1a) (ReplayFast.packedGroup 6 0x165471b41fb80de0204063802d2301079e0378081221e031c681802b1a2613e439441b7844206da0ebc37d0761068e0d181e0836f081c12b41919c1e1082078c2270bb901ae035802b1a26352406d8421004239b48c080f080d744d4093802b1a26352467c806b1a220e946858e6707fa007c029876f1a1213641788d01068e13240c89064829b08ac0f9808701a209c40378063001e02040a681ef1a0a33fc3088197036e07ec03d81d71a12017c0f341fb80de003c01b803f1a12079e86c8f171a1a0e6c68541b785c206da0ebc35506b2121c6858d0f1a22138c77741b7801e02042e185c90c761824165819fa19e45ec67d414d84e2049c007808122d2341c170814d1a0a0a14143827d19f245d445a88e0829b341c681808d19f60a9c38b41178176418c67f85cb0c52045c683819f19f20a140a6419f8b86045c68380bb20c633fc2e586290bda2ec40a68271050e09f408c83f107ee45b20a6ce511a061d8c67e41178176418c67f80c901020a0472882311a0503e60f681270db503de1ab83591a1639a468440f1836e3402015c02b01b6317429b8d0501ee34040f68223024e03e426484db1a1603c4687859509ee045c00383551a12130c67f818d03aa3b842e1912c822f121c6888023022d03c6264802b01b6317429b80f71a0207b41118cfd024e03c403f91070b86172c3048ee10c52067c0eb82df05c209c416a8d0681f300ac06d8c5d0a6e341407b8d0103da33f407c84f505460b8c46140f981e213d42ca8d0e81ef02ec862402b810203dc111802b1a0a049c29b80f91a1e16541d984f5092a132426d8d111a16121c0a683fd022f04dc67c40f99a0a00ac07c8c5d19fa049c29b80f100fe17243048116833f095415e8184822f049c04083b30e361c6424580c7047e3d4c68340f99cce04fc7de80211a1e04cc684845719f201ac685841b06a60fdc46c402b810200ac8ad8d0081ef3404015c23d09ba00aa078c35906ae342468580b185f2115a011ccfd18ba008c05880b7805a0244686839b08ae342a011c023010201bc05b8d00816333f462e8023010203c468080f71a0e02c407c8fe1218903e61388cfd05c2317401180811762122407c83f10b0a0f1467d8119034617d431e82cb1ced02c668382e118ba008c05780b10d3a33fc26e91331ca245ca07cc081176203e424440f799fa317407880f71a0103e622d8d0d0736342c2728f2903c103de040802322d20b72078c023010202de77a8c8504e20b746834023847a08fc6808c851a0d003e08b8d0b016e33ec00783a10736079c688400f81e233e40cf80dd01ee003c270870919f9003e07b80231a02003c68880b719f603c467c819f01ba116c6868089024e03e4689823f1e9a341a07cc127016e33ec0078d1108b6343407b80231a02045c68580f119f2067c26581d920c2341c27c82371a0503de09384d301e233e40118d0101ee341413885291a0e045c68583f71a1e01940cf85dd0b8e14b40fd81ed01f107ee0118d01016e33ec0788cf900ca067c01787bb1a0607ec169820505be3aea296c1cf067a01fc732452981e233e40118d0104ea03da269c00f1a2202dc2698cfa81ef003c68880b719f603dc269c08903cf116c68640f781e2134c67c40238046003c68882351a0608f46898087033e049c0788cf900ca178c32f80b719f6045c685845b0d6a3432011c0b719f603dc018801d004600a40178bb103be078426b90ae801f00bc0f38d01001e08ec78181e71a02003c11d80f119f2045c68583fd033e03747468efd0237021c78a8d02801f341c08b8d0b01ba03c467c8529023617dc32785f103ce34041fe8065033e049c77e88d1001d14a60f38d01024e09c40788cf9022e342c1fe8479016e33ec07b802f03c6077c63f852889c300bc0438e7683cf03c467c81171a160ff40cf80dd024e13846898905005e079a270c12701e233e408b8d0b07fa067c148c4cb22b605320f3c08717de340a0a6cfdd223a0d1a07cc13f18b902de0788cf901f234040a682751a0e09c405b808105b9053605b80f91a02045c68580f119f2053468381e7201a07d662e8ef519f9079e09384e082a334441488d0e829b02dc07c8d0101e233e401180290102031c06d8c5d190a33f205bc0b71a2603e468080f119f2067c06e823f0472341c68182a7029a054205bc0f91a0203c467c8085022e342c0cf84cb074602dc09386c703ce317413a852d1a0d02de74681171a160e8c07c8d0101e233e40428065033e178475f915b0d8e02dc3b68c5c83cf045c3008d0a81f3049c0a581f501f200bc0c884e081f3045c68580f1005e0e8c689823d03ce09a41e680f883eb00bc0fa823b22d2077a0fac1271a0e13740fa81171a16344c300c3a309c303c467c808509a703740cf85b283eb045c6858d13074603c467c808500ca067c06e8271024e44842ed8d030bf60a9c0a8411789c234040788cf909a631740fa84c9033e0374018812703da441c73781168a5b08dc681812703da1eea270c4e303e9134e07880310c4639b41a583c9213e107208bc11707e239b20fac0310699064613881e2829b180431e861f0bfa184c0c8827503ea074c12582ca81e3067c06e803101e233ec04284d309c2344c11f8239047a341c6818d01024e0a9c033852d029a342c7668d111dd634340a8839d1db1)) (q (ReplayFast.packedGroup 6 0x2462398e12810b0c5425940818646074203fc50d043901f6271833280db154c2ad829680d7141c28683b080570ef48a8402388863fea00ac50b098d003e18383651f8100362158d4480170abc4d1400781aa03c2002c17702d9000e179904c800344d4000806b18ba07b40028d0080030004035800b1a1a33f40068d0b000e33e462e80151a02000c2e185ed1dc23dbc19983f1099246147a2400b800e33e4035839f073a002a001ccfd002a34040038cf900d631740158001001a342c0648079001e000c6848e691faa13241f891411cde3d1200ac015005602ec8b7806b18ba005401580c90176020489685cb0c52008c68187630462341a011c0150002003468584e31ca10016000806b18ba00147e24015800209c400a8d01000e33e403581f4802b09c40068d0b000e33e401580c900d631740028cff225a170c2f6811907e23c62006c00719f201ac1d183a10017344c0118d10800b065c01580bb03c242e426e91891a15000600580011a0200148b4806b18ba1af47e240058002340408d800719f200ac064806b18ba018c7728003007a16cc67f8271002900068ad802b019201ac62e800d05be00042e485cb0c1218a467e8255057a433a000d15b005603240358c5d00f20004002400da2b6002c0068005a2b6001c67c802b019201ac62e80630bb2177477287ab0b86184c00283f100fe075419e84c9069e342a006c00719f200ac064806b18ba021c0428d0319f61c8c30b400b801601ac62e800d03de07b40368cff032e3402006c02b019201ac62e800719f2341c00690d11a010036005806b18ba003401e8cff002b065c01580bb03bd00360358c5d00c600ac064800d1dc9003e0358c5d007e0052006c00b1a0e001c67c802b0176021c000800d1a06003c67f819900da00542e18ee100e21a74680407184ea074a036c02b017601ac62e81ed03be340200ac02b019201ac03c8c5c801f002c0038cf91a0e01ac62e81ef001e340413a8710801f3e24005cd07002a021467d800b04e2001c67c806b18ba003c0408cfd05c245ec78d401584e200ac064806b18ba018c2ec85dd0c0617c40038cf900d63174007808119fa3dd4170819e800f001c00a8d0b081a343c0368d01044601ac62e81ed0056032403e807101ee1824264910680fb01ac62e806d1a0203e43038071800e005468584151a221034687802b019233f424681891a0a0b7c1708d0705063f1a00ac06d1a02088c0358c5d03da001c1f880710b8619147708fa1029a075400a834280e301ac62e806d1a0207b401580c91f4201fa036c007005602ec5d8812500da342c2088417216901b600381250056032405d806b18ba01b42e1912d22dd01b6003812507e200ac06480bb00d631743228d051e8204dc34e8d0f19fe07bc896811709920d141d184dd1a25001e0078081025640e40388d0b029a088c0358c5d03da01c4685800f010204ac036802b01923e8400340719d8e003c040812b00da09c401580c900d631745d88149050a0a2413f8d011e6207b411184c90c1d01be217843515f100ae01580711a1a0224048806f1a02088c09380711a1a02240358c5d00c602dc03e8d0b03da132473486c91a11024605b806f1a02088c0358c5d03da049c03181fe80e301f46858333099201bc040807d1a1601c47788d1302a209046838301012202dc6808223024e003c5d88f6f06960fc40ec8cf90822069401a803702a2341c03e8d0b1ede02dc093806f1a02088c1f881d919f2105468885a100d631740f680630e5e3b920a8c07d1a1602dc038806f1a02049c04090491a060ccc264864c816f01f468580b702a2344c1cf83331a190546040807d1a1601c405b8d13073e343477885211edd02de0ed8d1100de3404111812700d631740f681511e9e341c03e8d0b00e202dc7ce41db80de3404111812700d631740f681511e9e341c03e8d0b00e202041d2839d1a26343411f8ef082a301f4685800f010201b40958415090e344203ec00f0102076c03e815107e201b409541db80de34040a6822300d631740f68127001e020403e815107e204ac138860e829b132c0a6415183b60e6c1d08d0d02a234420edc06f1a02088c0938291029905460358c5d02a20d548be9007075d05460378d01044601ac62e81ed024e1cc40a6407d80fa05360158d1280fb01ac62e806f1a0233e411181ed024e020439883a305220d5c1f883fd02a101be03782351a0608f46898bb100fa342c2718f19069a0ccc1828d0d09f205343ca8ec5034234120a6cd0300d6317467f821503de07ea03ec07d0d1201bc11a8d03047a344c27c807d0476341c09381db029a186c1708cfc83b701ac62e81ef19fe05360cb903e80fb01ac62e8d0906aa01f403782351a0605343ca861519fd05360358c5d00de08d4681823b1a0e053467e407d80de08f468983a3046a340c043821f024e01ac62e84c903b609f468690851a1200fc178835503ce01f213ecd131a06021c0358c5d09f20bd40f388df06aa342481f8cff042a07ee103888a83cf13241d1812700d6317403181ef19fe40fc68483550b560d02037c06f024e01ac62e806301022ec47788d0d011207ec68581e707360bd40f7802b19fe341468990630d3a0a1413e8287044e132426b8cf90aba17743248341068e1acc1ab835507e234446878d0922fa) (ReplayFast.packedGroup 6 0xa8425b84250b2d12de0ff88430e6e21041db883d096e212431d84eb108e35dc425463b86261eca25bc57f054207fc42187371082165c41e8575067a18ec42684ef0f9a211c3cc831306bf127433786970ca61a8c25b835f03d6134231dd101108a07fc4218737108220f4428863b0dd23af239bc2a10afe1cda3d9c4eb108d1e664208449107a317c42145698ad22e123b7c05703851afe6aa82b30d7d1b7615882ad101909d630a8a590eb106468c084e30066064405d81e080e309d436e80708e3b023c38e476d81720eca3b5c49d036612da3b1c437086a25623adc2bb05723c223a6c74d10720abc3f847598076034403c4757810e08842ee45a98c46241c886445588b216a422a83e88eab1274852448789de15f41de84411c3a121c756827f06360d323a3c3bd08860f9c734861a8c4b1d2c31285b48e63006c89f472f83da05b2394c8eb04291c8e018802102211bb61a686ec8e2f1c5c303471b80da08ec2bc471980be130c36847178be244ea388ce791a3d1bf60658f8a8de30ef480f46dba13a26ba364c0cd01351b1e72b90528d87156414046bf857620fa35eca09100a060c4dd44878afa121c756422b845e08ac6ff45558aaa153c2ad828c8d6f31d435ac2ad057620da359c0f316711a7652f84628d130b2478746798cf2268415888008cf30aec156882c8caf15b42b38a5c8c9f127c760464d820a043401a463b88523602038c22f00e118d6043914e8c470e6c70d452d88da14b230fc20514851876065912a8c37110c8a6461787e6444230ac1592119184e283821c842303647e9419983320842308c5071eed0bfe06f82fe8c1f042c843460185f20c0c1f645f78f66434a2fac05b1d3116ce0668b6a8b57082489e438980b20bec1c4832c847308e47f345798aa61daa290c5a120f9136611d81e489a70be41964481862a10d48aa42e385c632aa188c3111e3d117e220827f1d59104623e90d686db141c7d542778c6a09da1a2c579067a12740e784d086231044506831114020db42178345144d0db65148345144e104450683110f3228021a2c311140228a42088a0d08fa1364512852113a10c4624083110822283421a85b286230d1439e8a2709a616ac40484d906220f14848836d08ee117c3ab875b0a1a029451a821d037613da1bbc5770e8d0c464f185b30822283426c8a250b5620243aa87590b1e1b3436986d50cc616ec346848f092211e4514834508fe081429a90910a3603541b289d10bb60dd41bb85cf0622025a26ccb4709b228042088a0d0bea11f451445f588220d142839117144e03e44f984d91402169c50644d993a2136424045e78a0e07d60fa821c89b316cc2f384d9142a428466544d98bce13643668ea509d2287226cc5e70bea13644f145f58cd6198c186837b07b6059485e880889b3179c2fa89f3214228542b090bd08d213622fac3450ac611cc52484d88bcf104450684390b671cf451345ab82ae2d1a2d3c56b086a3a12269c47909a514862088a0d0a421ba475e8a1d09c213ac2278a151b9e27ca290c411141a10b436144d393a210445068a29087236ca208c8a30a42289c2698a1d0af6104451282511f7e26fa269c411144a134c23c8dab145114b622583e88a5311343b945219452134c23c8c63057e26a416182eb137d13962528ff889a713942698a01088e1262269c411144a148426989be8a4314844c88a2909ca1264212845113a2289c45182eb0ae2162436586331cae1b4c32982bf0b4e26a413086fd04ee0ff40f683608a43148476f89be8a43104445182511449139623887be89c315ec80944d990120af42cf850d123912d624e84ce8823104425a8a26882340842089029168912d68818b471452104424c8425096a274485e8a15074e278c6ad8fad13e512d64e884110b3a140c2828507142a278c48e830f096a1b343498f9489a7094445144b59452159c2c484250931115e2368b6888230e9c4f1841113e627441868457144e12145149009140110462088e18890327cc7498b4688af115c845857d088a13b424089f308da0ef470e8e69090f451c20f448188f2115c2be8a2909da28742778a15093a44047df8991137e1cfc3718693010a120222bc9d108ae13bc50a44579402115c240c3a713c5115e2768a1d067a12742ba90a50d221a1426888a3039e44044c84417886e356a208c507068b3c8c48e41c580be071218ec4690a120db418e83988687020c03180cb21b9010e0f4818d0416033c0218f508683160420f433f960603f442842d38a22338c85342cb8d6e14d2153c47307cd0a5e043861c852301745854289a10a3eda143c4a51b850a165318fa885030a5c14c823b034509fe1de8ffb07ce017419682f9025e107a13ec2ad1289095613086c4848318c4137423d855a24e2118c335083d07fe150906683f710bc4dc41f5837e070c2838f3883cf0ab445e41df855a22e20edcad71455075654782ad13a5067e1db856b1d55000e1cf800282db05b40cf88e283a7024c104909283a3271c0d3c3151391067e0d3816d061a236a0b6c6f1034d054677c90a6815f10ec33c86570c8a181c19f80af030d05361d0848d07e60cfc649843a824f0e742468480823703842f3411780c607b41118ee481f3141c70c40f780aa02a2078c045019a056c825814e816f1a4c31590ab0969))))) (q (q (q (ReplayFast.packedGroup 6 0x2e4615b8d60908b357c4224a6984be29a25c7c2b906212e2e76784908f7b2e5c3de4107821e041c4ea4b85a1b607925bbc2b319112d1650d8e11141124364cf89911339231615d8d46918715b424f88c31ebe3f6c4d948c3918a3f3c46148c99ace232c0d8890c801b26dc4d9800d1369231e0d9826d118e0f5c4644ac39586264454c4a8f951e33bc5164a6984c22662525ccc5137509ce1db856d04e523865a282b311c227223fcc9b9093e294c201c1ab060e1402139c4a303260cf42688273080515a63fc8568894f12942534481886a12022d5c0cb0b551ace0188a4a85170a2c35940438446010a4aec0631dc9117e2be845e822f034c08b42ff80760bfa117c0d522f1076611781d892b70efc53447638ec6256a470c49f214e41dc7e78e8b060e06ac28089d88297161c0a5450191c214047e0495793ca26cc4c285c113d11d8e4ab8763087225725b5ce8b0a7a369a231c36f08c52d9616b84fd0da52a56189830f15292cde0d589b896572d9459b842b16552d96218843716c92a9e4fa82ad154d2da615782b9135508f611e8913055e267a11ec2b904792d1667889ee967f2cfc69189c0967f0aac8584983930629dc15689ba96732c1c1eb8afc8b8314442e04a23862226f47548a22965f042c75791289653054c8784a8f98c20c423fbca8f0fee1f62591c89f086a226a3fbc2af0fed1f9615d87e4963710d421589fa950b0aec54287da9617282421a89ee94f334744de4955855a0acc53c493392662552581c2b9055e269256ecb77086a2e3a3e3c2bb05721f1a56bcd8313e12b3e56787c705721f22567c2bb057a21e2563c3c5203a11747e18d4308352a8e782903c95432a8415782ad12112a8649282b912fd24f649e8919934a0abc48c4a93817602e416e82ea8c3f3a8430f90f3121914861d28520951f0af4546c2b1121510061db8400950b0ae46c64a8388c6403a536c50d1f5d29764e38a59923e0abc4d54a29925e0abc51e47ef8fde28a415e880a948710c421b8b5c927b0ab415c893c910f221c15c88a0946b015c02d817291e70f244794a3385723692514c2b90fdd289e82b8fc2943b246c15789a6941b0ae4156893e938f0ae44a141e783ce2292382c3c30c9a1c124d0caa1085e2a8a458c8b1136d01be0378b0508562bea479c58517151bb673e88f28057110c01544a7894e1bb24cdc3a9018d260e15582b3134925de232859e838300cc01081c0923b25dc1578ace80db01b40d148e3828a051c46dc04f1ccd118e1df84670d3a03ac231487b91b60ab415c887a91b7224c157887891a702e424446f187d200d2374c8a90566234a367c48902f2118a336c2170ede086231ccb2f08562c8a1f4cda907d1169e0bf80c68b1b0abc565453b88fa169a256c2ad158d0476134811c887f0f1c25642a9862a36b20f9c43f0de1052e0a58f370562238c0a5c53b029603e44a2414b91b643d429d88db143a3cac2c6846b1d361b2c72b82c90cda11e413086cd0c721b3c80e814b055e0ab4154890f03e6141c84c8ff5075d1b3e4d086890dd116363dc88db1e562a2c5428a8905d60afc2c686cf08f22a1c235901d1e1a120454190991239236e22c87b90a76287479589830592236446d84251115236e2b683a711b60ab44c889c693072a2c7898a85144e11c474d86cd0cc619ac1d38a83062a0dec7dc83da920f11ac80e453b95221ec450e8907128a14ec15689d713a6266c212810b1305266e1648a348a7728744838a8b0a76266a4c1ca0d014a421a29dc56d13060efc8a283070a76413a4c1c0fb0a763a7a483ca911452241c15689d713a6260c1648a33146b328c1884a33884a222c3e04a29928a2a2c5428a8f1466266c549857305760b5c41386cd145210942159097150e12148134a298d5226448058a83060e3f041b28a8d0a223d5227ec51109f9289e21290971526222e4458c62944b3ea426a4a1d93060ab45194a158b3a0872506c47507d20fbc1e0832d00b205ca4acce45139922ce4ac88b2940305dc0b7445988ea14a4085844d093211640b748558576215238ec71d05760af4487471d8ff60ae43f0401980321c721e6c01907990fae00c83ea8beb00642fa464d80321932255c019095512b600c84ac93e7006477842fd80320bf24f1c019215d275600c8fee92d700644b549d1803241224e7c0191f39031e00c80c6806b006401a43c380320f0a42bc8570576275241ec9bf107a0aec4d849bf85660adc3fd49a995ba003457049a1855a27323fcc1f3213114ee0d988b2896715040424481862a120429d853d0ff212ca4c8cd9d1fe51ed60d987b4928b251448e4959855a225a4a2c2af055a243a48ec9350572266a483c2ad14d9238e41382bb1335238628680a50435237e156831091b70ab44e448d9855a273a468cb2916362cfa45ec443201d22e61b28374916b0c5456f431b86360a9a451c2f1062d222e23c902690ef07a45d04195839e0652423c4672009210e052807e899737846e984cb1bcd21060f78cc2907f35bc6c589188fdf1fbc15d891e90130c3c4744555846e15523f8c5130a691f3623a83ee8f7f073c59d47bb886a244a1e8c87707a11ece1038d248f3337146cc8f611a6d1ba615689ca8caf15ac32b463b85c21caa1f5c64d07d507ee2b581fa879b0f341e58034890f13b424344b78afe) (q (ReplayFast.packedGroup 6 0x25fa171c4531c110a262a083d8810b10d4248400d801a3c42025c4b31d2d00ae29a84912236089c768400d8c3e00342d8856d099e162c3658e5705110036267804b0566029423b800d010a00ac2b0850d0b620f14837831d05c62ca4334830b0b0217d410e42e385660aac4cf89a3086a0b8a2d8c4cf0b6242f43e145eb811e022c10d45c18be632ea2d8c61f010b012c26780850f85133e267856d0b62162a2dcc443077a0a9a2d8cb3f08622a02201c49f1b5a100c83b44cf8c3e133c85e87bc899f012c1d384cf009602142b688450b62292c6438435137223144cc44cf801a012c0428443077a11cc1f38307074e15b44228a4b107a10e45294085908606ac2b6858b0d9a1a4c83b898280970214025856d1b3616e4720404b810a1f7c0258085001a111c2b68471093211e4267858b0d96395c39f8d9a899f42f4749856d129217046be42a9894614742674289856632847548c9e810b0a24042856d0b161b2c72b8a811d522cfa042c085001a012c22390bd05510216144804b001a02142f58c870d7e15b42c586cd0d261c845bb45eb8ada162c3658e570d9a1aa4349844708e2126423c873f11c217ac5ac90a9163917ae2b6858b0d9a1a4c3908f84810b0a240068e9301090aa62328485158d0a262f58289009615b464386bf0552292c41e84370b121b4c2dd86751ca6387c64f467588ca353a154cc870ada0aa231cc5bb1c3d17ae0258471001a111c36b45c19b5a0c3c45a45b98b1610c628885b88513012c006828903e5012e218804b0b822e4421c89be8b8310c40258845087220f22d8c2ad192110c6025800d1d2610c42c38b928863012c0068e9316590216221856d202e0c1c1598dad1911012e02582b30109012e30f856d0b121b5434686cd0cd6198c218820500961afc41e88450936321c18683db09220dec0b08e4c8937142c70c44318096098e28590b683272e1c87e80c68097260c2b685890d9a1a4c461400d8936098c025800d0862064c2b4c5b1085621ba218c959087210c44fd42b796c210c45934263801a1f0c025800d217a098c72085c11b35098e0258263056e161c284846f0ac202940b89023054a3ec4471430b8ada162c3658e57151e15a451142b7861615b4006858b0d9a19ac31c849b0cea1afc15b88010bd61fea33ac2b70ffd18e6006804b0616126c85e856d0b161b3433589570c72170450389d70bd627e231cca0313ea17ac4e945bd90b6217c19e885288f717cc10e430b801a012c131819383261f0a131c49b001a021615582e31345012e006847b06160acc02589fd085627ba025c56d0b161b343548693093e36b472f8fdf060e012c0d585b1085602144ed82630a02390a2d8c9eb08622722294cb1b13d610bc4f643d7948618e2185c47b001a0c2c24d8c890ada162c36686a9093e294c4dc8fdf0096098e2b6858b0d9a19ac36582b7190e1bd41318800861714a44c14263876e0c2c1eb82630b6114a623d856d001a162c36682b3137206ac52983070d52127c155861f0a022432037c10b00dd126e159800c88f7003423d87c3084a15b42c586cb1cae042c22c87cd060e36b424d447b801a11ec22c87c288f700343e1856d0b161b2c72b847b09370acc5a289fc88f7042c2b68ba114a509ce183849a84db0c84423400d801a1ef212ac26d20ed01be2388173013e19a4294844d215a1f32006c00d0ada162c366806f032609547f1827308f5126e2848d7488f711c40b7817303263f8c30f90230126198c2b685870a1619a458c849b08f62b848658aee88f719ac1db8e7b08f633a224dcef3198111ee24d8a690d8909ce2b6858b0d9a19ac31580fb07ae16f457089b7061a0ae46798aef129606ac4214255a146064e238810b089a05bc3e69023064e38c4877406f8ada162c366800d08b201bc0c982550cd2187a12acfe30cd61e343c741938ada162c36686a90cd61a4c07d8b3907ae127c8539077062a2bbc2018b9680df003422c8afd0ada162c366869320ee19ac46389b4801b1e2c037856d0b121b34335800d15f62c1457185eb15e20f5c07d866912990036006856d0f1601bc2c486d50d1a1b2c31986d30b76055c12a8193217a09cc0528ced0a8a0edc88c879718c22c22139c5890daa1a3436985bb02ae39043f8853510fa124428a80d5049a1ce439d8b8a832715b43c5806f0b121b4c2dd86d50d1a003412a8157116215b42c486cb0cea1b4c35186cd0cd60edc0c985eb04e62bd427483ac832715b42c486d50d1a1b4c2dd8789136213a412f819315cd095657c87910f26055c248848f08f642f457f8c5d0a6900363c5800d04a91e3e57e8b0715ca17ac579478d8cd61a4c3c68b6b13511e365768fcf15bd09562b6806f0b121b3457d8b05161a0edc24f825514e900362b6878b001a01bc30f85890d9a1aa43fc80a515fa2c1c1db8cec801b1e2c03789830ada1624366866b0d2641dc006826d055a29c42c486cd0cd626441eb8aee8f17393c2b6878b0f1a42f45878eb30a222c4a3c6cbb116191e2e23a85630f1a42f47b4878a8f1b15b42c486d50d1a2ec45838d7f16291e2e2b685890daa1a3436985bb0d9a198c0ab878b0f1e1e346308af68f1711d4085817301262e841bd47898f121e2c5748c61892214d488d8c5d8a2a3b425d8c56d021636b45d0c307108d2e5e4db82b91295) (ReplayFast.packedGroup 6 0xc3c49a418183020ae43ec87c705720b5c3668693036612ec15d830f0fc11f6e0d382d70d9a1a4c3fb87db0fba1f9c3f288988fcf0b5c36a868d0da6194c36686630d261f9c44f8375112d1f9e16b86cd0d261f9683c83108fbb1f740d347db85ae1b5434686d30ca61b34331869312221f7448b890f06eb1d541ba41a785ae1b343fb8015034e0ae43f282b905ae1b3434982ad036612ec49c8315126d069e3ed82d70d9a069c3f347db85ae1b34349891112261f6c43c47f7802a3a7400a8b0286eb10e4247830f1f9e11f41ba906106b51fbe0d9891e834f06c40d347e785ae1b3434988870fca0ae444d88990e420c423f2c693110221e4441804b862a012a2a0c5411d2d069e34982b9034e12ea3eec1810eb5069e0d38f3f13b1069e7dd81a68fb70c5420b84bb0366243a3e8c439091d060608582ed030244a23ddc7d107a21eec21a8b230572220a3e8c4bb205e2b5c56e82d70d9a0ae405b83d312c11eee1e881b103661eea3c7c5870fb91e363c6878e8c73079411d82e68303035c09c8fc8802b06043ed8639094a00543e888f5063e15843f147d18fb6129431c80150a16060410e80590fa2085a3f1d073077e278a3eec7c105721d8a140c129050118e631c861e8fb71f6c2c390bd09e90fae1de844307d51f6e31c88d4867f0cfc4e2455787ba210c65841078aae041c8a246c38aae1b0a267c327063e133a231ca83201e405c17d84628fa72b54188470d8e1a0c423e8c5831c960cac17c8f1517de139a3a3c4670e8d1f3e2268a828f871f3c52e46959d5e050231ccedf0301184634a8e1e8303060430887c30c722a823e7c7cf055a0ae4506915912811f3e1889159143918e630881810c721f0e28590fd07611efe6728aa28e570ab43e146398c720ae431c872b001a0ab45518ce512811cae30889430c711c3615c8f208c7315b418886110b161b4c2dd863913ca387c4f446398ada184438686110ada0c442c586d314ba18e45514611a17a0602289c311166a1b4c5518a1d0d460aa2005c00b122d06060c087bf0a26359446a86110fc9144e3df81811aca2354308872b0a262a12395c51303021efc6b288d50c22230a289c8d50f7e06046b285130c221fda387c2110c25144e3df85130ada060446a82df0fb6162436686d50cc619ac34682bb0e1e1f443e987cf061a0f6c248837b057203fc395470f9aca0b7c30882b905761f843f387e3061a1c3a3edc437086a2152289c67503031adc0c085130fba0aec3ed88d08fbb1fd454287db8ac2240a289c1810f7e144c38ec815130d144e38e81810576262c4628985086a144c2c7471d8302161c4098819086a163c46286cd0a16198c3f7418183020aec1d685610e3a0ae448187e28e3b06042b682ad05720aec38687dc8e1f0ae443e871c8e1b162c289c6cd0cc6200a15ec2ad106506062b6858b0da616ec18889090622235416f856d0b16238447b81811002162c3df82bd0b0e1f0447684a50a260c1c00a890f061a35c2289c6d50d1a1b34335866307b605840b2837b092227720c0c3110daa1a3436985bb0e1a1c3c3e487db057a10d429a84910a2614540c08eba91ef0c442b6858b0da616ec47b89099c3e203a47bc2bd0ac223dc48889038a1625da47bc58b057a1b3415886631006242a476c58b0d9a198c4f08803123523863df856d0b161b3433189d910061f9240ac2bb1029234615e890890230aec1568810918f1f24158889285ef0e8417b48c5950a230e6c689088fb71f6c44f487d8b1e1b4c32986cd0cc60c741b1837b00ea0aec39548038a16161c3f747bf8f7e03e446147ef843a024c776837a8fd70ab43e547db85761f4a3dfc7ef10061efa3ecc87d0fc51efe46188c511aa2b3c3ec858f0d9618cc27482bb05d61f6c3f582bf0f7d1f6654687d8918b0ae43fb48c3875a1fbe23689690fde11b46a747ef8fde14cc1d880d922a61d6e3ad87f6916b161c27a47e58fca3652401c71d087222d43f382b9100522d615e82bb122d21f615e82bb122121be7e181408d431a8437e485f82f2031a392c1370e49080e10b80f70176080a42dc8011261214e047808b042921162218ffe90870f740f48cbe895f066c2574427957e2aa42138ab48327141c0c9484194ce295c5308481149d20f65618aa4900342046c48f488ff71e5c46847f99a3234a400047cd861a0c4c42c42b7856e10ac21b8b328f872684215843515590b061608c2714811b7e1e38d968b4b1b7c5ba8b7285832b0458982c114c909de2b985a504ee1b9236fcb7f0dbe2df23dec3611d7216223cbc79716de0c341898b568f2f0c3c1898b528f27391c2c5428d851a08523c8cfa9083d1e3e5b3830d16a91e36187831316a11e265c18c7706aa3464000878902b6352a3c5ccc7087e00d23c4cd5106aa354a362c031065d16c636285b08e7f1cfc0f481ed19691cfe4208dd88e770174197470384461c0a376c8f711da1bb44814739871e0ca2381c0d303da096e12d8f3d00f11bfe5988b8916f610a45a446f5807600e400046c58e061b1236bc0d103111b165a18b4c8d7f0c4c77b8c5e8b631bfc5a54581999a329a267c9d512d61d22087c327021e211a255d0350956278a1fcc56b0ace2d7a17bc06905ee0fe471c44b383de257218ec43909223a0472a400d801a0c744c082ad14610c76159830b8556))) (q (q (ReplayFast.packedGroup 6 0x872399c31505a51b762b086dc8827042c8a5440f8826103c0cd42139642084c735472b89b60d3a061cb2b01851c160678756870317b432283fd0742326c184437f86fe0e021eec3dd0e0a07a442183f719191c1665883f719150f761ee81ef03da3252373c8ab11591b1600e86c48dbb142472d46bf80c601a466946b1874a0e8c71946899c0a0e8470542818b0a25ac14080348bcf142c25481b9098d08fe0cd823e8943161425045af88fa16ba226c46d089a1c141e1831f07cd16be2b88d9f0dce32920dec3bf0ac637040de458980be00d22bac47d097b123c8168c82820f12f4083454790e2286c07e8b70801f0b4c00784fa8a7f06cc35f45139bae246a1afc33d06be317a273c4e70fde2232273c1b1036a2292036c57f0abe01b414944a184d22d3a22bc31313b105460a8901887db1b744d682bb107109f613e8921055e26b213ec2b904f90dd61db85750a8d0b767b78fd5073109e650887d513ed08fe0d282168477429c18841c7896223220d4c01b005a0cbc87d417180de00320a9c95514f1052e09e866882132b24157897280df13f40a5806f147e04240378e9309f9042617584fd029611dc037810b02de280432b83bf12b60fb4212830714a61c32050c1cd0be901be27e814b00de029423b817105d63c3484c406f89fa052c03780a10a0a3a22037c06f01431c343df8a5c80df13f4037814b0a0a0bac23b8a0104f2028425881bf15261e3c210887b0b3e0bb409e837480df13f40a5847704f2141403780a109621ccc54982eb038e0b74176823f047610843c781bf05be055c2c390410a9e15240d484e708ae3fa42298153069200d2037c2790212391c2c486cd0d2601bc250887a80df41dc18882b900dd128625889290366144a084c4b11c8e1e8c3dd40a182120282240c72b0a51115e6088c1f17fe2eac01e90d4882f14fc62542798ea20e9c0a541cd806632f20a5c4b1029644c20e5c6d50d1a1b4c2dd86cd0cc63f94015414b89fa12c40a587e708ae11641d7414b8a66012c17581ab057e052c24084b10ace0b5c72c8c630d9a1b2c1d286930c5618cc83b86890622210412f8b3b19e6361c72f84bb223209e40e681cb0092037c25085250d6217c42d791130f5e26443d3414b8fea13f417582bf009606ac2588471146a179c049814b082e1f4c3669081101229423e9c69320ee1f4a20bc56705ae222c36684250d261fac1568311082e3a2c4ec44818fb612023fac4b10fcd1fae2b384b1107a2a546d647e7837e012a330c7c70e4113f633084fd0f8d1bbe15d88228cc31c8427ecb470eb60b5c36986610a1a13f435b87e705ae1b343498b470cc212c40a590a90dde0aec63247e7968e1d6c16b86d30cc2143427e87e70dde202c15688368fcf0b5c5a386cd0d2612c40a590a918d21ffa3a8c4b1226119862588660887f00c421f46c7a05e1b1c34846618ea21f9c33047518ea21f9e3f382bb0fce0ac43ec81ab0fd6397c24f83108fd715b44bf47e78fb206ac3f588110ada1f9a3f5c7f50ada1f640d587e78b161b3434984bb061e052a101c20304390f6618a83d88fb3012c46a47cb899213ca3e4c86905762822240ca1313f212044f4400b9276002a36fc55f0dbd183e01888f286370f0418d443f805a10fa290c2330a4110462b884108a7f0d546214457813a183a168c7d9158907ee0c088c683270ac43e4418185761faa037cd8712e5012e16880150326012c3e5806f095a2d8c0d982ad0fa62b040fd8e93156d01be025819305a21f6c22b404b8f96012c00a806f0301012e0c982d116c61f2c22b819305a22a7c0d982ad15560c5402584bb0d9a1a6c2c586310a7e09bc47480fb01263f223edca9f055a2b042408aaa8f97064c16887c785761506156883a88af064c16880150959064e0c987c686eb2eac0f78c10832706042d1837503263b7c175823721c10dd622b82d10a820b5c36a868d0da6194c36686630d260aec1568c7110520dd441345418fb60b42025c6930095115e16880150a82115c23c8f1318c515063ec85410cc30ab415d88288a830b5c366869305760ab463487cb0cc20c542a047e5855a20c23f0c1b322091f6e00a87d9855a0aec41843f98ada296a168c2d10302005450d89e90fb21f6c509848113f2055c3b3876905be3a4c1fc8a070b1610bc36986d50b761a3407c802b14591f6e3ec82d1002a27a41888a1b08b227e418a8dad1dbe2d023ecc2d10e43203c15889ae8d1323e4472848111dd0b4616887c6882f3f3c39089c885a3060434484170326141c87e83ae8327168c3ec82eb046e0b440c9441785ae1b4c2dd841701f21f6c18847dd934e0ac44034417882e1d44632848118e11f6e70f86b6882f105c3e3c0152261105e2838fad1dbe005420b87518ffa0ac44ce441798ca105c0a546899dbe1f6c16b86cb1cae00544c68a090ea21f1c74989a50d1227f23a8c0150fb628240c087530ea20b5c36a868d0da616ec16f8b0b0f8e055c3ee802b142d1f7616b86cb1cae168c17582bf1e1a318c7878479120e27f23edc181002a1f1c3ec8a1719ca0c423ecc4710b460bac17682bf1e1a3fa444547c7802a2b120c0c1811545069e15c82ad128d06063fb81a70fb60ae4764818105720b5c36a868d0da6194c36686630d261f1c442837510fd1f1e15c82d70d9a1a4c15681b30976) (ReplayFast.packedGroup 6 0x170c2f68119227609c46d7819902ae059c695840b0d59066627e8856829b0da419d81051b7a04ec22980e70136305c84a84070a6e0ebc0cc8e0b1c1a03b41d282271f3e32ec068874f1a42103c6954013807e03441f8809b00f6170c2e285ed0c863d14009814d06310da604d83b286773824082833b0f820acc1768aea86770cec83483688677382c83485871c12039c7018dbd091a0cec3fa84ed069e381219dc0e71c06026c24687f51c0a3dbc70382f3073a3dc465d803f06b2034403d85c30c820b8e1b3814d86e20eba073c09b00ba0b8c70280e70676382428f8e0b07e6053228fc33b01ce0da6244817d11c50cee19d8391071e083219dc10501ce114c0e0d0370651039e04d852b02760ebc29583f105c6381408284490262364c6de80e599760e4c695837d1c0e14c41cd82f5019631bc1b885ad068e13240e086fd0b860cec2f686411e8a04641b480e501ce15dc251851f1e8507060e084f28b5b32ec065803906e2017432385cf0132055c0ad8c731b5d14ae1f882e31c0a38241958cbb054e0e4c1be8d2b0216381a195c05d0136108218bc5b10a5638320a6c7af06ae0532171c05d020a305c36883171a3e03b473484a5198e42242bd8b1f05c50c5e082805d0da20be41958509182e3982082c105054f026c1d7414d884232ea082c317020a3814340814c845f082c350414d86360a9c1de8e6c820b0c5c80b8dbd062e38241e7839306fa34ac70382f5020a04b465d8357021605341f888091c15042e1ab8530820b0df4703839b072631bc6958069062e38241b88d9307ee36f46c9809b020a042c0a38f731ba61d2c2e885cd0be208bc89d85ad1c011a061c88fae8a633d5c30e431786e20f8c701813b197600fc1e7809b088636f40688317212a39b47b7834f0e560ecc70384e91c1a02240e6839f1d4e089c4ae431781a200fc03d85c30b8a17b432188a3062e381417780131cda0fc42068f451b25102e1028209041637fc8728dd2814341ac0504405a22a36ba11ccfc31b25083660b859e8383130c75341998816101451240c982be3b4c86940b5826a364a04dc0c9182e036406d8d2b1b7a32ec041803900c602d4706809b018201ec37e8dd30162335c29b820d1c0a42540e084c30332173c27b8dff0ffe0884703839b0bb5083605a8e0d01b632ec06c8d2b01361bf429b8039019201ec0588cd70e56136c22484f4813702d470680db197636f406c8d2b019202ec2e185c50b8e173c11c80b11c1208346ae86810a6232ec03180390106425434483e300ba08bc3828e011bfe026c6e9874b1ec60dc40ab815b1cf216b682a8dae81371fdc26183710b5a081404d4681997602c47048039092a1a0484a805d0a6e0eb41b8874b0136374c1028209098616b46ff468181621a0470440b186b20d5c70180b11c0908e606c8d2b01b632ec05a8e0d0b8a173c11c85c90c1236f41b88537075a122c0b1875c8e17116c6d742399a5e1d2c10282091ba608e46ff4681880e1caa1a5d01b1b5d08362e285cf041a1d02196c3810262364a05ac0db19760364695803901920cb405a909500f602d470283a3044e036c65d806301b234ac04180c91d6d02d61a58e09016a382c24a840711a502d611380db1976018c06c8d2b0072020c6de80c9074a176c2ec85cf0c06257405a8d5d02be1d041258184816b36f406c8d2b0106036c65d83a50192089c1a58e09065a380c03187a10b8e1a0484a840f016a305c02d81311b26202c1f8840508161c240cd80dd006a0c04385480b9cda3dbc385ce071f96081475846818c3a32ea1a5c32d1c06089c06d8cbb00c603646958039010636f4064835904b2170c1a58d4d1c150d2e06480db01b234ac6de832d1c0632ec01c835904b20d2c2e285cf01761a046d7815b0b56025c6ff82051fcd1a062e1822701b632ec03180d91a56020c06485d9073e116c703434b8b8a173c2e38cbb00c6374c3a58f6306e6056c7038daf0f42116c1d28e0a865b089c06d8cbb00c603646958039010636f4064834b1c0a0e8c1968e0906ae162675b8258865b0d2c70283a3044e036c65d806301b234ac0418dbd0192176c2e7840f0383017c01c84c3065a0704102809b0e820dc46ae83e30fed103e0418cbb00723a9c4ae432d865a0a441b887271ab90d2e11380db197603646958039010636f406480b5182e0be47ea834b07e2103c385840d080a382c6c983a512ba1c2475380dd03361622207cfd507e20be4734822701b632ec06c8d2b0072020c6de8c170d023ed46c9840f073e381c1be845b090a36bc1d68f3b09d2372c6ae440f87e20be406480b512ba1c2475380dd081e1622340c0db197636f470483f1044e018c06c8d2b01060324705848d074a1a02007c49f001d0b9e76e82e6901305f424448038ac22922338c80315990a2625c86710511200e1568a208fff0df40eb83ad1f020ca489190b320291ff60688f7c8fef130c19447f587e60d4c30b864b0cfa10f23f7c5d305721d023f5ce5d01311f9e647828f19751f6e6f3820b1a7d1f5644787d5143237d449047d591f628644b747d39a5a0c423dfc17f13a11b1e28e86c68f7706ac025437785920dda3d7c9cb055a2a1a3d3c1bb037200d23d1c06901120e6c2ee479d844607a43ce4043831a010c0f49164838f071c46589bb035e253a3c7c05f00b2)) (q (ReplayFast.packedGroup 6 0x9c1b887270b9a19043118101a2863812013cd9301c6004c6ae80f11c060dcc013848b054d03c61f88d9300263f540a28e051d06442a071c0131aba037c0af804121a617bc7378ec30fde0402041c371002635741be83830216380c69585d10b9e020c06685f101e236bc07181351ede364c1f890d281e3004c6ae80e101e1038e22d80e281cb434c6c940e39c0a01a40098d5d0136382c34480450bb6434c10f8d9302ea27ca055ce050136305c071811919763a0c1d883af1c160394695804d01560e142f2411981c638140098d5d00e6034408d85c30b92182408c815702be34ac108845b212a382c1c08238823703440098d5d007601cc3ac807b212a0bec3d68ea681c7004c6ae8daf01c2056405a80e3197603440098d5d1b5e056408cc09b1e8e061a071cdaf0026026c1d7849701c634ac026816f015103a60098d5d02b2038470480e91ef632ec0758e028217004c6ae8371070603be3938d2a81db004c6ae80e10bfa053a075c2fb00a608a2074c0131aba03a40688feb0236382c7018fb51c0a0d5c88a40e9802610940a240e781aa3d6a072c48b1b7a020c1d080690026357404d80cd02be3df40c3821f0c0e27cc2f881751b260ff486940e38026357424580e102ba36f42d980b58c0a17ec0a7404587e60ff405a8e08802703ac70280e501c6004c02280e708da07cc1f383c11cd9039e0738d9301d2039470180e31c1204b465d8359021501160758e0501ce364c0728e0301c63824009848b0b9219f40768e6d07e204b465d8359087a0394071804501ce364c00980eb1c0a39b40f9841501d21d3c3ec846f093103b60758e0501ca038c02280130606407c39140e781d6381460b80e7006203b407784d481cf044c0758e0501ca038c0228013182e039c65d804f022211b40f983e70aa6156c8bb40e781c6039a085c0450c3a348469540f7807e0962075c0eb01ca038c80b40eb808a03dc69580eb0232364a075c0e31c120394701835307ee1ebc071811301d6026c02280f71a56385428683350026305c735841a81ef038c70480e51c060d4c19a801301ee364c1fb87af090a106a07bc0eb002603941d380e31c12380c1a9812d021632ec70380cb07361e7c264831681d7038c70480e51c060d4c022809b01ee34ac0758e0706e6059c6c9812d197618742e186410c45059e0758e070136011407b8d2b01ca380c1b980e31c120d4c1fb85a881d7026c02280f71a560cd40718e090026122c0858d9307ee03ac3448dbd0e161c5c2d9410b81c638240728e0306a604b465d861d0b86191430b8e0b08b60c62075c04501c638240728e0306a6004c24583f71f36192c737867d227610f46d787d901d61d3a072c01308ca038c70480450026122c0728e05042234ac0b38e070332084c65d861d021617241f983f70c12382c6c9817d1b7a16cc1a5421383320394702816701c63824009812d1b260fdc7db87ae8333039470280e31c120d5c107416781ca38140718e091d5e32ec1ab80e31d5e32ec02282111a560394702805d1c1218742e185c90bda182433e8167079e044407480eb1b2636bc1fb913a82cf038c7048013091610ec1f98e0b08b609e46d740e581ca038c02280131faa422c68f83df02ce0e9c8a884f682cf017404d84d31a9e0ec2072c2f901de03b460b84d481c701140098c1701c603940b38e0300ba0f8c17c8d1f0da243fc076846f0a120b741a684a5198d059e009813b1976039469580390196020c03184951b7a382c0b38e07073a0bcc1b982130cb6197c2e385d70332178a109c3671c0d066637e82430d91059e00980e3088e3dba072c09b0026011460b8e1501ee14347d840e39c0a004c022813b092a36f470580e31c060f8c09884511b260ff4072871081c7004c6de84951c1604ec65d80d11c0a0d5401f807b065a170a022c1991c0601146958dbd002611c40ab848b0136305c0718cbb007e03440c386070b8e01ec1ac8f871c120ec41cb8fb081c7011469581671b5e01540ab80130136305c09d8e09025a364c07180ab070a0ec2071c0e30916305c1c183971c0e39ac70583f5073a439a0ccc0451a5636f402a81570026026c1c9840b0332083e7578cba8333122c06881870c0e18242e381990182374a0ccc6d90726305c10782131bfe1a2431a40459b7a0cac65d80451c0601740098c17033238241f18fb10722130419441998196055c245809b06d2102c70283570c3a06642e4440b89a642f41d843698072032c60b83710722026473585d31c1618247f5432b808a0cac701433b844e3832022c013008a055c2458dbd08161e9218ccdaf0026122c1ac861d0b92182413cc5b31b790666304818682d3122c30481871b79056e30e80cb1f45051e2948278823303a46904105843e031a073c073028d004e6de811901360cec09d8cbb01a2039c701803f0026041439184490262364c7368e05212a01ec3d785c307fa17e43208e0b075e0dc424481791b5e44dc311815b1c0e05361c18d2a82330cec09d8cbb01a204640b58c17029904660b480e71c060cec09d8cbb007e055c009809b1a5641c408c80990ba2171c30e909506d213b41d7833308ee0e620b4cc1702d205367c383688233026c1b8837321be436c4f98e0680270cec0738e03020a114c1f8813b026236f465d8d9301a200fc0a6807b0026) (ReplayFast.packedGroup 6 0x1d6401383b30916091c0c440278a6e0cea00cc0130d2a00647578cbb007636bc0468175015e009c70440af80c6020c7038003073a022404d848d020a1ff2013c0271d5e32ec01d8daf01a2018c00c80831c0e000c1ce8089015e3814074833d01621ff42ed85e1091611f432c86830c460dc41d685330a6e149c70640e99d5e00ec6d780b10106381c17a8eaf19760344031801900060e7404487fd0f46176c2f1848b0c92196431f83470c460dac24183710a3a03ac1d640b182ea023404d8104815f10347ea403b997603440098d5d00c600640418e0700060e7404482750c2a17fc2fc80b30c06091c0c24027815e38240778daf011a009c0ba80e90106381c00180131aba026c031803b01a201ec2e1810520b1009e00180131aba364c0138cbb0076034403d85c30bda0e040584027815e38240418e07004e34ac108839301e21ebc2218447065242f41d640ef815e382400180131aba038488a8615197617f42f881351b260c24058d0d31c0a0fc47ea40af8032000c0098d5d091a083c01d82591e021d7200cc0131aba055c0af82111a55000e70580af0106381c001839b1c0a0e7c7068009082a1caa004c0130289000e0048e0d015e382400180b1197600647578e028033002470680af1c12000c0588cbb1c160d4c70285f30e5634ac1f8841501c6364a001c0031c02020c70380890026357400c8cbb0076034411281188033002470680031c0202bc70580130136042c08d80ef045603dc00c411b815e382c0348e0500ca364c20a8e09002635747da8e6d1c0642ec1e9879a81ef05f40a240ef800638040418e07011217643018115002635740af80e68013000c70080831c0e02240098d5d0466002470180ef1a56010406680f7041e0466031858881ef004c6ae80ef1a56057c06680091c06000c7008233015e382470580831c0e022407b8cbb00c60d5c2ee8e0505fe3ed46c940f781de34ac0098d5d019a002470180031c0208cc0578e0b0106381c04481451f6a381403485db0b9e3db40a7874081df00247018e0b0136305c36c839300d639ac1d740098006380411980af1c12020c7038089002635741e98011197603bc004811506e61bca077c0831c0e02240578e090006380411980111976004c6ae85f31a5603341b980b5a2c6176a008c06306b2034475b80f6800702bc0098149002635740578e090022380c1e98e0b0106381c04d80031c1a1bac4e78d2b011a0dcc37980e11b5d000e0088e0b02fe026c4e880831c0e37fc27c8e030026357404d8c171eda374c0c790310baa1884695865f00060dc41d780d7076100461078e0b02fe026c4e88dff015e38240418e070112004c6ae80d100220d5c0588e051c1a3f547da822d07e222bc6c940118026357401d8e0b02fe026c4e88dff04b217142e780111a56057c2d540118b8a3b0c2e18f070026357401d817f013627446ff80831c0e022c36c8211139e169c10281571c1a1d1410f81f703f2004414d40af816a382c0418e07015e38141cd80690112004c6ae809b092a0ebc1d9837101de425429b8e0d01aa089c2ed85cf0e4e04562f98d2a81df382c24a809b075e0ecc1c78c171f0d02d670580131aba026c05a8115197600ec068807b0b8a173c24a83af06e20e4c0774115823602d605a810b819a03442e08d2a816b020c70380af1c0a0e6c17a8e03092a02d430285ef0b8a004c6ae804900d2022404d807b1976176c10f81351b26037c08a810b0116031c2d381791c0236bc1628efe8217004c6ae8e030092020c70380af1c0a0e6c17a8495016a171403d8cbb019704d40138d2a816b19640418e0701360b8a057c09b0026101c24a83af076639b477784690c0202ae27684528107042c0658d2b1b7a004c6ae815f016a380c02480af01560dc40418cbb212a056a085cdbd019634ac0098d5d019a02bc04d8f6f07e210340728d930bde03242e7848b02160eba076c06500c6364c074c1351975032e06580e881af17941c280d681d336f4057809b182e05a405540b5823202be05780b50299032e1c6838b041902be0658e291c0602d4695809b0152055c0098d5d1c1202bc6d780e11ef617a407640af816a34ac04d8383015e055c05480cb80420dba057c0b51a56116c70583831c1236f41b7848d0026357417782fb0602380c70283d306a60fcc05740b59b7a032c705870b1b7a004c6ae815f01c203b42f480b501d1046e04d8fbc81d714dc70640cb86ca032c0098d5d0082382404d8c17019a057c2468f97030e0dc407586071c06192430b81671c09032e65d80cb0235059e1808167076105a6180916702cf0ebc6d089768237046c703415d802635740ba84051b79046e04d811b075e305c1bf411b9976026c0ae811b03ad05762458e090026357401d8e0306b20f4c03d85c30b92191433e8617087638141f88f6e823732ec08d8dd3013614cc1d385371d4e383406982270182172c31485b504ae34ac10288d68237026c60b84c302ba14e408d859e82bb130c02f801302ba0ca43988f81078614b427b415d802635741b883931a5605740af8dbc82bb032c0098d5d007602640b485d2829f082c6e9411b871e0ebc236832881cb004c6ae83f1081a039208cc11906fa02ac6de411986663dbc009809b06fa075c1d784e920fe0ca2013c0131aba026c6c980e307e2)))) (q (q (ReplayFast.packedGroup 6 0xd202cc0ab04ce09a402c80810e6102ae1349073099d02061de84730a1a02ac5da908280b3158c1f0801b08820f8c0b980590b3e099c83a4059843a14340c1401b84ce020402e805f00b21e3c00d859d088205cc0c14081877a14340518cb90101006e010801b077a0fa42ce878f07d5062607588d4830f0be430d41838fb20fb2094c0d3044639d43ce4029805e00a4018864d025204f41e482690d8a39243074129830604a425085851e2e385a0c1c269005e00a401883c9003a0a442b080b1050105e671282e11b9105d65e9859e82df065c3b740bb81760eca075c2a301d501fe194832f00b201fa041c083143d05a6164819481530ef48668ffe814f029c7b380a882cf06cc18a826f0c5a18bc34b8288829b0ab45574013829a004c4fe414d836605320aec25f0aee18cc3428d8504f613441da81130461056e1c883ac82b310b4208414585760af2081c36f0d3903ae2b2859681d3263407e881a818710940a280c301d603a40818d3108c503ae0a280c308b22352061c0c301d610ac65940eb8186049c2b440c381860bb414e817107ad030e0618679018610ac63540c3828a109433a85870dfe030c15b85670a2203aa0a2c1450901053e1909016829b06bc4b24145884a05141df8772828b31c42178678824f0ab41598a72823741dc188411989c61e5208ac2c916d9042e2b68e7081e31544078410580d628aa081c0e90f9d00f601e84b2820310ac0cf40f7878e1e42078c54b0d8503be2b187e281d311c4597841281232364545400f812228440748d1500de2824638800f217a283a074cedf1a29024668a800f141e227c50989cd01de282c2b7873d13f613bc50480f101d202444ee40ef801e13b4507400f8622284c28880ef1412127c00780f713b9003e0058a1301de003c50440ef8a6603bc00540f78d762732078d051062627ec640835e81d3127485286910d0a03a41a290510e6e262a077c02d18da200c1d6402d805a03c455e89a3057620bc005880301dd03c601689a3057642f4417402d9572268c07b802d157e31c407880fb0cd240ea078cac105ae1b3407880b6801f003c63840f781ee00b455f40f795722a2454b830f13462b0416b86cd0d2603c425d40ef8a660eb2016c02d01dd03c60d988b681df268c1598a74805b22dc151873d01de0ba4556844f151241444d180f115763b7c51b84d9005903c6275853f157103be15188b7053e138451b8abb039e18e400140ed9ff20052075d047204d03a662f8ceb0ea90396236845e81c71f9440240e195a60c4206bccc903de376a066d0ed1bc9032e6f381ef19b5031e0f68cce816b1bb446e40b18ac20a1a057c89111fa25c40d78a1a815b0e1c1e88183038d02ae18d86f0801f1444007409b812623a2047d0df0911011606c80448107264c0e788a480f7200c35b406b810615840358a0f16d225dc285891e80d701ec4fa8435010601ac00a848b14ba163c36686a90ebe06e40dd83cd062215842c386b70d661e9c516853b1406023c23c909106ca350c6b98a1f087e2c04531408f80f627d421a8d7a811b11a47f84083942e2cfc76f806e80f71adc51682d70daa1a34041807b141e10bc6bf40839d26280a03dc07b1fda3a4c35b407b80d628b42b3807b142e2cfc0258b37062101ee35b806b002a1d7c52c846d146a06e4226406b8d6e28b416b86cd0d521a4c2b3831100d6285c83b840309cd01ae4018a5c80771444710402d839e000a013c0fd10d1002600489008033442466d4013913a06c448a40119aae07bc63e40098a2e144447f40039b7a004400480270106381c00c8e0305e6004c6ae804900060e740468d2b00d6381408587a3005a19242e3865906ce0c3403d910d007632ea035c0831c0e0e740098d5d0136305c03583f1081a03946c985ef0bee196424582e2811b0bcc1b98c790e4d01ae7368021008a3b2c02283af1fee02a2022c39700d64042016c0270106381c001839d011201a408585da8023004c6ae80191c0601240088daf01c2056401681028023042c0088009008a364c09a8009092e009c0098d5d0032380c02480831c0e000c1ce8479011232ec03185dd0b8e01ec7db845d212a0f2c73640458012004424b848b004e004c6ae80191c0601240418e0700060e7404480df1c5624140ab83f107fa381473680310606297a008c09b0766002401380131aba006470180490106381c001839d011201140468d2b011e004465d80630bba171c2f8807b212a0394055834e811f03442e0408d8012009c00c8e030106381c001839d0112004c6ae80cd06e603b405a40458026211a008c0090106381c2f980ca801338240098d5d0106381c00180191c0601146d78089073a009c0088cbb05e6026c60b8009011e049c33f86590119023e23c808307e20fcc7028e6d0606289a046c36706e20dcc1d783b101ae34aa022c0e102b23dec016c71f0c29009e04d802707e200b465d810100770114001402d80e6009c1f88019182e00b484a834f09b6137c7069177046608b470085551bfd00b600c8073004e0fc410f80131c06000c04d803b1c0a39b401680c702ba050201dc0131aba0124056807b0b860e0401d4027804e00ee6c9809b044a08841138e011bfe38340478f98804f004c6ae90d3004e32ec0718114804f39bc2e485f10c0e02b40098d5d0136) (q (ReplayFast.packedGroup 6 0x1c2298137075e0fc409e8be501b22f545e086f521a617b40814007800e05241ce8d431881052600381490a6e311a0eac13d17a905260698561044e00f4605812d839a111c736400797f6018c61f85370742311c00385f1026e2f941fe813d21a62f52030c12300d21be40308beb025a04dc62b412d812201a42b0856306b20d5c6228c4d06520e4c38c8f1706e22f24609829b045d018604885610a92157c2b1854d0226018462b841d06b20a8c58f4061822615842af812d03da13cc61084e3189a018415b412d8a6e316c11380d3012214cc2af812d188a00fc1aa820d04b631341cf82df18a60ccc7b7807d09920fc46108f830dc104b611385610ac60ca41be839318a607545e4412397f230dc09680690df215842b180910292048c1d38329185e0d54618840d1e321cbc00141238122034c031859b0ac2157c2b1859908a604c4206812322c205d46188355185e0ca41be83710456266c6198727043e41642e64149812201a42b08563186a0d641ab8c2f186201740a4429f8abe158c14f42998852011a12dc0d304b504b614c80690df230dc1f88be30a6e30e411383a500c6034c0eb85c3016639bc2cd85990182434c1018c0902ea04b400142b78ac2157c2b1809108a60d54151c3a70652311214cc0690df2157c2b18299163e1be403482990abe158c2298c3485330bb42b08563074e0ca404885490a9e157c61783550ff630c478c8299001901a62cd85490abe158c2a682a300d22eac20e8499163d01a65d682a3056e2e6c2af856308a60af45d383fd00d10af62b186f90abe114c1d3856106522e943fd8091084a0cd415e86570f790ade15182b717590af61148eb906c10ade1f88b9b1746019437c813d173a2e6486985f10a6e2ebc15ac3a5000d01a65d383a100d21be42b0855f0ac60e9c1948b9d174a0bc429b8baf000e0a9e32487cb068d0a8e5d1859b0abe158c09b812f175612645cc829f808e0fc458f40e981d2295214dc29b173e07b4602429b83de21da02fc5610b32065c02f418383062ee41038bbc851304bc5d1428797a2010c00042818122158c0558b8c80bf19b40df402980be15842b18599037e07347e68331072600a2115cc2f07262efa096c05b1d2104961f8812d081a04920eac39f0685017602e86d082cb16840574163861a05941ed866f0cd61994343837b02c612420b2c16102ca1244801837a830f04ec2f98a3a81231ee48108090819b03346f340918122061c3d84091952202440b882290d9a1a4c4eb8b4b045641da0c3c28101222a440b882290d9a1a4c3e990a70ace1b4c2dd86a9128a100c0c38e1f06da0752140c09115221f4c24f85671ebe22ca048c7d31522251404887b9043207543088f2a845706cc45940ab886e08aa050c0a10155074e84981d30f6509ee06f820880ff368c03f4279874e1f62137c06f05a109a6037893c81ef119c1df80f684cf0efc2b09041098a1aba12cca33100d02f605e8488848f086402c424584521e4a112ccf5001d086611282190a161584380829d05cd089633a850b075e0bac06c8edc84330bac10c82371db60892121c6ef132d089611285e7043219d42b086130e0243da112d0bd09861c3a10cc50b0b46086485e82251526358a112c50b04321584380414d829a27fa073c22501ce182405942398922003a118c3111c3e2a02115c43920a106ee0dd8325002908a676f82d71501021e0438dcc8437021c3fe403d810e00f2015c0870055084e04382f6841f021c2904117810e045a003c087000d0836043895c802f021c00b4025810e0092104c0870e11080e04387aa83f3021c64b41f7810e178a059c087016507ce04385da83af021c2ec41d1810e17720d8c0870bc106be0438ee8833f021c773418f810e3aea092c125186902fe05f81e082cf0c540d981670a86151425c8ceb07b1061e0e8830f08ad060e1058209180d04960238bd28083057c2118041056a3cca081c15f0b9a180c3834097810e037c86989050bde17c42e78607012e09140c240f79d623f5c08140898946143c27d408781ee021c16b8182810f021c09286cd0112061a092c561031e158415683790249063e3c0850320823502043c6cd010e02263548fdf031d021e0448087062102263668187055a1c54044824d0e690226156866301120aec37d408990063f943ba4087830603dc044808709fd06661c18a4c831f237c3be41878eee0ab43a9418383061e1a092d0410249060e1568768824b0ac437b40f781ee1d94156878481ef157c07b837920821d0a07bc67b0abe410469940ab93660aac4ce40a1855a0acc537408b85f2372a040ca6d12d2117a029c389043500a679c821c803700a4040801b00a6186c1a48585077a158c0cd906b0f520bf41f540538c36158c864834c805300a42218125003616141de85631ffe0f9c2ce85eb042e03dc0d2864c805300a430d8443024a02047c091230e620be4326803500a6050a014c443024a0ef428685b91f1a0c8c2f5801b0b0a0ef41f1841f05f20d341de8563005212aa040c01b0e92049422184a6803707fc00d4059a17a235200dc5590036142c47a861b00b213a43a3405989ea0d245db896a80373a4c00d826904ce16141de8563088616e442283e701421674101401b84d2099c00d80590116020202cc01b04ce09a402c8081830e) (ReplayFast.packedGroup 6 0x23ec13881b5025100e601f8029012200f41ac86f9074e00e2012c03f0052024401e8359084a1be42b08563074e0ca429b8c4701a601041a78f6f1cda3c642648c410066050c60c8fd1073e00946054041807e1214000403f8052158c2af8091007a0a7c2b087c106b21be40218329075e2f5406c82b90ec600fc02040438052024401e8549084a158c2af8b1f0a9a00041ab8047083e0a7c1ac804317aa0e4c73487191e2e13241438006808700a4048803d00020d5c02383590df214dc2a484250ac6157c58f854d083e0fc43e082b90ec600fc8ae8be5188e089c0208bfb070602940218c40808f0a7c2b1855f163e10545eb812f186100f601486f9007a2e6c02383a7053e0a245cc4047807a2e6c0148091000215842af856306522e941a98797174e1054061403d8052024437c85610abe158c089803d174a011c58f83a701861e5a023c00107e21214014804717321be40488113007a2e9429b8baf044e15842af85630f8202ac3cb8b9d05721d8c01f8041070602945d4804382220e7c06e8208808315842cc81f4807f166402a8cb8807b00a421286f90ac215242af85630a9a0ca41d38b1f053e107c02e8b98805300a45d18029175600042b1855f00822e9c24a845308122e6c37c8537175e0e8c11383f1027a2e7413d8b98805315842b18029007e010462183291a360be47348371178e368c01e822f182101060208000807f00a400086f90ac200fc1b883a700be018419983830992138c5e38c1f03da010c60881bf040a1a82030c00100521be401f83a700be018420a8be907e214dc62c822707520dc406985610abe314417984f3073e000437c85330992138c32e8c1f09f2076461487bf1879018637c8001074e166c2a68f6f0d9d017e2af8563080e114a01fc091000200a423c804100c212142b0855f0ac600fc3cb40418b3615348ab8407092a1b3a014c091000211e42b0855f0ac600a4194807d00721e5c24a803f9af61e3201cc0910ac2158c194807d00021be42af8c3f092a14dc5fd8453188e0fc4204822707462f941048c2f01be0752014c09100021be4299859b0ac2157c2b1859906e206a4014807d00720d5424a853708a6313c204822717ce00fc60681ef0c4a2f0c1c18c49073e067c5fe403f86aa1be429b8c4f044e0ea401f807d000214cc2b0856300be07b402081bf0f5230c460d885f0b4e08140a5874f02de1e245fe8c3b0c762f0a02fc0d3007e158403c85cb0c523e9c12b404183da010460d4039812201f42b185610b32166c0d480010df2157c61f84950752034c29b8453188e0fc4204822707462f9482e8bf310be00e40f781ed18163064020c23500bd00e65f286f90a6e311c11380391816067c5fd40398df214dc623822701a60004299856300722f0402b8fa5040a029412b8c730c4e2f542e383388073166c2cc809308b60e62014c3710ac2158c01c8393178600a4350820504160714606402983de00a460640398df20e9c2b185610d8a01041c980d306fa157c2b1845307e21584362859b06e2153434e815700d22f1401c80990ba2171c0608029181d01a62b0855f07360bd431182a70cb501061b8859b0a9a0df41c980d318a22f1c01c869d0c46055c3f540018b3615842b1854d00d20244000804100fa0ca41be845c80fb105c1ac8357187d0106000859b09320102030c5610ac60ca46218f190e5e307a020c00100c2048c03486f90b361534020853700fa0c0422e407d812214cc2a4854d1cda0d3420e84c909c601f41ac829f025e2f5203ec0d300c6157c6218c1f18b200fc1078c3d05060a9416f87028083000403485610ac60ca41c98e6905f21cec6d1807f007a001c1408bc717b201045ff400798220a7c5e740018ac6158400381230a9a15242af86f906520e9c39282f91b460e4c73486d1003e01fc09e8201030601a437a845307e204dc0698371007a01e435085c3176600042f690d2807b138c14d40078246018403486f9000e040c1d3803d01220d545fe85610abe158c279816d09c61aaa01ec53701220d541d380d10756122c031807d189e089c1d2813d007a086c5eb8c0d02ae057c6b18bc280fb15842af80910ac61e5c01f8117074a0e7462a807d0e5e308a08bc117025a089c1108c23023230aa096c48b00c6158410d8157025a1f6208cc4e311d5040e04880690df2048c03080070b3615842a4855f0ac615343928453026e0fc409e811902061e5c86d83af01b205cc3ec80d1007e15842b190b902da06fc0f6820517a22f845dd872d01be057c1598f928233018c5ee8bcd01a614dc8698c030be2089c1d281d08207048c2af8563027a114c1f8854d0a921c9409b80690df201840688103179614dc5ed8227074a00f40fc8203179e09c408c8bd0820701842af856308a60fc4091813700d21be403181030eb2170c2e385ed21a614dc15a8bec8207048c2a685490abe158c392813700d2158408181ed09e6138c5f0410386e2157c2b1845307e2048c2a685490e4a01a42cd859921a617bc2f885cf0e4e040c1cc81ed00fa2eea081c38300c201a406880630ac2157c0f6810311ce0a6a081c5611e6a05bc60a8c1d073a1d5a003c5610abe158c5fd800706e20e9c229813707e204f45f28bd521a617bc73785cf0b921c9c0608efb1782302c0b78c18800f2fec069855f0ac6))) (q (q (ReplayFast.packedGroup 6 0x21c1b1842506ba005c075808b1bbe32bc0998d9107ee049a045c09103660c3c25d86990caa021c1b1842501d61a6c30c81f103920d741b88017011612c47579123024e32b41f983dd196e05f4150812a810f07b404a81b301220c3c047807700c612c404b8ddf1baa165427984f709921374299813d026e37c46ac8db71b22089c1d180df041206c404383fb07fe1a0c12f864f0a49025e04a807306e212c41948f81012e13cc2ca844b02523a9a04bc4b106e20ca404a809709da112c1d64097812a12c41b8832907c2017427b40958122023c1ab807700c601cc0d98371061e12ec34c8655002e022c33384b102261cfc6f18f811eba3b8c6fe82271bd60e8c04b809b09ee14cc6dd8e2f01ce02540d7409b81220d5c03184ed075a1ffc2458dfb1fb2180c6dd8e2f0dad025e2588096811f024403981b306e20c3c25d86990caa005c04584b11bda37847c08557011e025e27982a103c5023e2648f8106523784048807700c601cc2ab84dd1dc637e46f4809709ee14cc29c820f1bee3eb40474097844e13b41d687ff091637cc1cf80b30c123d4c6dc408b81220cd41a78fd5012e0d7200bc1b301220c3c25d86990caa12c404581b301220c3c25d86990caa0dc4258809b0192005c0928caf06c632b4194842509e6164c749827f04222852064c3f11d5e17cc06d84211bbe349c0278133019e35646c88db701920eba04dc3f10366024418783710232377c04d8139026617cc06d8d591b2236dc69383af01aa032624580c8813702440d9830f06e212c400b80e509ee14e404d821c823306cc048830f06e212c47578329002e039474982110c2613da045c37101220cd4091835d06b6109404b83290116403a04bc4e30231005e09683f1036602441878371096206fc07284f70a6e005c6ef8caf1bda044c6f8807500ee0e8c09e81371ab236dc6c888e902be025a00bc4b1036606fc0488371061e04b40728329096206fc30d8e93002e1d32072c0e509da0eb2072c09101ca11141948112825b06cc048830f09761a6432a8371096206fc0918125195e0ca4279846708bd04962798091024a0d5c0968ead0652377a096c0910b2a43a408983291f020394094d0db03c104962be8ded06520ef4072855721b6040a091c091066a0d34734835d060a377c27986df034204660f68dd48227044c65741179ed61f7a089cded06ae37ba000c001047d041e0008284820700040d140ed800231ea06ec001095d0346000828c818700040ce40a58002410204fc0010f1502660008384810b00042fa407f800245da03ec001227101e600081fc80e300048444069800242d2030c0010349017e0008f7880bb00047c340558002066a022c0010ab9001e0038031029e00c4003826d027a0bb400640418002167a003c04100620114003875a808b00fc1d640418016099c018403b81f633ca005c031002a005c00580ed176a041a005c031002a005c401803f0b0e024401d82730156163c366823d0daa1a3436985bb0ca619ac1ea853d1546002c52e8637010a14d41ad82650a360354109403b800200542848ff680730b5c1fc858a802f00c400a801709ca010200bc031002a024401c8437007e161c2848d75060e005c2c786cd0cd61b54346803b07b61adc02280518576058411c40458b1e1b4c2dd85350a221f1c407403b8dba005201cc0910062005401c86dd015500e601f85870072339c08240398062024401f8587002a14246ba8307002e00ec43289f8802f0c444308a6b0b161b2c31986d30ca61b343358015086e0aec439881f10ea1f5c12f86dd10da39ec1ea83db00720eec1dc80ff06c606b40f58016808322d401fc031007e42f43ad403f848e00c60b8898304d200fc037809100820114023803108721f22018c06f16f201bc10282df05763a6c36a868d0d9a198c31587d90356206c434885919e61f4424880fb08fa219c45e885d0f9a03fc01840478a1a000474740458002410c8984041800209bc02080fb1f92027c0228ff6808309bc02082d70d9a18ac021803f00de0ab451c87bb19e5010e0008a48808300fc03784ac807f00040378091226200fc1378385123100fe000800f087200fc40280410a0e03e42cf89ef08d2058c4ef4041907e00fe48c803d8002410a01cc5670b161b2c72b85190daa1a3431986d30b761b34315843919e614d431b84910a36168423e827b021500ce2e781f280631cb41bd402981aa063a012c3130121001e2858fac80031be40128001027200c40488029084a399c09985f3006e00cc5dc800717be2f3c5fa80cf09160a640af8e2a8067009400081390b3217cc2cd81730062087401485610abe1f5413c8280804b02440148001004a30c41a98eaf185d009600080db012200946178f6d00663cbc7364033981200040148191000607a40c684250ac215242a7855f0ac616642a683f1162204945f1841d00e20bb4616817f13a2085c612800d040e25bc1898962805300047b680db0002166c2b085990be6108410e804f007204fc0148c11178e00cc5ff40398b3208742cd8561181205d45df8bf9006705cc4af4029800204fc014403180a20002014c13917b1009600085610ac6457a000c0010df214cc2b0855f012200a401e8359007200940be84151f6a39b478c80330062008460c8fcd018604ac0f68c0b114e) (ReplayFast.packedGroup 6 0x13427781bf0afe09c427685370c1a440415081ff0b2e04d400280c5043e122403c80af003e326414982e511d6071c0e9914905861e6200fc0af026a1c6c06284890122013400e81bf057e08dc16781d3003e415c112836501be05644b340df815e037c4b685af12c9037e4488dbf0a2501e66f08d571b1e36d46f283a101be0ff4104401f82aa061c3f98259070e1fb436387e8800b0a842bf8597026a013400f81bf03c230042bc807903a63ad4027804d02ee00140c38f0a822737242ca8dd08217107c083834c820304040674109821213b4067410989da040601e80c881ff0ac404d403f855a00fa003c00716b503e6003849281ef001c80040e7800e076a072c0070ce1038600387d481b7001c4e140cf800e09f2064c00707d902de00384268167001c3b040ab800e2ad2050c0071409027e00389e68137001c4d6407b800e2652037c00713ed01ae0038ada80cb001c54e405d800e2aa202cc0070f0501460038a2e8097001c427403f800e22fa01cc007101900c600388a68053001c070401590ce03f45ae400d801a25d41288950801b092c1268b168017092c5234007801600c424d800b000e2a8a005c01500720ab40168039005200c400a800d00b2012c02e805105ae1b4c2dd8e1f005200c400a800d00b200fc025803900a20aec156800b037206ac25281bb043201ec04882df15360b5c36a868d0d9a198c3158205063a1f4423c847d00ca20844318cf301fe0c347514065a11e1acc559826b013d0146156805d04320b7c56c82bb055a161c0488a7f1caa094c12486d30d961b542dd86330d1a1fc424881850c16180c31e81d7059a01940858770807300a40188015001a0164025805d0b0e086416f8105001e00e421a858f0da61b542dd868d1c3e1d9c4cb856d012218dc29a87f10922145412981f703ae18fc301818500a204042414039802a00c40258587001a0864082805900ba27e4218803880bb2c9410c8a6b0b161b5434686d30b760c4416f82ad05763c94016877b0055012e3868aa30c2200c401f84e914b900fe02c802900ba012c01f82450d96042448e8e5700d616344ba406b849a144449f81151255012e02e804b0062200c0a287dc80bb012c02c800d006200a402e821910061adc0378b4680bb00fc12286d30d961a8c319809b014201ac02e892f06ee25f2050c97912f624b483d89408137026c157824d15a1026e12286d30d4601ac51482af0155012e02c8015001a0b7c014803f009501764a382a91249012e12286d50d1a1b4c2dd805d055a00b40258435057602cc04d8779014102ce51e877f0165026e36985bb22b2026c54c40b3848a1b5434686d30b761a8c05080b300563c92059d15901570aa456c40a180562b2a02ec587048a1b4c2dd805c81371b4c2dd85350396145c3e2406f8d4e2004121406b849a1a9c42d4059801a0a7402c405d820a0c4429a8e1f1ec90166176800c80972a9c2d28534801b003402c8030801b2cfc00682290da616ec118800d04521b4c2dd8a811c3e3c7200ac04b002a198400a80951501012e55180158062005433a805d00962d1a02ec6b500d5012e67288d5002b00c433a8015012a2cfc04a86111e21005600a82d70da616ec014824d1c3e3b5200ac0310cea271c0354007800e0234018400788ce00c44b48031002a0b5c36985bb009642f40de80070b061f0a025c03101ee0052018c0311dbe012c4c14029809601bc0ef806f0302026c02e848b012242f405581e700ba01bc2c786d30daa16ec34682ad0e26230415c85350922123c23f851b056600a204dc15700de01740488007087208a436986d50b761a341568713217a079c159802a80df01bc46390bd03ce22a416b86d30b76387c739406f8096228202ecb3d00ba003c43d8893012a064a02ecb3d055a21ec0c080950059012e02e81ab01663c440b882290d9a1a4c0258fcf012101760b882290d9a1a4c02584bb061e0242025c0a100de08a4366869300ba012c0d590770135028602e80a081670174025409b91be2a6202ec09100ba05c411486cd016e026c06482ad15623a4c0598aa506264412064c0db013620d402e409b80ba0aec0b882290d9a1aa424f809b0d2641dc0d590a7060e140404890a9016e0324415801b10590326156805c816f01740b882290d9a1aa4349809b01b602dc064849f214e41dc18381ab0a021502064c05d02e208a436680c902e208a4366866b0122317c02e80fb019d02de0b882290d9a19ac0488c5f00ba1a4c05b80fb04aa033e1568aa50166033c42340b781b605c411486cd0cd6024462f856b00ba1b4c2dd86a90d26026c05b82ad0166100c70f883701f231a206dc2bb00b9033e1839104819302dc15680b3836622ea052d06b10a501760b882290d9a1a4c04d811b03560294309839500b902960b88311013614340358b6504520c4404d86cd0d26429c183811b03561aa424f85010e41026e04d8b8f1daa026e3a8861f00de08a4366869320ee06ac0258505014a1d6a04bc30d012102561319021013213da047c4290121015602a81c281171414020408780ba056c0204017812206cc18784bb0d36186404381f104461a6432a836306ba0dc4258801709ee14e429b808b1c320ca2045cddf195e37c409c8133074635646c88db707ee09ea00bc09103660c3c25d86990caa)) (q (ReplayFast.packedGroup 6 0x4ac0798045097e3a9c0f3806b00a600240a182ca80fb02e4003811900fa1db4095407d803201f405c808b00d200e400380f301ea1b143d480c31d4e050c00d407d8172046405d800702f603da034c0b90232001c03e811309ae01a43b6912680d301a402280c501e604aa03ec02f000d006600381350171003600683ac800f001c03281110017042400583ac801b17cc09d83368017010c097400780fa01940888007075a002c43d814702ae08141b680ed065205b4668814102d6108c69c400b822201f400383ad028e2e1400581cd0222436c86f834d0a6e03dc00c400b822201f40038b851d4d001e026811100ca002c00380a70176079429780030086050c713800c814f0d341a7830514c604e2005c065022201f400580bb03c9002e021800301f2031c0948127039e002a03ec0b900ca04ec2f990c280a3022c05c404f800601f405c8425014e1c7407480250296013c007898900a2265a027c02501fa1f844358817104619dc02785710801052e4c780fd1039029e0e787dd0566029a088c1190171006e00d8cce801b003444480c9049e079a00cc003018e0064094407180e2044205cc11b0171006600181ed0031052671182e11b8d020604086db01c1029e03080fd021d02360a3808d07590246282850909e1017615680a680170174005400780ba0242002c005000d00d601a8006815b0174056400d80ba00320a3c4ef000d051602e815282870174373406d80da001a09fc05d067d04f602e82c082731b7c003413780ba260a099c05d167d04be02e861e808f0174023412d80ba1af2094c05d1265049e02e8926824b01740e3412380ba0b6208fc05d1489046e2b280068233114400341178b22001a08ac57f000d044e2bd8006821f0174424410d80ba29ba085c05d10a1041e02e88b0820b017457a410180ba2bda07fc05d109903e602e82d481ef017416d40ef80ba26f2075c05d1381039e02e889481cb01744dd40e180ba271206fc05d14f5036e02e88ce81a3017442540cf80ba2602064c05d119902fe2ca80068173165c00340b780ba253a058c05d12a102ae02e89528153017441240a780ba28c2052c05d1331028602e8a76813f017453e409b800e065c02d8795017e15fc03840978542001a04ac05d1679022e22780068103017487c903280fb419c00340798892001a037c007084a1654089858100f6371a035c05d0dd1019602e88d480c332cc02ed021000d009e1a780588043009c828401d803a00840aa834d0ff22e0c03d8c7680b337846ef807b1959014e2b78571029901462b8847d01c10136234808a80970094044900b0ca100fe29c815a807313ac003402f83ca078c062802f0255002e126800a805b00b401c8cdf00de38fa01cc05100f63382016ce3d19ba01e471d402b999e07bc6ee40298382001a00fc4750312001e06d80cf01be033c00383bf0002007c06482ad0d5e00ac01680ab00d6019407b8307009a123c34380290cc622e2014c3bf08ce00043678028805729b40034029877e027a011c0c50911001e067801f01920ab406780db012a001c07d805d0cd2019402c802d01b6055c01c82df0096025c235817301260dec33286670d161b040154007807e036c0678095055a001c016806b004602dc07b80ab1d2a40aa011c0cf007214cc156806b000e014c27b80db012a00b401c880300ca008c07285170ade3a1c29a84790d7211ac1e286a908ba0d9484d80288047012c04b83db004619cc12e824080a7033c01c80db012a0ab402c802d000e055c16f809b10060194025809707b619bc33585bb0d0e00aa01ac32922020e3c0ad8f7e806302846b54023878a02c200dce2300f63892000ce93019200042338922800302a4000846d0101000605483bd004615f4220801b0062141c2438ead17e20f94000812f07d6041c20f4031877a110401a803101ce0d02018c441077a3dac2be80eb083a11541de857d088203ac20e8023015200d405283490c9a04347b5807d00c2029c01884671a8638742868052814f031405c80a701a100c6233803081d71104073403589e2008e27583bd0afa110401a8e1d00460c7c5c080e7825e41a2054c44101d60ef408b4035877a3dac2be844101d616740738327063e130c1f280a9023e1f7c2f580010069039e220857d1d5a0ef400d8845025e042a00dc7370036033a070c04f1a2d037e04a80c8816738b403d8e34814331f403d8d6c813f119c22e409b81f206cc00f80e081233f1c1d9408986c6024203dc355012101e61ab809080eb01d4048407780ee0242037c359012101461a98090809f0cf4048404d885a0242025c4330121011e25b804a807304040734031a0da122200fc01f0202041200fc01f008e027a00fc03101f2007c04840318072014404d81010192036c15882ab020a0254007804d01ca15bc28b804f00de01e42129047078a35e403d8169006101e604a800f009e01bc25e847921220d94044802880df003c05081470ae9013e28b856f1d26028423e8e86809b0254007809b094a013c03783bf1d26043c05086af009a0c7c16480ef00f5013e082809f012a0f3c02786630cd602443e0830d06f60f6c04980fb2185013e35c8687079e003c05987c1005501360ac80908073200c07f8038803f014418782d30051001629c8e67000a3db423d4005809e) (ReplayFast.packedGroup 6 0x401c80030289000600682b3000204bc021800d05760ab4054400180020034156810c8003000409b800500c200940068095036623a4049816701f60aec003859d02e60344399813e800f000409b800500c2003415d82ad0082037c399846b02150016000813700c2003400280070202025415d816701fe03ec23882b902e60ec404e80aa800f000c0068109000e026415c80b0800f000c00682bb021d00161d681370006003408480c9020a005c15d81bf007a043a001c007000a000c00682ad014100160028969000a0194401814708e20eb2003c2b300190016551887b000e00145504007801a0ae40068003000e09c40934007800e097c0e78e7f032a0ae405b81470155000e0008061001a000c0028008800700340058025099212c42788011001e001c2bb825f093a1a7c37184cd19de0cd40838ec10236000c1da8ffd083100460d3803d0f8d002e006825f001500360068094801f1a4c3db400d801e003409b400f802232a400281470022003c1288992801f051c0998011058e00e4009400d801a04cc1288010801b00346548010801b0014000800f002204240068cef0dc61b94349868f096a27c4012823a8023038400a801901de0014084801101d5006607280e7000e001406784b50d4a16fc1bb80a4802b051c075803901de14cc2648005003100460008095002a0944067857300c200e40088025010205441884019812a00540408013143e264c04189ab000e098413b401384a2004a00aca2d04a20382009c0e701de09440ca80ce8023228412880e4800300140459017003e0004245808680030004009813c800303e400080030236007c00a83e707de156c03f8010802b004c01f8e1880271164032401191b600b2007c109000e0512006c30b019d0026159805c800f1474003800509923c9c08f4007800e147418840078566001c00487b50129002600180070962145c1da800d00c2007c1f383070f6e002409980ed02490036003851d076e041c08d8003093a003c0ae8691001a1dac06d400f839e036a006c001004a0182005c025093a023c1ba40098d3618c401d900e800f145c1598137028e0ab404f4003817e000a002c097000702e408c800b03f6001405c800d0072022c0018c9d001e138c037916b03de36d2001c005000e02e4006803900f2022c0058109022a00240088003023a019c1d6876d09123a9c1b88cd9039a06fc8b5874f01aa088c736820519a231f46698049074216dc633839500bd004600680070172001426e8cdb09c6334c1d186bf09ae077401c8079001604241d6876d09120dc406a822703e6173c0088cad02de06fc0e18c67040a00dc2db401186e202e4003808b022a02b43a58c670332028c1ca807110de1182004c005000e02e400680390116002c08a800f09ae138c0048723052201c402d81ef00b1002605c800d000a00e400784e301160504004803122d60042007c1ed0005002603b8005000e02e400684e309ba0a3c0908063007201e4045810909120eb41d9837101b200d4059801b00121ac411980330e4d002e0058004801b001408480b9001a001401c82d100a201cc05c8425009631aa002c0b900f20012004cd3900f634ea002c015000a0d3c0078147075a02ec3b6852f0912004c0048e3519b60dc400c807b072638b2004c147001201aa00ccd3f0fb61a82009c147017202ec2978007075a02441b886bf011604542128ea7019623ac0f081030d62035c0c584a9076a169411684c7060e0df41c983d503a619bc329808900ee01d414b85b709f234f2007c00501720d3c35f8015011613c429c8537001e1ce40148bf703520dc41d483930026006475380cb11d6078486387290d62074c10f802b003a01dc03a81ef0b6e349200eccad02ca336200cc0b9000a13c4045800f00520ea429c87390352004c1c9837117ee0c1c29b8533069e005403580b5003a006466d8c670a46189200ec4cb218e033200cc00704e2034c06085c30b8a172c77085cf0c521e743a581b7000623ac69a400f801e0252009c0070046004a007c007000a00540138ea711d607bc00e800f19b2008c05e80139012169c036400f802a001400384f10a6e009c06580191d4e23ac1a781ef01ae00741d7802119a607242d080130036003c47883fd0fcd008605c808b015e08540cc806119aa009427c8b948027009c278847d08d203b4009401d81b2234c10a8cd9015e0f4423e8012803307bc6684005800e02e409a801900da001405d4019803202e42f9813b066e019200cc123075d00560468045000e02e40e68f6d011645ac1a88019026200c4037801500ae0484017801d01c5005605c8007022a06fc045842500aa177c14a82bf02460ebc731812d0a8e00842088014808b001c25884f1008a011c2ef8295024601341d74047817212c400c8131005e0192022c0070962073405c81151eda022c8b5835100aa015c00c8131024200bc00e8047008a0a2c06e404582f2052401285bc805f015c8614019839a41ac7b687a90282001c0788115010a026c2bc40078032042400380b900f200bc09a81310232022c0a38003008a014c027846b01da06fc753405383da31f2022c007017201e48118131026a03e40a18ccf1b6235a413a8dc4803302e403c80b9003201f42788117000e01a408c876d224e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27074 : (runProg 6 (evenMask 217) (s27074,get4 s27074 0) p27074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4401 := (m.poolC true [28, 50] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h15 h24 h28 h30 h64 h76 h80 h84 h88 h90 h93 h100 h103 h104 h109 h116 h117 h127 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s27074 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4943 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5386 u90 90) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2210,(R Z6338 u80 80),Z2210,Z2210⟩,⟨Z3447,(R Z7588 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R Z5062 u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1372,(R (R Z5520 u93 93) u127 127),Z1372,Z1372⟩,⟨(R (R Z2423 u15 15) u45 45),Z6741,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,Z3754⟩,⟨⟨(R Z461 u12 12),(R Z5184 u84 84),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u65 Z1698 65),Z5615,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6888,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4086⟩,⟨⟨Z773,(R Z5314 u90 90),Z773,Z773⟩,⟨(R u104 Z1953 104),(R Z5788 u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u121 Z3058 121),Z7155,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4411 u93 93)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4963,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u24 (R u7 Z1132 7) 24),(R Z5410 u90 90),(R u24 (R u7 Z1132 7) 24),(R u24 (R u7 Z1132 7) 24)⟩,⟨Z2240,Z6438,Z2240,Z2240⟩,⟨Z3525,Z7663,Z3525,Z3525⟩⟩,⟨⟨Z291,(R (R Z5082 u84 84) u90 90),Z291,Z291⟩,⟨(R u76 Z1430 76),(R Z5542 u93 93),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u57 Z2515 57),(R Z6785 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3787⟩,⟨⟨(R u76 Z525 76),(R Z5206 u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1755,(R Z5665 u100 100),Z1755,Z1755⟩,⟨Z2839,(R Z6938 u80 80),Z2839,Z2839⟩,(R Z4151 u84 84)⟩,⟨⟨(R u65 Z851 65),(R (R Z5331 u90 90) u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1995 7),Z5978,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3231,(R Z7254 u28 28),Z3231,Z3231⟩,Z4514⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4981,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1177 u88 88),Z5436,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2271,Z6606,Z2271,Z2271⟩,⟨Z3620,Z7797,Z3620,Z3620⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1554,(R (R Z5571 u93 93) u127 127),Z1554,Z1554⟩,⟨(R u116 Z2598 116),Z6812,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3831⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5231 u93 93) u117 117),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1788,(R (R Z5698 u100 100) u117 117),Z1788,Z1788⟩,⟨(R u57 Z2945 57),Z7009,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4239 u117 117)⟩,⟨⟨(R Z913 u84 84),(R Z5349 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u121 Z2117 121),Z6070,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3341,(R Z7416 u80 80),Z3341,Z3341⟩,Z4674⟩⟩,⟨⟨⟨Z88,(R Z5017 u117 117),Z88,Z88⟩,⟨(R u57 Z1248 57),(R Z5490 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z6716 u80 80),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,Z3671⟩,⟨⟨(R u1 Z392 1),(R Z5138 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u24 Z1614 24),(R Z5589 u100 100),(R u24 Z1614 24),(R u24 Z1614 24)⟩,⟨(R u116 Z2648 116),Z6852,(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3881⟩,⟨⟨(R u30 Z664 30),Z5272,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1843 u40 40) u52 52),Z5758,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7100,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4305 u90 90)⟩,⟨⟨(R Z966 u84 84),(R Z5368 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2173,Z6182,Z2173,Z2173⟩,⟨Z3388,(R Z7524 u28 28),Z3388,Z3388⟩,(R Z4925 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4948 u90 90) u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1079 24),(R Z5397 u90 90),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2222,(R Z6362 u28 28),Z2222,Z2222⟩,⟨Z3472,(R Z7593 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5068 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1377,(R (R Z5525 u93 93) u100 100),Z1377,Z1377⟩,⟨(R (R Z2452 u103 103) u127 127),Z6747,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3760⟩,⟨⟨(R u76 Z477 76),(R Z5193 u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1714,Z5622,Z1714,Z1714⟩,⟨(R u126 Z2815 126),Z6893,(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4122 u84 84)⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R Z5318 u90 90),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨Z1957,(R Z5812 u117 117),Z1957,Z1957⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7194 u80 80),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,(R Z4421 u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4968 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1141 7),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2244,Z6478,Z2244,Z2244⟩,⟨Z3550,(R Z7741 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z295,(R (R (R Z5087 u84 84) u90 90) u127 127),Z295,Z295⟩,⟨(R Z1473 u61 61),(R Z5549 u93 93),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u121 Z2542 121),Z6793,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3803⟩,⟨⟨Z535,Z5216,Z535,Z535⟩,⟨(R Z1759 u100 100),(R Z5670 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2851,Z6959,Z2851,Z2851⟩,(R (R Z4176 u84 84) u117 117)⟩,⟨⟨Z859,(R (R (R Z5336 u90 90) u93 93) u117 117),Z859,Z859⟩,⟨(R u104 Z2072 104),Z6006,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨Z3317,(R (R Z7297 u28 28) u80 80),Z3317,Z3317⟩,Z4562⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4986,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u24 Z1189 24),(R Z5444 u100 100),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨(R u76 Z2278 76),Z6630,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3645,Z7812,Z3645,Z3645⟩⟩,⟨⟨Z334,(R Z5118 u84 84),Z334,Z334⟩,⟨Z1566,(R (R Z5577 u93 93) u117 117),Z1566,Z1566⟩,⟨Z2613,(R Z6819 u28 28),Z2613,Z2613⟩,Z3854⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z5236,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1805,(R (R Z5703 u100 100) u117 117),Z1805,Z1805⟩,⟨(R u121 Z2949 121),(R Z7058 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4267 u90 90) u100 100)⟩,⟨⟨Z917,(R (R Z5353 u90 90) u100 100),Z917,Z917⟩,⟨(R u121 Z2125 121),Z6090,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3355,(R (R Z7446 u28 28) u80 80),Z3355,Z3355⟩,(R (R Z4905 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5036,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5502 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z6723,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,Z3707⟩,⟨⟨(R u65 Z415 65),(R Z5150 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z5595 u100 100),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨(R u116 Z2693 116),Z6860,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3885⟩,⟨⟨Z685,Z5292,Z685,Z685⟩,⟨Z1894,(R Z5770 u117 117),Z1894,Z1894⟩,⟨(R u57 Z3020 57),(R Z7128 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4311 u90 90) u127 127)⟩,⟨⟨(R u24 Z971 24),(R (R Z5372 u90 90) u127 127),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2185,Z6218,Z2185,Z2185⟩,⟨Z3415,Z7532,Z3415,Z3415⟩,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4952 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1109,(R Z5401 u90 90),Z1109,Z1109⟩,⟨Z2230,Z6386,Z2230,Z2230⟩,⟨Z3500,Z7608,Z3500,Z3500⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5072 u84 84) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1386,(R (R Z5530 u93 93) u100 100),Z1386,Z1386⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6756,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3775⟩,⟨⟨(R Z491 u90 90),(R Z5197 u90 90),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1725,Z5636,Z1725,Z1725⟩,⟨Z2827,Z6898,Z2827,Z2827⟩,(R Z4131 u84 84)⟩,⟨⟨(R u1 Z823 1),(R (R Z5323 u90 90) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u104 Z1962 104),(R Z5848 u117 117),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u116 Z3105 116),Z7207,(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4429⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4973 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1148 7),(R Z5418 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2250,(R Z6542 u28 28),Z2250,Z2250⟩,⟨Z3570,(R Z7750 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5102 u84 84) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5555 u93 93) u117 117),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2560,Z6799,Z2560,Z2560⟩,Z3821⟩,⟨⟨(R u76 Z576 76),(R Z5221 u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1763,(R (R Z5676 u100 100) u117 117),Z1763,Z1763⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),Z6965,(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,(R Z4191 u90 90)⟩,⟨⟨Z877,(R (R Z5340 u90 90) u100 100),Z877,Z877⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z6030,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨Z3323,(R Z7353 u28 28),Z3323,Z3323⟩,Z4582⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4990 u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u24 Z1200 24),(R Z5463 u127 127),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨(R u76 Z2287 76),Z6658,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3653⟩,⟨⟨(R u7 Z339 7),(R Z5125 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1585,(R (R Z5581 u93 93) u117 117),Z1585,Z1585⟩,⟨(R Z2637 u52 52),(R Z6840 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3861⟩,⟨⟨(R (R Z625 u15 15) u45 45),Z5242,(R (R Z625 u15 15) u45 45),(R (R Z625 u15 15) u45 45)⟩,⟨(R Z1817 u103 103),Z5710,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z2955 121),(R Z7074 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4289 u90 90)⟩,⟨⟨Z928,(R (R (R Z5359 u90 90) u100 100) u117 117),Z928,Z928⟩,⟨Z2140,Z6118,Z2140,Z2140⟩,⟨Z3375,(R Z7470 u80 80),Z3375,Z3375⟩,(R Z4910 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5046 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1341,(R Z5511 u93 93),Z1341,Z1341⟩,⟨(R u126 Z2390 126),Z6728,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3713⟩,⟨⟨(R u65 Z424 65),(R Z5158 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u1 Z1663 1),Z5601,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 (R (R Z2715 u84 84) u100 100) 116),Z6866,(R u116 (R (R Z2715 u84 84) u100 100) 116),(R u116 (R (R Z2715 u84 84) u100 100) 116)⟩,Z3935⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5302 u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1924,(R Z5778 u127 127),Z1924,Z1924⟩,⟨(R u57 Z3030 57),(R Z7136 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R Z4365 u127 127)⟩,⟨⟨(R (R Z994 u28 28) u52 52),(R Z5377 u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z2189,Z6238,Z2189,Z2189⟩,⟨Z3425,Z7545,Z3425,Z3425⟩,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4959,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5406 u90 90),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2236,Z6418,Z2236,Z2236⟩,⟨Z3515,Z7615,Z3515,Z3515⟩⟩,⟨⟨Z269,(R (R Z5077 u84 84) u90 90),Z269,Z269⟩,⟨Z1391,(R (R Z5538 u93 93) u117 117),Z1391,Z1391⟩,⟨(R (R Z2503 u80 80) u128 128),Z6772,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,Z3782⟩,⟨⟨(R (R Z518 u12 12) u15 15),(R Z5202 u90 90),(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1735,(R Z5646 u127 127),Z1735,Z1735⟩,⟨Z2833,Z6924,Z2833,Z2833⟩,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u65 Z843 65),(R (R Z5327 u90 90) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1975,Z5958,Z1975,Z1975⟩,⟨(R u126 Z3204 126),(R Z7248 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩,(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4977 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1171 71),(R Z5425 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2259,(R Z6566 u28 28),Z2259,Z2259⟩,⟨Z3591,(R Z7767 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z5109 u84 84) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5566 u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6806,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3827⟩,⟨⟨(R u76 Z586 76),(R Z5225 u93 93),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1770,(R (R Z5689 u100 100) u117 117),Z1770,Z1770⟩,⟨(R u116 (R u104 Z2916 104) 116),(R Z6993 u28 28),(R u116 (R u104 Z2916 104) 116),(R u116 (R u104 Z2916 104) 116)⟩,Z4201⟩,⟨⟨Z897,(R Z5345 u90 90),Z897,Z897⟩,⟨(R u57 Z2091 57),Z6046,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3333,(R Z7404 u80 80),Z3333,Z3333⟩,Z4614⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5006,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u24 Z1206 24),Z5471,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u109 Z2334 109),Z6698,(R u109 Z2334 109),(R u109 Z2334 109)⟩,Z3663⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5129 u84 84) u100 100),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5585 u93 93) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u116 Z2644 116),(R Z6845 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3866⟩,⟨⟨Z653,(R Z5251 u100 100),Z653,Z653⟩,⟨Z1833,(R Z5742 u127 127),Z1833,Z1833⟩,⟨(R u121 Z2962 121),Z7087,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨Z943,(R Z5363 u90 90),Z943,Z943⟩,⟨(R (R Z2161 u46 46) u58 58),Z6154,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3382,Z7497,Z3382,Z3382⟩,(R Z4921 u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5057 u84 84) u90 90),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1364 u28 28),(R Z5516 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2401,(R Z6733 u80 80),Z2401,Z2401⟩,Z3725⟩,⟨⟨Z436,(R (R Z5174 u84 84) u117 117),Z436,Z436⟩,⟨(R u65 Z1689 65),Z5608,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2735,Z6884,Z2735,Z2735⟩,(R Z4060 u90 90)⟩,⟨⟨(R u71 Z746 71),(R Z5307 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5783 u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3034 57),Z7149,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4401 u93 93)⟩,⟨⟨Z1047,(R (R Z5381 u90 90) u127 127),Z1047,Z1047⟩,⟨Z2200,(R (R Z6310 u28 28) u80 80),Z2200,Z2200⟩,⟨Z3441,Z7551,Z3441,Z3441⟩,(R Z4939 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4945 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5387 u90 90),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2213,(R Z6346 u80 80),Z2213,Z2213⟩,⟨Z3469,(R Z7589 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5063 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1373,(R (R Z5521 u93 93) u100 100),Z1373,Z1373⟩,⟨(R (R Z2427 u15 15) u45 45),Z6742,(R (R Z2427 u15 15) u45 45),(R (R Z2427 u15 15) u45 45)⟩,Z3756⟩,⟨⟨(R Z462 u12 12),(R (R Z5186 u84 84) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u65 Z1700 65),(R Z5616 u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2809 126),Z6889,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4094⟩,⟨⟨Z774,(R (R Z5315 u90 90) u100 100),Z774,Z774⟩,⟨(R u104 Z1954 104),Z5796,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u121 Z3059 121),Z7157,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4413 u93 93)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4965 u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u24 (R u7 Z1135 7) 24),(R (R Z5411 u90 90) u127 127),(R u24 (R u7 Z1135 7) 24),(R u24 (R u7 Z1135 7) 24)⟩,⟨Z2241,Z6446,Z2241,Z2241⟩,⟨Z3545,(R Z7733 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z292,(R (R (R Z5084 u84 84) u90 90) u117 117),Z292,Z292⟩,⟨(R u76 Z1439 76),(R Z5544 u93 93),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u57 Z2518 57),(R Z6786 u80 80),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3789⟩,⟨⟨(R u76 Z526 76),(R (R Z5207 u90 90) u127 127),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1756,(R Z5666 u100 100),Z1756,Z1756⟩,⟨Z2843,(R Z6939 u80 80),Z2843,Z2843⟩,(R Z4154 u84 84)⟩,⟨⟨(R u65 Z853 65),(R (R Z5333 u90 90) u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1996 7),(R Z5990 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7265,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,Z4530⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4982,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z1183 24),Z5438,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨(R u76 Z2272 76),Z6614,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3633,Z7800,Z3633,Z3633⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5115 u84 84) u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1557,(R (R Z5573 u93 93) u117 117),Z1557,Z1557⟩,⟨(R u116 Z2602 116),Z6814,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3833⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5232 u93 93),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1789,(R Z5699 u100 100),Z1789,Z1789⟩,⟨(R u57 Z2946 57),Z7012,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4259 u90 90) u93 93)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5350 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),Z6074,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3351,(R Z7427 u80 80),Z3351,Z3351⟩,Z4702⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5018,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u57 Z1250 57),Z5492,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R u109 Z2346 109) u125 125),Z6717,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,Z3672⟩,⟨⟨(R u1 Z398 1),(R Z5142 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 (R u24 Z1620 24) 30),(R Z5591 u100 100),(R u30 (R u24 Z1620 24) 30),(R u30 (R u24 Z1620 24) 30)⟩,⟨(R u116 Z2649 116),Z6856,(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3882⟩,⟨⟨(R u30 Z666 30),Z5275,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R Z1844 u40 40) u52 52),Z5759,(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7104,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R Z4306 u90 90)⟩,⟨⟨(R Z967 u84 84),(R (R Z5369 u90 90) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2177,(R Z6194 u28 28),Z2177,Z2177⟩,⟨Z3390,(R Z7527 u28 28),Z3390,Z3390⟩,Z4926⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4949 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u24 Z1088 24),(R Z5398 u90 90),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2223,Z6370,Z2223,Z2223⟩,⟨Z3473,(R Z7594 u28 28),Z3473,Z3473⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5069 u84 84) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1379,(R (R Z5526 u93 93) u100 100),Z1379,Z1379⟩,⟨Z2454,Z6750,Z2454,Z2454⟩,Z3761⟩,⟨⟨(R u76 Z479 76),(R (R Z5194 u90 90) u93 93),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1720,Z5623,Z1720,Z1720⟩,⟨(R u126 Z2816 126),Z6894,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4123 u84 84)⟩,⟨⟨Z811,(R Z5320 u90 90),Z811,Z811⟩,⟨Z1959,(R Z5816 u127 127),Z1959,Z1959⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7195 u80 80),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,(R Z4423 u100 100)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4969 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1143 7),(R Z5415 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2245,Z6490,Z2245,Z2245⟩,⟨Z3564,(R Z7745 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z296,(R (R Z5088 u84 84) u93 93),Z296,Z296⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5550 u93 93) u127 127),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R u121 Z2547 121),Z6794,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3805⟩,⟨⟨Z545,Z5217,Z545,Z545⟩,⟨(R Z1760 u100 100),(R (R Z5671 u100 100) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6961 u28 28),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,(R Z4182 u84 84)⟩,⟨⟨Z864,(R (R Z5337 u90 90) u93 93),Z864,Z864⟩,⟨(R u104 Z2076 104),Z6014,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z3318,(R Z7299 u80 80),Z3318,Z3318⟩,Z4566⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4987 u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z1193 24),(R Z5447 u100 100),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2280,Z6638,Z2280,Z2280⟩,⟨Z3647,Z7814,Z3647,Z3647⟩⟩,⟨⟨(R u7 Z335 7),(R Z5121 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1574 u15 15),(R Z5578 u93 93),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2632,Z6822,Z2632,Z2632⟩,Z3858⟩,⟨⟨Z599,Z5238,Z599,Z599⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R Z5704 u100 100) u117 117) u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u121 Z2951 121),Z7060,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4271 u90 90)⟩,⟨⟨Z919,(R (R Z5354 u90 90) u100 100),Z919,Z919⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6102,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3357,(R Z7461 u80 80),Z3357,Z3357⟩,(R (R Z4907 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5037,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5505 u117 117) u127 127),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 (R u109 Z2384 109) 126),Z6724,(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,Z3708⟩,⟨⟨(R u65 Z418 65),(R Z5151 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R Z5596 u100 100),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128)⟩,⟨(R u116 Z2694 116),Z6862,(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3899⟩,⟨⟨Z696,Z5296,Z696,Z696⟩,⟨(R Z1897 u45 45),Z5772,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z3021 57),(R Z7129 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4322 u100 100)⟩,⟨⟨Z973,(R Z5373 u90 90),Z973,Z973⟩,⟨Z2186,Z6222,Z2186,Z2186⟩,⟨Z3417,Z7535,Z3417,Z3417⟩,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4955,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1121,(R (R Z5402 u90 90) u127 127),Z1121,Z1121⟩,⟨Z2232,Z6390,Z2232,Z2232⟩,⟨Z3501,Z7609,Z3501,Z3501⟩⟩,⟨⟨Z247,(R (R (R Z5074 u84 84) u90 90) u93 93),Z247,Z247⟩,⟨Z1388,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1388,Z1388⟩,⟨(R u104 Z2482 104),Z6757,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3776⟩,⟨⟨Z493,(R Z5198 u90 90),Z493,Z493⟩,⟨Z1726,(R Z5637 u127 127),Z1726,Z1726⟩,⟨Z2828,Z6900,Z2828,Z2828⟩,(R (R Z4133 u84 84) u93 93)⟩,⟨⟨(R u1 Z825 1),(R Z5324 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 Z1963 104),(R Z5852 u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u116 Z3106 116),(R Z7217 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩,Z4431⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4974 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1149 7),(R (R Z5419 u93 93) u100 100),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2253,(R Z6546 u28 28),Z2253,Z2253⟩,⟨Z3572,(R Z7751 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R (R Z5103 u84 84) u93 93) u100 100),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5556 u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6800,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3823⟩,⟨⟨(R u76 Z580 76),(R Z5222 u93 93),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1764 u100 100),(R Z5677 u100 100),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2878,Z6968,Z2878,Z2878⟩,(R Z4192 u90 90)⟩,⟨⟨Z879,(R Z5341 u90 90),Z879,Z879⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z6034,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨Z3324,(R Z7398 u80 80),Z3324,Z3324⟩,Z4594⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4992 u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 Z1201 24),Z5466,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R Z2289 u100 100),Z6662,(R Z2289 u100 100),(R Z2289 u100 100)⟩,Z3656⟩,⟨⟨(R u24 (R u7 Z340 7) 24),(R (R Z5126 u84 84) u127 127),(R u24 (R u7 Z340 7) 24),(R u24 (R u7 Z340 7) 24)⟩,⟨(R Z1600 u93 93),(R (R Z5582 u93 93) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u116 Z2640 116),(R Z6841 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3862⟩,⟨⟨(R u109 Z632 109),Z5244,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1820,Z5715,Z1820,Z1820⟩,⟨(R u121 Z2956 121),(R Z7075 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4291 u90 90)⟩,⟨⟨Z938,(R (R Z5360 u90 90) u100 100),Z938,Z938⟩,⟨Z2151,(R Z6130 u28 28),Z2151,Z2151⟩,⟨Z3376,(R Z7491 u28 28),Z3376,Z3376⟩,(R Z4914 u84 84)⟩⟩,⟨⟨⟨Z141,(R Z5051 u117 117),Z141,Z141⟩,⟨Z1355,(R Z5512 u93 93),Z1355,Z1355⟩,⟨(R u126 Z2391 126),Z6730,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3715⟩,⟨⟨(R u65 Z427 65),(R Z5160 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u1 Z1666 1),Z5602,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z6870,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3947⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5303 u117 117),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1931,(R Z5779 u117 117),Z1931,Z1931⟩,⟨(R u57 Z3031 57),Z7145,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R Z4374 u93 93) u100 100)⟩,⟨⟨Z1023,(R (R Z5378 u90 90) u117 117),Z1023,Z1023⟩,⟨Z2194,Z6262,Z2194,Z2194⟩,⟨Z3427,Z7546,Z3427,Z3427⟩,(R Z4936 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4960,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1127 u94 94),(R (R Z5407 u90 90) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2237,Z6422,Z2237,Z2237⟩,⟨Z3517,Z7627,Z3517,Z3517⟩⟩,⟨⟨Z270,(R (R Z5078 u84 84) u90 90),Z270,Z270⟩,⟨Z1392,(R Z5539 u93 93),Z1392,Z1392⟩,⟨Z2507,(R Z6780 u80 80),Z2507,Z2507⟩,Z3783⟩,⟨⟨(R Z519 u15 15),(R Z5203 u90 90),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1743,(R Z5661 u100 100),Z1743,Z1743⟩,⟨Z2834,Z6925,Z2834,Z2834⟩,(R (R Z4144 u84 84) u100 100)⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5328 u90 90) u93 93) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1990 7),Z5962,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3205 126),(R Z7249 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4473 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4978 u93 93) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1172 71),(R Z5426 u93 93),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2264 u12 12),Z6574,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3606,Z7769,Z3606,Z3606⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5111 u84 84) u93 93) u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5567 u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6808 u28 28),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3828⟩,⟨⟨(R u76 Z587 76),(R Z5228 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1771,(R Z5691 u100 100),Z1771,Z1771⟩,⟨(R u57 Z2939 57),(R Z6994 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4203⟩,⟨⟨Z909,(R Z5346 u90 90),Z909,Z909⟩,⟨(R u57 Z2093 57),Z6050,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3335,(R Z7407 u80 80),Z3335,Z3335⟩,Z4650⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5012,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u24 Z1207 24),(R Z5472 u127 127),(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨(R u109 Z2336 109),Z6706,(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3665⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5132 u84 84) u100 100),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1604 u127 127),(R (R Z5586 u93 93) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u116 Z2645 116),(R Z6847 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3868⟩,⟨⟨Z654,(R Z5256 u100 100),Z654,Z654⟩,⟨(R (R Z1839 u40 40) u52 52),Z5754,(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u121 Z2963 121),Z7092,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4300 u90 90) u117 117)⟩,⟨⟨Z956,(R Z5364 u90 90),Z956,Z956⟩,⟨(R (R Z2162 u46 46) u58 58),Z6166,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3384,(R Z7502 u28 28),Z3384,Z3384⟩,Z4922⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5059 u84 84) u93 93),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1365 u28 28),(R (R Z5517 u93 93) u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2406,Z6735,Z2406,Z2406⟩,Z3727⟩,⟨⟨Z440,(R Z5181 u84 84),Z440,Z440⟩,⟨(R u65 Z1692 65),Z5610,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6885,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,(R Z4067 u93 93)⟩,⟨⟨(R u71 Z748 71),(R (R Z5309 u117 117) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z5784 u117 117),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z3046 121),Z7151,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4405 u93 93) u117 117)⟩,⟨⟨(R Z1070 u93 93),(R Z5383 u90 90),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2204,(R Z6318 u80 80),Z2204,Z2204⟩,⟨Z3443,Z7553,Z3443,Z3443⟩,(R (R Z4940 u90 90) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4946 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1076,(R Z5388 u90 90),Z1076,Z1076⟩,⟨Z2217,Z6350,Z2217,Z2217⟩,⟨Z3470,(R Z7590 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5066 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1375,(R (R Z5522 u93 93) u100 100),Z1375,Z1375⟩,⟨(R u109 Z2428 109),Z6744,(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3757⟩,⟨⟨(R u76 Z470 76),(R (R Z5187 u84 84) u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u65 Z1701 65),Z5618,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2812 126),(R Z6891 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4098⟩,⟨⟨(R (R Z779 u12 12) u15 15),(R Z5316 u90 90),(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨Z1955,Z5800,Z1955,Z1955⟩,⟨(R u121 Z3060 121),Z7160,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4966 u93 93),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u24 (R u7 Z1137 7) 24),(R (R Z5412 u90 90) u117 117),(R u24 (R u7 Z1137 7) 24),(R u24 (R u7 Z1137 7) 24)⟩,⟨Z2242,(R Z6454 u28 28),Z2242,Z2242⟩,⟨Z3546,(R Z7734 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z293,(R (R Z5085 u84 84) u90 90),Z293,Z293⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5547 u93 93) u117 117),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2535 121),(R Z6787 u80 80),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3792⟩,⟨⟨(R u76 Z529 76),(R Z5208 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1757,(R (R Z5668 u100 100) u117 117),Z1757,Z1757⟩,⟨Z2848,(R Z6949 u28 28),Z2848,Z2848⟩,(R Z4162 u84 84)⟩,⟨⟨(R u65 Z854 65),(R (R Z5334 u90 90) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1997 7),Z5998,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7274,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4531⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4984,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u24 Z1184 24),(R Z5439 u117 117),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2274,Z6618,Z2274,Z2274⟩,⟨Z3642,Z7802,Z3642,Z3642⟩⟩,⟨⟨(R u71 Z330 71),(R Z5116 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1558,(R Z5575 u93 93),Z1558,Z1558⟩,⟨Z2605,Z6815,Z2605,Z2605⟩,Z3835⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5233 u93 93),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1790,(R (R Z5701 u100 100) u127 127),Z1790,Z1790⟩,⟨(R u57 Z2947 57),Z7018,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4260 u90 90) u93 93)⟩,⟨⟨(R Z915 u90 90),(R (R Z5351 u90 90) u127 127),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 (R u109 Z2121 109) 121),Z6078,(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨Z3352,(R (R Z7444 u28 28) u80 80),Z3352,Z3352⟩,(R (R Z4717 u117 117) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5020 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1251 57),(R Z5493 u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u126 (R u109 Z2377 109) 126),Z6718,(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,Z3675⟩,⟨⟨(R u1 Z401 1),(R (R Z5144 u84 84) u117 117),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R Z1653 u80 80) u88 88) u94 94),(R Z5592 u100 100),(R (R (R Z1653 u80 80) u88 88) u94 94),(R (R (R Z1653 u80 80) u88 88) u94 94)⟩,⟨Z2658,Z6857,Z2658,Z2658⟩,Z3883⟩,⟨⟨(R u30 Z669 30),Z5279,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1871,(R Z5760 u127 127),Z1871,Z1871⟩,⟨Z3018,Z7106,Z3018,Z3018⟩,(R Z4307 u90 90)⟩,⟨⟨(R Z968 u84 84),(R Z5370 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2180,Z6202,Z2180,Z2180⟩,⟨Z3412,(R Z7528 u28 28),Z3412,Z3412⟩,Z4927⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4950 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u30 (R u24 Z1090 24) 30),(R (R Z5399 u90 90) u117 117),(R u30 (R u24 Z1090 24) 30),(R u30 (R u24 Z1090 24) 30)⟩,⟨Z2224,Z6374,Z2224,Z2224⟩,⟨Z3489,(R Z7596 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5070 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1381,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1381,Z1381⟩,⟨Z2461,Z6751,Z2461,Z2461⟩,Z3762⟩,⟨⟨(R u76 Z481 76),(R Z5195 u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1723,Z5632,Z1723,Z1723⟩,⟨(R u126 Z2818 126),Z6895,(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R (R Z4125 u84 84) u90 90)⟩,⟨⟨(R u1 Z814 1),(R Z5321 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1960,Z5841,Z1960,Z1960⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7202,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4425⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4970 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1145 7),(R (R Z5416 u90 90) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2247,(R Z6534 u28 28),Z2247,Z2247⟩,⟨Z3568,(R Z7747 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z305 7),(R Z5089 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u62 (R u30 Z1507 30) 62),(R Z5552 u93 93),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R u121 Z2548 121),(R Z6796 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3806⟩,⟨⟨(R u76 Z574 76),(R Z5218 u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1761 u100 100),(R Z5673 u100 100),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2874 u103 103) u117 117),Z6963,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,(R (R Z4186 u84 84) u127 127)⟩,⟨⟨Z866,(R (R Z5338 u90 90) u93 93),Z866,Z866⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z6018,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨Z3319,(R Z7300 u80 80),Z3319,Z3319⟩,Z4570⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4988,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1195 24),(R Z5452 u100 100),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u76 Z2281 76),Z6642,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3649,Z7827,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z336 7),(R Z5122 u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1577 u15 15),(R Z5579 u93 93),(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R Z2634 u52 52),Z6823,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3859⟩,⟨⟨(R Z620 u15 15),Z5240,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R (R Z1814 u100 100) u103 103),(R (R Z5706 u100 100) u127 127),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z2952 121),Z7061,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4278 u90 90)⟩,⟨⟨Z922,(R (R Z5356 u90 90) u100 100),Z922,Z922⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6110 u80 80),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3372,(R Z7465 u80 80),Z3372,Z3372⟩,(R Z4908 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5038 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u30 Z1305 30),(R (R Z5509 u93 93) u100 100),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u126 Z2386 126),Z6725,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3710⟩,⟨⟨(R u65 Z421 65),(R Z5152 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),Z5598,(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u88 88) u94 94) u128 128)⟩,⟨(R u116 Z2697 116),Z6863,(R u116 Z2697 116),(R u116 Z2697 116)⟩,(R Z3903 u84 84)⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5298,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u109 Z1902 109),(R Z5773 u127 127),(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u57 Z3022 57),(R Z7130 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4334⟩,⟨⟨(R u24 Z976 24),(R Z5375 u90 90),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2187,Z6230,Z2187,Z2187⟩,⟨Z3422,Z7539,Z3422,Z3422⟩,(R Z4933 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4956,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1123 u88 88) u94 94),(R (R Z5404 u90 90) u117 117),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2233,Z6402,Z2233,Z2233⟩,⟨Z3503,Z7611,Z3503,Z3503⟩⟩,⟨⟨Z267,(R (R Z5075 u84 84) u90 90),Z267,Z267⟩,⟨Z1389,(R Z5532 u93 93),Z1389,Z1389⟩,⟨(R u104 Z2485 104),Z6761,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3778⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R Z5199 u90 90),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1729,(R Z5642 u127 127),Z1729,Z1729⟩,⟨Z2829,Z6909,Z2829,Z2829⟩,(R (R Z4135 u84 84) u93 93)⟩,⟨⟨(R u1 Z827 1),(R Z5325 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z1965 104),(R (R Z5859 u117 117) u127 127),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u116 Z3117 116),Z7220,(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4434⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4975 u93 93) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1167 71),(R Z5421 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2254,(R Z6554 u28 28),Z2254,Z2254⟩,⟨Z3575,(R Z7753 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5106 u84 84) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5557 u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6802,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3824⟩,⟨⟨(R u76 Z581 76),(R (R Z5223 u93 93) u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1765,(R Z5678 u100 100),Z1765,Z1765⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R Z6972 u28 28),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,(R Z4199 u93 93)⟩,⟨⟨Z882,(R Z5342 u90 90),Z882,Z882⟩,⟨Z2083,Z6038,Z2083,Z2083⟩,⟨Z3326,(R (R Z7401 u28 28) u80 80),Z3326,Z3326⟩,Z4602⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4995 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z1203 24),Z5467,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u109 Z2325 109),Z6670,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3658⟩,⟨⟨(R u24 (R u7 Z342 7) 24),(R (R Z5127 u84 84) u100 100),(R u24 (R u7 Z342 7) 24),(R u24 (R u7 Z342 7) 24)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5583 u93 93) u117 117) u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u116 Z2642 116),(R Z6842 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3863⟩,⟨⟨(R Z646 u93 93),(R Z5246 u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1822,Z5732,Z1822,Z1822⟩,⟨(R u121 Z2957 121),(R Z7079 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4297 u90 90) u117 117)⟩,⟨⟨Z940,(R (R Z5361 u90 90) u100 100),Z940,Z940⟩,⟨(R (R Z2157 u46 46) u58 58),Z6138,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3378,Z7493,Z3378,Z3378⟩,(R Z4915 u84 84)⟩⟩,⟨⟨⟨Z157,(R (R Z5053 u117 117) u127 127),Z157,Z157⟩,⟨Z1358,(R Z5514 u93 93),Z1358,Z1358⟩,⟨(R u126 Z2393 126),Z6731,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3716⟩,⟨⟨(R u65 Z428 65),(R Z5172 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u1 Z1672 1),Z5603,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 (R (R Z2717 u84 84) u100 100) 116),Z6878,(R u116 (R (R Z2717 u84 84) u100 100) 116),(R u116 (R (R Z2717 u84 84) u100 100) 116)⟩,(R Z4057 u90 90)⟩,⟨⟨(R u71 Z742 71),Z5304,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z5780,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3032 57),Z7146,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4379 u93 93)⟩,⟨⟨Z1044,(R Z5379 u90 90),Z1044,Z1044⟩,⟨Z2196,(R Z6294 u80 80),Z2196,Z2196⟩,⟨Z3428,Z7548,Z3428,Z3428⟩,(R Z4937 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4961,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z5408 u90 90) u117 117),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2238,Z6426,Z2238,Z2238⟩,⟨Z3519,(R Z7645 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z287,(R (R Z5079 u84 84) u90 90),Z287,Z287⟩,⟨(R u76 Z1426 76),(R Z5540 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u57 Z2509 57),(R (R Z6783 u28 28) u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3784⟩,⟨⟨(R u76 Z522 76),(R (R Z5204 u90 90) u117 117),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1744,(R (R Z5662 u100 100) u127 127),Z1744,Z1744⟩,⟨Z2836,(R Z6933 u80 80),Z2836,Z2836⟩,(R Z4147 u84 84)⟩,⟨⟨(R u65 Z847 65),(R (R Z5329 u90 90) u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1992 7),(R Z5970 u80 80),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3207 126),(R Z7250 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4979 u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1174 71),(R Z5428 u93 93),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2267 u12 12),Z6586,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3611,Z7772,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5112 u84 84) u93 93),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5569 u93 93),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u116 Z2589 116),Z6810,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3829⟩,⟨⟨(R u76 Z588 76),(R Z5229 u93 93),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1773,(R (R Z5692 u100 100) u127 127),Z1773,Z1773⟩,⟨(R u57 Z2940 57),(R Z6995 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4211⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5347 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2112 121),Z6054,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3337,(R (R Z7413 u28 28) u80 80),Z3337,Z3337⟩,Z4654⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5015,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1235,(R Z5480 u127 127),Z1235,Z1235⟩,⟨(R (R u109 Z2342 109) u125 125),Z6713,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,Z3668⟩,⟨⟨Z387,(R (R Z5133 u84 84) u100 100),Z387,Z387⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5587 u100 100),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u116 Z2646 116),Z6848,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3875⟩,⟨⟨Z657,Z5270,Z657,Z657⟩,⟨(R (R Z1841 u40 40) u52 52),Z5755,(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7097 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R Z4303 u90 90)⟩,⟨⟨Z958,(R Z5366 u90 90),Z958,Z958⟩,⟨Z2164,(R Z6174 u80 80),Z2164,Z2164⟩,⟨Z3385,(R Z7522 u28 28),Z3385,Z3385⟩,(R Z4923 u93 93)⟩⟩,⟨⟨⟨Z164,(R Z5060 u84 84),Z164,Z164⟩,⟨Z1369,(R Z5518 u93 93),Z1369,Z1369⟩,⟨Z2407,(R Z6738 u28 28),Z2407,Z2407⟩,Z3729⟩,⟨⟨Z459,(R (R Z5182 u84 84) u127 127),Z459,Z459⟩,⟨(R u65 Z1694 65),Z5611,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6886 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4068 u93 93)⟩,⟨⟨(R u71 Z749 71),(R Z5311 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u104 Z1951 104),(R (R Z5785 u117 117) u127 127),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u121 Z3047 121),Z7152,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4407 u93 93) u117 117)⟩,⟨⟨(R Z1072 u117 117),(R Z5384 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2207,(R Z6322 u80 80),Z2207,Z2207⟩,⟨Z3445,Z7563,Z3445,Z3445⟩,(R Z4941 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4947 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u24 Z1077 24),(R (R Z5389 u90 90) u127 127),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2220,Z6354,Z2220,Z2220⟩,⟨Z3471,(R Z7591 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5067 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1376,(R (R Z5523 u93 93) u100 100),Z1376,Z1376⟩,⟨Z2434,Z6745,Z2434,Z2434⟩,Z3759⟩,⟨⟨Z473,(R (R Z5191 u84 84) u127 127),Z473,Z473⟩,⟨Z1712,Z5619,Z1712,Z1712⟩,⟨(R u126 Z2813 126),Z6892,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4114⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R Z5317 u90 90),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨Z1956,Z5805,Z1956,Z1956⟩,⟨Z3071,Z7167,Z3071,Z3071⟩,(R (R Z4419 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4967 u93 93) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u24 (R u7 Z1139 7) 24),(R (R Z5413 u90 90) u117 117),(R u24 (R u7 Z1139 7) 24),(R u24 (R u7 Z1139 7) 24)⟩,⟨Z2243,Z6462,Z2243,Z2243⟩,⟨Z3547,(R Z7740 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z294,(R (R Z5086 u84 84) u90 90),Z294,Z294⟩,⟨Z1461,(R Z5548 u93 93),Z1461,Z1461⟩,⟨(R u121 Z2541 121),(R Z6789 u80 80),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3801⟩,⟨⟨Z531,Z5209,Z531,Z531⟩,⟨Z1758,(R Z5669 u100 100),Z1758,Z1758⟩,⟨Z2850,Z6951,Z2850,Z2850⟩,(R Z4170 u84 84)⟩,⟨⟨(R u65 Z856 65),(R (R Z5335 u90 90) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z2070 104),Z6002,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7275,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4985,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u24 Z1187 24),Z5440,(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨(R u76 Z2275 76),Z6626,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3644,Z7804,Z3644,Z3644⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),(R Z5117 u84 84),(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨Z1560,(R (R Z5576 u93 93) u127 127),Z1560,Z1560⟩,⟨Z2611,Z6817,Z2611,Z2611⟩,Z3840⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5234 u93 93) u127 127),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1791,(R (R Z5702 u100 100) u117 117),Z1791,Z1791⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7045,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5352 u90 90) u100 100),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2123 121),Z6086,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3353,(R (R Z7445 u28 28) u80 80),Z3353,Z3353⟩,(R Z4904 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5023,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5495 u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 (R u109 Z2380 109) 126),(R Z6721 u28 28),(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,Z3677⟩,⟨⟨(R u1 Z402 1),(R Z5148 u84 84),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1654 u88 88) u94 94) u128 128),(R Z5593 u100 100),(R (R (R Z1654 u88 88) u94 94) u128 128),(R (R (R Z1654 u88 88) u94 94) u128 128)⟩,⟨Z2665,Z6859,Z2665,Z2665⟩,Z3884⟩,⟨⟨Z683,(R Z5281 u117 117),Z683,Z683⟩,⟨(R Z1893 u45 45),Z5768,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u57 Z3019 57),Z7110,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4309 u90 90) u127 127)⟩,⟨⟨Z969,(R Z5371 u90 90),Z969,Z969⟩,⟨Z2183,Z6206,Z2183,Z2183⟩,⟨Z3413,(R Z7530 u28 28),Z3413,Z3413⟩,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4951 u90 90) u127 127),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1108,(R Z5400 u90 90),Z1108,Z1108⟩,⟨Z2226,Z6378,Z2226,Z2226⟩,⟨Z3498,Z7605,Z3498,Z3498⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5071 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1384,(R (R Z5529 u93 93) u100 100),Z1384,Z1384⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z6754 u28 28),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3763⟩,⟨⟨Z484,(R (R Z5196 u90 90) u100 100),Z484,Z484⟩,⟨Z1724,Z5635,Z1724,Z1724⟩,⟨Z2826,Z6897,Z2826,Z2826⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z5322 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1961 104),(R Z5846 u127 127),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7205 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4427⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4972 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1146 7),(R (R Z5417 u90 90) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2248,(R Z6538 u28 28),Z2248,Z2248⟩,⟨Z3569,(R Z7748 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z5101 u84 84) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R Z5554 u93 93),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R Z2556 u117 117),Z6798,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3808⟩,⟨⟨(R u76 Z575 76),Z5219,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1762 u100 100),(R Z5674 u100 100),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2876 u103 103) u127 127),Z6964,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,(R (R Z4187 u84 84) u127 127)⟩,⟨⟨Z875,(R (R (R Z5339 u90 90) u93 93) u127 127),Z875,Z875⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z6026,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨Z3321,(R Z7322 u28 28),Z3321,Z3321⟩,(R Z4575 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4989,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1197 24),(R Z5460 u117 117),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨(R u76 Z2284 76),Z6650,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3651⟩,⟨⟨(R u24 (R u7 Z337 7) 24),(R (R Z5123 u84 84) u117 117),(R u24 (R u7 Z337 7) 24),(R u24 (R u7 Z337 7) 24)⟩,⟨Z1584,(R (R Z5580 u93 93) u127 127),Z1584,Z1584⟩,⟨(R Z2635 u52 52),(R Z6839 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3860⟩,⟨⟨(R (R Z621 u15 15) u45 45),Z5241,(R (R Z621 u15 15) u45 45),(R (R Z621 u15 15) u45 45)⟩,⟨(R (R Z1816 u100 100) u103 103),(R (R Z5707 u100 100) u127 127),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u121 Z2953 121),(R (R Z7072 u28 28) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4286 u90 90)⟩,⟨⟨Z926,(R (R Z5357 u90 90) u100 100),Z926,Z926⟩,⟨Z2136,Z6114,Z2136,Z2136⟩,⟨Z3373,(R Z7468 u80 80),Z3373,Z3373⟩,(R (R Z4909 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5040,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5510 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u126 Z2388 126),Z6727,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3712⟩,⟨⟨(R u65 Z422 65),(R (R Z5153 u84 84) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1659,Z5599,Z1659,Z1659⟩,⟨(R u116 Z2703 116),Z6865,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3931⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5301,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R Z1920 u103 103) u117 117),Z5777,(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u57 Z3029 57),(R Z7134 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4362⟩,⟨⟨(R u24 Z982 24),(R Z5376 u90 90),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2188,(R Z6234 u80 80),Z2188,Z2188⟩,⟨Z3424,Z7542,Z3424,Z3424⟩,Z4934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4957,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5405 u90 90),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2235,(R Z6410 u28 28),Z2235,Z2235⟩,⟨Z3505,Z7614,Z3505,Z3505⟩⟩,⟨⟨Z268,(R (R (R Z5076 u84 84) u90 90) u100 100),Z268,Z268⟩,⟨Z1390,(R Z5535 u93 93),Z1390,Z1390⟩,⟨(R u104 Z2491 104),(R Z6764 u80 80),(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3780⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R Z5201 u90 90),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1734,Z5644,Z1734,Z1734⟩,⟨Z2830,(R Z6922 u28 28),Z2830,Z2830⟩,(R (R Z4136 u84 84) u93 93)⟩,⟨⟨(R u65 Z840 65),(R (R Z5326 u90 90) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u104 Z1966 104),Z5954,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z3120 u128 128),Z7224,(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4435⟩⟩,⟨⟨⟨Z35,(R Z4976 u93 93),Z35,Z35⟩,⟨(R u71 Z1169 71),(R Z5424 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2256,(R Z6558 u28 28),Z2256,Z2256⟩,⟨Z3579,(R Z7763 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5108 u84 84) u93 93),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5558 u93 93) u127 127),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6803,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z3826⟩,⟨⟨(R u76 Z582 76),(R Z5224 u93 93),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1767,(R (R Z5679 u100 100) u127 127),Z1767,Z1767⟩,⟨(R u116 (R u104 Z2910 104) 116),(R Z6992 u28 28),(R u116 (R u104 Z2910 104) 116),(R u116 (R u104 Z2910 104) 116)⟩,(R Z4200 u93 93)⟩,⟨⟨Z885,(R Z5343 u90 90),Z885,Z885⟩,⟨(R u57 Z2086 57),(R Z6042 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3328,(R Z7403 u80 80),Z3328,Z3328⟩,Z4610⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5000 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z1205 24),(R Z5469 u117 117),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R u109 Z2330 109),Z6690,(R u109 Z2330 109),(R u109 Z2330 109)⟩,Z3661⟩,⟨⟨(R u71 Z361 71),(R (R Z5128 u84 84) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5584 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u116 Z2643 116),(R Z6844 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3864⟩,⟨⟨Z652,(R Z5248 u100 100),Z652,Z652⟩,⟨Z1827,Z5741,Z1827,Z1827⟩,⟨(R u121 Z2961 121),(R Z7085 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4298 u90 90) u117 117)⟩,⟨⟨Z942,(R (R (R Z5362 u90 90) u100 100) u127 127),Z942,Z942⟩,⟨(R (R Z2159 u46 46) u58 58),Z6142,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3380,Z7494,Z3380,Z3380⟩,(R (R Z4917 u84 84) u117 117)⟩⟩,⟨⟨⟨Z160,(R Z5056 u127 127),Z160,Z160⟩,⟨(R Z1363 u28 28),(R Z5515 u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2394 126),Z6732,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3718⟩,⟨⟨(R u65 Z431 65),(R Z5173 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u1 Z1674 1),Z5605,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 (R (R Z2718 u84 84) u100 100) 116),Z6880,(R u116 (R (R Z2718 u84 84) u100 100) 116),(R u116 (R (R Z2718 u84 84) u100 100) 116)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u71 Z745 71),(R Z5306 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5782 u127 127),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u57 Z3033 57),Z7148,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4399 u93 93)⟩,⟨⟨Z1046,(R Z5380 u90 90),Z1046,Z1046⟩,⟨Z2198,(R Z6298 u80 80),Z2198,Z2198⟩,⟨Z3430,Z7549,Z3430,Z3430⟩,(R (R Z4938 u90 90) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4962 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,(R Z5409 u90 90),Z1129,Z1129⟩,⟨Z2239,Z6434,Z2239,Z2239⟩,⟨Z3524,Z7660,Z3524,Z3524⟩⟩,⟨⟨Z290,(R (R Z5081 u84 84) u90 90),Z290,Z290⟩,⟨Z1427,(R (R Z5541 u93 93) u127 127),Z1427,Z1427⟩,⟨(R u57 Z2512 57),(R Z6784 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3786⟩,⟨⟨(R u76 Z523 76),(R Z5205 u90 90),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨Z1746,(R Z5663 u100 100),Z1746,Z1746⟩,⟨Z2838,(R (R Z6936 u28 28) u80 80),Z2838,Z2838⟩,(R Z4150 u84 84)⟩,⟨⟨(R u65 Z849 65),(R (R Z5330 u90 90) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1993 7),Z5974,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7253 u28 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,(R Z4494 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4980,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1175 71),(R Z5429 u93 93),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2269,Z6602,Z2269,Z2269⟩,⟨Z3613,Z7778,Z3613,Z3613⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5113 u84 84) u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1553,(R Z5570 u93 93),Z1553,Z1553⟩,⟨(R u116 Z2590 116),Z6811,(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3830⟩,⟨⟨(R u76 Z592 76),(R Z5230 u93 93),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1787,(R Z5696 u100 100),Z1787,Z1787⟩,⟨(R u57 Z2941 57),(R Z7000 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4231⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5348 u90 90) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z6062 u28 28),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3339,(R Z7415 u80 80),Z3339,Z3339⟩,Z4666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5016,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u57 Z1239 57),Z5488,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u109 Z2344 109) u125 125),Z6715,(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,Z3670⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1606,(R Z5588 u100 100),Z1606,Z1606⟩,⟨(R u116 Z2647 116),Z6849,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3880⟩,⟨⟨Z663,Z5271,Z663,Z663⟩,⟨(R Z1842 u52 52),(R Z5757 u117 117),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7099,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4304 u90 90)⟩,⟨⟨(R Z964 u84 84),(R Z5367 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2171,Z6178,Z2171,Z2171⟩,⟨Z3386,(R Z7523 u28 28),Z3386,Z3386⟩,Z4924⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z5061 u84 84) u100 100),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1370,(R Z5519 u93 93),Z1370,Z1370⟩,⟨Z2409,Z6740,Z2409,Z2409⟩,Z3752⟩,⟨⟨Z460,(R (R Z5183 u84 84) u117 117),Z460,Z460⟩,⟨(R u65 Z1695 65),Z5614,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6887,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4082⟩,⟨⟨(R u71 Z751 71),(R (R Z5313 u90 90) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u104 Z1952 104),(R Z5787 u127 127),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u121 Z3048 121),Z7154,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R Z4409 u93 93)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),(R Z5385 u90 90),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2209,(R Z6334 u80 80),Z2209,Z2209⟩,⟨Z3446,(R Z7568 u28 28),Z3446,Z3446⟩,(R Z4942 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27074 ok27074)
