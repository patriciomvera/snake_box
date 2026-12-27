import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s11951 : Store4 := (node (node (node (node (node (lf 57349) (lf 136903762043093) (lf 11543085096) (lf 138001058758704)) (node (lf 2214846487) (lf 59930565173291) (lf 963856087935844376) (lf 855765297221763084)) (node (lf 12349489300) (lf 16711876792) (lf 7114014760) (lf 87963749056538)) (node (lf 58829040083011) (lf 3490139) (lf 126450951569466) (lf 118759604682840))) (node (node (lf 42334217707533) (lf 6241869853) (lf 125355869110316) (lf 138004682096710)) (node (lf 88858040197222780681601030) (lf 15906676909) (lf 116555346771992) (lf 855771894291628044)) (node (lf 11584834534455804051498) (lf 3449251) (lf 9150404810258172526636) (lf 936839987327189018)) (node (lf 5436465227) (lf 3391859) (lf 1117004865827717196) (lf 5436465227))) (node (node (lf 14228357269) (lf 7181475939) (lf 14362001466) (lf 104457765601288)) (node (lf 58827831861283) (lf 2056439) (lf 774704903854850076) (lf 104458571202572)) (node (lf 12349472928) (lf 3490077) (lf 1026915279752085548) (lf 855774093314965540)) (node (lf 102762974726248130400632900) (lf 3473789) (lf 2056309) (lf 102762974726248130400632900))) (node (node (lf 50031738740763) (lf 108203214782563847118798886) (lf 117661971955796) (lf 1507336)) (node (lf 3288719403) (lf 974951) (lf 1035913683048022044) (lf 747678906701889556)) (node (lf 98531217821735768159698950) (lf 3547567) (lf 9150548930943806783542) (lf 1507370)) (node (lf 5973401685) (lf 14227767320) (lf 958490) (lf 5973401685)))) (node (node (node (lf 548899) (lf 136354006221012) (lf 13690830888) (lf 138002669437008)) (node (lf 2214830105) (lf 13355929156955920744490) (lf 94565113888792) (lf 82465117093900)) (node (lf 34638307581975) (lf 2056413) (lf 1026932871938015272) (lf 87965628104730)) (node (lf 12175328519692063694914) (lf 3514795) (lf 9150539933640156676168) (lf 972885277557702724))) (node (node (lf 385055) (lf 6241820701) (lf 109963377180726) (lf 16846028880)) (node (lf 1884327) (lf 16040960177) (lf 117654858416152) (lf 90162772344844)) (node (lf 4094009373) (lf 3178761) (lf 1116987273641410604) (lf 104457765732378)) (node (lf 7449731143) (lf 3408249) (lf 1117004865827848268) (lf 7449731143))) (node (node (lf 84022336846697872777953286) (lf 1876069) (lf 868410) (lf 91262283989000)) (node (lf 33538393350187) (lf 2056419) (lf 9150404801462079504412) (lf 81366679240724)) (node (lf 46734412161093) (lf 3309863) (lf 9150611975841031946284) (lf 101166210170918)) (node (lf 121510330671253) (lf 3383707) (lf 16845832200) (lf 121510330671253))) (node (node (lf 1286173) (lf 1108016365720846502) (lf 136353669906516) (lf 972885277557686280)) (node (lf 3154468903) (lf 16712130775) (lf 94561892663336) (lf 738672804676976662)) (node (lf 40136939708425) (lf 3227975) (lf 109957203165242) (lf 104465953275966)) (node (lf 5973401625) (lf 16643981336) (lf 16845635616) (lf 5973401625)))) (node (node (node (lf 73735) (lf 50033349713947) (lf 15435874344) (lf 138001460543550)) (node (lf 3422904355) (lf 7315742765) (lf 117653516009496) (lf 91262015455244)) (node (lf 105015777091735) (lf 25636552814) (lf 136347495645224) (lf 90162772344858)) (node (lf 59928551710789) (lf 3424615) (lf 8486529204579442917448) (lf 114356189265990))) (node (node (lf 5435957261) (lf 14832738461) (lf 12214550582) (lf 1744928776)) (node (lf 26940786663433) (lf 130857723101360) (lf 85765799608348) (lf 855775192826560524)) (node (lf 4228341815) (lf 3162383) (lf 7822338316140471222316) (lf 1507354)) (node (lf 14027432137) (lf 3506553) (lf 9150611997831264501844) (lf 14027432137))) (node (node (lf 1753239) (lf 129757741859012) (lf 126457259802696) (lf 12348375048)) (node (lf 59926403964941) (lf 1728691) (lf 1116978477548388380) (lf 972858889278275604)) (node (lf 125907840344261) (lf 3522861) (lf 100061598400566) (lf 101166210400294)) (node (lf 990909030104334484) (lf 10469212167) (lf 16845832204) (lf 990909030104334484))) (node (node (lf 18143888187405) (lf 66527500755017) (lf 868442) (lf 573448)) (node (lf 1450033) (lf 16577650871) (lf 94565113888808) (lf 738672805079711766)) (node (lf 57729259986953) (lf 3178833) (lf 1035940071326974010) (lf 936856486981271620)) (node (lf 5973385241) (lf 10469457948) (lf 16845832234) (lf 5973385241)))) (node (node (node (lf 22541666230281) (lf 1810525) (lf 11543199788) (lf 138001460822078)) (node (lf 15369347237) (lf 1941733) (lf 109957203165208) (lf 4697833484)) (node (lf 16711622839) (lf 3195139) (lf 819749694074175532) (lf 792724797103849498)) (node (lf 120960239378628) (lf 3457387) (lf 8412670172889455689804) (lf 120960239378628))) (node (node (lf 1812127763) (lf 193520221159456) (lf 136351656640566) (lf 82466190835720)) (node (lf 57727649128457) (lf 974931) (lf 1035913683047612444) (lf 4966400012)) (node (lf 12819243169) (lf 3227927) (lf 9150503889449974857772) (lf 7010510435711887654948)) (node (lf 6107603027) (lf 3375485) (lf 1117018059967332442) (lf 6107603027))) (node (node (lf 18143619768329) (lf 1892455) (lf 125358016593996) (lf 104465953177608)) (node (lf 11812577444) (lf 958549) (lf 918820093004709916) (lf 720657309206052884)) (node (lf 125358017413317) (lf 3359035) (lf 8412616117599299239990) (lf 101166210678822)) (node (lf 135254427492562) (lf 12214255640) (lf 1130491477466808342) (lf 135254427492562))) (node (node (lf 10738704532) (lf 66527500738601) (lf 15435907174) (lf 118754235842568)) (node (lf 1499315) (lf 1693419988130267224) (lf 112155286781992) (lf 101165136691222)) (node (lf 57729259970569) (lf 3490133) (lf 125351037190202) (lf 1507402)) (node (lf 5973286937) (lf 10469720092) (lf 138002668585002) (lf 5973286937))))) (node (node (node (node (lf 548869) (lf 136903762043081) (lf 12214255656) (lf 1130507971886301232)) (node (lf 2080595991) (lf 59930564976683) (lf 900814488306286616) (lf 81368558239756)) (node (lf 11946721428) (lf 761917) (lf 1026930672914726952) (lf 792721498568917018)) (node (lf 58829979623499) (lf 3408225) (lf 918844282260521032) (lf 15973417070))) (node (node (lf 42334217674757) (lf 761941) (lf 11543593004) (lf 138002668585034)) (node (lf 88859811084653856798556166) (lf 1957999) (lf 1117009263874179096) (lf 87965628104716)) (node (lf 11584834534455804051482) (lf 3514795) (lf 900814488306401324) (lf 1071947978161569818)) (node (lf 5436465223) (lf 3424627) (lf 1026932872340865100) (lf 5436465223))) (node (node (lf 1237015) (lf 7181492323) (lf 737338) (lf 213000)) (node (lf 10994736881380318609451) (lf 2023651) (lf 774704904928591900) (lf 675621309711040532)) (node (lf 4765294659) (lf 3522845) (lf 94565114265644) (lf 90164919877668)) (node (lf 102762974726248130400632852) (lf 3506557) (lf 16844423176) (lf 102762974726248130400632852))) (node (node (lf 50031738707987) (lf 108203214755541699262988326) (lf 14227816532) (lf 12348882952)) (node (lf 3288719399) (lf 974935) (lf 1116978477548650524) (lf 747678906970325012)) (node (lf 1646665) (lf 3178821) (lf 1026920777310224438) (lf 12348882986)) (node (lf 66526426882133) (lf 737304) (lf 2056218) (lf 66526426882133)))) (node (node (node (lf 9518817198302440767492) (lf 136354006221000) (lf 14227767336) (lf 2056376)) (node (lf 10625473221738958618640) (lf 1941613) (lf 1116987273641295896) (lf 82468338319372)) (node (lf 11437512784544503578662) (lf 1941725) (lf 1117004865827602472) (lf 87965896540186)) (node (lf 1679437) (lf 3391845) (lf 9150548940839411433544) (lf 107759119417412))) (node (node (lf 647215) (lf 6241755165) (lf 112162400469046) (lf 138002668781648)) (node (lf 15436529831) (lf 16040730801) (lf 1117010363385823256) (lf 91262283989004)) (node (lf 1564735) (lf 3227913) (lf 7822320301741961707564) (lf 4966400026)) (node (lf 1712209) (lf 3424633) (lf 8412679184486756958292) (lf 1712209))) (node (node (lf 84023517438318590189256710) (lf 107598678076773038304280644) (lf 16643981370) (lf 101166210138120)) (node (lf 26941055131661) (lf 2056371) (lf 900805692213379100) (lf 855765297221812244)) (node (lf 55531042086981) (lf 3457321) (lf 1035922479409578028) (lf 91264431505446)) (node (lf 990910679573217476) (lf 3408255) (lf 138003205521416) (lf 990910679573217476))) (node (node (lf 18143888236565) (lf 66527500755045) (lf 14362165334) (lf 107759119400968)) (node (lf 4228243499) (lf 16712130743) (lf 918828887084204072) (lf 747680004065935382)) (node (lf 57729796874311) (lf 3260743) (lf 1026930672914726970) (lf 972881985465417790)) (node (lf 66526426882073) (lf 10469310492) (lf 16845684774) (lf 66526426882073)))) (node (node (node (lf 188423) (lf 1558296054712647754) (lf 868392) (lf 138001460576318)) (node (lf 6644129827) (lf 7315693645) (lf 6040272920) (lf 2818785292)) (node (lf 105015642742935) (lf 210014640652350) (lf 1035953265466703912) (lf 792723697592205338)) (node (lf 42336231399437) (lf 3457383) (lf 9150611991234194735176) (lf 118754235842630))) (node (node (lf 2214731785) (lf 121510263619740) (lf 125356540198966) (lf 2818670600)) (node (lf 57727649128487) (lf 15973613744) (lf 918820090991149084) (lf 91264163037196)) (node (lf 1564854) (lf 3211535) (lf 8412634126500250615852) (lf 12348882970)) (node (lf 14027423944) (lf 3539321) (lf 1117010363385856086) (lf 14027423944))) (node (node (lf 14362787991) (lf 129757741858980) (lf 13422641224) (lf 104457765732360)) (node (lf 26941055082509) (lf 1126035161941164210) (lf 8412616103305648078876) (lf 720657307058569236)) (node (lf 125908377215173) (lf 3178801) (lf 100062672142390) (lf 101166210433062)) (node (lf 1761367) (lf 10469212184) (lf 138001460477964) (lf 1761367))) (node (node (lf 85837127663780156267462668) (lf 66527500754985) (lf 16643981402) (lf 6979895304)) (node (lf 1369121227842846736) (lf 2039929) (lf 1116987273641295912) (lf 828753600967917590)) (node (lf 57729796874309) (lf 3375445) (lf 112157300195386) (lf 13154844740)) (node (lf 66526426865737) (lf 109961632350236) (lf 138001460477994) (lf 66526426865737)))) (node (node (node (lf 79791760533807327459983364) (lf 761947) (lf 112161729380396) (lf 1130534361105285182)) (node (lf 15302230181) (lf 1941709) (lf 1117002666804314136) (lf 4966268940)) (node (lf 2039993) (lf 3227907) (lf 7379517379178834346028) (lf 101166210138138)) (node (lf 129756332400836) (lf 3285391) (lf 954875278302806092) (lf 129756332400836))) (node (node (lf 1220629) (lf 1585317652275527712) (lf 13422362682) (lf 10066509832)) (node (lf 10920940892388331929636) (lf 811091) (lf 85769020833820) (lf 12348637196)) (node (lf 12416589985) (lf 3277079) (lf 8486457131592242069548) (lf 747687702794911780)) (node (lf 6107619411) (lf 3391869) (lf 136347495776346) (lf 6107619411))) (node (node (lf 32437673631771) (lf 61029942616103) (lf 126457528238156) (lf 12348604424)) (node (lf 129754184655012) (lf 991351) (lf 9150503880653881835548) (lf 7674566191972782178324)) (node (lf 125358554284229) (lf 3391803) (lf 9150485880549023481910) (lf 1071957877524906022)) (node (lf 1108004270019068054) (lf 475160) (lf 16845553686) (lf 1108004270019068054))) (node (node (lf 14765260957) (lf 57731139051561) (lf 136354877866086) (lf 15972810760)) (node (lf 12013838485) (lf 16712122584) (lf 116553870164008) (lf 972878684648833046)) (node (lf 57729796874249) (lf 3359067) (lf 126450683035706) (lf 12348883018)) (node (lf 8120901657) (lf 125354795368476) (lf 2056234) (lf 8120901657))))) (node (node (node (node (lf 286739) (lf 136903762026697) (lf 475176) (lf 16845766704)) (node (lf 4228112411) (lf 61030076604459) (lf 954857684640038936) (lf 81368826675212)) (node (lf 12349374612) (lf 1711431637323710524) (lf 1035937872303685672) (lf 101165807435802)) (node (lf 58829979607107) (lf 3440993) (lf 7896161336625625464904) (lf 130854232637544))) (node (node (lf 42334217805837) (lf 761933) (lf 136350985551916) (lf 2056266)) (node (lf 88859811120685952352403462) (lf 7449960551) (lf 117653784674328) (lf 87965896540172)) (node (lf 4094124077) (lf 3547567) (lf 94564040261676) (lf 96760244813850)) (node (lf 5302214727) (lf 3252619) (lf 9150611993433217990732) (lf 5302214727))) (node (node (lf 17044108140563) (lf 15504023779) (lf 15301640250) (lf 87963749056520)) (node (lf 10994736881380318601250) (lf 2023635) (lf 9150359765465805717532) (lf 720657306387431444)) (node (lf 5033746499) (lf 3244321) (lf 1116987273641672748) (lf 90166933143588)) (node (lf 121510599237781) (lf 3539325) (lf 137999715434504) (lf 121510599237781))) (node (node (lf 10404224882845128286226) (lf 131407143526567) (lf 125358553464916) (lf 107756837699592)) (node (lf 4228259887) (lf 974903) (lf 9150611967044938924060) (lf 972878684514615316)) (node (lf 44535120453701) (lf 3162439) (lf 9150611981338590085174) (lf 104458571202602)) (node (lf 5973401673) (lf 15301640216) (lf 138001058627616) (lf 5973401673)))) (node (node (node (lf 872488965) (lf 136354006204616) (lf 737320) (lf 16845832296)) (node (lf 1319068) (lf 7315742821) (lf 900819985864507416) (lf 87963077918732)) (node (lf 11437512784544503578646) (lf 16779149532) (lf 1026937269984591912) (lf 972865486348091418)) (node (lf 44535388921925) (lf 3424613) (lf 1026930672914874440) (lf 936856481612562500))) (node (node (lf 9961593105864873607174) (lf 14832804045) (lf 116560447045686) (lf 2056296)) (node (lf 26940786663461) (lf 15906513073) (lf 136347495645208) (lf 792724797103849484)) (node (lf 34638576148527) (lf 3178765) (lf 900814489514475564) (lf 114354578341914)) (node (lf 5436448841) (lf 3449251) (lf 9150548947436481200212) (lf 5436448841))) (node (node (lf 84023517546408279781031942) (lf 107598678076773038304280612) (lf 13422510152) (lf 11140382728)) (node (lf 24741897609229) (lf 1859795) (lf 85767947239452) (lf 81368558288916)) (node (lf 97926090784102505085681668) (lf 3195179) (lf 1116987273641803820) (lf 91266444771366)) (node (lf 990910679573217428) (lf 3441023) (lf 2056200) (lf 990910679573217428))) (node (node (lf 18143888236557) (lf 57731273498697) (lf 136353804124246) (lf 114354578571272)) (node (lf 7449468971) (lf 16577781975) (lf 954857684640038952) (lf 82466190868502)) (node (lf 44535120453641) (lf 3293511) (lf 109958276907066) (lf 12752191550)) (node (lf 5973385289) (lf 94568469331996) (lf 138000520839210) (lf 5973385289)))) (node (node (node (lf 319495) (lf 1558296054712647706) (lf 16643981352) (lf 1130517868430622782)) (node (lf 1351717) (lf 7315693613) (lf 954873077803057176) (lf 12348243980)) (node (lf 9076626847213796245654) (lf 25636552766) (lf 1117018059967332392) (lf 855774093314916378)) (node (lf 44535388872717) (lf 3359083) (lf 9150620998433449492552) (lf 14496366680))) (node (node (lf 3288473609) (lf 193520221225040) (lf 126456051843126) (lf 98312)) (node (lf 57727112241161) (lf 15839396016) (lf 85767947091996) (lf 91264431472652)) (node (lf 12819308721) (lf 3244303) (lf 8486421102795223040044) (lf 738678302637850656)) (node (lf 1728595) (lf 3187075) (lf 9150611998930776129622) (lf 1728595))) (node (node (lf 18143619768341) (lf 1062975421309026468) (lf 116561923440716) (lf 344072)) (node (lf 90673421238059478307651620) (lf 991349) (lf 9150485866255372320796) (lf 7010483405318030360596)) (node (lf 125908377247941) (lf 3424567) (lf 7822320307239519846454) (lf 972878685722574886)) (node (lf 48934106488855) (lf 327704) (lf 2056204) (lf 48934106488855))) (node (node (lf 85837127663781805736230924) (lf 57731273269289) (lf 15301689444) (lf 606216)) (node (lf 1450157) (lf 1693419988264583272) (lf 1116992771199516712) (lf 101165136429078)) (node (lf 44535120437257) (lf 3391829) (lf 1035944469373550650) (lf 12348883014)) (node (lf 66526426865689) (lf 112160655638556) (lf 16844898346) (lf 66526426865689)))) (node (node (node (lf 79791760605864921497911300) (lf 6241869909) (lf 116559775957036) (lf 16844931142)) (node (lf 30239321546787) (lf 1941677) (lf 963886874261880856) (lf 118753161592844)) (node (lf 34638710399003) (lf 3252619) (lf 7527091331768779194412) (lf 91264163037210)) (node (lf 129757137731789) (lf 3482023) (lf 1026932871938129996) (lf 129757137731789))) (node (node (lf 46731190542357) (lf 1859683) (lf 13690830906) (lf 90162369609736)) (node (lf 58827831877675) (lf 679987) (lf 1116978477548240924) (lf 1507340)) (node (lf 12752191648) (lf 3195163) (lf 954857686116761644) (lf 747687703063347236)) (node (lf 14430150867) (lf 3416479) (lf 9150621013826612281444) (lf 14430150867))) (node (node (lf 32437539397651) (lf 57731273252903) (lf 13691076684) (lf 12348637192)) (node (lf 15839133869) (lf 8121147495) (lf 9150548916650155622428) (lf 7969714097152671875092)) (node (lf 98530627489893313900199942) (lf 3506491) (lf 918834386655871030) (lf 12348637226)) (node (lf 135254360342678) (lf 13422362648) (lf 137999446966298) (lf 135254360342678))) (node (node (lf 14765236372) (lf 66527500509225) (lf 16643981418) (lf 720657306387382284)) (node (lf 12416491669) (lf 16712122552) (lf 6040272936) (lf 101165136936982)) (node (lf 57730333745161) (lf 3391835) (lf 136347495645242) (lf 114361558171728)) (node (lf 66526426767385) (lf 10469851164) (lf 16845176874) (lf 66526426767385))))) (node (node (node (node (lf 548883) (lf 119311374647496) (lf 13422362664) (lf 16845832266)) (node (lf 1318945) (lf 13355938164705535475786) (lf 963864884028997656) (lf 972858889278226444)) (node (lf 1499191) (lf 2056429) (lf 1117002666804314152) (lf 855771894291628058)) (node (lf 12175328513094859710530) (lf 3490145) (lf 954873079279550536) (lf 936856480001867844))) (node (node (lf 9887797121270329483268) (lf 761885) (lf 12214288438) (lf 138004682096714)) (node (lf 1491111) (lf 1958118) (lf 1026938369496236056) (lf 972865486348091404)) (node (lf 4094124061) (lf 3383707) (lf 94565114003500) (lf 12348375066)) (node (lf 7449731147) (lf 3375481) (lf 1035940071595622476) (lf 7449731147))) (node (node (lf 47832447000599) (lf 15436906723) (lf 15435874362) (lf 855774093314916360)) (node (lf 1417261) (lf 2023603) (lf 819740900128636956) (lf 747678904554307604)) (node (lf 1613893) (lf 3162407) (lf 1026915280154820652) (lf 7010555471708161441828)) (node (lf 119311307415701) (lf 3359103) (lf 16844668936) (lf 119311307415701))) (node (node (lf 10404369013426501148690) (lf 135255434215590) (lf 14227947604) (lf 936856480001851400)) (node (lf 7449485359) (lf 16712130791) (lf 9150620974244193681436) (lf 720658405899059222)) (node (lf 57729259987013) (lf 3211591) (lf 954873077803057210) (lf 101166881767472)) (node (lf 8120901719) (lf 868376) (lf 1130507970812559392) (lf 8120901719)))) (node (node (node (lf 4630618117) (lf 51133398212635) (lf 15301640232) (lf 138004682702958)) (node (lf 2886000675) (lf 7315742797) (lf 109955995090968) (lf 90162369609740)) (node (lf 105015777091751) (lf 7986864191) (lf 116555346772008) (lf 747687700647411738)) (node (lf 44535388921869) (lf 3457381) (lf 1117002666804461640) (lf 972885278631592004))) (node (node (lf 1140957193) (lf 14832803997) (lf 117659958689846) (lf 16846274670)) (node (lf 22542605918217) (lf 15973843152) (lf 774704900767809564) (lf 101166210138124)) (node (lf 34638576148511) (lf 3244301) (lf 9150485875051465343020) (lf 118759604551706)) (node (lf 12396576851988690042896) (lf 3473785) (lf 1117009263874228308) (lf 12396576851988690042896))) (node (node (lf 1491095) (lf 107598678076771388835266596) (lf 125357748158536) (lf 96760244813832)) (node (lf 33538124898317) (lf 1859763) (lf 85769020981276) (lf 81368826724372)) (node (lf 117111747322053) (lf 3457325) (lf 900819985864540214) (lf 828759099599880230)) (node (lf 972894631594852500) (lf 3506559) (lf 138000520839180) (lf 972894631594852500))) (node (node (lf 15944730714125) (lf 57731273498665) (lf 15301640282) (lf 118753161953288)) (node (lf 7449600047) (lf 16577781943) (lf 1026915279751708712) (lf 855766396733440022)) (node (lf 48933166964745) (lf 3195211) (lf 1117002666804314170) (lf 104465953521726)) (node (lf 8120901717) (lf 100066027552796) (lf 12348989482) (lf 8120901717)))) (node (node (node (lf 581639) (lf 12765561280206010400794) (lf 100067101294636) (lf 16845881406)) (node (lf 55528357437477) (lf 7315497005) (lf 963880277192015896) (lf 104457765601292)) (node (lf 1515703) (lf 3187075) (lf 1117019159478976552) (lf 91262283989018)) (node (lf 1062970472298815684) (lf 3391851) (lf 1117002666804592712) (lf 1062970472298815684))) (node (node (lf 5435957257) (lf 193520221224992) (lf 12214681654) (lf 720657306387382280)) (node (lf 57727112224777) (lf 974947) (lf 1026906483658653724) (lf 12348375052)) (node (lf 12819308705) (lf 3293455) (lf 918828889097732140) (lf 747687700915863588)) (node (lf 5839167571) (lf 3219847) (lf 125351439925338) (lf 5839167571))) (node (node (lf 13745439023113) (lf 129757741613220) (lf 13690945612) (lf 101166881308680)) (node (lf 90673421238057828838834188) (lf 958565) (lf 918820091930968092) (lf 720657308937617428)) (node (lf 116561924391109) (lf 3522871) (lf 900819987072614454) (lf 12349390886)) (node (lf 65426780905495) (lf 11543085080) (lf 137998775828502) (lf 65426780905495))) (node (node (lf 121506840682645) (lf 66527500738633) (lf 136354743648356) (lf 114356189265928)) (node (lf 3959873587) (lf 1693419988264583256) (lf 109955995090984) (lf 82468338483222)) (node (lf 48933166948361) (lf 3424597) (lf 1117010363385823290) (lf 130854232637510)) (node (lf 8120901705) (lf 116558702215196) (lf 16844931114) (lf 8120901705)))) (node (node (node (lf 24740957921293) (lf 6241869901) (lf 11543461932) (lf 2056262)) (node (lf 56628540153895) (lf 15906676941) (lf 1026937269984591896) (lf 87963749056524)) (node (lf 34638576050203) (lf 3318163) (lf 819749697295401004) (lf 91264431472666)) (node (lf 129757137707204) (lf 3359091) (lf 112157300310092) (lf 129757137707204))) (node (node (lf 14295474325) (lf 6913040483) (lf 14227767354) (lf 2818785288)) (node (lf 58827831894059) (lf 13651122103079349665842) (lf 7527046286976412385308) (lf 12348882956)) (node (lf 12752126112) (lf 3244315) (lf 9150548925446248644652) (lf 792723697592254500)) (node (lf 1744981) (lf 3441021) (lf 1117018059967381604) (lf 1744981))) (node (node (lf 50031738724379) (lf 61029808136231) (lf 136353133035596) (lf 118759604551688)) (node (lf 15839109284) (lf 8121147447) (lf 1026906483659063324) (lf 747678904822841364)) (node (lf 98531217785703672605851654) (lf 3522875) (lf 8486457137089800208438) (lf 118759604551722)) (node (lf 1777753) (lf 13690830872) (lf 12348989466) (lf 1777753))) (node (node (lf 2214846491) (lf 59930565173323) (lf 900805692213133336) (lf 81366679191564)) (node (lf 12349489316) (lf 136905708208312) (lf 125351036928040) (lf 747685501624123418)) (node (lf 58829174317131) (lf 3440987) (lf 1117018059967332410) (lf 14497022040)) (node (lf 119311441764553) (lf 136349911810076) (lf 138004682096682) (lf 119311441764553))))))
set_option maxRecDepth 524288 in
private def p11951 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x29600b8160802b0054052404d802601320e1c2d903850bd616a82f485f30b5417c41c185b20702125c2d70495093616b824c85930eb41bb4269875a0e42061c3bd0185002e1d2800a84230d841af41a986c20d420d3c361068506261c48386830b0e241c0410f87120de2079c389068103be1ce839881db0e741c940e7873a0e3a072c3c9072903861e28304818b0f0c18240c387760c12051c3b9060902861e0830481270efc182400b8636002a045c2e90f79000e00185ca80ff000c2e240678006170a031c0fd0eb901861ce834e80930124036806b0d090126352806f0db100de07e86e2806b1d4c08486f8806706c40cb402d80061722015c16b0be100a600a833880330cb4013400980061732003c0030b8d00161b283288007178c0018035000a000c019807e800b000c01785d3000a17ec08f84fd0006001400c8492800700b40018007000a04cc08380290012043c0248604801300ac30280090bd500b6016800300c218440d28612805b000c014c0370be9000e0018029000a04cc016810f00931834206402d8bd600a42fd80e1000604cc08380098022022a001c0050012000c0168610801317d4001c003018600440044003818600a400380e50092018415382590c22000c30c4061800a00b2024c2a704b217d400185fc805b047c22140298c0a001e00380a30c520aac19b4007809200b430f800700c204d4050802880c3001c008800901e2004415382ab0126096430a80630c5603ac0b885f0800f0124003802d810a018409c80c2800f180c30f8011000e0026004802d06660edc1b780050c5e17ec0338624800f185c2fd80070c49019e0a28066805300a42fd40c3810a185a051c1a30c3d028615586088093180c024409185aa0d5a03fc13502721792024c6170bd6012400282c9058209a430f862f04be030c2bd4065876e0dba025c02d0f8a012a031c1450c45018603f83170bce044c099404985920b043074037834a17da014c62f009203b40d48011011e180c12f860701450016002802f0ba90016014862f0c4a069c00286170bf60a1401b80498bd6180c1834037805218bc30186050162039c0308500800b00a431781a700220214077802d06660edc19e834d06de17ec142811f012203140028064805300a403182ab0c0a18b405c8404805318a401b80110bf6012401480850f8601fc30b85e9026604e408381130c0a17ac045c0b10115012615382590c4a001c30b81330092187c0d08011028a0282003c2a704b2068401b801101d600b41998335076e0e9419e834d06d2001c30f8011014305b40af408b81e60282024c1070c4a068401b801106d20dac1d2839b066a0cec01680e101d218142f58139022617a402485da806b00d401785ce80c7017c03181850bb6030c30b8133020e022c1a441858186185c3df860a8187047c2fd40938bda0aac2fc40918442047c1428211000e030c06281870b820c3c0948090801300242f980ed0c3502460498091052e0e7a033c28503110026075833e800f03ac08f80070012019c0c280c4800702e40b880110005022e02c808a8093016402443378c0218840d2862681cb0d2c07285f281470cdc05140f3868e03ca1d0c03f03a10afe1de83a1057d183e13382a68c0f02c43024603826a182a2ffc087076b03d409f434b81d60384301433f81de17fa19cc0390106047c084806500920ce419f4319801600b43078318865b0cb40164049807201220ddc21b0376085205dc35b01760d2c1d7435b85aa0ed21a2c3bd06b5022e00880330102022c02483390689177617a85d9860a0ea41de83ba86970e741a545d7857a1e7a17bc2d5037207d410e82f6876b0b6c17a437d877a0df21d5c3ad07550dd61de837486a70b8c18a433181ee04c4091406180c2178a18bc3b50bae01fc2ec40e7802a039c0168331062e0d4c079432b874a0caa1acc3c906b10ed604080830bb90e7e15f83050f4e0e7a196c331076a0cb2300c1a70352187218ec3350059000e0168331066a0c5c18e832906d2000c00e45f1805a057c19a85d1874a0da21a4c5e9026e182a183c7c10be218041a487c1060e17440658423050a181a300c7c10c010ce61d283388f8b0ce41d283348c1b172405c860c8f87020c2ed40038006057a3e0c10f014d0c1e18380dc86cb0ed41b2460f876e0cca1a4c60f022e04ca18fc31f06910e5e1de83968f7f04440274337869200b418f83368143023c050479d82360bf21abc2db0f39072e0a7822d03950c9619283568f7b080417f4323840a0bea17bc1c306f20bdc19183b0878f089c0448236864f0e9c19383c70f770b6c18a42eb85d6046608c82fc8f7303e40804385846e0b640db838506aa070a3dbc2e506291ed60de822f0f6700fc0e647b186ea0ef41c147af85aa0bda1d1c23106f70a6c186437787460afa1aac3ad06ed0c861e4837a821b0c841aa810c8f530b243d447ad846a0eac1d68384871b094418581ca868f0d1c1da835286e30e6c19d41af860a0e341d683be8003000c000816b02ba06bc1b283b506e11eae16f81fb05ed1ea6118830c843f087c0c1828f04260c141bd87a787920ee23d2c2d505ea09341d4838b877a0e2a3d1c0d50f430c141a7839d0781085e10f8183042d1e7e10d82148f3b0bd4189c3130f370e9c3ccc3c9078d1e5e16a82df05ed) (ReplayFast.packedGroup 6 0x108c0dc8217038204741bc413f85160c34118810981be106a079c0790076038e06c841e81bf0a3c21140d385aa030c1d487ab07ad026615080988197008404ec419010303d41d64021823601640278021084e029c202808100e602bc1d4809d087d02be11780ad807e01f204ec375080a0b7c039822303de0ec40c483db088606e417b81c1007601e403e8087026e08c411d843d031a06541bc868b02121ad2040c055080a0b541f88129044e1764039c2df0f2e0bd40ef81e703de09cc220843f088e06f417681da80ab0a442244023804a1172010c11b00b2013c06f802100e601541f5802306ba0104116840d0812017c012869280470fac09d81370102008a02ac05501fa02341ae83ef07fa0e7407b821905aa0d6202ac055014e1cdc04e873f01661d1204ec711014e04d409d82ac80ab029c1dd80550c9202dc3a64055815e015431c8633026a04ec3298645021201b41f7408180be1032039c021009e046c02c80df014e02f404081350276086409282d5086e0ff41c2809d00760104116845d052e009407081a700e502761d983808103013c08d805901be023409f4021809e046c02c80810041008e05386ed0e2e1c94394863f0212008a040c0df0119015605780ad0c9d008e05884028043013c08d805901be049416a800900aa034c01080fd06ba0f4c1f787ab01ee0ea41a28131024100861c4805501a6029c186829b05320e1406580f30e7e09543a186a90e6e1cd437880e307de0f441f583f502fe06040108023010200e404e83188713015406980a7026a0c3414c829b019603cc156c38904aa0fba079c09707d60f542048089004a1a7a065c0a708660fec065835c81a702f41c2405580aa02f4063830d05360a6422e83fd0826026c079847480ab029c34986ed0e2e1cac02a871101a61c9409a82ad061a1ca414d872d0212063c21540558e0203f41ae86c900aa0f4a09fc133027d0d761cf835d00da01bc369435d873e19fc035869e84ab1aa4036873481e7009404b868e819703f414d803b019604d414c845908de095423a40cb853604fc09580f3017a0ff4209845d070a00940658691015e18c2079c0f7024a04841ae80f305320fec23781250442017c03983a501950e161c283fc81bf04941e683c30462007403e80df027604dc01d803f00120c34145829f0572029c205842d08ca025c1df42b984460ae21e6c12505aa0a5c11283cd045e0f140f783ab81260eac19d43cd844a0a5c092807d007600fc1e4c3c505730b540f780c50126043c15c43c585aa0f8421685d90f550f0e09282d507be10ac3d583ab0782024c10c822300fa00fc22a43c1852211721dfc0cb0712047c39c864701621d1a1c4c7410de2042439b40dd83e203660dc81c280b3013c225805901b20ffc02f847281b310e406c80a701be0c2c1c4842501ba04ec1dec0fd00f10e26239823108be03f403c813708fa095605e8183077a1d9206cc0d9084a0e241858219045e08c4234845f08e60b640dc83bf078200ec1f481f10206070416781470296095423b43c18372070c0f883e8877f0a5c0928350877b1bdc084874a87130364212812500fa00ec1f48009007e0c34234828b05b2088c0f8838908e50ee612080bd03060a221d2c0d30e49032e347871101961c4a02cc3a507fe10e40538059084a03641ca80df81fa01f206cc0d901be04ec1dbc30b00f5016620a83bd076e0ee402c43b781fa01f4118847d08be11cc05e81830e55016602c80fd00f204dc23e80bd0e510e961db83a5077e03f423e80bd0e5204dc1cf43bf874a0edc0538059882a0fa41de868f0e2a1ba4388863d019604d409b80590e050ef623e80bd077718fc0578716876f10e42128131076d0ee638781090dd10ece1d981090d861b9c0388688876f0fa41d6813502761bbc38380590c810ece37f86c700e21a421d6c29d01b90e96098843884970284073824a873f1a4c38080710d9100160d280048133026406f439d82620fba1cdc219072a0fb41ccc35907f90e5618580f501b90d660928358870b017c2384381870a0e0436a806f0d41043608683cc870b0e143834325864a0eca1c9c291086d0e460f78466871f07bc21642ff85d20bfa164c2c907990e260dc833d867a024a1c3c35103810e1636580710d2d0e06035806d0d010dfe03786a686b30a4405e80a306b20482009c03900250de60c681950d810dde0de87b286df09040b0404b83120312009c01300950d5617782d2866704c43cb879b06290c0e181835506de04ac199436f860607841c24369836e07840e14355836e0d521b0c189079d0d560f0835303860d541e6435f81ea05021abc29d06190d4608780c4869f086c11b434d85320c321a5c1bd039d0d2605080ef05110d1e166815704a107360de81cc8687054c1c64341821e0ec43d7433f86fe0cf61aa81c286770b6c3d742b98756070c15c87ae81cb03940514339812a00fc081433784320c3219ac0f505690cb6196837e8667021c09e432d87561eba00ec23100f500160a2817102be001400e42a985520c32123c24705a50ca6117830c806b00d43b4431b81f203fa156c2ad06190c5e0a1815c861f06c415a4307835e0582182c151053e1ea4128424f818a062411a40018346000200ec0110039006e008801a82c30b5c127415f802e057a0aec01702b9)) (q (ReplayFast.packedGroup 6 0x2cc3a780b50cad02ce05980b90c9507ce0fe81f303ea120a0fec52b03fa121215ec1ef0b0e07f4250414f83ce07ec25340338536053c0194215857a085213fc241051a09fa0e5c2db03950d060f381fb094907360ff81cc84ff09e413f4239852a0a342a64161828e058211bc23704710c4e18987ae867f07e42c443338f5a1eba198c331052e0a3c29e43318b360a44298432d848a0d520edc18303b50c9e0dc8214840707c40f6c49b03da128a0d6c1ad040616b40f28588862308bc14c8251059a0e82187c48b03d214fa17fc4ad03d216ca17cc1fb03ce07dc24b42d385a60a3c148853885a7153414b85a883271de43b981930d790afe113822509b10ac6112821b0b3d0ab610d822709c50a8616a83aa85170bb41694287844e089426d41c3853a070a140c295018509c60dc827084ff025c3d2427185b20e1a130c1b1055d09560d582a3056108de1468236849b090c1528286847308e414a82930a6d08e62a382970b4508de148828f0a65035e3d080d6845307842da41af835e093210fc27d04e2144a10bc05f09a5076e16d81ef065a076a108c1db037207bc19f420383ce07dc2c241db837201ca0e5c3270f5d070e07a82b08383030c1d4835a8377090416d87a483430b5c0d041ad83da07bc0f0858a8353079c24e41a1851a09041a4417d85ca0cca0a5c28d029505560d5817c827f05c409f414982aa05220cfc29b061d060610d8238811f0a341b74015811e00520bfc77b0f0a0a143b1414b82960dba035c06b06fe1c320bec16d02e900e601c8083063105ee14987a482f308740dc81c08097012c11d416982d21e32035c07100d61a720bbc7830ef20a143b0417582ee05d40bc8790827f05ac09f41778f0e05ec3c540d38532034a0b7c077011905260a4878902fa1e2a0a4c177029105560b4817102de1e3a06cc21d01b105260bc8792827f059c333413784820a34126412f825e1c2403786a2825f01c40358698825b0b6c188410f85320942079c24504cd0136041803900990056074801481bb06f417882d281a7091412840cf85e20762039c21b042501561528260806b0204009c0210026034c22582d5084e106402a804f014e101403980dd0752030c09483f1019e09f413c843b088a04cc1828035087a11240c18442819f1d8c06786be81bb086c22140d38026008417e82e7088e112415382a50f05034617482fc815b0a3c1dc401d85ce0bf2009c013004204cc098876c8027004c0108439003a10c203ec2d10201007600e83ef015e01f2045c04b046d01f600e83ef0436105c1c98125085a0b64045842f015a01f401d835106d102b621681b905b208c4215821f086d022e21682ff07b2080c214808b046210ac0d98157035a05243b8408b85b2086c1c9812500fa00ec00fc35101b90076034805f003a022c21683d9011a0104044803d0d89007610d84170726049421781bb030a17840624013815a0084009801f003a049416a80af07f20f4c10d87ab0752030c02cc29107f90076010801f00b20074065c2230436118a00ec125003a03440f780ca81a30f1414884668197021c09282d501a6062411d81ab0f2e0ea4061828b052e0f04118819c803b049403c801d00760f0c14b83c880b3008400f83f7044607bc069810f03120164065808701ee0b5409e812b0731032e0f78223047606ac1fc81b90382051c0cc80cb07e901661fb822303de034c0c4810f01ee0b5418583f704460fe411981b90382051c0cd81ab0476021c09e812b0735008e14b83c0803f049416a839307de02bc1c7842d04460314087818907b2088c0118087003e01e2011c2230476008c118842b086206e406581c08047088c03e801f8076037421840138042004c218805f00d201641ec4013809e008405680d105aa089c0928013052a030c1d487ab01c2084407b81310246017c1f1401385be089c09282d501e60314061818907521eac3d781f703ce008c07b8227017a0d6439386f50d6e1d74097812d003e01b400981a10471008e0ef8069072211ac22981bd070a072c011869481e70a2c14b8291078203cc233811d845a05540cf40f388de037e02f873081a3089c056812505aa00840f780d101be0b7c3d783a901860a4414a847481bf0e4c15c803d07b103460f7822700d2049416a80df01e61e5c1d480c305220e1439380d10d2903ce09282d5072610dc07080bd03521d8c13e8273085210d414c824504a6094404a815101ae009421540e381860ea417c40df844e07bc09282d501be030c1d487970805037e148841281a7049416a83b1018a1e5c1c940ad8042105c056841d01a60fb4114812701ee0b7c16a81ef0f5e0ea40618137057e108c13f82810eb9034e16f813703de088c3d783a907620dd40c480f303860704043803b047601f4118841b019706540c686ba815b008420f80ad045e032a056c41f015a032e1f6805f07da0f5c02cc08d01121c12010c0090236016401080cb0102105c08e83ed01be049c11380d305160c3206fc3ed024e0b7c16a821901c61074116841f0836017c06f80e104220cc2071c3ed01c607d41eb40e384320d041eb803d01c504de0dc841e823b105c16f82d5015e107411181ef0f5e0ea41d8837506fa06240798087026e08ec1eb817f023a04fc061417f844601f401d80dd083d0476118841b083e) (ReplayFast.packedGroup 6 0x13c0058037087e110c01c843c806f0004013807b0462026403c803f0076013c0058037083e106c20e80398306084201bc001004e01ec1188099004601e401f803b009e002c16a8125007200dc1ef801f08a900e615c8462806f02f40928001004e01ec11880990046013c00582d501ca009c0c1800100f608c404c802300f20edc144823d00c6094a010c02b00690006013804f000200840408043006e0fe41f883fb07ea0ff405e81250306068201bc05d00160b5401180a101de010c01c804508de111401b8474808b002c13c840d082602b420240438016108413c8400806f02f401840218002009c027800b05aa02640118021006e0fc41fa83fd07da02f40c1812501460d2419082bb00e500de01380370836108c1eb84190306017c044870a806f009c01b8043004a01141ed8449030602243524045804e017c05e868d01120f9a021c43d017a117201bc031087a0f7c02f80890e0100c601286b90d26060c02f844880430f8c1fc8457083e009402980890d3d00160d8802080030a6c0058037033a066411681470082012c0a88001008a015c0058391051a009c02782d500ba0284073808f012a040c07c8034800300dc0cc829b033a08b402581510082062c013800b05e601641f183f908c611bc044803d00b6012413c826b0db619f41048031008618dc0e98001000901660cc8163053606741168041055e051c0c58027009e002c179805900b60d7402482090086074c0d2814502ba0d9c03281870506017400582d5018604ec1c183c707c10176094812701390166151800b07ee05e41b987990259012e0208147004e002c1798139041a056c02d809907f20fc41f683f7024a016409d4037804e002c17981b1027200dc226827d04ee01742374037801606c409c829b004e0bcc02583dd07e610ec044805f0e1a083408e80368097002c0d881390356009c02782f305aa09f413b805d07f611141f2804b00be022423a870b05061c0202ec29b023a010410683eb00b701ac036404f8432089c03d821b07f10126024804f0e1601c434d405787a607d41fb404f80921b3a022c3e503ea119201cc00b08b209e420440378016113c13c84068047008c0844027806a095c040809b006a09c40b7829900ad00860a8819880330a6c130401582e205d2005c00b001b0bac01a400b8896020400a8415016a11f4006800b016e02e42128291017a049408b82710bde00fc23482230031003600880a7009e00843a986af0e361d443a486f3005e00340d28145018202fc01c401b817a112a005c44b082a11f400a80b7017202d400580a707fe089c093847d0036006414880810849006e08b847300be177a00cc47d0102033c212400b87fe005404180190036002c38b86ab0e6e01bc07e86de80371cf435a871f00de00da00cc6b30e3a1cec03780fd0dc1002e00a808302e2002c3568691023e04d4358400b828a069414280c1017a02fc008802f001a016c391871900ba0064013832f0ba20cac005815d003601140e980510dd501760c782ab0e41016e02d805d0631020e00887530d5e1c6c3a88749005e003402d805d034a051405f80c10631014e22180bd08e1005600a803501320bac23e844b084a02f408b8650808704bc164402b8136095a00ac035002a00ac175847a805700d4015826f05d61052015c2eb08ed0056173801505de04ca00ac01500860b9c095867100a60b340ee813302320964239847d08da07540eb86750c6a190c32a81a5028a0a14041820f0cf6099432680e90056055a029c26705ce1f0433040158caa18ec1738015009e044432e401585ce0964338805306da0c7c00a804e80a705140d28259014a074c02981110cc100560838113002a1932173c1b505cd00ae00b803100550b9e1738309822e00d2173c44b03a210e4098865883a3095c040809a836b0b9c3ce4161836a0aec0b081d085c70d941b140dd822a0374028410b82620b7c139810b064a0d6a085c09f0215074611781d085930b24341406d8d0e1b4403686dc85931b5c03686cc82bf05140d2815e8037003400d42bd81ee048a045c22701150ad601f87b885030b2418a4271822e1ee212fc1270185096e16a81270456070212bc1170635012e04481270095094612f825b0ee90436172810d0f6d05760d2814502b907ce171810d06a5066e11280c2821703dc085410f82a6043a019c22d006506660cd830b0331059e16b828082af08d41b083148293052433481670cf104ee10e8270827307dc0fd83dc819b0a5c1488572805300a403fc299045e015a014c2990052015e004830c805308c4014829901ea0ad2014c23100520a6415a4029819a083403f807704620864034813b0272015c3dc802880af07cc0f681ef02ae0c4a014c0a7009e197c39787550ebe1b943b586fb00ae00a20abc12505aa025407882bd0662033e05e87a2819b08c4184807f053208341de807901f603341a3832d0152055c12882c3022a033c028413d854e0aba066c07f077a04cc09e407f8532036c12b830d041a000c033807f03e60334003431383de0c4a12bc2990462055c12b40db81ea036a071c2d501c5059e0b3866e867f15540f7855a856b06cc15a431383ee159a0f9c1f303d9080e0f781fb092907f616d831283db080c19f81ec820b00fc08240b18cc61d9c05887588167))) (q (q (ReplayFast.packedGroup 6 0x25416d817b04820afc09980788207007404a82db02061e9409482410a6d040e16d84d9096609fc25f40e5844a039206dc0db064504060f381fb09510076059801c81ff04b412a810281d3022403a40398072035a06ec0e901b903ee04c801c81d30a4c14a84ea81c707a41e340dd89de0a5c28440d382161472068c4dd0aee02d42b0406f80de0c3a064c4bd0a160094279402d81c600b406b40bf813e15ea052c1fb0269023611485b080ef07ec0f3849080df07ec09c406b85ae0c1a027c1f10b6100fe104812e80730adc015402d85ba0b7c08e401b80361092015c2d7035d009e104877e802b03243a64003802a00b40138309056a00ac1758002805700b4013802b05d600a2015c309004e00b4138802b00ee0d5a016c0270612005401682cb020200fc0688003841a000a016c02d072a0d5a016c0270612005401680d1005100b61848015005a056c0688038805b009c1848104804f0c240168309002a0344013404181d201bc2684027804e0c2400a804f0612009c02080fb0219013e08c81008083005408c80fe804f01ac00a804f01ea023412b8271008203e404d8299004e06cc09e408d809e03d4009404f86120232001c7b5009e000a01cc20d009e00e2028c24500a10056184801480fb04a403c40158102005400ec257002500560a18015041602fc001806b010200740ac834d039209c4009401d8286005410580bf0006020403e80d301350056180801d02860bf416082c700d604040e381c50366005415382b2802b005417e82c100d60aa40bb81930b0501f603e80a501f600d4028838d058a02a406e40bf828202fa052c043014a05140a08148828b02fc3ca414185f2050203ec07d039d050e1848207008606b4000878080e30b1c0864039829201c200ac015007105060fc81e5095504fe3bb875b04ba1e12041c1b70606020a09cc1e7090d04d60f38480804f09140134119858e083408c4055813e0152082c09b0209039610d84d6814b0294072406385aa018a051c21b014504ce0998129024a133a099c527024e130a097c05d0f0104ae10d822709bd048e000807880e701cc258812909d1047e117811e814f029c079407b83fe01ea032c1b100c9048614885a6823f00fc0e6411d83de157a08cc2d103b104561128227096504360208100811b02340a040f385da03ca084c297051e152a00ac015027e19940b9866c80e7049c09284ae80a30b0c167805100e503be07781ef0b550306149819a814b029406080a50212140a081c2db04360cca07ec117056903be0f581e3093d021e11282230b3101c6038855b0ade021c26a858f016b049c09887b700be02d41e5408780e2164c2ad856f0b1e021c2c4859704820a3401f80f705ae04c4172821b0f6e0d641e582810a5e0e2c14e832902c20b2c19c408781ee04c42c782d705ca06e414082410b2d01c6043810301de03f4086807103f61262038c13100e104360fd848e81fb021c08180fd01df0cec1d483b1068a062408c80ef0262049c0fe82bd0546017c08a8499044e022409040ef82320cec1d88189074e1e641d4856b01de043429185690f6e0d3c09585fe823305f42654071824e01c2086c12902cd040e08c8102810f0434043822f03be0ddc17c411983f61232043c10302fa021c081c5590a9e0cec1d3879907520b6c081812d023a0ccc151811f0a350436027810d02fa0462090c11d047614b408fc1ab03850466086808785be15ac043811f0256046208fc3b50a4613dc13f856c82330cec1d387990f6d021e19d83b10312021c1a78568821b15642a78555067e0cec11183a9021a04ac08e851b076a021c08c411d824a059a08cc33f06760ec40c4834f0aad043619f81ca808f011c0864115842e1632088c2d70495042613985908207086c2ab40fd89aa07ec23f40ef844e132a060c27904d6141205fc0c1017d03ae0a1814c80ef01dc1af40e9824a049c26240e581ca03a42de827b0b2903a613a826f0b250396283851504da145a01cc0390cee05a43c8403982aa00e433940db85860b14102834280c70b5c16c85b080bb018c02e40d785aa1772067c0cf097a09ac25c40cf84de09e427340c183a60be40f4849a817f0be425581f90b1502e605c85a5052e152205cc295052614e205bc2390a920a442df40b5868a0df42eb812280e3017c110807080ab0b8402a403982d600e202bc1a300ad02ce14e80da81630d0417f40ad843a0c9a052c277043d01b6062813b030a01b410940a3846a012e0d5804a813b0ba410082fa811f011c09880f703e5020e16c833c80f70bb40de81d880f30b540e0405584860152039c0a9022901c63dd83cb068a0df410a812280df04a4093852880db06340c8824e80d708b41bd4065853a0cd2031c1fb03d207c42d6405d80ba128c0f084aa80bb07bc0d4405b82520a5c012822b01ad016605e80f702620494090405782ca0c5a029c0eb0639013e0f681f70405012e1188196809302cc0584045852e030a021c11b060100e60b681650cd500de228800508b5009e0de828a803f07bc0f3846080170a7c08e4001806e11c40058001004e01ec01b823100f200fc01d804f05aa00e404c844908ce0f9c0118423024a007a01cc037001611d413c8412806f00dc01c80c7004100e601b8081008500de000802700f608c403c803f0076) (ReplayFast.packedGroup 6 0x1ed400e8005008208fc0198009006201ac04e81ff0f6a00740028041047e0b5c019800900620d2c01d80e10056069c13780cf007b00f4074401b8036014c023801a8017036c005402d8446020a00ec02d019600cc0014005800a0072023c0050119011600280d0801700140054043800a0fa201fc005007d0106002847a807b00140644039800a040a01bc005008100c600280b8805f0014169402d800a0a1a014c00508d9009e0028468804b001425e4023800a1312010c00509a1007e00284dc80330014264401588fa001601a80050032000c08b810f00220142002c0190042001417980a7003e00041048794800b00140388018800b008400c8001000a03ec04a80ab01320d6c1d387990046009400a82a50259005606582db0002009c0668553005a027c00a80ba804f000409280d7052e042c2ae40258002009428f810b0a4d00961ad83af01da009c01280d2804f015428c402586b60ea41cb8007030604ba011c0230a76152c01e85348047032c0008023005a04940568575007a15c2011c1090241008600c800105e600bc001401981020082002c019000a026403f8073000600cc03f8115000202640118078803300942074005804a032c0028027096e13fc286801903de0b6c3d783b103120ea41ba829b006100660f782db0f5e0e9c3cc80290542006406e402985b61ebc1d38799004a049400c84ee804f00a427d81ef06760ec40c483a906ea0014013803709f200f42804029800a009c04c8029024a13b401c84eb09e200f60ed8006807307bc19d83b103120ea41ba8037853e00c601b80068053026406580290046048a014c3050005009e04c80cb096212bc02484ba800b0094034800500e6049c04c84fe800b032c012802709fe13ec001809903de0a842748297000a13e2013c02703de0cec1d4837d00be001a013c0cb004a143404c84ed0092143a012c08100ee00d41248003009a000429380250a7a03f401984c3046e096c29b4025806a09c401d82db009a001c17b8488803b0fa4003801d09ca0094018803d0aca16c400dc01b04ad00760018025023e020400e40258afe00942b281170052139407e8085004d00a606f8006804b15fc07b81310b6a011c1f4401d8b620074272803d000d007600e804f0b62088c0318549053615fc05b8007024a012a00ec0b90b4a013c2d880630a92001c00e81250afd00760dc822300d9006e004809a803303d414e80ff000f0034040806f000e110c239800106b60ea404c82d5003200a4182801b0a860ac42cf81250089006e04c84730532107c05e80490bfa0cda003c57908e6006400385b68033000c00c811b0086081402b4019803a006400d85b909c60b5c15680390b420a4c06080a10706039c02c80250b5e02cc2dd4059803200e42d0801d0b720b5c28884e30a8a025c032805a80730064156801d0b720b5c2888003003600e42a28295012e0284030805900cb15f405e85ba80b30354078819e8073006400e85b900720a342dd403980320ab400e85b905ae138c00d80c3070600942d783e905ae02240f8808a804b002403e85b2803b02640018019001a138c0058545000a168401282330532019c1864019803203e40018059022e00cc086401980b2007403285790006006401c406580e2016607280590036048a02cc081004500e62b181310121006e02c812709fa00e42be82eb003606d405f8550807301640938039003a15e202cc03909be016400e84e280b312d4175801b036a131c04f84e08073026402c80390981016609281290999012600081250091001e003804d014a1674147800105b60bd41d48345024a016403c856301fa021a003c04d0006028c1828065017a001c1d1406580ca1502051c003009a028c1488005014b02042a040a380020b6c17a83a90006001416a84df0256097a026c03505b6000417a83a907160132046c00b00050216077808c80fb038c1f44037814605e2018c4e5016a15fa00dc11b036a00da005c099023a002c21283ff08e6117c00d803080ef031c037c2490041002601a800901f2026400182f1037a01ec123401f810a0004179801f00ee04040a780af01320294037829100f901de080801f015e0a34042800100f202940938076810b0bcc10d80b080e30014001405780e20bf2029c0db0005003e0b2800e807b00f406c404f83f6013a01fc03f0a41013609b809504ad01261488078807f04642b2403781561d5a017c117007e00460b1801101e600bc3ab8057002203cc153402f80021dec35f841108f201240bf82ab006e063c3be401183a6058c0548259014e041c00880010d7e198c3b1877b0eea1ccc017815f034a0dac2e88371009a1bf4089876f010a014a02bc251027d003e02b800f032a03aa06cc08901b10246000809081b307c406c412f851e0932059c14b012a02ca08ec1530621046604b84f4802f09bc11f82628023004400b865a8037006c23e40d9869e1ec406c404b8276093c0a3804a8147051c051406b828e01aa060c2d70181041604d831a8207122c04484c481cb089c07240eb85c603aa056c581024a152a02fc05f01590076000801c80cb0194001401d80060d6c1d38799003a04b400cc2a3003100e60938524803b02040008105003a025412482370232040c01c4119803a02540dd82be820b0004040801d0526)) (q (ReplayFast.packedGroup 3 0x74404080030012001c01b800b006600c400282d7008600040074007815e0022000c01d00120004062818901c60114003400f80120004007400986120204009801104e200ec004802700ba00b4014401181020044082803480230044001400f8032007c047802080130024040802e801301c4002828d00290006001800b00f6027400481ff0f6a00dc04e81ff0f6a00740028041047e0b5c01980090062006c015803f01c2024c06281a704d2062400780010221003e04e81ff0f6a00741708009006606fc0e981470696010c003803b004a025c04f80230072005c0c0800f00e9009600e803d004900ae04e804303fe) (ReplayFast.packedGroup 0 0x3400480030016))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11951 : (runProg 5 (evenMask 217) (s11951,get4 s11951 0) p11951).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z494 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 27] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h47 h48 h63 h64 h69 h76 h84 h90 h93 h94 h96 h99 h109 h112 h116 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u32 := (R u96 Z1606 96)
  have u111 := (R (R (R (R (R Z2451 u79 79) u103 103) u109 109) u112 112) u127 127)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u120 (R u96 Z3305 96) 120) 126)
  have u68 := (R (R (R (R (R Z188 u66 66) u67 67) u72 72) u76 76) u84 84)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s11951 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2271,(R (R u69 Z4124 69) u84 84),(R Z6496 u28 28)⟩,⟨(R u7 Z710 7),Z2726,(R Z4742 u76 76),(R Z6892 u70 70)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z5111 u84 84) u93 93) u117 117),(R (R Z7295 u77 77) u85 85)⟩,⟨Z1877,Z3739,(R (R Z5577 u93 93) u117 117),(R (R Z7764 u28 28) u116 116)⟩⟩,⟨⟨Z263,(R u62 Z2358 62),(R u69 Z4232 69),(R Z6652 u99 99)⟩,⟨Z938,(R u126 Z2816 126),(R (R Z4864 u76 76) u117 117),(R Z6937 u70 70)⟩,⟨(R Z1469 u61 61),Z3333,Z5220,(R Z7327 u77 77)⟩,⟨(R u7 Z1981 7),Z3835,(R Z5730 u109 109),(R u7 Z1981 7)⟩⟩,⟨⟨(R (R (R Z488 u66 66) u73 73) u76 76),(R u57 Z2512 57),(R (R u69 Z4388 69) u93 93),(R (R Z6770 u68 68) u77 77)⟩,⟨Z1041,(R u121 Z2954 121),(R Z4929 u109 109),(R (R Z7003 u70 70) u101 101)⟩,⟨(R (R u96 (R Z1658 u94 94) 96) u128 128),Z3456,(R Z5286 u109 109),(R Z7503 u85 85)⟩,⟨Z2157,Z3877,(R (R Z5942 u47 47) u111 111),Z2157⟩⟩,⟨⟨Z615,Z2635,(R u69 Z4556 69),(R (R (R (R Z6845 u28 28) u47 47) u68 68) u111 111)⟩,⟨(R u7 Z1132 7),(R u63 (R u57 Z3029 57) 63),(R Z5031 u109 109),(R Z7100 u99 99)⟩,⟨Z1791,Z3620,Z5479,(R (R (R (R Z7649 u28 28) u47 47) u85 85) u111 111)⟩,⟨(R u48 Z2243 48),(R (R u69 Z4012 69) u76 76),(R (R (R Z6281 u47 47) u77 77) u111 111),(R u48 Z2243 48)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R (R Z2291 u76 76) u112 112),(R (R u69 Z4148 69) u84 84),(R Z6552 u28 28)⟩,⟨(R u48 Z771 48),(R Z2744 u61 61),(R (R Z4780 u76 76) u117 117),(R (R Z6901 u70 70) u77 77)⟩,⟨Z1358,(R u126 Z3198 126),(R Z5142 u84 84),(R (R Z7300 u77 77) u99 99)⟩,⟨(R Z1897 u5 5),Z3763,Z5670,(R Z7799 u99 99)⟩⟩,⟨⟨(R u7 Z314 7),(R u62 Z2367 62),(R u69 Z4324 69),(R (R Z6680 u47 47) u111 111)⟩,⟨(R (R (R (R Z966 u67 67) u81 81) u84 84) u87 87),(R u120 Z2908 120),(R (R Z4872 u76 76) u117 117),(R (R Z6947 u70 70) u85 85)⟩,⟨(R u62 Z1520 62),Z3351,(R Z5233 u93 93),(R (R Z7334 u77 77) u85 85)⟩,⟨(R u7 Z1996 7),Z3859,(R Z5748 u117 117),(R u7 Z1996 7)⟩⟩,⟨⟨Z514,Z2560,(R (R (R u69 Z4408 69) u93 93) u117 117),(R (R Z6806 u68 68) u85 85)⟩,⟨Z1078,(R u121 Z2958 121),Z4964,(R (R Z7056 u77 77) u85 85)⟩,⟨Z1723,Z3505,Z5301,(R (R Z7568 u28 28) u85 85)⟩,⟨Z2180,Z3881,(R (R Z5992 u28 28) u68 68),Z2180⟩⟩,⟨⟨Z652,(R Z2665 u99 99),(R u69 Z4584 69),(R Z6859 u68 68)⟩,⟨(R u7 Z1141 7),(R u121 Z3047 121),(R (R Z5059 u84 84) u93 93),(R Z7174 u77 77)⟩,⟨Z1822,Z3645,(R (R Z5524 u93 93) u109 109),(R (R Z7735 u28 28) u101 101)⟩,⟨(R u48 Z2249 48),(R (R u69 Z4044 69) u76 76),(R (R Z6340 u47 47) u111 111),(R u48 Z2249 48)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2313,(R (R u69 Z4172 69) u84 84),(R Z6576 u99 99)⟩,⟨(R u1 Z828 1),(R u62 Z2781 62),(R (R Z4817 u76 76) u93 93),(R (R Z6919 u70 70) u77 77)⟩,⟨Z1373,(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R Z5170 u84 84) u109 109),(R (R Z7308 u77 77) u85 85)⟩,⟨Z1930,Z3787,Z5693,(R (R Z7825 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z338 7),(R u126 Z2394 126),(R (R u69 Z4340 69) u109 109),(R (R (R Z6715 u68 68) u70 70) u77 77)⟩,⟨Z976,(R (R u120 Z2928 120) u128 128),(R (R Z4907 u84 84) u93 93),(R Z6962 u70 70)⟩,⟨(R u63 Z1566 63),Z3382,Z5258,(R (R (R (R Z7359 u28 28) u47 47) u77 77) u111 111)⟩,⟨(R u120 Z2068 120),Z3863,Z5777,(R u120 Z2068 120)⟩⟩,⟨⟨(R (R (R (R Z541 u67 67) u73 73) u76 76) u79 79),(R (R Z2607 u116 116) u122 122),(R u69 Z4496 69),(R (R (R Z6819 u28 28) u68 68) u85 85)⟩,⟨Z1086,(R u121 Z2963 121),(R Z4977 u93 93),(R Z7064 u77 77)⟩,⟨Z1750,Z3534,(R (R Z5423 u93 93) u109 109),(R (R Z7590 u28 28) u99 99)⟩,⟨(R Z2187 u122 122),(R u69 Z3898 69),(R (R Z6064 u28 28) u70 70),(R Z2187 u122 122)⟩⟩,⟨⟨Z663,Z2674,(R (R (R u69 Z4636 69) u109 109) u117 117),(R (R (R (R Z6866 u47 47) u68 68) u99 99) u111 111)⟩,⟨Z1182,(R u121 Z3060 121),(R (R Z5069 u84 84) u117 117),(R Z7203 u85 85)⟩,⟨Z1828,Z3689,(R Z5537 u93 93),(R Z7743 u28 28)⟩,⟨(R u48 Z2255 48),(R (R u69 Z4068 69) u93 93),(R (R Z6456 u28 28) u85 85),(R u48 Z2255 48)⟩⟩⟩,⟨⟨⟨Z158,Z2348,(R (R u69 Z4200 69) u93 93),(R Z6596 u116 116)⟩,⟨(R u90 Z908 90),(R u126 (R u120 Z2809 120) 126),(R (R Z4841 u76 76) u109 109),(R (R (R Z6925 u70 70) u77 77) u99 99)⟩,⟨(R u96 Z1427 96),Z3319,(R Z5208 u93 93),(R Z7321 u77 77)⟩,⟨(R (R Z1972 u70 70) u101 101),Z3806,Z5711,(R (R Z1972 u70 70) u101 101)⟩⟩,⟨⟨(R u1 Z398 1),(R (R u48 (R Z2478 u47 47) 48) u64 64),(R u69 Z4364 69),(R (R Z6752 u68 68) u85 85)⟩,⟨Z989,(R u57 Z2940 57),(R Z4916 u84 84),(R (R (R Z6976 u70 70) u85 85) u101 101)⟩,⟨(R u96 Z1640 96),Z3425,Z5266,Z7492⟩,⟨(R u57 Z2089 57),Z3873,(R Z5826 u109 109),(R u57 Z2089 57)⟩⟩,⟨⟨Z551,Z2613,(R u69 Z4532 69),(R (R Z6839 u28 28) u68 68)⟩,⟨(R (R (R Z1123 u70 70) u85 85) u94 94),(R u62 (R u57 Z2971 57) 62),(R Z5008 u117 117),(R Z7076 u101 101)⟩,⟨(R (R Z1761 u66 66) u97 97),Z3589,Z5448,(R (R Z7595 u28 28) u116 116)⟩,⟨(R (R Z2236 u99 99) u111 111),(R (R u69 Z3992 69) u76 76),Z6176,(R (R Z2236 u99 99) u111 111)⟩⟩,⟨⟨(R (R (R Z699 u70 70) u77 77) u94 94),Z2681,(R (R u69 Z4696 69) u117 117),(R (R Z6879 u68 68) u116 116)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z3097 u28 28) u64 64),(R (R Z5104 u84 84) u93 93),(R (R Z7251 u28 28) u101 101)⟩,⟨Z1834,Z3713,(R (R Z5560 u93 93) u109 109),(R (R (R (R Z7756 u28 28) u47 47) u101 101) u111 111)⟩,⟨(R u48 Z2260 48),(R (R u69 Z4092 69) u109 109),(R Z6476 u85 85),(R u48 Z2260 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z2276,(R (R u69 Z4132 69) u84 84),Z6500⟩,⟨(R u7 Z716 7),Z2729,(R Z4772 u76 76),(R (R Z6894 u70 70) u99 99)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R u62 Z3193 62),(R Z5132 u84 84),(R Z7296 u77 77)⟩,⟨Z1879,Z3759,(R Z5659 u117 117),(R (R (R Z7767 u28 28) u47 47) u111 111)⟩⟩,⟨⟨Z266,(R u62 (R u48 Z2360 48) 62),(R (R u69 Z4240 69) u117 117),(R Z6656 u101 101)⟩,⟨Z940,Z2825,(R Z4866 u76 76),(R (R Z6939 u70 70) u99 99)⟩,⟨(R Z1470 u61 61),Z3337,(R Z5223 u93 93),(R Z7331 u77 77)⟩,⟨(R u7 Z1984 7),Z3837,(R Z5739 u117 117),(R u7 Z1984 7)⟩⟩,⟨⟨Z493,(R u57 Z2518 57),(R (R (R u69 Z4392 69) u93 93) u109 109),(R (R (R (R Z6776 u47 47) u68 68) u77 77) u111 111)⟩,⟨(R Z1047 u5 5),(R u121 Z2955 121),(R Z4933 u117 117),(R Z7037 u77 77)⟩,⟨(R u1 Z1663 1),Z3458,(R (R Z5288 u109 109) u117 117),(R (R Z7506 u85 85) u101 101)⟩,⟨Z2159,Z3878,(R (R Z5956 u68 68) u70 70),Z2159⟩⟩,⟨⟨Z618,Z2637,(R (R u69 Z4560 69) u109 109),(R (R (R Z6846 u28 28) u68 68) u116 116)⟩,⟨(R u7 Z1135 7),(R u63 (R u57 Z3030 57) 63),(R Z5034 u109 109),(R Z7101 u101 101)⟩,⟨Z1818,Z3632,(R Z5482 u109 109),(R (R (R Z7650 u28 28) u85 85) u116 116)⟩,⟨Z2245,(R (R (R u69 Z4020 69) u76 76) u109 109),(R (R (R Z6284 u47 47) u77 77) u111 111),Z2245⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),(R (R Z2293 u76 76) u112 112),(R (R u69 Z4152 69) u84 84),(R (R (R Z6560 u28 28) u47 47) u111 111)⟩,⟨(R Z779 u32 32),Z2772,(R Z4782 u76 76),(R (R Z6911 u70 70) u101 101)⟩,⟨(R Z1363 u28 28),(R u126 Z3207 126),(R Z5146 u84 84),(R (R Z7301 u77 77) u101 101)⟩,⟨Z1924,Z3776,Z5678,(R (R Z7801 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z316 7),(R u62 Z2368 62),(R u69 Z4328 69),(R Z6684 u116 116)⟩,⟨(R (R (R Z967 u67 67) u81 81) u84 84),(R u120 Z2914 120),(R Z4874 u76 76),(R (R Z6959 u70 70) u85 85)⟩,⟨Z1553,Z3353,Z5248,(R (R (R Z7337 u77 77) u85 85) u101 101)⟩,⟨Z2030,Z3860,Z5755,Z2030⟩⟩,⟨⟨Z515,Z2581,(R (R u69 Z4416 69) u93 93),(R (R Z6808 u28 28) u68 68)⟩,⟨Z1079,(R u121 Z2960 121),(R Z4967 u93 93),(R Z7059 u77 77)⟩,⟨Z1729,Z3512,(R Z5303 u117 117),(R (R Z7572 u85 85) u101 101)⟩,⟨(R Z2183 u122 122),Z3882,(R Z6016 u68 68),(R Z2183 u122 122)⟩⟩,⟨⟨Z653,Z2668,(R (R u69 Z4608 69) u117 117),(R (R Z6861 u68 68) u116 116)⟩,⟨(R u7 Z1143 7),(R u121 Z3048 121),(R Z5062 u84 84),(R Z7175 u77 77)⟩,⟨Z1824,Z3647,(R Z5526 u93 93),(R Z7737 u28 28)⟩,⟨Z2252,(R (R u69 Z4052 69) u84 84),(R (R Z6440 u47 47) u111 111),Z2252⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z2316 u47 47) u61 61),(R (R (R u69 Z4176 69) u84 84) u117 117),(R Z6580 u101 101)⟩,⟨(R u1 Z830 1),(R u62 Z2789 62),(R (R (R Z4818 u76 76) u93 93) u109 109),(R (R (R Z6920 u70 70) u77 77) u85 85)⟩,⟨Z1384,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z5178 u84 84),(R Z7309 u77 77)⟩,⟨Z1931,Z3789,Z5696,(R (R Z7828 u99 99) u116 116)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z2396 u109 109) u112 112),(R u69 Z4348 69),(R (R (R Z6719 u68 68) u70 70) u85 85)⟩,⟨Z977,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z4910 u84 84),(R (R Z6964 u70 70) u99 99)⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),Z3384,Z5262,(R (R (R Z7360 u28 28) u77 77) u116 116)⟩,⟨(R (R (R Z2078 u72 72) u103 103) u112 112),Z3864,(R Z5794 u109 109),(R (R (R Z2078 u72 72) u103 103) u112 112)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),(R (R Z2608 u116 116) u122 122),(R (R u69 Z4500 69) u117 117),(R (R Z6820 u68 68) u85 85)⟩,⟨Z1088,(R (R u121 Z2964 121) u122 122),Z4996,(R Z7070 u85 85)⟩,⟨Z1752,Z3545,(R (R Z5427 u93 93) u117 117),(R (R Z7591 u28 28) u101 101)⟩,⟨Z2189,(R (R u69 Z3976 69) u76 76),(R Z6068 u70 70),Z2189⟩⟩,⟨⟨Z677,Z2675,(R (R u69 Z4644 69) u109 109),(R (R (R Z6867 u68 68) u99 99) u116 116)⟩,⟨(R (R Z1207 u32 32) u56 56),Z3071,(R Z5071 u84 84),(R Z7217 u28 28)⟩,⟨Z1830,Z3707,(R (R Z5538 u93 93) u117 117),(R (R (R Z7745 u28 28) u47 47) u111 111)⟩,⟨Z2256,(R u69 Z4076 69),(R Z6460 u85 85),Z2256⟩⟩⟩,⟨⟨⟨Z163,(R u62 (R u48 Z2351 48) 62),(R u69 Z4212 69),Z6600⟩,⟨(R (R (R Z913 u66 66) u81 81) u84 84),(R u126 (R u120 Z2812 120) 126),(R Z4847 u76 76),(R (R (R Z6926 u70 70) u77 77) u101 101)⟩,⟨(R u96 (R u90 Z1433 90) 96),Z3321,Z5210,(R (R Z7322 u28 28) u77 77)⟩,⟨(R (R Z1973 u70 70) u101 101),Z3823,(R Z5713 u117 117),(R (R Z1973 u70 70) u101 101)⟩⟩,⟨⟨Z440,(R (R u48 Z2480 48) u64 64),(R (R u69 Z4376 69) u93 93),(R (R (R Z6761 u47 47) u68 68) u111 111)⟩,⟨(R Z992 u28 28),(R u57 Z2945 57),(R (R Z4917 u84 84) u117 117),(R (R (R Z6995 u28 28) u70 70) u101 101)⟩,⟨(R u96 Z1649 96),Z3427,Z5272,(R Z7494 u99 99)⟩,⟨(R u57 Z2095 57),Z3874,(R (R Z5833 u109 109) u117 117),(R u57 Z2095 57)⟩⟩,⟨⟨Z602,Z2620,(R u69 Z4536 69),(R (R (R Z6841 u28 28) u68 68) u99 99)⟩,⟨(R (R Z1124 u85 85) u94 94),(R u63 (R u57 Z3019 57) 63),Z5010,Z7077⟩,⟨(R (R Z1762 u66 66) u97 97),Z3591,Z5452,(R Z7596 u28 28)⟩,⟨(R Z2239 u99 99),(R (R (R u69 Z3996 69) u76 76) u93 93),(R (R Z6224 u47 47) u111 111),(R Z2239 u99 99)⟩⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u94 94),Z2682,(R u69 Z4704 69),(R (R (R Z6882 u47 47) u68 68) u111 111)⟩,⟨(R u90 Z1322 90),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z5105 u84 84) u93 93),(R Z7253 u28 28)⟩,⟨Z1837,Z3733,(R (R Z5561 u93 93) u109 109),(R (R (R Z7757 u28 28) u101 101) u116 116)⟩,⟨(R u48 Z2261 48),(R u69 Z4100 69),(R (R (R Z6484 u47 47) u85 85) u111 111),(R u48 Z2261 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2282,(R (R (R u69 Z4136 69) u84 84) u93 93),(R (R Z6524 u47 47) u111 111)⟩,⟨(R u7 Z719 7),Z2735,(R Z4774 u76 76),(R (R Z6895 u70 70) u101 101)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z5133 u84 84),(R (R Z7297 u28 28) u77 77)⟩,⟨Z1888,Z3760,Z5663,(R (R Z7768 u28 28) u116 116)⟩⟩,⟨⟨Z267,(R u62 (R u48 Z2362 48) 62),(R u69 Z4248 69),(R (R (R Z6664 u47 47) u101 101) u111 111)⟩,⟨Z943,(R u63 Z2836 63),(R (R Z4868 u76 76) u109 109),(R (R Z6940 u70 70) u101 101)⟩,⟨(R u62 Z1509 62),Z3339,(R (R Z5227 u93 93) u109 109),(R (R Z7332 u77 77) u85 85)⟩,⟨(R u7 Z1990 7),Z3854,Z5741,(R u7 Z1990 7)⟩⟩,⟨⟨Z494,(R u121 Z2535 121),(R (R u69 Z4400 69) u93 93),(R (R Z6781 u68 68) u85 85)⟩,⟨(R Z1049 u5 5),(R u121 Z2956 121),Z4935,(R Z7053 u77 77)⟩,⟨(R u1 Z1672 1),Z3471,(R Z5290 u109 109),(R (R Z7510 u85 85) u116 116)⟩,⟨Z2175,Z3879,(R Z5976 u68 68),Z2175⟩⟩,⟨⟨(R Z620 u5 5),Z2652,(R u69 Z4568 69),(R (R Z6856 u68 68) u99 99)⟩,⟨(R u7 Z1137 7),(R u63 (R u57 Z3031 57) 63),Z5045,(R Z7133 u28 28)⟩,⟨Z1819,Z3642,Z5497,(R (R Z7654 u85 85) u101 101)⟩,⟨(R u48 Z2247 48),(R (R u69 Z4028 69) u76 76),(R Z6312 u28 28),(R u48 Z2247 48)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z2294 u76 76) u112 112),(R (R (R u69 Z4160 69) u84 84) u109 109),(R (R Z6564 u28 28) u116 116)⟩,⟨(R (R (R (R Z806 u72 72) u76 76) u79 79) u112 112),(R u62 Z2777 62),(R Z4801 u76 76),(R (R Z6917 u70 70) u77 77)⟩,⟨(R Z1364 u28 28),(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128),(R Z5151 u84 84),(R Z7303 u77 77)⟩,⟨Z1925,Z3778,(R Z5681 u109 109),(R Z7810 u116 116)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),(R u126 Z2391 126),(R u69 Z4332 69),(R (R (R Z6704 u47 47) u111 111) u116 116)⟩,⟨Z971,(R u120 Z2920 120),(R (R Z4881 u76 76) u109 109),(R Z6960 u70 70)⟩,⟨Z1564,Z3372,(R Z5250 u109 109),(R (R Z7338 u77 77) u85 85)⟩,⟨(R u48 Z2041 48),Z3861,Z5759,(R u48 Z2041 48)⟩⟩,⟨⟨Z519,Z2582,(R (R u69 Z4484 69) u109 109),(R (R (R Z6815 u47 47) u68 68) u111 111)⟩,⟨Z1082,(R u121 Z2961 121),(R (R Z4971 u93 93) u109 109),(R (R Z7061 u77 77) u99 99)⟩,⟨Z1734,Z3519,(R Z5308 u117 117),(R (R Z7576 u85 85) u116 116)⟩,⟨(R Z2185 u122 122),Z3883,(R (R (R Z6020 u47 47) u68 68) u111 111),(R Z2185 u122 122)⟩⟩,⟨⟨Z654,Z2669,(R u69 Z4616 69),(R (R Z6864 u68 68) u99 99)⟩,⟨(R u7 Z1145 7),(R u121 Z3058 121),(R Z5063 u84 84),(R (R Z7176 u77 77) u85 85)⟩,⟨Z1825,Z3649,(R (R Z5528 u93 93) u117 117),(R (R (R Z7738 u28 28) u47 47) u111 111)⟩,⟨(R u48 Z2253 48),(R u69 Z4056 69),(R Z6452 u85 85),(R u48 Z2253 48)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z2318 u47 47) u61 61),(R (R u69 Z4184 69) u84 84),Z6584⟩,⟨Z864,(R u62 Z2790 62),(R Z4839 u76 76),(R (R (R Z6922 u28 28) u70 70) u77 77)⟩,⟨Z1391,(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R Z5181 u84 84),(R Z7311 u77 77)⟩,⟨Z1937,Z3801,Z5700,(R (R (R Z7849 u47 47) u111 111) u116 116)⟩⟩,⟨⟨(R u7 Z340 7),(R (R u48 (R Z2475 u47 47) 48) u64 64),(R u69 Z4352 69),(R (R (R (R Z6728 u47 47) u68 68) u70 70) u111 111)⟩,⟨Z980,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R Z4913 u84 84) u109 109),(R (R Z6965 u70 70) u101 101)⟩,⟨(R u96 Z1637 96),Z3385,Z5263,(R Z7399 u85 85)⟩,⟨Z2083,Z3866,Z5805,Z2083⟩⟩,⟨⟨Z547,(R Z2611 u122 122),(R u69 Z4516 69),(R (R (R (R Z6826 u47 47) u68 68) u85 85) u111 111)⟩,⟨Z1098,(R u62 (R u57 Z2966 57) 62),Z5000,Z7073⟩,⟨Z1755,Z3575,Z5444,(R Z7593 u28 28)⟩,⟨Z2198,(R (R (R u69 Z3980 69) u76 76) u84 84),(R (R (R Z6092 u47 47) u70 70) u111 111),Z2198⟩⟩,⟨⟨Z678,Z2676,(R (R u69 Z4680 69) u117 117),(R (R (R (R Z6871 u47 47) u68 68) u101 101) u111 111)⟩,⟨(R u120 (R u96 Z1223 96) 120),(R (R Z3093 u28 28) u64 64),(R Z5100 u84 84),(R (R Z7228 u28 28) u85 85)⟩,⟨Z1831,Z3708,(R Z5546 u93 93),(R (R (R Z7752 u28 28) u99 99) u116 116)⟩,⟨Z2258,(R u69 Z4080 69),(R (R Z6468 u85 85) u99 99),Z2258⟩⟩⟩,⟨⟨⟨Z164,(R u62 Z2354 62),(R u69 Z4216 69),(R (R Z6632 u99 99) u101 101)⟩,⟨Z919,(R u126 (R u120 Z2813 120) 126),(R Z4859 u76 76),(R (R Z6928 u70 70) u77 77)⟩,⟨Z1450,Z3322,Z5211,(R (R Z7325 u77 77) u99 99)⟩,⟨(R (R Z1974 u70 70) u101 101),Z3830,(R Z5726 u109 109),(R (R Z1974 u70 70) u101 101)⟩⟩,⟨⟨Z453,Z2507,(R (R u69 Z4380 69) u93 93),(R (R Z6765 u68 68) u77 77)⟩,⟨Z1032,(R u57 Z2947 57),(R Z4919 u84 84),(R (R (R (R Z6998 u28 28) u47 47) u70 70) u111 111)⟩,⟨(R (R u96 (R Z1655 u94 94) 96) u128 128),Z3443,(R Z5273 u117 117),(R Z7495 u101 101)⟩,⟨(R u121 Z2112 121),Z3875,Z5855,(R u121 Z2112 121)⟩⟩,⟨⟨Z605,Z2623,(R (R u69 Z4540 69) u117 117),(R (R (R Z6842 u28 28) u68 68) u101 101)⟩,⟨(R (R (R Z1126 u70 70) u85 85) u94 94),(R u57 Z3020 57),Z5027,Z7078⟩,⟨Z1787,Z3595,(R Z5460 u117 117),(R (R (R Z7646 u28 28) u85 85) u101 101)⟩,⟨(R (R Z2241 u99 99) u111 111),(R (R u69 Z4004 69) u76 76),(R Z6236 u77 77),(R (R Z2241 u99 99) u111 111)⟩⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u94 94),Z2686,(R (R u69 Z4716 69) u117 117),(R Z6886 u70 70)⟩,⟨(R u90 Z1328 90),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z5107 u84 84) u93 93) u109 109),(R (R Z7255 u28 28) u116 116)⟩,⟨Z1838,Z3735,(R (R Z5564 u93 93) u109 109),(R (R Z7761 u28 28) u116 116)⟩,⟨Z2262,(R (R u69 Z4108 69) u117 117),(R (R Z6488 u85 85) u116 116),Z2262⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z2290 u76 76) u112 112),(R (R u69 Z4144 69) u84 84),(R (R Z6548 u28 28) u101 101)⟩,⟨Z758,(R Z2740 u61 61),(R Z4775 u76 76),(R Z6897 u70 70)⟩,⟨Z1341,(R u126 Z3197 126),(R Z5136 u84 84),(R Z7298 u77 77)⟩,⟨(R Z1894 u5 5),Z3762,(R Z5668 u117 117),(R Z7798 u99 99)⟩⟩,⟨⟨(R Z270 u5 5),(R u62 (R u48 Z2364 48) 62),(R (R u69 Z4316 69) u93 93),(R Z6672 u101 101)⟩,⟨(R (R (R (R Z964 u67 67) u81 81) u84 84) u87 87),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R Z4870 u76 76),(R Z6942 u70 70)⟩,⟨(R u62 Z1510 62),Z3341,(R (R Z5231 u93 93) u117 117),(R (R (R Z7333 u28 28) u77 77) u85 85)⟩,⟨(R u7 Z1993 7),Z3858,(R Z5743 u117 117),(R u7 Z1993 7)⟩⟩,⟨⟨Z503,(R (R (R Z2556 u81 81) u97 97) u117 117),(R (R u69 Z4404 69) u93 93),(R Z6797 u68 68)⟩,⟨Z1076,(R u121 Z2957 121),(R Z4958 u109 109),(R Z7055 u77 77)⟩,⟨Z1712,Z3498,(R Z5299 u117 117),Z7513⟩,⟨Z2177,Z3880,(R (R Z5984 u68 68) u85 85),Z2177⟩⟩,⟨⟨(R Z625 u5 5),(R (R Z2663 u99 99) u116 116),(R (R u69 Z4576 69) u117 117),(R Z6858 u68 68)⟩,⟨(R u7 Z1139 7),(R u121 Z3046 121),Z5049,(R Z7173 u77 77)⟩,⟨Z1821,Z3644,(R Z5522 u93 93),(R (R Z7695 u28 28) u116 116)⟩,⟨(R u48 Z2248 48),(R (R (R u69 Z4036 69) u76 76) u117 117),Z6316,(R u48 Z2248 48)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2304,(R (R u69 Z4168 69) u84 84),(R Z6568 u28 28)⟩,⟨(R u1 Z823 1),(R u62 Z2780 62),(R (R Z4814 u76 76) u93 93),(R (R Z6918 u70 70) u77 77)⟩,⟨Z1372,(R u63 Z3229 63),(R (R Z5153 u84 84) u117 117),(R Z7307 u77 77)⟩,⟨Z1928,Z3780,(R Z5685 u109 109),(R Z7813 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),(R u126 Z2393 126),(R u69 Z4336 69),(R (R Z6708 u47 47) u111 111)⟩,⟨Z973,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R Z4904 u84 84),(R (R Z6961 u28 28) u70 70)⟩,⟨Z1565,Z3375,Z5256,(R (R Z7358 u28 28) u77 77)⟩,⟨(R Z2053 u56 56),Z3862,(R Z5766 u109 109),(R Z2053 u56 56)⟩⟩,⟨⟨(R (R (R (R Z540 u67 67) u73 73) u76 76) u79 79),Z2585,(R u69 Z4492 69),(R (R Z6818 u68 68) u85 85)⟩,⟨Z1084,(R u121 Z2962 121),(R (R Z4975 u93 93) u117 117),(R (R Z7062 u77 77) u101 101)⟩,⟨Z1749,Z3531,(R Z5419 u93 93),(R Z7578 u28 28)⟩,⟨(R Z2186 u122 122),Z3885,(R Z6060 u70 70),(R Z2186 u122 122)⟩⟩,⟨⟨Z657,Z2670,(R (R u69 Z4628 69) u109 109),(R (R Z6865 u68 68) u99 99)⟩,⟨(R u7 Z1149 7),(R u121 Z3059 121),(R Z5067 u84 84),(R Z7179 u77 77)⟩,⟨Z1827,Z3663,(R Z5530 u93 93),(R (R Z7739 u28 28) u116 116)⟩,⟨(R u48 Z2254 48),(R u69 Z4064 69),(R (R Z6453 u28 28) u85 85),(R u48 Z2254 48)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2320 u61 61),(R u69 Z4196 69),(R (R Z6592 u47 47) u111 111)⟩,⟨Z877,(R u62 Z2792 62),(R Z4840 u76 76),(R (R Z6923 u70 70) u77 77)⟩,⟨(R u96 (R u90 Z1421 90) 96),Z3318,(R Z5185 u84 84),(R (R Z7320 u77 77) u85 85)⟩,⟨(R Z1971 u101 101),Z3803,(R Z5703 u117 117),(R Z1971 u101 101)⟩⟩,⟨⟨(R u7 Z341 7),(R (R u48 (R Z2477 u47 47) 48) u64 64),(R (R u69 Z4356 69) u117 117),(R Z6733 u68 68)⟩,⟨Z986,(R u57 Z2939 57),(R Z4915 u84 84),(R (R (R Z6972 u28 28) u70 70) u85 85)⟩,⟨(R u96 Z1638 96),Z3388,(R Z5264 u117 117),(R Z7489 u85 85)⟩,⟨(R u57 Z2086 57),Z3868,(R (R Z5824 u109 109) u117 117),(R u57 Z2086 57)⟩⟩,⟨⟨Z548,(R (R Z2612 u116 116) u122 122),(R (R u69 Z4524 69) u109 109),(R (R Z6829 u28 28) u68 68)⟩,⟨Z1101,(R u62 (R u57 Z2970 57) 62),(R Z5004 u109 109),(R Z7075 u99 99)⟩,⟨(R (R Z1760 u66 66) u97 97),Z3579,(R Z5446 u109 109),(R (R (R Z7594 u28 28) u47 47) u111 111)⟩,⟨Z2209,(R (R u69 Z3984 69) u76 76),(R Z6172 u77 77),Z2209⟩⟩,⟨⟨Z691,Z2680,(R u69 Z4688 69),(R (R Z6876 u68 68) u116 116)⟩,⟨(R u57 Z1248 57),(R (R Z3094 u28 28) u64 64),(R (R Z5103 u84 84) u93 93),(R (R Z7232 u85 85) u101 101)⟩,⟨Z1833,Z3710,(R Z5557 u93 93),(R (R Z7753 u28 28) u99 99)⟩,⟨(R u48 Z2259 48),(R u69 Z4084 69),(R (R Z6472 u85 85) u101 101),(R u48 Z2259 48)⟩⟩⟩,⟨⟨⟨Z261,(R u62 Z2356 62),(R (R u69 Z4224 69) u109 109),(R (R (R Z6644 u47 47) u99 99) u111 111)⟩,⟨Z926,(R u126 Z2815 126),(R Z4862 u76 76),(R (R Z6934 u70 70) u85 85)⟩,⟨Z1461,Z3326,(R Z5218 u117 117),(R (R Z7326 u77 77) u101 101)⟩,⟨(R (R Z1975 u70 70) u101 101),Z3833,(R (R Z5728 u109 109) u117 117),(R (R Z1975 u70 70) u101 101)⟩⟩,⟨⟨(R u90 Z485 90),(R u57 Z2509 57),(R (R u69 Z4384 69) u93 93),(R (R (R Z6767 u68 68) u77 77) u85 85)⟩,⟨Z1038,(R (R u57 Z2948 57) u61 61),Z4926,(R (R (R Z6999 u28 28) u70 70) u116 116)⟩,⟨(R (R u96 (R Z1656 u94 94) 96) u128 128),Z3445,Z5283,(R Z7501 u85 85)⟩,⟨Z2136,Z3876,(R Z5858 u117 117),Z2136⟩⟩,⟨⟨Z609,Z2632,(R u69 Z4548 69),(R (R Z6844 u28 28) u68 68)⟩,⟨(R (R (R Z1127 u70 70) u85 85) u94 94),(R u57 Z3022 57),(R Z5030 u109 109),(R Z7095 u85 85)⟩,⟨Z1788,Z3596,Z5468,(R (R Z7648 u28 28) u85 85)⟩,⟨Z2242,(R (R u69 Z4008 69) u76 76),(R (R Z6253 u28 28) u77 77),Z2242⟩⟩,⟨⟨(R u7 Z707 7),Z2725,(R Z4739 u76 76),(R (R Z6889 u70 70) u85 85)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R Z3120 u122 122) u128 128),(R (R Z5109 u84 84) u93 93),(R Z7294 u77 77)⟩,⟨Z1874,Z3737,(R Z5575 u93 93),(R (R (R Z7763 u28 28) u47 47) u111 111)⟩,⟨Z2270,(R u69 Z4116 69),(R Z6492 u85 85),Z2270⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11951 ok11951)
