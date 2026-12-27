import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s20911 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7896161321232462676012) (lf 155653) (lf 155653)) (node (lf 12819243183) (lf 1130511268676403222) (lf 12819243183) (lf 12819243183)) (lf 1004422578034032798) (lf 3490135)) (node (node (lf 95118293049477) (lf 131949449314358) (lf 95118293049477) (lf 95118293049477)) (node (lf 6644392003) (lf 7231790284410349322248) (lf 6644392003) (lf 6644392003)) (lf 13355938164705535475786) (lf 10469965835)) (node (node (lf 1237015) (lf 1026938369496236096) (lf 1237015) (lf 1237015)) (node (lf 5302214727) (lf 8781541974282720559126) (lf 5302214727) (lf 5302214727)) (lf 1859795) (lf 117658213859382)) (node (node (lf 12013887651) (lf 8412697199984778100822) (lf 12013887651) (lf 12013887651)) (lf 135804653068439) (lf 3244303) (lf 94566053412904))) (node (node (node (lf 1597579) (lf 94566053920812) (lf 1597579) (lf 1597579)) (node (lf 91882494582086001678942224) (lf 138000520839200) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 140752589668568) (lf 3506533)) (node (node (lf 1433735) (lf 7114129466) (lf 1433735) (lf 1433735)) (node (lf 125908377182403) (lf 855775197792616456) (lf 125908377182403) (lf 125908377182403)) (lf 16175177901) (lf 9060286522)) (node (node (lf 50031738707987) (lf 1080989262411497536) (lf 50031738707987) (lf 50031738707987)) (node (lf 925793) (lf 1071965570347876384) (lf 925793) (lf 925793)) (lf 7986798647) (lf 10469572672)) (node (node (lf 88858040197222780681601030) (lf 8855473103149164445786) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 66526426865737) (lf 3162407) (lf 963886874261880872))) (node (node (node (lf 11074117765) (lf 126450682822710) (lf 11074117765) (lf 11074117765)) (node (lf 1351829) (lf 138001461362730) (lf 1351829) (lf 1351829)) (lf 128108474425541) (lf 3408249)) (node (node (lf 11879456909) (lf 1080983764853276730) (lf 11879456909) (lf 11879456909)) (node (lf 1035941177349128326) (lf 1044943974328483848) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 62129856946225) (lf 1008923973335646294)) (node (node (lf 120956816408716) (lf 1080981565829988424) (lf 120956816408716) (lf 120956816408716)) (node (lf 14698569875) (lf 7305793449980110340134) (lf 14698569875) (lf 14698569875)) (lf 2105581) (lf 10469965896)) (node (node (lf 90068884478223274941366282) (lf 131949449314410) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 9224371956933029675210) (lf 3440955) (lf 8053932072))) (node (node (node (lf 9740205138888510980100) (lf 981902372551442486) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12819218590) (lf 122058542325854) (lf 12819218590) (lf 12819218590)) (lf 131407143297191) (lf 3383707)) (node (node (lf 151734014066692) (lf 117653516124224) (lf 151734014066692) (lf 151734014066692)) (node (lf 113263322349706) (lf 127556100718612) (lf 113263322349706) (lf 113263322349706)) (lf 958547) (lf 131951865233448)) (node (node (lf 999903581552459926) (lf 8412679184486756958292) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 990910679573102740) (lf 1071964476205285444) (lf 990910679573102740) (lf 990910679573102740)) (lf 3285391) (lf 119857237278810)) (node (node (lf 97318390292621) (lf 1130488178260787212) (lf 97318390292621) (lf 97318390292621)) (lf 1826911) (lf 3342663) (lf 94565114003500)))) (node (node (node (node (lf 548883) (lf 954857687056285740) (lf 548883) (lf 548883)) (node (lf 16040452267) (lf 138004279771158) (lf 16040452267) (lf 16040452267)) (lf 6510338137) (lf 3473755)) (node (node (lf 385035) (lf 123151745286202) (lf 385035) (lf 385035)) (node (lf 15235326147) (lf 6124994647185017716744) (lf 15235326147) (lf 15235326147)) (lf 1941613) (lf 7113867271)) (node (node (lf 14429708439) (lf 117655797940288) (lf 14429708439) (lf 14429708439)) (node (lf 7449731143) (lf 891802890870751264) (lf 7449731143) (lf 7449731143)) (lf 991349) (lf 10469851190)) (node (node (lf 55528088969221) (lf 1008923971389489238) (lf 55528088969221) (lf 55528088969221)) (lf 9076770979996205891734) (lf 3195157) (lf 8053506088))) (node (node (node (lf 7158066364012550996100) (lf 116553870164022) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131953275027628) (lf 792723702222815268) (lf 131953275027628) (lf 131953275027628)) (lf 7181475939) (lf 3391851)) (node (node (lf 1695919) (lf 1008922871206674490) (lf 1695919) (lf 1695919)) (node (lf 125357547602052) (lf 855780695350837256) (lf 125357547602052) (lf 125357547602052)) (lf 7584211047) (lf 9060286528)) (node (node (lf 87421711769747) (lf 8053932096) (lf 87421711769747) (lf 87421711769747)) (node (lf 6107603027) (lf 8781415881189735350308) (lf 6107603027) (lf 6107603027)) (lf 1693419988264583256) (lf 123155772080192)) (node (node (lf 126455045701766) (lf 1080983765390327898) (lf 126455045701766) (lf 126455045701766)) (lf 15101272279) (lf 3195179) (lf 1008923970718318632))) (node (node (node (lf 13221798021) (lf 117653516124214) (lf 13221798021) (lf 13221798021)) (node (lf 1396180759362289686) (lf 104465416757296) (lf 1396180759362289686) (lf 1396180759362289686)) (lf 1062977070778040516) (lf 3506553)) (node (node (lf 1812111379) (lf 123152416636986) (lf 1812111379) (lf 1812111379)) (node (lf 40136939708425) (lf 1044957168468213768) (lf 40136939708425) (lf 40136939708425)) (lf 141303419363561) (lf 1035951068658057312)) (node (node (lf 2214846491) (lf 119854821228616) (lf 2214846491) (lf 2214846491)) (node (lf 51133264076821) (lf 8191327237512327004198) (lf 51133264076821) (lf 51133264076821)) (lf 7986864223) (lf 1026937273742819412)) (node (node (lf 94569476931722) (lf 1130485978969063432) (lf 94569476931722) (lf 94569476931722)) (lf 6510321755) (lf 3350935) (lf 1008900880973873196))) (node (node (node (lf 106507) (lf 117655797940278) (lf 106507) (lf 106507)) (node (lf 12819218590) (lf 1130514570432561222) (lf 12819218590) (lf 12819218590)) (lf 9076843046387410583718) (lf 3506559)) (node (node (lf 14295408787) (lf 7114129472) (lf 14295408787) (lf 14295408787)) (node (lf 614469) (lf 8781541973183208931348) (lf 614469) (lf 614469)) (lf 974899) (lf 94568469495852)) (node (node (lf 1335331) (lf 8265123246295321624660) (lf 1335331) (lf 1335331)) (node (lf 65427317907527) (lf 127557845893208) (lf 65427317907527) (lf 65427317907527)) (lf 3449251) (lf 123155772162144)) (node (node (lf 1062946280693907596) (lf 1130496974353940492) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 6510338079) (lf 3391821) (lf 954857684640202796)))) (node (node (node (node (lf 1138821) (lf 981879284820557868) (lf 1138821) (lf 1138821)) (node (lf 1450033) (lf 1130496975293464602) (lf 1450033) (lf 1450033)) (lf 6510288929) (lf 3277151)) (node (node (lf 1187975) (lf 131948912050234) (lf 1187975) (lf 1187975)) (node (lf 1613893) (lf 7305586267904576503816) (lf 1613893) (lf 1613893)) (lf 7315742765) (lf 9329115176)) (node (node (lf 1237129) (lf 1080983764853276736) (lf 1237129) (lf 1237129)) (node (lf 16040714443) (lf 107764890763296) (lf 16040714443) (lf 16040714443)) (lf 991351) (lf 116558702215226)) (node (node (lf 15369281699) (lf 1026938370838528086) (lf 15369281699) (lf 15369281699)) (lf 53332287348821) (lf 3227927) (lf 8053538856))) (node (node (node (lf 2483101701) (lf 7114014774) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 1130525563267301412) (lf 1466419) (lf 1466419)) (lf 15369789603) (lf 3342703)) (node (node (lf 2214731789) (lf 116556286296122) (lf 2214731789) (lf 2214731789)) (node (lf 1630279) (lf 891817188951375880) (lf 1630279) (lf 1630279)) (lf 110620845065368920025317422) (lf 119855827861576)) (node (node (lf 981871590655615114) (lf 1008922871206674504) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 14430150867) (lf 7969885242734605287460) (lf 14430150867) (lf 14430150867)) (lf 2056411) (lf 10469965888)) (node (node (lf 26940786663433) (lf 123153356243040) (lf 26940786663433) (lf 26940786663433)) (lf 51133398278171) (lf 3457325) (lf 1080983764853276712))) (node (node (node (lf 319495) (lf 131948912115766) (lf 319495) (lf 319495)) (node (lf 1414163272303001642) (lf 909823889604427824) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 1892455) (lf 3375485)) (node (node (lf 5570256915) (lf 125352379449402) (lf 5570256915) (lf 5570256915)) (node (lf 4899512329) (lf 7305586274501646270484) (lf 4899512329) (lf 4899512329)) (lf 141303419314353) (lf 123153356161035)) (node (node (lf 6375596059) (lf 123153356161096) (lf 6375596059) (lf 6375596059)) (node (lf 119311307530437) (lf 972881984928546864) (lf 119311307530437) (lf 119311307530437)) (lf 25636487262) (lf 116558702510164)) (node (node (lf 26941055131661) (lf 1130500272620437512) (lf 26941055131661) (lf 26941055131661)) (lf 794717) (lf 3473729) (lf 94566053494828))) (node (node (node (lf 1155211) (lf 1026943867054456886) (lf 1155211) (lf 1155211)) (node (lf 175926223011872) (lf 1130525565817438282) (lf 175926223011872) (lf 175926223011872)) (lf 15638249700) (lf 10470121536)) (node (node (lf 1286293) (lf 981901273039798336) (lf 1286293) (lf 1286293)) (node (lf 5033730061) (lf 855780696290361366) (lf 5033730061) (lf 5033730061)) (lf 13651122103079349665842) (lf 1026915283510263852)) (node (node (lf 3422904355) (lf 8855446078252865290324) (lf 3422904355) (lf 3422904355)) (node (lf 103367511432038939215151126) (lf 8191327255104513048646) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3178761) (lf 1080989265364385892)) (node (node (lf 3288719403) (lf 138001461182484) (lf 3288719403) (lf 3288719403)) (lf 105784551419033653416149022) (lf 3342673) (lf 1035922479140831276)))) (node (node (node (node (lf 1204359) (lf 1026915280154820652) (lf 1204359) (lf 1204359)) (node (lf 62126769446957) (lf 1130514567479771162) (lf 62126769446957) (lf 62126769446957)) (lf 1153045214564942040) (lf 3375461)) (node (node (lf 1302667) (lf 119852807815226) (lf 1302667) (lf 1302667)) (node (lf 6778593349) (lf 891787497707929608) (lf 6778593349) (lf 6778593349)) (lf 893029) (lf 9060286518)) (node (node (lf 1777801) (lf 123152416636992) (lf 1777801) (lf 1777801)) (node (lf 1071978770998051014) (lf 15570812960) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 974951) (lf 126454307012666)) (node (node (lf 1368103) (lf 8855446081551400173658) (lf 1368103) (lf 1368103)) (lf 66526963769431) (lf 3178785) (lf 7114063912))) (node (node (node (lf 9463472261) (lf 117653516058678) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 1130512369261789222) (lf 1466531) (lf 1466531)) (lf 13134604257418382426180) (lf 3391859)) (node (node (lf 3288604689) (lf 1080981565829988410) (lf 3288604689) (lf 3288604689)) (node (lf 98531217821735768226848774) (lf 1071961174046523400) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 131957436235950) (lf 131950455947336)) (node (node (lf 121506572230797) (lf 116556286296136) (lf 121506572230797) (lf 121506572230797)) (node (lf 14698602707) (lf 7305703377987562766374) (lf 14698602707) (lf 14698602707)) (lf 1711431637323710524) (lf 123155772080200)) (node (node (lf 58827831877675) (lf 125352379498596) (lf 58827831877675) (lf 58827831877675)) (lf 12765561280206010400794) (lf 3424567) (lf 125352379449384))) (node (node (node (lf 1368199) (lf 1026937269984591926) (lf 1368199) (lf 1368199)) (node (lf 1414162721943142426) (lf 138001864179780) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 128108608643239) (lf 3473789)) (node (node (lf 10403111059) (lf 131948912394298) (lf 10403111059) (lf 10403111059)) (node (lf 6107553867) (lf 855780696156143636) (lf 6107553867) (lf 6107553867)) (lf 1153054011731804336) (lf 9329115242)) (node (node (lf 14966579355) (lf 126451891093576) (lf 14966579355) (lf 14966579355)) (node (lf 121510330671253) (lf 1044943977012838448) (lf 121510330671253) (lf 121510330671253)) (lf 3195139) (lf 117658214137942)) (node (node (lf 90673421238059478307651596) (lf 1130512367248523272) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 14832853149) (lf 3211591) (lf 981879282807029804))) (node (node (node (lf 1155085) (lf 1080989262411497526) (lf 1155085) (lf 1155085)) (node (lf 5570601027) (lf 138004683096174) (lf 5570601027) (lf 5570601027)) (lf 59930564976683) (lf 123155772399712)) (node (node (lf 1745045) (lf 1080980466318344256) (lf 1745045) (lf 1745045)) (node (lf 647243) (lf 127556100734998) (lf 647243) (lf 647243)) (lf 2023603) (lf 10469457974)) (node (node (lf 15235063971) (lf 1035944470581657684) (lf 15235063971) (lf 15235063971)) (node (lf 135804653084887) (lf 8191327257303536304202) (lf 135804653084887) (lf 135804653084887)) (lf 3195149) (lf 131951865233514)) (node (node (lf 7449468971) (lf 1130494776001740822) (lf 7449468971) (lf 7449468971)) (lf 1008928926708973774) (lf 3424597) (lf 954857684640268332))))) (node (node (node (node (node (lf 286725) (lf 8265096202707324796972) (lf 286725) (lf 286725)) (node (lf 16040468655) (lf 1130512368188047382) (lf 16040468655) (lf 16040468655)) (lf 1843297) (lf 3359067)) (node (node (lf 702640716170477700) (lf 4832362554) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 13356277955) (lf 7305577260705321746440) (lf 13356277955) (lf 13356277955)) (lf 13355938164705535475754) (lf 10470121592)) (node (node (lf 10256632915856606773254) (lf 1035945568885194816) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 6375989323) (lf 972881983452151834) (lf 6375989323) (lf 6375989323)) (lf 1859763) (lf 119857237147702)) (node (node (lf 15235113123) (lf 981902373625217110) (lf 15235113123) (lf 15235113123)) (lf 9076798002144061571270) (lf 3260687) (lf 125351036895272))) (node (node (node (lf 1335443) (lf 1080958476622889004) (lf 1335443) (lf 1335443)) (node (lf 132503030849709) (lf 16845881376) (lf 132503030849709) (lf 132503030849709)) (lf 140752589652184) (lf 3359079)) (node (node (lf 1695879) (lf 131948912115770) (lf 1695879) (lf 1695879)) (node (lf 125908377182341) (lf 7305658325498614562824) (lf 125908377182341) (lf 125908377182341)) (lf 15906676909) (lf 8053538827)) (node (node (lf 10404224882845061103626) (lf 125352379449408) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12396716473472877395984) (lf 855775199671664676) (lf 12396716473472877395984) (lf 12396716473472877395984)) (lf 7986667575) (lf 116558702215232)) (node (node (lf 88859811084653856798556166) (lf 1035947769116541018) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 66526963769417) (lf 3227943) (lf 1008922871206674472))) (node (node (node (lf 13221601413) (lf 7114063926) (lf 13221601413) (lf 13221601413)) (node (lf 11946721428) (lf 1130512369530224682) (lf 11946721428) (lf 11946721428)) (lf 128108474425509) (lf 3424633)) (node (node (lf 11879456905) (lf 119854821228602) (lf 11879456905) (lf 11879456905)) (node (lf 1035945575395639430) (lf 8781541966586139164680) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7584210993) (lf 117655797940235)) (node (node (lf 990878240020267148) (lf 117655797940296) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1744981) (lf 7969885243834116915238) (lf 1744981) (lf 1744981)) (lf 2105565) (lf 963886878959517780)) (node (node (lf 90068884532267569981440010) (lf 137997837049864) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 9224371956933029675162) (lf 3473723) (lf 131949449314344))) (node (node (node (lf 79791760605864921497911300) (lf 1008923970718318646) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1564846) (lf 138003609010270) (lf 1564846) (lf 1564846)) (lf 9076870068535266394310) (lf 3408255)) (node (node (lf 1243039678052057092) (lf 119852807815232) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 119860593516682) (lf 7305793440084505690132) (lf 119860593516682) (lf 119860593516682)) (lf 958515) (lf 10469965864)) (node (node (lf 53330676293649) (lf 963886875604074580) (lf 53330676293649) (lf 53330676293649)) (node (lf 1761367) (lf 972886383914582086) (lf 1761367) (lf 1761367)) (lf 3318163) (lf 119857237393498)) (node (node (lf 97318390243469) (lf 137998104789004) (lf 97318390243469) (lf 97318390243469)) (lf 53332690034775) (lf 3424585) (lf 1080958476085575724)))) (node (node (node (node (lf 548899) (lf 8265105209906579554348) (lf 548899) (lf 548899)) (node (lf 12819226791) (lf 1130534358420930582) (lf 12819226791) (lf 12819226791)) (lf 53332690018337) (lf 3490139)) (node (node (lf 385055) (lf 125351036977210) (lf 385055) (lf 385055)) (node (lf 13624729795) (lf 6493929528659879837704) (lf 13624729795) (lf 13624729795)) (lf 7584194667) (lf 7113867275)) (node (node (lf 963857191810515078) (lf 1008926169741606976) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 7449862223) (lf 891803990382395424) (lf 7449862223) (lf 7449862223)) (lf 958565) (lf 10469965878)) (node (node (lf 10773096719422698307588) (lf 8855446079352376918102) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 9076798002144061472918) (lf 3227925) (lf 4832313384))) (node (node (node (lf 1089541) (lf 119852807700534) (lf 1089541) (lf 1089541)) (node (lf 1080961229026328720) (lf 1130500274499485732) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 7181492323) (lf 3441003)) (node (node (lf 7600842271574581133446) (lf 1026937269984591930) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1026937276495052932) (lf 7305703361494888349704) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7584211023) (lf 4832362507)) (node (node (lf 120407194837147) (lf 131949449314368) (lf 120407194837147) (lf 120407194837147)) (node (lf 6107619411) (lf 7305703376888051138596) (lf 6107619411) (lf 6107619411)) (lf 206716307161204) (lf 125354795368512)) (node (node (lf 126455515504774) (lf 1026943867457142880) (lf 126455515504774) (lf 126455515504774)) (lf 15101272277) (lf 3244331) (lf 117655797940264))) (node (node (node (lf 1105927) (lf 123151745351734) (lf 1105927) (lf 1105927)) (node (lf 11437512780695877238806) (lf 138001461411888) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1062977070778040484) (lf 3539321)) (node (node (lf 3422724115) (lf 123153356161082) (lf 3422724115) (lf 3422724115)) (node (lf 5973286983) (lf 104463000141836) (lf 5973286983) (lf 5973286983)) (lf 132507192074417) (lf 1080987064931844192)) (node (node (lf 2214846487) (lf 1026943867054456904) (lf 2214846487) (lf 2214846487)) (node (lf 48933972254741) (lf 855780697632538666) (lf 48933972254741) (lf 48933972254741)) (lf 210014640652382) (lf 1035944472997576788)) (node (node (lf 95668988559498) (lf 1130488177992351752) (lf 95668988559498) (lf 95668988559498)) (lf 6241869909) (lf 3375425) (lf 1026915279751790636))) (node (node (node (lf 221195) (lf 1008926169741606966) (lf 221195) (lf 221195)) (node (lf 12819218590) (lf 1130525565549002822) (lf 12819218590) (lf 12819218590)) (lf 9076870068535266164902) (lf 3539327)) (node (node (lf 10537312403) (lf 131948912115776) (lf 10537312403) (lf 10537312403)) (node (lf 761931) (lf 855768601662275606) (lf 761931) (lf 761931)) (lf 811091) (lf 94568469561388)) (node (node (lf 2885984291) (lf 981901275053113428) (lf 2885984291) (lf 2885984291)) (node (lf 52232641372183) (lf 7969885260326791331908) (lf 52232641372183) (lf 52232641372183)) (lf 3482023) (lf 1080987066341130336)) (node (node (lf 1062944631225090188) (lf 792710508083281932) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6376087639) (lf 3178833) (lf 963864884029161516)))) (node (node (node (node (lf 1204357) (lf 8412724198492798189612) (lf 1204357) (lf 1204357)) (node (lf 35737416622121) (lf 138001461231642) (lf 35737416622121) (lf 35737416622121)) (lf 12986944728738600517664) (lf 3318163)) (node (node (lf 1302673) (lf 8053588026) (lf 1302673) (lf 1302673)) (node (lf 6778560579) (lf 7969669054559328321544) (lf 6778560579) (lf 6778560579)) (lf 7584194661) (lf 94567060275244)) (node (node (lf 1777815) (lf 119854821228608) (lf 1777815) (lf 1777815)) (node (lf 14966972615) (lf 108864402407456) (lf 14966972615) (lf 14966972615)) (lf 8121147495) (lf 117658213859386)) (node (node (lf 11611185285) (lf 117655798104150) (lf 11611185285) (lf 11611185285)) (lf 48934106603593) (lf 3277079) (lf 117653516058664))) (node (node (node (lf 2483134469) (lf 8053538870) (lf 2483134469) (lf 2483134469)) (node (lf 3959873587) (lf 1130496976098770982) (lf 3959873587) (lf 3959873587)) (lf 15504007363) (lf 3457393)) (node (node (lf 2214731785) (lf 1008923970718318650) (lf 2214731785) (lf 2214731785)) (node (lf 56630687899719) (lf 909831587460890632) (lf 56630687899719) (lf 56630687899719)) (lf 132507192058063) (lf 123154362794056)) (node (node (lf 981870491076804746) (lf 1026937269984591944) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14698586323) (lf 8191327236412815376420) (lf 14698586323) (lf 14698586323)) (lf 893021) (lf 116558702215240)) (node (node (lf 26940786647049) (lf 1080987063925211232) (lf 26940786647049) (lf 26940786647049)) (lf 52232909840411) (lf 3178801) (lf 119854821228584))) (node (node (node (lf 581639) (lf 8053653558) (lf 581639) (lf 581639)) (node (lf 1414163272303001626) (lf 1130514568956166192) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 61029808136231) (lf 3391869)) (node (node (lf 10403094675) (lf 126450951569466) (lf 10403094675) (lf 10403094675)) (node (lf 5973286921) (lf 891794094777696276) (lf 5973286921) (lf 5973286921)) (lf 1153054011731837160) (lf 125352379449355)) (node (node (lf 6375596055) (lf 125351439925320) (lf 6375596055) (lf 6375596055)) (node (lf 117112149942421) (lf 1071961176730878000) (lf 117112149942421) (lf 117112149942421)) (lf 17248952545) (lf 981902376980660310)) (node (node (lf 59926672416811) (lf 138001461084168) (lf 59926672416811) (lf 59926672416811)) (lf 761941) (lf 3522881) (lf 94562832302124))) (node (node (node (lf 1269899) (lf 123152416636982) (lf 1269899) (lf 1269899)) (node (lf 1441187618913386528) (lf 1130534361910591562) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 16108036326) (lf 116558702215175)) (node (node (lf 14295474325) (lf 1008922871206674496) (lf 14295474325) (lf 14295474325)) (node (lf 565261) (lf 7305703369191469744150) (lf 565261) (lf 565261)) (lf 2056439) (lf 94568469839916)) (node (node (lf 11208532131) (lf 1008922872817385556) (lf 11208532131) (lf 11208532131)) (node (lf 103367511405016791359471638) (lf 1044953874094030918) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3211529) (lf 125354795532388)) (node (node (lf 3288719399) (lf 1130488178931875862) (lf 3288719399) (lf 3288719399)) (lf 123710025195735) (lf 3342675) (lf 94565114052652)))) (node (node (node (node (lf 1335431) (lf 1026915281094344748) (lf 1335431) (lf 1335431)) (node (lf 35737416572945) (lf 1130534358689366042) (lf 35737416572945) (lf 35737416572945)) (lf 123709958095064) (lf 3391845)) (node (node (lf 1433739) (lf 123151745351738) (lf 1433739) (lf 1433739)) (node (lf 55531042054213) (lf 972852292208558088) (lf 55531042054213) (lf 55531042054213)) (lf 7315693613) (lf 4832280587)) (node (node (lf 118757323341960) (lf 1080987063388209216) (lf 118757323341960) (lf 118757323341960)) (node (lf 794703) (lf 891820483057057824) (lf 794703) (lf 794703)) (lf 974935) (lf 10469851194)) (node (node (lf 30239724216359) (lf 1008926171352268890) (lf 30239724216359) (lf 30239724216359)) (lf 66526426882121) (lf 3211553) (lf 131948912050216))) (node (node (node (lf 10000343173) (lf 119852807749686) (lf 10000343173) (lf 10000343173)) (node (lf 1466515) (lf 1130514568285077542) (lf 1466515) (lf 1466515)) (lf 13134604257418382426148) (lf 3424627)) (node (node (lf 270353) (lf 117655797940282) (lf 270353) (lf 270353)) (node (lf 98531217821735768159698950) (lf 7305793433487435923464) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 131957436039342) (lf 9060679752)) (node (node (lf 121506572181645) (lf 1008923970718318664) (lf 121506572181645) (lf 121506572181645)) (node (lf 14430134467) (lf 7969786164642314584102) (lf 14430134467) (lf 14430134467)) (lf 2105595) (lf 125354795368520)) (node (node (lf 58827831894059) (lf 1080989262948466788) (lf 58827831894059) (lf 58827831894059)) (lf 12765570287405265141786) (lf 3522871) (lf 1080990361923141672))) (node (node (node (lf 1630343) (lf 116555346772022) (lf 1630343) (lf 1630343)) (node (lf 4362575931) (lf 138001998397510) (lf 4362575931) (lf 4362575931)) (lf 131407277777095) (lf 3506557)) (node (node (lf 12013756563) (lf 8053932090) (lf 12013756563) (lf 12013756563)) (node (lf 7181393995) (lf 7305703368091958116372) (lf 7181393995) (lf 7181393995)) (lf 1153054011597586608) (lf 131949449314315)) (node (node (lf 12819095703) (lf 8053932104) (lf 12819095703) (lf 12819095703)) (node (lf 990910679573217428) (lf 8191327243009885143088) (lf 990910679573217428) (lf 990910679573217428)) (lf 3219847) (lf 1008926173768187994)) (node (node (lf 90673421238057828838834188) (lf 1130514566271811592) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 15101305045) (lf 3227975) (lf 1008900880973905964))) (node (node (node (lf 9887652990688889487364) (lf 125352379449398) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 5033746499) (lf 5534689829625983565832) (lf 5033746499) (lf 5033746499)) (lf 61030076801067) (lf 10470121578)) (node (node (lf 10537312389) (lf 116556286296128) (lf 10537312389) (lf 10537312389)) (node (lf 647239) (lf 7305793441184017317910) (lf 647239) (lf 647239)) (lf 2056419) (lf 10469507126)) (node (node (lf 11476983971) (lf 1080980466318524500) (lf 11476983971) (lf 11476983971)) (node (lf 119311441649815) (lf 8781650096957661364312) (lf 119311441649815) (lf 119311441649815)) (lf 3244301) (lf 10469965930)) (node (node (lf 7449468967) (lf 1130496975025029142) (lf 7449468967) (lf 7449468967)) (lf 1008928926708973726) (lf 3490133) (lf 1008900880974020652))))) (node (node (node (node (node (lf 548869) (lf 954857686116761644) (lf 548869) (lf 548869)) (node (lf 11745452199) (lf 1130514567211335702) (lf 11745452199) (lf 11745452199)) (lf 53332690051161) (lf 3391835)) (node (node (lf 774698310208405636) (lf 116553870213178) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 13624713411) (lf 7969660047360073564168) (lf 13624713411) (lf 13624713411)) (lf 13355938164705535279146) (lf 9060286504)) (node (node (lf 10256777031044682629126) (lf 117654858416192) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 7449731147) (lf 999903581216423962) (lf 7449731147) (lf 7449731147)) (lf 1728691) (lf 123155772080182)) (node (node (lf 1351717) (lf 981902374564741206) (lf 1351717) (lf 1351717)) (lf 8191327264458147414166) (lf 3293455) (lf 7113981992))) (node (node (node (lf 1597587) (lf 4295442486) (lf 1597587) (lf 1597587)) (node (lf 132503030833297) (lf 138003608223776) (lf 132503030833297) (lf 132503030833297)) (lf 1859683) (lf 3457383)) (node (node (lf 1433759) (lf 8053653562) (lf 1433759) (lf 1433759)) (node (lf 125358554259650) (lf 7969741112153366380552) (lf 125358554259650) (lf 125358554259650)) (lf 1957999) (lf 9329115194)) (node (node (lf 10404368998033136959498) (lf 126451891093568) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1728595) (lf 7305658340891777351716) (lf 1728595) (lf 1728595)) (lf 16577781975) (lf 117658213859392)) (node (node (lf 95668720124038) (lf 1080983764853407834) (lf 95668720124038) (lf 95668720124038)) (lf 123709622509781) (lf 3309863) (lf 116556286296104))) (node (node (node (lf 11074183301) (lf 8053588022) (lf 11074183301) (lf 11074183301)) (node (lf 30239992635415) (lf 1130525563669954602) (lf 30239992635415) (lf 30239992635415)) (lf 128108474179749) (lf 3449251)) (node (node (lf 1204243) (lf 1026943867054456890) (lf 1204243) (lf 1204243)) (node (lf 1035945575865442438) (lf 8191327221019652587528) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 1657386792662171696) (lf 1008926172627337306)) (node (node (lf 120956816359564) (lf 1026940568519524424) (lf 120956816359564) (lf 120956816359564)) (node (lf 51132995625029) (lf 1044943976341749798) (lf 51132995625029) (lf 51132995625029)) (lf 1941725) (lf 981901277469032532)) (node (node (lf 783720904639398026) (lf 16845881461) (lf 783720904639398026) (lf 783720904639398026)) (lf 9224362949183415074970) (lf 3506491) (lf 94561892745260))) (node (node (node (lf 9740205152083120300038) (lf 1026938369496236086) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1564830) (lf 16846225598) (lf 1564830) (lf 1564830)) (lf 9076870068535266394278) (lf 3441023)) (node (node (lf 151738241949714) (lf 123151745351744) (lf 151738241949714) (lf 151738241949714)) (node (lf 119860392116362) (lf 7969885233938512265236) (lf 119860392116362) (lf 119860392116362)) (lf 974947) (lf 94568469413932)) (node (node (lf 1297071879269629968) (lf 8855401042256591503444) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 52232775720983) (lf 972888582937837642) (lf 52232775720983) (lf 52232775720983)) (lf 3326211) (lf 1026943870812586080)) (node (node (lf 130304007577741) (lf 1130493675819008012) (lf 130304007577741) (lf 130304007577741)) (lf 6510338139) (lf 3195211) (lf 94566053527596)))) (node (node (node (node (lf 77978150488493595035746308) (lf 963864885371519020) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16040452263) (lf 1130493676758532122) (lf 16040452263) (lf 16040452263)) (lf 6510338081) (lf 3539291)) (node (node (lf 81605370723245044590002182) (lf 126450682822714) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15235342531) (lf 855766401699463176) (lf 15235342531) (lf 15235342531)) (lf 7315742821) (lf 131950455947304)) (node (node (lf 10134659209) (lf 1026940568519524416) (lf 10134659209) (lf 10134659209)) (node (lf 13893198023) (lf 104465416192032) (lf 13893198023) (lf 13893198023)) (lf 958549) (lf 10469507130)) (node (node (lf 11611185315) (lf 1008923972329013334) (lf 11611185315) (lf 11611185315)) (lf 9076798001593970114710) (lf 3162391) (lf 7114014760))) (node (node (node (lf 872488965) (lf 123151745237046) (lf 872488965) (lf 872488965)) (node (lf 131953275027600) (lf 138001461313572) (lf 131953275027600) (lf 131953275027600)) (lf 15504023779) (lf 3457387)) (node (node (lf 1187857) (lf 116555346772026) (lf 1187857) (lf 1187857)) (node (lf 1026937276495052932) (lf 7969786148149640167432) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 7584210991) (lf 8053587979)) (node (node (lf 120407060603027) (lf 963886874261880904) (lf 120407060603027) (lf 120407060603027)) (node (lf 5839151123) (lf 7969786163542802956324) (lf 5839151123) (lf 5839151123)) (lf 1693419988264583256) (lf 126454307012672)) (node (node (lf 26940786663461) (lf 1026943868396666976) (lf 26940786663461) (lf 26940786663461)) (lf 123159866687700) (lf 3326251) (lf 1008926169741606952))) (node (node (node (lf 73735) (lf 125351037042742) (lf 73735) (lf 73735)) (node (lf 33539064422427) (lf 882802291840155696) (lf 33539064422427) (lf 33539064422427)) (lf 1062975421309026468) (lf 3187075)) (node (node (lf 1812127763) (lf 125351439925306) (lf 1812127763) (lf 1812127763)) (node (lf 4899528713) (lf 891789696731185164) (lf 4899528713) (lf 4899528713)) (lf 141303419363505) (lf 123153356161031)) (node (node (lf 6375612447) (lf 123152416637000) (lf 6375612447) (lf 6375612447)) (node (lf 102762974726248130400632900) (lf 972881984525893674) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 25636552814) (lf 116558702395476)) (node (node (lf 1417261) (lf 137997836353544) (lf 1417261) (lf 1417261)) (lf 761947) (lf 3408193) (lf 94565113970732))) (node (node (node (lf 352267) (lf 119853881704502) (lf 352267) (lf 352267)) (node (lf 35738221944865) (lf 138004280164422) (lf 35738221944865) (lf 35738221944865)) (lf 9076870067985174806694) (lf 10470088715)) (node (node (lf 117108525670547) (lf 8053653568) (lf 117108525670547) (lf 117108525670547)) (node (lf 893003) (lf 891795194289324054) (lf 893003) (lf 893003)) (lf 811059) (lf 954857689472204844)) (node (node (lf 6644080675) (lf 8412724220483030745172) (lf 6644080675) (lf 6644080675)) (node (lf 65427317907479) (lf 8781541999571487998020) (lf 65427317907479) (lf 65427317907479)) (lf 3547567) (lf 123155772276832)) (node (node (lf 1062946280693858444) (lf 138001461116940) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 6376087631) (lf 3211601) (lf 1008900880973955116)))) (node (node (node (node (lf 1335429) (lf 1008900881645305900) (lf 1335429) (lf 1335429)) (node (lf 35737416605737) (lf 1130511268944838682) (lf 35737416605737) (lf 35737416605737)) (lf 123710025212121) (lf 3440993)) (node (node (lf 1433745) (lf 116553870278714) (lf 1433745) (lf 1433745)) (node (lf 55531042021443) (lf 1044917586049024008) (lf 55531042021443) (lf 55531042021443)) (lf 925805) (lf 94567329103916)) (node (node (lf 1220745) (lf 1026943867054456896) (lf 1220745) (lf 1220745)) (node (lf 16040714439) (lf 118760007204896) (lf 16040714439) (lf 16040714439)) (lf 8121147479) (lf 123155772080186)) (node (node (lf 15369347237) (lf 1080981566367072342) (lf 15369347237) (lf 15369347237)) (lf 66526426882133) (lf 3195163) (lf 119852807749672))) (node (node (node (lf 4630683653) (lf 4832362550) (lf 4630683653) (lf 4630683653)) (node (lf 3691405331) (lf 1130500274633703462) (lf 3691405331) (lf 3691405331)) (lf 15504007331) (lf 3482023)) (node (node (lf 3288473609) (lf 1026938369496236090) (lf 3288473609) (lf 3288473609)) (node (lf 98530627489893313900199942) (lf 972881982244192264) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 132507192058031) (lf 125353386082376)) (node (node (lf 981871590588432522) (lf 116555346772040) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 14295916739) (lf 8781415882289246978086) (lf 14295916739) (lf 14295916739)) (lf 892989) (lf 117658213859400)) (node (node (lf 1333091880732508196) (lf 1035953266674679908) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 12765570287955625001034) (lf 3359031) (lf 1080987063388209192))) (node (node (node (lf 1122439) (lf 963886874261880886) (lf 1122439) (lf 1122439)) (node (lf 1414163272302936090) (lf 127555160940592) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 13208400242012121219110) (lf 3416479)) (node (node (lf 12013707411) (lf 1080990361923141690) (lf 12013707411) (lf 12013707411)) (node (lf 12101460469257547055112) (lf 7305649324896429572116) (lf 12101460469257547055112) (lf 12101460469257547055112)) (lf 1085498367919587504) (lf 126453166309478)) (node (node (lf 10671579287) (lf 1080989262411497544) (lf 10671579287) (lf 10671579287)) (node (lf 121510599237829) (lf 7305793455477668479024) (lf 121510599237829) (lf 121510599237829)) (lf 17248944352) (lf 1008923974744932438)) (node (node (lf 24741897609229) (lf 1130511267736879112) (lf 24741897609229) (lf 24741897609229)) (lf 15101305051) (lf 3547567) (lf 954857684640153644))) (node (node (node (lf 1400971) (lf 123153356161078) (lf 1400971) (lf 1400971)) (node (lf 1597507) (lf 138004280361054) (lf 1597507) (lf 1597507)) (lf 16108036324) (lf 116558702633044)) (node (node (lf 1220741) (lf 1026937269984591936) (lf 1220741) (lf 1220741)) (node (lf 12249124504285399777292) (lf 972881983183716374) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 2023651) (lf 1080958479038808108)) (node (node (lf 11476967587) (lf 1026937270387376212) (lf 11476967587) (lf 11476967587)) (node (lf 119311441748167) (lf 8781623065464292442182) (lf 119311441748167) (lf 119311441748167)) (lf 3227913) (lf 126454307045478)) (node (node (lf 7449485359) (lf 137998775877654) (lf 7449485359) (lf 7449485359)) (lf 123710025162959) (lf 3375445) (lf 1080958476085624876)))) (node (node (node (node (lf 1597575) (lf 1035922480349102124) (lf 1597575) (lf 1597575)) (node (lf 62126769446953) (lf 137999849668640) (lf 62126769446953) (lf 62126769446953)) (lf 1153045214564942040) (lf 3424613)) (node (node (lf 1695883) (lf 125351037042746) (lf 1695883) (lf 1695883)) (node (lf 6778691653) (lf 7305649318299359805448) (lf 6778691653) (lf 6778691653)) (lf 892973) (lf 7113981963)) (node (node (lf 1269787) (lf 123153356161088) (lf 1269787) (lf 1269787)) (node (lf 794697) (lf 972886377069330464) (lf 794697) (lf 794697)) (lf 974903) (lf 131951865233466)) (node (node (lf 56628003282983) (lf 1026940569861783642) (lf 56628003282983) (lf 56628003282983)) (lf 53332287332425) (lf 3244321) (lf 8053588008))) (node (node (node (lf 11074084997) (lf 123151745286198) (lf 11074084997) (lf 11074084997)) (node (lf 1466533) (lf 1130525563401519142) (lf 1466533) (lf 1466533)) (lf 107598678076771388835266596) (lf 3252619)) (node (node (lf 401425) (lf 1008926169741606970) (lf 401425) (lf 401425)) (node (lf 127008023044291) (lf 7969876220142187741192) (lf 127008023044291) (lf 127008023044291)) (lf 131407076245678) (lf 8053653515)) (node (node (lf 86321998758028) (lf 1026938369496236104) (lf 86321998758028) (lf 86321998758028)) (node (lf 14430134419) (lf 882809991709884454) (lf 14430134419) (lf 14430134419)) (lf 2056429) (lf 126454307012680)) (node (node (lf 58827831861283) (lf 126451891126374) (lf 58827831861283) (lf 58827831861283)) (lf 122610245066907) (lf 3359035) (lf 126451891093544))) (node (node (node (lf 1122313) (lf 1080980466318344246) (lf 1122313) (lf 1122313)) (node (lf 4094124077) (lf 138002266832970) (lf 4094124077) (lf 4094124077)) (lf 131407277777063) (lf 3539325)) (node (node (lf 14161240211) (lf 131949449314362) (lf 14161240211) (lf 14161240211)) (node (lf 99740291233317385788735498) (lf 882809990501924884) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 974965) (lf 10469507112)) (node (node (lf 14966579351) (lf 131949449314376) (lf 14966579351) (lf 14966579351)) (node (lf 972894631594852500) (lf 891820491110137924) (lf 972894631594852500) (lf 972894631594852500)) (lf 3227907) (lf 1026940572277702746)) (node (node (lf 90673421238059478307602444) (lf 1130522262853320712) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 15101304989) (lf 3260743) (lf 1026915279751823404))) (node (node (node (lf 86321394720901) (lf 126451891093558) (lf 86321394720901) (lf 86321394720901)) (node (lf 5570617411) (lf 666607513789169672) (lf 5570617411) (lf 5570617411)) (lf 61030076604459) (lf 10469965831)) (node (node (lf 14295474325) (lf 981902372551442496) (lf 14295474325) (lf 14295474325)) (node (lf 778319) (lf 7969885235038023893014) (lf 778319) (lf 778319)) (lf 2056403) (lf 10469572662)) (node (node (lf 12013854883) (lf 116556286476372) (lf 12013854883) (lf 12013854883)) (lf 135804653068487) (lf 3162383) (lf 131951865299056)) (node (node (lf 11879702699) (lf 1130500273559961622) (lf 11879702699) (lf 11879702699)) (lf 1008928926708908190) (lf 3359063) (lf 94565114118188))))) (node (node (node (node (node (lf 286739) (lf 8855392013067104190508) (lf 286739) (lf 286739)) (node (lf 12819226795) (lf 1130525562327777302) (lf 12819226795) (lf 12819226795)) (lf 53332690051105) (lf 3440987)) (node (node (lf 774704907479523466) (lf 119852807749690) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 14161584323) (lf 6051207670890045292552) (lf 14161584323) (lf 14161584323)) (lf 13355929156955920744490) (lf 123154362794024)) (node (node (lf 84023517546408279781031942) (lf 1080981565829988416) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 6375989319) (lf 8781541976481743814682) (lf 6375989319) (lf 6375989319)) (lf 1126035161941164210) (lf 125354795368502)) (node (node (lf 55528357437477) (lf 8412724221582542372950) (lf 55528357437477) (lf 55528357437477)) (lf 9076798002144061571222) (lf 3326223) (lf 131948911968296))) (node (node (node (lf 1597603) (lf 4832313398) (lf 1597603) (lf 1597603)) (node (lf 97318457409680) (lf 1130494776941264932) (lf 97318457409680) (lf 97318457409680)) (lf 6913040483) (lf 3359083)) (node (node (lf 1695903) (lf 963886874261880890) (lf 1695903) (lf 1695903)) (node (lf 116561454579844) (lf 8781415865796572561416) (lf 116561454579844) (lf 116561454579844)) (lf 7584211051) (lf 4832362503)) (node (node (lf 85232590957989897410068490) (lf 131948912394304) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 5839167571) (lf 7969741127546529169444) (lf 5839167571) (lf 5839167571)) (lf 16577773782) (lf 119857237147712)) (node (node (lf 1035923583015338118) (lf 119854821359706) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 14564384981) (lf 3457321) (lf 981902372551442472))) (node (node (node (lf 13221666949) (lf 116553870278710) (lf 13221666949) (lf 13221666949)) (node (lf 1396180759362289702) (lf 138004279935018) (lf 1396180759362289702) (lf 1396180759362289702)) (lf 130307497435301) (lf 3473785)) (node (node (lf 1543675923) (lf 1035951066443415610) (lf 1543675923) (lf 1543675923)) (node (lf 4899528773) (lf 1044953869933281288) (lf 4899528773) (lf 4899528773)) (lf 132507192107241) (lf 119854821228555)) (node (node (lf 1302559) (lf 119853881704520) (lf 1302559) (lf 1302559)) (node (lf 51133264076869) (lf 8781541983078813581350) (lf 51133264076869) (lf 51133264076869)) (lf 140754267504860) (lf 1008922875233304660)) (node (node (lf 95669055742090) (lf 1130484879457419272) (lf 95669055742090) (lf 95669055742090)) (lf 1810525) (lf 3522875) (lf 94562295398444))) (node (node (node (lf 79174032212100) (lf 117654858416182) (lf 79174032212100) (lf 79174032212100)) (node (lf 12819218590) (lf 138004682752110) (lf 12819218590) (lf 12819218590)) (lf 8781695141208057757862) (lf 3473791)) (node (node (lf 1220755) (lf 125351037042752) (lf 1220755) (lf 1220755)) (node (lf 981897982089117834) (lf 1044943975133790228) (lf 981897982089117834) (lf 981897982089117834)) (lf 974931) (lf 94568469446700)) (node (node (lf 1297089471455674384) (lf 963886876543598676) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 52232641470535) (lf 999917877283504216) (lf 52232641470535) (lf 52232641470535)) (lf 3350935) (lf 1035951070067343456)) (node (node (lf 1062946280693907620) (lf 1130494775330652172) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 6510338135) (lf 3244363) (lf 94562832351276)))) (node (node (node (node (lf 1106053) (lf 8265123224305089069100) (lf 1106053) (lf 1106053)) (node (lf 16040583343) (lf 1130494776270176282) (lf 16040583343) (lf 16040583343)) (lf 53332555800609) (lf 3211615)) (node (node (lf 1187979) (lf 7114063930) (lf 1187979) (lf 1187979)) (node (lf 8338874188302428700867) (lf 7231799291609604079624) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 893035) (lf 9060679720)) (node (node (lf 1237141) (lf 119853881704512) (lf 1237141) (lf 1237141)) (node (lf 14966972619) (lf 891809487940616224) (lf 14966972619) (lf 14966972619)) (lf 2023543) (lf 10469572666)) (node (node (lf 125905692565667) (lf 1026938369899003990) (lf 125905692565667) (lf 125905692565667)) (lf 1777753) (lf 3211543) (lf 131948912001064))) (node (node (node (lf 1409359877) (lf 125351036928054) (lf 1409359877) (lf 1409359877)) (node (lf 131953275011216) (lf 1130512369127571492) (lf 131953275011216) (lf 131953275011216)) (lf 15369789635) (lf 3285391)) (node (node (lf 1140957193) (lf 1080980466318344250) (lf 1140957193) (lf 1140957193)) (node (lf 125358554259588) (lf 882809989696618504) (lf 125358554259588) (lf 125358554259588)) (lf 7449960551) (lf 9329115200)) (node (node (lf 711654513434574986) (lf 981901273039798344) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 102157552558725185994768402) (lf 972881984123240484) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 206716307144792) (lf 10469851200)) (node (node (lf 22542605918217) (lf 1035951067651424352) (lf 22542605918217) (lf 22542605918217)) (lf 1794139) (lf 3391789) (lf 119853881704488))) (node (node (node (lf 188423) (lf 7114129462) (lf 188423) (lf 188423)) (node (lf 32439015923739) (lf 1130512369932877872) (lf 32439015923739) (lf 32439015923739)) (lf 1062977070777794724) (lf 3219847)) (node (node (lf 5570224147) (lf 1080989262411497530) (lf 5570224147) (lf 5570224147)) (node (lf 5973286981) (lf 909831587729326092) (lf 5973286981) (lf 5973286981)) (lf 132507057856689) (lf 123154362990688)) (node (node (lf 2080595991) (lf 1080987063388209224) (lf 2080595991) (lf 2080595991)) (node (lf 102762974726248130400632852) (lf 909831590145245232) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 25636552798) (lf 1080980469271363668)) (node (node (lf 26941055131685) (lf 1130496974085505032) (lf 26941055131685) (lf 26941055131685)) (lf 6510321749) (lf 3440961) (lf 1080958476085542956))) (node (node (node (lf 614411) (lf 119854821228598) (lf 614411) (lf 614411)) (node (lf 175926223011888) (lf 1130534361642156102) (lf 175926223011888) (lf 175926223011888)) (lf 132506789404901) (lf 123154362793995)) (node (node (lf 14295408787) (lf 963886874261880896) (lf 14295408787) (lf 14295408787)) (node (lf 614413) (lf 7305658333195195957270) (lf 614413) (lf 614413)) (lf 679987) (lf 963864888726962220)) (node (node (lf 2886000675) (lf 1008922871877861460) (lf 2886000675) (lf 2886000675)) (node (lf 103367511432038939215151174) (lf 8781560015069509140550) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3383707) (lf 125354795417700)) (node (node (lf 1433647) (lf 1130512367516958732) (lf 1433647) (lf 1433647)) (lf 6376087583) (lf 3244369) (lf 1026915279751872556)))) (node (node (node (node (lf 1597573) (lf 1008900882584829996) (lf 1597573) (lf 1597573)) (node (lf 62125695672361) (lf 1130512368456482842) (lf 62125695672361) (lf 62125695672361)) (lf 141302345490649) (lf 3514795)) (node (node (lf 1695889) (lf 117653516124218) (lf 1695889) (lf 1695889)) (node (lf 5704851525) (lf 104462731706376) (lf 5704851525) (lf 5704851525)) (lf 7584194605) (lf 4832280583)) (node (node (lf 1777813) (lf 1035951066443415616) (lf 1777813) (lf 1777813)) (node (lf 16040845519) (lf 122058542137376) (lf 16040845519) (lf 16040845519)) (lf 8121147447) (lf 125354795368506)) (node (node (lf 15369281669) (lf 1008926170412744794) (lf 15369281669) (lf 15369281669)) (lf 53332287348809) (lf 3244315) (lf 123151745286184))) (node (node (node (lf 4630814725) (lf 116553870213174) (lf 4630814725) (lf 4630814725)) (node (lf 3959840787) (lf 138001461329958) (lf 3959840787) (lf 3959840787)) (lf 1876069) (lf 3359091)) (node (node (lf 139273) (lf 117654858416186) (lf 139273) (lf 139273)) (node (lf 98531217785703672605851654) (lf 127556100620296) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 131957436235982) (lf 9060565064)) (node (node (lf 86322065875085) (lf 1080980466318344264) (lf 86322065875085) (lf 86322065875085)) (node (lf 14295916691) (lf 855780697364103206) (lf 14295916691) (lf 14295916691)) (lf 761917) (lf 119857237147720)) (node (node (lf 1400875) (lf 1080989262411546724) (lf 1400875) (lf 1400875)) (lf 12765570287955625000986) (lf 3408183) (lf 123153356161064))) (node (node (node (lf 1237127) (lf 1008922871206674486) (lf 1237127) (lf 1237127)) (node (lf 11584825526706189451290) (lf 138004279984176) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 13208400238163494748198) (lf 3441021)) (node (node (lf 14161191059) (lf 126451891093562) (lf 14161191059) (lf 14161191059)) (node (lf 1663051) (lf 7305658332095684329492) (lf 1663051) (lf 1663051)) (lf 1153054011731837104) (lf 8053932039)) (node (node (lf 12819095707) (lf 125352379449416) (lf 12819095707) (lf 12819095707)) (node (lf 119311307415701) (lf 7969885249331675054128) (lf 119311307415701) (lf 119311307415701)) (lf 3187075) (lf 1026938373254447190)) (node (node (lf 90673421238059478307651620) (lf 891787500862357512) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 14832853205) (lf 3162439) (lf 963864884029112364))) (node (node (node (lf 1663115) (lf 125351439925302) (lf 1663115) (lf 1663115)) (node (lf 5033730115) (lf 1130534363252768862) (lf 5033730115) (lf 5033730115)) (lf 61030211084331) (lf 117658214260822)) (node (node (lf 14295408773) (lf 116555346772032) (lf 14295408773) (lf 14295408773)) (node (lf 1695823) (lf 999903580947988502) (lf 1695823) (lf 1695823)) (lf 2023635) (lf 94568469954604)) (node (node (lf 12013838499) (lf 1026937271326900308) (lf 12013838499) (lf 12013838499)) (node (lf 122610110881991) (lf 1044957172628963398) (lf 122610110881991) (lf 122610110881991)) (lf 3178765) (lf 126454307160166)) (node (node (lf 3154468903) (lf 1130493676490096662) (lf 3154468903) (lf 3154468903)) (lf 123710025162911) (lf 3391829) (lf 94566053576748)))) (node (node (node (node (lf 1335435) (lf 1080958476085968940) (lf 1335435) (lf 1335435)) (node (lf 62126769446929) (lf 138000118136864) (lf 62126769446929) (lf 62126769446929)) (lf 140752589668572) (lf 3457381)) (node (node (lf 1302663) (lf 126450682888250) (lf 1302663) (lf 1302663)) (node (lf 55531042021381) (lf 7969732104954111623176) (lf 55531042021381) (lf 55531042021381)) (lf 16175177957) (lf 8053506059)) (node (node (lf 50031738740763) (lf 125351439925312) (lf 50031738740763) (lf 50031738740763)) (node (lf 925769) (lf 127556636950560) (lf 925769) (lf 925769)) (lf 7986798679) (lf 10469965882)) (node (node (lf 56628540153895) (lf 1035947768177016922) (lf 56628540153895) (lf 56628540153895)) (lf 66526963769429) (lf 3178789) (lf 8053653544))) (node (node (node (lf 13221568645) (lf 125351036977206) (lf 13221568645) (lf 13221568645)) (node (lf 1466517) (lf 1130500274902138922) (lf 1466517) (lf 1466517)) (lf 13134604257418382180388) (lf 3375481)) (node (node (lf 9731940489) (lf 119853881704506) (lf 9731940489) (lf 9731940489)) (node (lf 963883583311200390) (lf 7969885227341442498568) (lf 963883583311200390) (lf 963883583311200390)) (lf 1974385) (lf 116556286296075)) (node (node (lf 120956816408724) (lf 117654858416200) (lf 120956816408724) (lf 120956816408724)) (node (lf 14698569923) (lf 1071961176059789350) (lf 14698569923) (lf 14698569923)) (lf 2056413) (lf 131951865233480)) (node (node (lf 90067113590792198824411146) (lf 1080990362460094566) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 122610245001371) (lf 3391803) (lf 131948912394280))) (node (node (node (lf 9740061023700435124228) (lf 116556286296118) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 4362575917) (lf 138003206357080) (lf 4362575917) (lf 4362575917)) (lf 128108608413863) (lf 3359103)) (node (node (lf 1220629) (lf 116553870278720) (lf 1220629) (lf 1220629)) (node (lf 119860593516738) (lf 972881983049498644) (lf 119860593516738) (lf 119860593516738)) (lf 958563) (lf 116558702215208)) (node (node (lf 14966841503) (lf 8265105231896812109908) (lf 14966841503) (lf 14966841503)) (node (lf 990909030104334484) (lf 127556503715908) (lf 990909030104334484) (lf 990909030104334484)) (lf 3252619) (lf 1035947771532460122)) (node (node (lf 97318390292645) (lf 1130525561388253192) (lf 97318390292645) (lf 97318390292645)) (lf 14832803997) (lf 3293511) (lf 1035922479140782124))) (node (node (node (lf 95118293082253) (lf 8053932086) (lf 95118293082253) (lf 95118293082253)) (node (lf 5570650179) (lf 855765302187819016) (lf 5570650179) (lf 5570650179)) (lf 58830516477995) (lf 10470088824)) (node (node (lf 14295408773) (lf 1008923970718318656) (lf 14295408773) (lf 14295408773)) (node (lf 909391) (lf 1044943975268007958) (lf 909391) (lf 909391)) (lf 2056371) (lf 116558702215222)) (node (node (lf 15235080355) (lf 1080980466855444564) (lf 15235080355) (lf 15235080355)) (lf 122609976533143) (lf 3211535) (lf 94565113888808)) (node (node (lf 11879702695) (lf 138001461198870) (lf 11879702695) (lf 11879702695)) (lf 1008928926440472734) (lf 3408215) (lf 94566053642284))))))
set_option maxRecDepth 524288 in
private def p20911 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1643214c6182ae317e10082668b4f01b40df41b58c0a06d42d386468c0b14243024c5d842a085c4934c5b84b609ba62cc53d03da07ac62bc1fd039531563318c538caa16fa5f7c0c103c6089a5efc6890b9d2f5e0c28242979f05ec10281ca974707fc0d247998a561e1629c86410caa194a2d3c6350b4d1a760468bdf00c1199e0098039028a04ca321c1ff0ccd16f60d68a2c820f14c408388bf09fa098c2fb89c50202236c302863f0cc2197c5e683e107d60f9445b8ba307522322083c1070b7a210a302c5110a5516f608382630bee04044e2851d125216f41f08bcd0f0a197a2dec531121e13cc27e8a6307d60f944828bd7123108de33181718caa1812083c25b04c617dc4e28101020e08cc12985bd0b8e19842ea863f0cd605c411b452d843a09ba11bcbcb0a62269c27984fd07c20fac1f2899317ae26c20b8c5170a55041e298886d0d3a041c13185f70202271412d84f309fa21fc288879904a609540b88237179e173c2e986450baa190c335852d179a0e3c1f083eb070e219a5e7c04f04de09c410a82130296070408187af982216aa3ccc51104c627142de87858cc218fc295468b988216f43308bce8d13191432145f7942613065f189fe86db19542fb410784c6041c10887990f1a096c1b6878d04b615ba083ca23142627143c685310f5e292c3cc826d020e07345e88a4103a61e142de86610ca22fba083ca4b04da02e45098be313fe052c29887af0d1614f43bf8689148207a40f88c4313e2031c3c285c70982175433581068f0b1e341b6cc410f09041e2a685510a3a0db41f681068d131e340db82550b8e175433584c10a9a14743c244c18b8e1754335860d0b7a198432885310f5e130418583050a9e139c1dd44c183ea27143c685310f5e1a2c3448be109822fbe1e68bee98a30b9c52e4c4f839629022b7c26f0ade16f2626c51b07ce153a625cc3714b9312652e830514cd2f4603981c9038e008c0528bd0988f05a40e44be382aa2f8a621c0730a62310a622c0730a6200b401789ed13e2310e0698137026531061198252987f198432f8bcc8b1316243278572987b284423e8a18943f051c50f8149029628445f189fa97f307040468bf90b51168e31e85a2987718f42ba4c3380a206c46194107809e02346078106987319842de4c378a6230d603b82e2986700bc02f4c319476114c5344be197c20882617c531141e2864229830d142d2e6e2788539173618da616c54f0a722e6c32f4c2380a2308a60ec313183930ae0218084981b129c46945e18a7e0436086813e8b4314fc01c803b0285159e182830914d1158e2f0808d0ace161a2abc5a10b4a155c2b185710bbe3032614c5810119309e05e81f50a6230245088a43139e0c2426189a111aa047c2afc08d0afa16042ab855f0ae2176c606cc0d00c5309602880531471308e0b781a2984314c41714c1f84f60dac15d4c1d8a62306260dc023039530661bf8400982f11f413d83b305b92f8e0398be2982b0c345354561819a1582609c03d175115862b0808c982318f42c84c0f8b2218f42c045618ac2160a606c005056d302e23e8a04981301ac0368a1087c7013c1f14c07809e00c4059805f180b02345efcbdf0ae1300e02c81a48ac315842c98102980319342d04bff8c9e16525fec17503952fee32685d697f3193c2bf4bf78b32059a098c53100e604c22adc093044d0f8e066808d0afa15fc2c085570ab6157c2cc85950b22059c09283e302092fd62c6864d0ae12fce070859b17e3193c2c44bef84b614e25f6c66317d719543144be98b4a02342b1858497c714c45f14be78abe162c0704be580e62f8e06c813497c302342d98bdf8c9a15f25eec531060e0c0c5edca6f061a29ca5ecc09f014209aa5ebc3a9070d2f56049809504d5199e0b981a48c67199c262856b8ad618ca5e9c511170f15345c3852897a314c45c4c073026909962888b8884c7099405282628b77083c25e80a704cd15b62b685ba82fb05f40bf8506979f172c1384bcd8a22153a5dfcbbf0b7915a632185690b9e09ba28fc51f05660dba0bcc179005115be2b785ca979714742a74bc984e209242e585b58cc216d25e3c0f3027d2f1619883a717870f7c5e0c0f306b518ee31d84f08bf319142fc46038cc2180a5dfc6610c7d16e62b485b9049117d61b785f50bfb19842fe44c7898e151a5dec50d07260c9c1a64bbb80260094153430d80ee0c3414582e695830b2c5604bb98bba18bc2c94bb7813a028c0144bb58a1610fc5d9c5390c3a191432b417982ee05e428343858a4a0e1402d830d05812ec602d830d057d2ebe26984db04060c5c0554bad89ea14041c34bab80aa030c0334ba980aa019a5d3c5d7174b19342f54ba389e60e1c45b438b871613dc1c243fb80b60a0c16043f987f6029c1fc4ba18a7209bc32986550b992e7e0cb819100512e761e682db091e0ed429c8603173719843284b998a1214ac21d8b978c82186e32a861a972b075c5c9c5390b6218d432c4b91879a0b6c1dc4b8f87920eda5c6c0d701ba04fa5c5c5090a2211b42528b898a5615345c3c63f1317198432f496592ca25c41ca898a92cb0e641cf8964970b142428b852c97070cd419b8028970308cc12d825096ff2dfc1cc839b11c92dfe47083a311fd2df65be88490746218a5bec3990736212a294c5090a51) (ReplayFast.packedGroup 6 0x33413189fe97df2f7452b8a09011200ac5e78c09028e01340908c05011a2fbc60bc15f182b29040fc8a66980b051c298857d0b02193431e85990b222ff41f0815f148b29e45028a4517712ff65ee8bef81122fa6131816097bb295c504808900562f3c6048147009a04040ad8a051482299c0fc808d0afe193c2f28bdd182e29725eec08900562f3c6048a57028e01345048a67148207e404680a7014a027c04c853114e30b9c538828514b1285652b8a090056022405380a5013e02642988ba505ce29c41428a14977301340824ba580562f3c0448a75820e30f450d42dd88fa0b72538c5810c7a176c13a8027009a0b2463682b694af28241848a2b84c6299a504c2fb1411283e2068ba49413022450482631425282605380a5097a11440158c43028e29940ad815f059a28245078a74944b29e45124a0f819a01341b5810517720ae2506cc3714d1157e026855e940f0c3453845678ace29bc1808a72940b2ff45314a01805627ee5e78a4093eb15f4046457988c22902015c57902b600ac51b422194ae116c527402b93ea029c0528221097a11442bc815b180a00ac0a3804d0bee288c53b8a6300d602cc4fe8585036227ea4fec53106060c1c52e830d14b527d6110857902b627d40f989fb949627de5f78a6493eb15e40ad8a36844315e40ad822113e7299c0fd8a36844315e40ad8a670af2056c602822114c516ce60a8a70844327cc2bc815b13ee27d44fd8a37014a16cc11081b1035e28aa2d9c15b14ed08861858147009a01ac046857d0c9a16cc0ad8585014a02645208a4b038e0734254822093f715e40ad8089142527d62bc815b011227d450949f7861627cc0448147014e0264026853113ee041c50789fb1812284461e808d08fa0c341738581185e285c13a82850c7a28542ed8c6e93f702240a380a7014a027c04c804d039631a40ef802702d227845068069035e161422884530582285a4fbc30b13e6051c026806b011a27d42be864d0aee15e40ad806b014a026452081c718d2073451889ec93eb0c2c4f98147009a01ac046857f0c9e17942ca857902b6029c04c853105c601ac185814714ba0ecc23e8c5093e715e40ad87ad8166288a2bcc02b011227cc6028a070132029c29880a50af227ec0e5802705ce28141d989f902ea27dc0d7853f0a7627d420f840d0f5916165f481a28af300ac6028a070af227e45ee808913e601ac0a380a7014a01340fb8a01141612f422889fd034616943098585189d27f60d889fd17de2822500c02b13f207dc6028a070af202244f9806b028e01345008a05076611f44fa80b3011a15fc32785950bca314616e8a0380120492500c08913e601ac0a380a701320134298830d05ce280c13a828508a6280416482b70bb618f42c08c4f811a02cc4fa4c058056057c5fec15d13fd2fbe05380a518cd2f76052809902d205bc0e589fa94f3057c511402b8056098c5114a4781fa0d7a31cc6550c7213c2521c2ef14b905962ce81648b3701340d7803100bd164e066806b0b36048a015c2631486164c015402d980a0192015ca470112284c066810102c202cc0a3804d0a6200ac03085710c9a1634082836307f2100c53c402b81260264015802d010627b253cc0b3028e15d602680610aea18f42ce816694ef029404c816902de313a523c1010112058416682d314ee296c1bb8a5e8b2702241318a13019a02cc0a3804d148e059c2ce863d0aea16442c9810506c629de053809f059a0b4452d8a5905060afa523c08904c6284c066810102c2051c026853108060fe41b181050b1a19342b885930822297c1bb82cd14b5164e29f80890282098c080816107c202cc026806100ca00c40d885931495166e29885970b2a18f432785910b360414522c16706c6100c1fc4a4384c628da51ec07b13cd28c6016807a8bbb114425e4593814a2fbc518815f145913061318a5c88c307c4525445f814e0294180830514d629dc0abc461097902260ab8159011228f45e78a45023a041c05380a5013e026429881a514ea009c62182e714ee11f453841578112055c51b80a7014a0264298845f06060c2c1838bdd097a11841718a6888bf2f3c260815708be176c2ee863d0c5e16042c98a4117fa07e45338c4314c9117e22f8157014e029404f80990a6206940138c5088bf2f3c260811d020e029404f804d14f211f40d58a4708a2117c60f8a4294f31304052809f009a06ac2288c1f18e229bc22f8a7898e311846218a6c98df0b2415b4c6d88a2069a621c0a7014a117425e408982ae2f8c04489fe97a302cc05e8a2081132f440ab80890362292a5e8cbd1011130861858bdc97a304740838157035e28b453281df1482029c04980a5013214c411684cb14ce11f41718a5c8983055c26045798a620c0c1838a05061a280a044c157014a01346228a230166017c2b885730c9a193c2be858d0af22ff404481f303ee292c5208bd118d2073403d89ec97fb055c51180b302b2298c0a3804d0a622ff44f880c7020a0dac52d830d14ba01bc181808c97fb055c51180b302b2298c0a380a70132013462189ed00d202341818c2114b928ae5158a3f00ea2ff2635c2030979077e0ba81de98d301c40f081c698cf132c25d4ba5811a0c8c5d2857c98cb080c26945898b1203825e7c075179d318e060822683bf01d40ef81c88c87)) (q (ReplayFast.packedGroup 6 0x1004035804d146e296c52581b1183a0ddc4ff8a5f029e0b4c01645778a6200ac1fe84010a7e14ec4f789e4861314ec29e8a3082d30c242988121005601741fe840308020d8c035804d05f60b340b48bcf05be28ac1318a41149607e426183230bde17c431e85c90bb6161c15c808d023e295a16fc20d0aed05a616682fb061214c4090802b00ba0ff4201840106c601ac02685a51456278c2ef811f011a05a416f45df89e60ac427d846d13ce1eea2d2c2cd05f601342bb81ef041e08245208a37149605bc0d885a5056a09d413d84c114b916962eb85df0c9a184c2f585a50646068c25f8451096d23560a4826b14450c2618481ff0056017461b8a07009a01740908531005610041b183fd08060c240ff82cd0aee28ac17d806b04f60ad42eb85db0c9a18f42f5858106460b6c256808d023e22822bbc2fb097612f425f856388a215da260c53100ee0b9a184c2b100ba279451583090a620484015840106c601ac02682cd09820b7c2b1845311aa07e404681491439158e026805d024214c4015840106c60ff420182b113ca28ac16684c105be0c2427984fb08da01ac2b187ba91ab0ac42988c3108a601dc1738a33004e315a3ddc309181a15de15c8ba706450b7e18482b10a62160431e85db056a0ae413a82df1861130616682b100ba2794515830909e613ec2368531024200ac1fe840308020d8c035804d04f60ad42eb85db0c9a18f42f58581064613042b1c11f011a07bc0fd8a0a898312fc25488d483171eec25787be80bb00ac05481210626017452241698b0218f42ed857d0c9a17ac166804d0a6209ec50882b508a60d8c51a83f9098628f202ec121061e13040b48121062e28ac02e82cd08fa22820b4c121061e02a40158a0705ee01ac0908317145601740fc804d023e02342c0863d0bb615f432685eb059a14c413d818a80bb15dc09083170a7614f42b184d7059a28ac187831305ee02a404e811d09f613cc236805d038e07340b4811f11aa279e2298a571469235660688d482d3278c035804d02d2294c51d81b109862f824f1c1f503f628d202ec04d00ba28fc51981b108a6309a2b1c5630aef2f3c1318a408ac7048418b8a2b061e0bdc054806b0056013450382ef0aee286c51981fb14d6287c2b145778aee05244f1457782420c5c51582f713d2279c0fd857693cb13ec27989e49463083451884ba82af08340ab4a6d83fe055c25d84cb14d92e9602684510b0a06c41104a3d88060c8a518c4bd08ba136a314c6290caa289e331854a93cb080c25d84bd099611a2171c07705c5167e03b853105c70c3c171418b94220ad41b183f9080612a4191416980d6013404685810c7a176c015853104f6279451a8169015210041b182cd056905a603a857d0c9a167c0e381cb039a05a40ba8a27006206cc0c549e5809a02342c0863d0bb629aa2bbc07500d601340468121005607f40ef8a1b038e072c0e6816913ca15dc517c53f0a6214ec189840107fa27be1bb84228aef15f4326857700d628bc4f7803100f52796035804d011a15f4326857713ca00c451e804d08a606bc2c249e58afa19342bb806b14622792535c4531421299e29d853d041212ec25e845b09b5295e29d853d0986135c25788d8943707f463441218242098c53142c98056317a105c20704d5048605b820b024228ac0fc853114360c34610815100d6013404685810c7a295c2ed82c894af098c52d4a4584ce296a505c02b04ce28da164c04d059a01dc29883eb056a09d4172420b80560b245e78a41041609aa164c1211456286c03b8c2102a201ac2988a0b148a02a40f7820703fa0b9c5048a3714960a1422980b503620b2452c4a459416286c29880771489282e5208a0b143601dc29880a905c529160e5802705c9286e1d984c094230be4026827b1421285e0268a11859a0ada505c02b04d5157e0e68c2a8113022404642c98592157a503c26714b904860908a07041e298a503c02b04d6298a090c53102420ecc0158a5d1403083c135459380ea08240e580270a620c44173412180ee0c4417140898b0230ec031402b84c61eb40158089014e029429885930242285c1868157174904860908593011200ac5e78c09028e029c052804d0a62281c0af815d03862844500830d14161654327857f18920232505c125019a27fa503c02b140e0294053859304c6070a503ca110056164c503812101122f3c6048147009a0234131857f0c9e17942ca8c09028e14c409280091482296c533830d05ba2972090c5930056029c05285311436057c0e1812114020c340ab8c489403057c2c98a5a838727ec0fc8a5b02ae299a090ca1b02ba057c2c9808900562f3c6048147014e02940268531011a15fc32785950b52296c1868157140204840918007019a070c6058a0a8243286c2c0863d0b2215f4326859902be0f840a3853102422912500c15f1401286e0448be90b26056c5044a07814e02942988a1b184229ac22f8a069437055c17e8a6a942b14c45ed4a118b2600ac05380a51886055c5364a098a62296c531830d076629722c9c08900562f3c6048147009a282452b85931436284450a81f90119164e5f78bdd028e01345fe815f14f2164c4ff4bef97ba295c504808900562f3c6048147009a2fbc602808d182e2fa2602cbdd011200ac5e78c09028e15fc3278595024a) (q (ReplayFast.packedGroup 6 0x196000808900620014035804d14b628dc53381b103e629040b78ba5097a12dc04d8095097e2f840e681d1039e27b45168041010900c618a8a5a8003098c002853b0a7a019426b8031059a00b4015804d0a62292c00082bf145610041fe84c3024e0d8c2018562800301940c58bcf182a00b4002853b0a7a135c0008a4a8317001429d853d00ca135c158802d09f613cc2368a2b1496049e26181c280cb00c41668005005a14c429d853d094a019410784bb097a136c23789451292142c1324065800a00c4184802b0a62019415f840107fa0d8c20185a480cb0b34002806b009a049c230808d0afa19342b88089146e06c403241278112049c0f98a36824f00c4035804d011a29042c982090bba062a044c005149500c6002802d0a6214ec29e8031179e022413184d71496049c15f8a2b14820c3c26181bb94ba11f44d24127805a00140188bcf0112098c29d853d09ae292c60a8001859a01ac0268531011a15f42bf85810c9a193c31e85710bd616542d485db14820004127824d1456271426189a5064611ec23b84af07a2285c15c851b04fa2e6a000c02d00d601342988127118200040038063042e06fa044c0a900560c5c0dd80a90056099c188831701520b34002806b009a0224230808d0afa062c32684510bd612e425f832314c6160431e85db059a013452e827b07ce0ad2044c9fb00630ac4002802d09f613cc29d853d0062135c2368a2b0386130c0448a4a838714c44d284af134100c6054802b062e00c40ddc267057d00c6054802b04d600c2044c02b015209aa018c0a9013a0b34002806b009a06ec52081cb02ea28dc5258a2d03e606c4018808883770c4404b80a9013a0014035804d08c202340c58451097212fc51b8a5d14960bbc17481b117c227b42af8a58800b00140dd82f705f60bfc17c8a1502ae28320ddc00503fe00ac46a800503fe00ac135802b0376070c5318a2f14b5070e035804d04ea00140ff81bb038602342bf864f0bca2f3c016853104fe27145208a2b14b60c3413b8a5c84ff09d45368004837709d40028bcf005a01ac02681bb05ba3054046857f0c9e17945208a2b04fe312a16ec00514c60b34015804d0a6210041fe836308060b7a0ddc275000a07fc5e78059005a01ac026853103763054046857f0c9e17945208a2b04fe297403b8a7083770b3413a800503fe2f3c016806b009a12ec25f81bb14450a0652189ec83770f840dd8a0e84eb00140ff802b04d609d213fc27b05b909d61bd8275057e0c4c52d427586f600145e78275182a00b4035804d0a6202342bf864f0bca27145208a5b14560c341898a5d14c609de23e8277117e09fc140824f049a152417582ed17350dee13a8005005a01ac015804d059a13040a782bf145627fc1878a5d04f609dc2f3863d0bb60dea260c005179e09d460a802d00d6013404684c10afe193c2f28a6314560c3c52e827b04ed13061668275000a00b4035802b009a02342c0863d0bb628ac1bd83e1056214c427984fd071a27fc1b58983095e0ae21bdc1ff00b22e8c0d5802308a2042c1b182b884eb0c5c18a82bf04ea296a15fc15114c506ee29f853b081a107c0dd427586220c5c13a8a2282d305a41164275800a2f3c016806b009a14fc29d841f04ea02340dd840d14c506ee29888bd132e06ec5204275800a07fc02c818b08a206aa0c5c5810c7a176c5088a5c8013142413240058592001400482f705f60bfc17c85771429002651b8005005a01ac015804d0a62062c20083fd0aee0d8c20189f31456177c29884fb09e60ac4166800908a611b42eb899f0c9a129c2f58322831700b40358313062e0c3c52d8a2b14ba114c13d8a1104ee176432785e48013013416684c0800b00b4035804d0a62062c2f885b314c628dc52d815100b60c3452e87bb13e628ac046857d0afe1604326864f0c7a15c42f2859104ee09d4004800505a60afc52f836306f604144ff47bb840605a425d45b38a620bf417c85b28c27089405545f1831600b4035804d0a620bdc5318a5b02a20c3418a8a5d13e628ac046857f0c9e16542f28a0304ed17be17789ec84ef0b7452082ef143627b2002c531061a29740268275000a09dc0318a59035e2994516844500920aa20c5c02d00d6013429884fb09e60ac417d82cd031627944f9846d14c628dc515815108a602344cf857d0b02129c326863d0bd6176c19183e709830ac415a82b904ea09ec2608c3114e5062e16682fb056200b4035804d0a6213ec2798a63146e05440c58a2b13e611b4229808d133e15f42c084a70c9a18f42f585db06460f9c15c418b81520bec035804d062229740908a1108a212e40b4c4cb14c904862ed863d0b02023417781f700bb27b450d8a40805b02dc0b4805d005a048451582ff0316098c52581f50bdd062e015802d03fe09ac02e8169005a048451582ff038617ba090c02b041a055c522402d82d214c4090802b00ba0ff4200853f0a7600b451582ff0be2317c4f7853b0a7a135c27d84f31472293c23681b10986062a2f8c9f30bdf05a4090853100560174200836300d601342efca5b183a27fc066814f044302346078104805b05a402e81210a7614f42bb802d03de12ec25e84db08b608840f98a38805b048402e857702d214c42c38a5b005a0c3417c8a5c8b0f00ac500402d82d20484298802b00ba) (ReplayFast.packedGroup 6 0x16c2019c0b5186500ae01c80bf1751006613180058056001408e800100322f3c2bc85f713a629745118a4b009e052c08a806f017227c4063811914be00cc0ac8a6300ca019a019c0050002274c01980590a7e00ec09840658606117a00cc02b000a2f8c08e8001003217dc4e98a5d146e288c525814b0066045403780b903e627c4063811914be0194098815914c627f4033c3650441019629f800113a6015401dc145017e019a016c0c7020500ae016800514ba00044e980730a7e14c40158a1b03fa072c0118133022a0512015c06f144604742fb814b17c6006401580d305f202342be864d0b32052c00089d30232297c2088166806700ec039853f0a62199a00cc04f00a227e2002ca1314ba00145e78a41181200cc00c8a2b08fa292c00089d30a7614fc29e84d70986047c3bc401980ca288c0a48a4b01722f3c2bc801914b6014c04685830c5e184452089c50a7614fc2988309062e107c53183b3081a043445e83f108f211fc175824d049e0222019c005005b00044e980c300b2041c1404019862a055a002ca13000a29740358a23029200b462480331496288c05c8a3700a207cc515853b0a7a135c26180b100ea00640e381cb039a05d42de8be0803302940548018816302e402881f3011a15fc32785a9148205bc23e81c118ba1efa019ca5d14c60ecc5318a2b1446292c29f85310a7614f426b841f081a130c4cc402d946e00cc016405d841212f2019c3170002274c02a80190126041c2f740198a7e14c429d8018805b288c0a4806b149602e402881f314c60c0c04685830c5e18441d984a50a76271429f8531083e0434206890b117a0fc4136851b0a9a197c33186610caa19442df802d170221aa016c47905d614e200cc3fd08020ea421140059426001405280990002274c0168a410032072a016c033189228ac4f98005146e29dc52e800113a600b40a38093013e11f402e816114f2041c028800113a601ac4f680b1011a15fc32785a900ce070401e81d514590176049815d024d00ce4fb8004805b01ac0028147014e30944f2856713e6297451b8a2b14b629dc13d8453005a27fc066812108fa290402e81df145a00cc00685590c9e15fc2ec808d183e02c4512412189e628dc05389e51456296c229800113a613ec236853f0eea047e08a813e805b28dc05389e51456296c22984f309f611b429f8531020228141d9802d08fa290450d81410ebd0016002807503fa072c00089d30033030c00d801500cd001627d84f30032001453a814f057e297451b8a41145627fc60e847d08da296c0168453023e234a002ca13029e0afc4ff8c1d00090066000853d00322904090805b13a6297451580c308fa019c01e80390b4207ac51689ed03aa1bca093c00113a60ac402d85311412019c2d087608243290400c84f3000213ec23689d314ba28dc52d8a2b00aa030c229847d0eea168403341078072019a00cca13040600640838315097a116c532410789e6302429884fd184a279400282f7071a297451b8a5b14c627fc13d836b076621843d3819f0576034c09040199482006453a8107183a0ac404e853114ba2824515847d0bc21d82086ca63144614fc298853b083e10344cb410789e613ec236809d0a7e297451b8a5b1456114c23e810d0ee9027600089d28033080c02b8001020e272c0618019013a02aa083c01913ca307408380010222277a083cc1d0562282429d853f183a107c1018057000214c44e98a230186103436280aa81a702ec51140c5800202ec4e6402b948207dc51b4019812e080c0b44005862e2792000c263000200ac2988a1300e604d4012800505ca2972002c001142614c4039802b026a00640118107000a28dc5e78a4108fa28ac10681a480cb0bdc180815714b5001600085f7000a052c5114005800a292c00085f7142614c4039802b026a034c4f88bd1186615c4326858d0afa07cc03780c5009a023408282f706060d8c2008a62800b0004083802b009a14c40328a130bee28ac0398135188a0094002806d03f211f452e830d05ce296c17b830f016e298c16681530d39001600281fd148102261b4836717350196000802b0a7e14c410180b7142601cc09881350032034c04480010bee284c622804d05ee0c4418b831514ba298c52d827b00c90276039807100ee27841778a18811302ac060814480cb0b341b58061056a00c65fd8570800b00040158531142629040398c1b0269000600080b3016a28841648004805b28dc515853109f613cc2368a5b08a6267a002c7ad000314c400082fb05fe0be450a8587000a0c3452e400585f60be42d9859f14d1000613180050a7614f401884d7000200b404481bf013a0224002853b0a7a00c426b8001005a00ac2988065024e053c0c582be824f00c44f98089000a14ec29e84d7000200b4035804d145628dc0dd84c3024e06c403a845117c216140e68c46813b0224002853b0a7a00c426b8001005a02740dfcbcf037714c45158a5b1482130c18681ba813b0224002853b0a7a00c426b8001005a019418982bf0a6200b40008031000a14ec29e84d70112019418689f301520274035804d145628dc52e84c3036226945f0847d039a071c520406589f613cc537846d024d00c60158a0100020014032803106110196000802b0a6200c4032814f057e296c0c5cc1913fd)))) (q (q (ReplayFast.packedGroup 6 0x26860d78686933f0074007899987560a9a135c0550142027c1358a7e93070b2c5424309885212341844945885a112a46ac50109ea0e22267c47508e610b4226422b814202442678475094608aa235c427065d119e23584f508cd0aae00e800f0555234e288854a8bbf0f7c5234031829e177a005c01d001e0a9a001c00b000600c23ddc3ff0f75218602b80551529147e193851e8f7f016c3df82cd05a22b8a3dfc05b00aa2a0c1638a80853f0f2461641d1853e07423ddc05b00aa2ddc1668ac88f5b128c2a347a7864e0d323ccc05b00b201545518785964a06cc59c477980b6016402a82cb05a62a8a3bac1ad035e2ab234ecbcb0ccf09bc330c2df0cd5197e1ef82a687870f642a341a38786068a32ec14f1791196e3ab83990ec919665db8160862b0c540b04657812e025425e43bd877a2e2226cc17d1805135626a854109b1182616086088cab0474129465380ae015408d464589321912328c3350551193e14d864d88520cba20fc3dd083d191614c832e8c5318a4240458d88961124024858c81df08ec07782428c7b126c12f8187042a077231dc3ab0b1118de257845486bb0a441ae4627879e143431346358a2a0e5429746318c820dea317c2c3069918b624f85468c4f08cc2f1462584f6188e32083688be317c413f45f780e201d425185f6828701c403983df01fa050a30fc51706f518761ed83a50af9185e28487988c2b10a4184461385b60ed2308c329069d181e03b807307ae181a305c2db090d181e199818a84af12440dc82570906180616085c28bf709d415d832e8bef06540f54559885612440dc85590905178e12e85e28be7140c12145ef8a2e17ba2dcc5b90cc917c616e8c408bdf0924294856d0c9517ae1f283b68bd301c403983dd02810c0e181866484fb09f41a642058a1214ba0bdc20502f6069a2f0c1ff0bc1179e02180848bcb1244257827b0cc617722f1c491037209dc61c82508bc305cc0d345df819a0882174c2e905e62b3a2eec5190a99176e61f863e8bb310a45cc45d786ce17565cb837a86fb097c138428d86760df414685068b5b015c2d6433187ba0e941988bc0856f10a415b45d38a122e1412f87848b93097c10c8ba08b8f13142b586468b7f08dc1db45ad80b60e2a140c2810b5916f61008226816f02dc17c822081b7036c5c44221809e08822d9c0490051042e0aa80d902150dde1bb81478626051a117c0c1010908a611780950451158e2b18b848b630f6c21145af9316313215ac2b50c3116a62fc86648b4b0f6c2a345a1867206922cfc4a70a991656163836e8b27096c12a42af8a1a0f4c13a42a5854a005c15745918086163614282a68b17140c226427d858609f22c4c3d706660d6a2c3c6410c0914ae246852a8b0b0db430d832f09d60d321ddc3eb0775160e199835e890b065412142b9892209dc15c84848b030cc41ae457f84ea0b04243457d86620d6a20cc38f083115e62a9854689e313c430a45778586159e32485288acb144429485638c7e262c2a7455f8c8214a22aec431085e00a22acc2b904ed155e19981688a93088c30941538796054a29fcbdf04e114f607e82428a73045c09f452f8f0a14a2295c06f00da1302278c6890a511306214848682a70ca41dc407b8086020a026c07b029e013203dcaeb02a62c12026c15115ed00c603d8031009907d655481f5157110861ee8144825f055406c812e883710842a1841a8973030c01fc03f175112de19c83d507e605a223fc071028511f61ef854688f70c0c30383b488f30ca41da415b80ae056c055446189a2151a101c203044d048e0918be70b2d117e1e9827e86ff0c4c1bf814688a3009c154443f85c22fda21ecbf302cd0fee18a83fa88772ecc15b42ab888a0aaa21cc27f05be09c2144c289050e141a1f1c15107c50f1602885848787014c2ab43878296301a1c2c385070d00b60a5802c8783052c5dc406385a62b02026c04d00c5017e026805e80c3013403042b78a1610f2091c06b0245068602881a0838301b40e0412580d6049203dc053056d01a6034807a834701440d14105809e04121a7c50d069d0dee284852a86d31424297434d8a1a0d321b3c50b087d0cbe28584388613142c21d43038c8a18ea17bc6450bc50bb6322861c84f7195413d42eb8caa17a2173c6550b5d077e31e81de85cb18f42c542e18c9a27d216fc5d50ba50b762ea85c68593185c30542c58c2e1802161c6170bf50b0631a862c857f18d431242bb8c6a187a127c661049d0ae63308626856b1984311424d8b920932140c5c90c61074632781d084ff197429c427d8cb614e213dc6530a7109de328853884eb196429c426d8cae14e2127c63709e109362f9832e801b159400641df8aba00320e8c5590019072e1ef8bc6839301645d1408580e202120e3c07705c1071603b82e4835301640d441a780b2069a0d5c0590355070e03a81ca837f01d40e241bb80ea07220d2c5310785062e29883c482d314c41e0416180b60b02085c0570215020e0388082810f01c4043412f80e604ba0abc05b0585051e02d82c4826b0b5c00c413380ea315a098c28b1761049e01e8baa800300044ee41218002276a086c00113b1041e00089d4820700044e840d38002273a058c0011391023600089c6811300044e140678aaa151a032c02f016a1624619403b8c6a) (ReplayFast.packedGroup 6 0x1db21e2c3c5081e1014388c2710cc22f2a1e2cb85077618fc20383c48d9f0f443b246cb87a21ca2364c21517411776257865317da17721e0c3c1037d1b062b4837a8d67129410884d68bab12342ea864c8c5f1884326429b853608b4310c62f0c411aa619389848d1f300c23643c188620f0213ec32904f91a1e14e85848cff061c5cc467989221fba0e4c0150391144e2138513173119be252866e8cef319426d46758cce121a162cc6b09b50b0e16282c30a3610d619383e7086909f6286827c8cdf084426a46438ca62072233c46f0afe119c32184d48cdb0e541cf89868ca710ac25784808c9f0bb40cd46038932127440c45cf854e11322cec3d307a21d1a041c0410105166e10881e68b3306b413745958b0a188a2bfc42d08de112a2bdc31109ad15ce1ca87548ae3001c3594567841e135a278c51b07d630b2209c4f10825158e1d1839b131113d600386ba89d7001c35442ab8a2a0aaa261cc550a9d130624684c0890f14742a644618a4a0e0a1dcc42b0a2618e431841fb858618820c1c18309be138424386090771060e13b857f0c0607ea0bac18302ea112a019c0330cc9116e1cf83a1129d11662548bd2887b0e641d1892c886b16541a6433d867a141a1e2c98b1795028624689148037006c05081c2878305d422643bd894e2f4a1ddc53f17090e1e0cf8b3e86e709ec2c3436f873a0e7c4ab43558a22185a18ac39d073e0e444a142fd895e231a170c4a700110ade62a854c85570e6429742698a3a158a12bc25d04ad066e246819a82cf14540b3422d891a193a115c32b077503760ac80dc801f116400741fb89d60ee20eccb9303b107ce17381d8835307fc0d541a382e606a2030c0c7005e0f045fa80608007000c0d141e58e22096c39141a184b61c920cdc29d056d05f624a848f093226da0b3c395064e0dca071c3db06b5018e0718063158d038e16689c281bb03741de40cb8de20a7437640af86660692045c507051201a621a802880b3116c18a40578f0a06c41c3405587ba00b62a989ca801f13d427d850102fa07fc0d3400b89320cba003c02d000e0b3402a800b00ae022c058800700d20d54430831d04562a2c430805500ae0164544801d001e0aa42228a87035a1a1a045c0070016267c034c2cd045901961e583290699002e032801d001e00b44cc802d00ca01a41d3800a80d3001c03280a3013e0074007831d0d820acc1b586c9063e0aa4365846f0f75019603280690142027c02a8261155d01a6163800680cb0b34003405f87c2176a025c2710b9e00ce3448604805b07cc06f8652800f09a40f9805b00b2001c585802d161e00cc02581e503c62c7c58481af0122003c041805b00aa04340fd83dd063a1a1a025c091001e0212019c05b005e2b3405780330af601a40e680a10122089a019c05b159a02bc02b8aed018e0164585802f18760b942cd80e316120d0c58f82ab05a22c6a016c1f3000e09a402d805715da031c02c80651615001e0f98269005e016c02c8057005a012c045814b15de2bcc16882d3063a00cc0d88afb15fa15c42b98c0117e2002c1a180e3000e032c0d085ef07561b3a025c26903e602cc017805b00b2015c168831d02ce167461d82e500be0f140cd803315de2d040258b448337016c02b8b5516b22bcc025c2ab018e0d0c071402d863a09a4168802d03e602cc017804b018e052c21e404b80b601540868057003a003c57d8aff0cbe08aa016c1f301be015c02a811b071e19b413481f3016600bc02582d108c2100c1d583a906de19d433b867f029a0bf4193851502ce14a42ce85990c7e30ec60882e10bfa017c1b9802d0336016c02a810d00b22d045a2835504550dbe1c783ab075219d433b867f064e14541b782c50acd118618e8678878b130c02d8799070f06bc595426980aa016c5ec8ab084cb016c02c852508d108b602b8055058e2a3a0f9c1f304d2045c3df41f384d2007400782a706ae07cc132805700aa0eac1d382cd14f60f1453e422b845607ee230822c83e7099402d868f03e6103456941f380b601545418ae703e60bf402b8ad100b22b5c00e800f15a60aa44d284450cde2b540d7838683e7016402d8ad703e607ec56d8ae9099608b2347c11704d116b60dc8b8086ab00740078355054d09a613283e100b61a3c20d85ad04d21de41698b1d081a26822d6c3e1083616b2347c05b0d1e0b341698ae48d1f016c02a8983150516b616682cb07c216b402b805515362a4c1e2c40d06d61b02134c3e10b5a016c02b805515322afc2088a9106ca1b02132c265059a09a2135c16f078909a613589c5138e099413482d300b60b444e48b6a8d1b07dc61144c3842206c43cc42698aa609a4166805b045a0b4c5ab4269859a1de40d889cc84cb271c4e2826b00b601541348abf0ef20b3c55d8241153a27242a9822d155606b402a805b045a2aac4eb868d0d1e130c132426985960154050809f04d22ad24e6c68f0bb7176c30249c99392108a4e5c4a10a8d272600e800f06b20a9a116c0a1012208b209ac135024118461e58610938f045c13549c584d60c740788678934309044d089c48ef3016c02c8779168527161698b3093870b4c5b9426b863a016c02c8055003a003c1358ad715061efc57389c3055211144d08ad4938709ac4d2c05b00aa2a0c1698ae5133e1efa135c2cd04d5)) (q (ReplayFast.packedGroup 6 0x2f2a15bc003026a04242228591039a03c413182b7075a044c2f38363015a195c11082150f4a1edc3c487910c4e1f02110cb4b169e2bc456c8b0d16a601b40fc82f9018e052c1104109888a010c084838f062a03c412185db0a0a13e411c823b07c20e0c14186588213111402180710c0a192c16f825f01e2090c13185db0a0a13e41f082b712be0eb40898109071a0e761418304872f211448e88930c4e24a21c3c33314110de61d18894856f2d4459781cf1699000e0218003045e0adc00184d500860dae32b80848633112c281842f0862090c0758028856f000c0218071088a0adc2c883118bce02440f042b7888a000c0218071093e1a4c0f082b6860b08e411d8028856f010c2f380930cae135c2a18553056e0a9c5dd828714122e2443442b787c206062ed87ff063a205a0adc5090c49055e26480a30a8d04ee3ff8817073a202209cc7df095e1f8209bc9e30fe504d600181bb030211144ec412b8a120ee2094c81707ca204202ec3f906660172001c195000504260038684814716ec002405d87f20f640c5812b07fe0c5c26a4003808601c40018591050a267c05181368007010c02e807f00e2127c00181e7044604241ef82a101e62f1409a854709a2112c280843106b615e40ab813907c20c645048129000e1ac41f28570825300a40558129027d04e60ab81390bb613d209cc02902720fe4096818a82730c6405581290a7104d60028c61027d042624f800303ce088c108804300ba00ac153842f0896134409a85790a8e04e409d83d900860a9c141801d00fe00ac03880d707c20c640558a15023604040ad8109048608c418a83e1056e0dac1cb42b787c22c0c2f7836b16ca0ecc43540d7860a176c06b8a0b04b61a72103c919095e245a001c04300e2006c00180a90386009c09b82a683df096c2a78c5504a9000e00d804300e2000c0f0c2a1026f03cc01940b7856e21d2019c0ef048608e4014400382f60784021805d0056127c1538bbb004e0a0c14381c3014a07bc10380050af2135c2a180030316282408e813707c20ffc05b828900660c162ed8a0685fb210c2578840821f223c257888c806708c40e18207036e00cc2ed804d04b20b743358bcb141e153a019c17b036e00cc2a888330f220e1c46b40b786f20e0408d40b585fa2322026c8db095e235a001cb8907fa03c429c810f0716013418a800316ca2d8c57a8adf016e2ad2001cb7b16662d6c5bc8b7116922b141828453035a02d4001420b87ce176a02ec49f00ba079c26584cd089613ec217865f0a8d017624f820900ba070c0538311004e05d41058005054e132423e40ed87be2e0c01480ed06b515e61ee8578940f281c48e4a19832a07b250bc8b1052e229250ac3ad02122fa215bc25b056e09524d2c9a510bd284e49d88ed11f60e7448e493b92760e841cf88e49423121c2a68a0f8a3221f22a8c25b0aa1282e465831d114915461288c550aa121d650588c281af214c18e887481ab035406b85068b7f14442df4a0d87be0512505c54b117528261ec8168940f0c744764a0586820692501c49507a62e82469c195089900ce01988d28f331e641b04a0194020e841ca893e940324d41cd896293ff237c1cd88ee93fb042c08d4645885219124fdc10b027d1a4e003869280070b3400144818852120247ec329064e23f24fcc3e1083521a6078813e8b7f146c28e88688a97146c1f5832b0b7e152a4fbc097080127d61e683d312d5259e194832b12cd27ce1ef835a8d93097c364496187322582155c509055527c61f2851d1796198c616817109c22e3a4f7c857079621aa219c5250a0e01a6219806893db145c33f408b8a4a022a33fc429091a19fa400c399073e20024f4c29106c11856246861493cf0b9c2e645eb893612344104237879e0f942f582371795193e285864e8c2b14a45cb861493cb186c1b6861513ca0d3a0fdc1fb033519d6253867493cb037c5eb49e3895e1fc24f0cbb30c9911560cf8454821f043c09f46098c121202327c64f04d9277e14482a88c07123c30149dd853a18ba26cc20d09b1276e04b83fe93b303c412140fb81f6275e0cb824293ab0c8418e88ea93a7129c24349d1894e14742a545ab84f6289a187c30f038d169e14b8bbc83bf047409f416b82d6077c2d585a6939f127c2bf496987a625a24e6c29704f9272614b8064938f12742478804938b0ca45c849c3802a009c153496987a20f344b4493187a224c22f5c3290bd52056247849d1029269643a839d10a526361e783cb133524ee49d88f292bf0854137493b8746237a21ec8570742212a1cbc951136226344d782b3095e2dd218ac93b062a10f41cb493b92be24ec4d249b7879225aa4afc95f12e60e6c498493b872a0e8449d49a592a20e4c4c6439792ce0e5c49c447f812200a2204c40908222c5a1b5cb15081a2d9a039c07308fd02de1b580c700de02da4d0c145017e046a0fec5170a2a20e20dfc1fd037d267e14281c6903f123c40f4561809e15824ccc48f093a20823e7c49109161f3a333c6670a99171e2e3860493070f34435494f894e1204272854c84e71734139481f892a127440f492d87921d82463c76f09361bca430c3cd07a2266a3dfcbc512791eee39383c90e511e6614885d48f0b2e5c2944779893e10b423784488eab123424886f08cf3123433c440587a2) (q (ReplayFast.packedGroup 6 0x11bc26d40d9893e00745e9854301b104a600e8001093e15fc09483df07ba284c1e380b5027626640e38160816b181432582df0a1200242ed81370816205405a825b06e504a61ec83dd07be0f1c0948a07133202c4031808d042a058612f826f1742173428684e3145227ac62988b103aa0942094c5430012036625284d681af0124224409f9292268c3d9896b10de0a5c0cf8b3c803b01c40dd83d907be0f741e38001048204f45c48bbb0ef201c45c48bbb024e06140c08211003901c6052855a803b047406c811b071e035c00e809f016204a41f28070813f00240b0840d013d0076503818b003a0da40da819f0c8222343f88c5303b506ee00081dd044e024c0dd41dd800202940ddc0f107b204f406d824283032f542de41778cae080a0b0cacb05e62c4209cc097044d04360dc8b94813f205404f80b4820f261416d899281a70a1401440c5818a226c1d088a8818b0e7c1bc409f8a120da4312864106da097440187fb1392203a038c8c3134e25ac313886e8007005401385ce800301c424f800300020f7c07e835f06c214041998335066e11345cf8539013e2e22058c81704be02c202ec43d07460172058c96912a225cc4cd849d1399023618e87fe8077097c4af400180061de4015849f097e05dc01d85530af213ec22681910376034c1208107011a02c400082cf0696225449a81b90ff102c6083808d006a0f74201841f018a04fc1bb8be3021a02c417d82c7018e0c8c0708bf10bd9024604989f6807700ec0bb8003093e024409c8041032201c4084847f0109055e10784bc815b0c4c0b0409182ae01040c2803b02ee000c3bc8071093e07140428091012a024c04b80ad01822f5432b83c102c20ff426b800509aa150c2218b9f060a03ac5c6813f0a0e047406c81dd0302281c2ed820711120f9444341dd871e0e2c18a418180f2143c1fe852703c60d8c11081810252071e10a80630f6d06064cc896914c230b40c0825d1415055e001849f0273113428189d8826f01341be8138809b096c138403b82ee000c3bc849f085e113422481c70a620f642a384c9002e02145ea833f07b214c40c28079009a0e3c18a8a13026e26644d280f1134204fc11e811d0a0e0e04504840905ae00ec465413787b218142ed864107c2314c0d2811d0012102421e80b5021f096c620404d802e02145ea833f009a055c1ec86050bb619041f08c53034a0474004813705fa043c0edc25d1881013619f83d9002e061403c80850126025c434811d03ba266412a8a0905ae099401d804d142e2d8201dc51d04b631042e182dd18a600ec160866b0b9a153c138828703b6190a143c40d1361099643f85dd10f9095619f853107fe0efc147822f847a0a320eec5110c0a176c320864b18a60b7c00481dd0a6e09c420380b51882095443981b90f91076e0dc81da82af055c3fb41c782ee127c0018779038d081e302864118a603c42ed813f031604740048c4104ba04da0f1c6050bb60024320864b18a60b7c0ee853704e2101c05a8c4113dd077628481e304be0774312895f0922074c12a878c83c7142409c825b1882095431284770f99071e00b8025010a024c06086571712135c2a18868831720ec1f2883c82ef05dc281819513b104261ec810882ef127c00188d282130d040968109061e062a084c3d9141206940e3812d176d03b64b386a912d502de2a183d9011715ec61a4063863a1e7a02ec84710960e7c429401d8f2e0f943ca4003893e000c2bf846f003a154c0ca8108803b000c24f857f008601c403181cd00ba03b402182a70b22018c0e6800308de127c2bf804300e200740128283050e119c2f384b3012603045ea84db000a150c04583ff14122e24120813e811708f4045405d80c60734001842d08de127c2bf804300e20e3c0f183df05420d5c1a885e70122024c04b80c109aa136c252853b133e04fc08e805d00520c1409685070a1e14945c38861016e24242a58912816f21d412e854d016e198c0dc8c530621018e001849f0afe010c0388177040e018c076c2a10bce02440c880ec80c705dc103800308de010c01582a70506018c3fd87e70ff21ff43ff87d30a1a0e7c1e7848f0a22096c2974177800610b4237849f0afe010c038838f03c60f7c150835706a2081c2f380910126025c06084d509b6129429d899f027e047402e8029060a04b4283850f170e1fdc3f288171332204443087d104b627c202ec02302ee2e24045805d070d081e001849f032a15fa0f1c003085a11bc24f857f075a149410381e30182089c25a81ff08c9081e00183ad0a4a10b423782650b22127c2bf804300e2064413184d5000a12d4601846905060dd418285068213136c33b8c628007000c0e68043045e000c0e680430212081a0eec25f056e09bc2e685cb05ce314c4c581dd142212440268311988221fa15bc25f0ad214a2103c36b09a9055e1cb88fa826b14342f2410980060734021822f088a000c0e6849f026a164408483dd0aa6055c26b4109800607342228109026b010c03883108213000c0848135123a23ec4498925125214341e7825d095e156209ac591088a03c412185db0a0a0f84504800905fa081c1f288f1110e189c4874109826a1114001804300e2042427a82b7071e0c5407882430a0a08c427c830505060e241c1810107c226941d9c51d0b72) (ReplayFast.packedGroup 6 0x11a607c863a8783140c27c84ff0a0a11a426c83c086a70c7419088a281ab0f7c1b0404581aa0d4c02245919002202c1ca8802812b26741f289ac807b00f40b980948ac301ac2b0458b8ec60fac3ac457f842a0874411457b8a1614344bb457197060d7a17fc3dd027d0bee1ca839f0f510be617d82ff05f22dba2b7c7c30f0208643ce4317862e10020e0c16f03ee0702056c0ad1759025604a8ba88ad30f4c399456787a61d422b1c5eb103612444dc455f892a09da277c50b0701094e629817104a613bc5c740b78c1a0b2416e8669016d080613382010acd02b605688d4816f02dc0bc455b87a21daa1c2c3390709156639183cf0e51149e62982f08143028448c438582d20ce42d0812f070903de14c83be81d303a407b80288a43126429344b18a321482161c393058506062488180865b0f3419640138046004a07fc0ff0961072606181c88aaf0f5c2ab415582aa2f922a8c50d0c69062e250818a8a9712344ee45458932193a2a1c48b129d150624f85ce8213123431740138026042229fc0f3141905e612d8252808b01140bc424b829e092a24bc043050a0aa20bfc497059605fa24bc497059e0b4c55d4497892e2daa1b5c3d1053a0e7c1b5435981f20d6223ec3d1093209ea1b8c4a108f90b160cf84568583069c2f08431089505961f38c2c81c30c9c28a839f079e14a416086410c7e0db42fe834f0f4e0dc416280350296038405d82e502c90b0e1e782c28a77146c62d86610a9d14be1d58bc28a4f0f4c3434427874227221bbc42706ed02fe1d080be895312a44df84af138112a625384a91379126e246849b0fe5148621586368a1f142c28689328a0f01b45fc450187e6106a208c11d039509ce13d841104e513d6119863888bb056c1b485650c96101c16f804c88ab0e4422a41ab88ba06aa1cec39d0dd2096c373439d84be0974386405b80b60e72241c4830c020942274c55d032a11fa271c195006513561188bd6847706542a2823b099b162c12144cb893a204225dc78506cd12d6182824289670a7400544b18a0a275a24bc17f05a22afa135c1f704d5120619985110b120d7c1c78291077d0d661d3857c84770a841518359006503ae11d80eb090911fe251844c88cf0fac2b2436584920d945e54465837208cc12e8250841f13e427b80fd0646090c148820e88c70e5422ac327053a0f4c1a64453832603fc1214451931a26dc4b94443808601da04ac09518050c4e1cc839f11dd08f611e8288855b096c1894289851216ca0e4c1c917510a060fc81c1050212c2135c06d04d501fe03f814482ff0b1c1668abc8007009c0bf80030559110612d870e887b097c37544138b5201921a7c327072a0d3a204cb85177e2e021ffc5530b490ff61e683d10d890fe616d848f0c120ed21f8c50d0b550f8e29883d50a8d0f0627c850308c5098624b85c8813706e4352409981360264130401180420044154428f894e0a3a1dfc78504c90ee61e883cd132d0e5e49687688713122c10243878a8a134a1c1c29d04c9093624985d6801b09340064381891a2782101c51704050df6015811a86f325342b189b086ef148422a437584b62e0413781b70b350dce12d8ba0830309740c0436b8b0a157a1abc01508a10d46251819512890d2e251844a817f0a5c1e984990b2900e601c80be868308b41d08784867f1e9c19385f4867b08cc128432d8656184a191c3df06bd0c4e2b78b808497033408240258026009415440518e720f9439b400f801e1784226404f809e014412543118a82079a0d5c20d03550c0e181854e861f03f42c442fd87e204945ff860e85e712644dc40af87ae02ba178c2330ca90b16063832d06e1033e06780c7069d0b061e7839f08250ade118824e855708cc123428f842e125c2e34287843a316a13ec48d09010996246864c827b0f5409e408d87b202320e1c4a3038505260a4865c84af01ac1f1403180d600c212ac11d178d089e1e6826c84470f4c2d3422181f2081a107c18506cd081e1d580e2840714fc1bd41e3858a134a0f0c48f092a27020eec3e51795076e05280a7097502fe05f8084834710bc150844882eb113c225842f054d027e1e5827c80bb0f8420e401d87a624c200dc05d13490006000849f003a06540f585f70346027c0ba801b03ab0a8c0f0409f87be127c00e81950002027c0d184410006062a0e7c3d10555071e1998337171107160e28004838710c40c7844a837730d40024175893e07ac0d181bb02ea062a0ddc49f03d601d40f6844109a2000c62c8546836b10c400141a3893e07ac0f6844d044610c40e1418b83d607b411181c2830306e40eb416193fe0e541d088e0827b0fcc2d0413b9752046a09cc0f30c7504a60e7826e81b30a8419a835e81a70f441e688bc816f13a42a740b58a4a0cf204fc09f085e112a058c3d307a225ca001c49f000501de03b80d2803b007400080f10289023e047809b044d027e225844f0a0603ec153408d825a2812031c0a902710076094801d07ba0f7c1ec83c70a86000424f80631426023426d80b5088a04ec4cc80f104be04f413181a3134a047404f89f1119626bc4d88233085612bc12b408d893e04da031c49f003a02dc09483dd07be0f6400080d91332281c0588063011a08540c08a55088a05820c0c3dd078e1b24503416193d629441788a4c826f))))) (q (q (q (ReplayFast.packedGroup 6 0x87e499860f11ce0dbc2cd41c9807a00bc131809f043e07241ee85530466145c28485370806096c2f089cb0a62001447488e305ae10a4194847b09ea0f8420c8622843f183c0e4c3dd0aa603c409f811d1882170416e86890cd60da45e6838f00b900f60178263013e145c44e8895007a17942d2403d87ba154c28b88a1091a00f43e9867f0f1500f645084a10a8e13cc27d8531000a027416b830d0bba227c5c58bcf007a07240f3409f805e2134413809f043e212c1058bc51091087e413809f041f154c06e409f906a213c4238509070100be04f802f0e81080e08e866318a63102057c98b18722f2c1f080af188105361f2829e805f027c01780fd114a11d41ef895712ba124c28588530a3a04c41998323028a04fc24b811d0aae31041f084c2827b1c4434583e1015f0474057413181fa25245e285750792254408bc3ab0759027e09e8131005e027c39d873f01f20e3c2c4811700a2176a08bc3db01c60d8428282910a2e2f5c126409f827a145c0988117013e14a432582df0e7e1164390852d040504f637e8131827a00bc04f811701fa083c28b83df026214a209ec02f013e045c09e821f10a2124c0a6421f81fa0f7c1c7830f0afa0eb45be414d86d2192c16f8bd3095a12ac2b288350d361a5c233845d18b6053410f843e827b03f41ef884d0c0a04c63208527027d045e38788a3005e209c28b889d027a0e3c1de88a0813f1104017809f01fa045c12d8131041f0e3c312413191d603f41ef83690aca0ef431f83e1131604c44a383330aae0c8c24b8144826307741f5894d066224fa08bc02f013e183c07e85170a6a228c09e838f06d2045c32088990c360ccc1078323052211ac197889f084a13b41b4863f0b6a145c5e98565048e12941f081990aae11b409883210662226a09ec0fd07be16f406a81850bd9045e1b4863f131615940ee83eb11360cc444b409f904e096c41a40619272173c04f402f8a1e00bc228806112ae257442988a50e8224e4249845f05ba310408e83d910d1018608b8733005e045c228806104d60e3c28783950e7609cc09e845b025e250209ec493027a0b7422f413d873e310408e80c1027a1ce2139c38f00362124097c3d5025d09ae1c78895018a0e541ea8897025f04f41f984b7070a04bc145838a80c31cec0308732840708cc2888bd3170a0eec320863f0c9609a40a68c530b6a0b7c185833d048e316c05c826a822f09cc08b8451005e0ebc2eb8511068e211c49b88df0466124c10185a9001218142ed840f029a0c2c320863f18a6262c2da8c4106ca0bf4124434784e60e3c0178395068e116c2808940868f00bc13983950c6a11442eb826309260a942d480f106920d1c56e4635871e006c28088488baf0e3c499836f13f2176a2cdc36917a6159411983bb0c82192c18585ef18a60b7c620833d04de07e405c8256822f045c017445188a2229423ac25b11d91146017811704b609cc1c781610a02284a139c27300c224dc1de893484e725541de8952822f227444a8117071e0e540628501112d045e41380b38a2e1692030c59b0c0900be0178741088202ca017c263005e01841c7850f01e20eb450980b312ae25743cf895108a2124c13940b38bae1812030c475016500be1318475005e0d8c0308b688167183c20182a5053a2d7a030c1130232045c58c8af9156e2b84059806085fb033417e4219843209ba2ebc6890c82143c2eb827b07a6089c4974403912a096c46f402f88ea00bc0608475080600be131802f16d20c54317c0f1075900be078802e8aeb2524278894281830304399446790a6012c41a44038e821cdc2338734875b0f74210813f0056055408d402f84c60eb420183dd084204fc0158155156e2b8457c8b19016600bc0a585748bf7142c2fd4571804a15c2313c0490c0117b6148824c86bf0d7c1d88337066a064c0c68028888311042f688828c4b0f7c1ad8361066a0aa402181448c430f7c07e85bd01aa038c02486508c1f227412d88e6855b06e415645e18bc2220c12f87d281bb0f7c29780f30756107406e813e81831d041ca8734808b03040434007800e01122b8c0070ae103a600380e889c7001c271423b800e08ea25ac007096913a600384e880d3001c0344433800e10ca221c00708850a260038288847b001c11e455d800e157218cc007063101de0038076860b001c18241d5800e0752019c0070065152600385488c1b001c5d74609800e2e7a055c007015500a600380288c03001c5c14273843a09ca2fac43d0e4117b612d87208bd7118c470400b87a60a741b584e509ce188400545e5818a22921b7c36f12950426193810887030a741e9825b0701178612e825b0fcd175e24a849912a9173e49c829d12ad17261d385888b8716bc31f43b18762090a29ec0fd0a7a141419145bd81fa14f4282835a8b73090c28280e28b070f5c2c145b3823a043a1d8c50506bd00361d8800c8253097c0948b808b5703f406a44eb891e185a003c0070d76001c34c85ab000e1a142758693042a097c28b86c08b57001c2d586990a2e13ac250837b0c82192c30d8c5305be16cc1ba86a08b67001c0c281950d6a0c2435b45ab800e1ae427580070d321a1430f821d0c960b7c62d86a08b53145c30b45a79786141429e45a58a52166e290864086d712641b54595891a279226cc1b31549) (ReplayFast.packedGroup 6 0xac08d834d0b2a241c3f5828f0f251656320836d0b0b088c2f0434d87ba03ac242808109d2141427f8239052201dc3d6834d082e282447e45218276058400083bd11f104ee1ee80f3075604fc06a810b0546268409d42958a2e0dec32081710c36038414a829b82c20db414d858e865b038428b837b0c82186c0b882950b0a23d214ac3dd0a5e03cc1d5863b064a04fc06a811d052209945c8890c81c30cb414a80e111e623fc28b85290c820db411188e481c312040704407880e1fb2070c32d01c214822c7c8f51202088c473429b86da186c2c2829b0bd5161632288de8a43145c14a88f30b4a2452070c32d052a148447a80e11201148628b85290c8218fc2d7852111dd0cb65bf832d11ca1614000831f123516162c28914865b0cb4240c00113a90cb628b85290c8205c41ef80f3063a238447383e709020cb447145858a2e014630a80510ba915f61138752883308c420c402d8a620f5401644f58efe04a43c644b1893225d222dc321115109e62d284aa83cf067c25840cb891e22ac12d85a8806f079c0c380ca801b145c1df8b850c821424214863904f216945c2864117d614ac28b83bf0c2a00dc214848d0ad216a40068197030e1f52204c3d112dd09ae2938616837b096430b40d188b609aa006cb850c7e16d43208c530a2e1424119810f081206f427a804f01a20032095c3270a2e04aa22bc48f0b5103ee2fb84a30896140c07d43198ba6056c12d87d6848b0f442d4416784be1bb2095c42b02560acc22b824502cd03ee07d83188af7089c381457584b61be22b9c25f0dc9113e24e87e081df03bc274847f0a06114a074c5f70946068c0e1844f054603a2056c42d0159002e1cf800a82e7154c26b400382e6000a0eac1d50323050c0c8434982860d220f5c5090af504ce0f6813303d509b6285826c858307fc1604003802a000a1fcc3cd07f1152e1e9854a8a8b0f4c2a2423b8bee08ea274c5f709d110de1e8886284e709cc1cf83990e850d0621b829b009506860d08712853714dc1a084e7053515a62ab87e904ba22122abc25f04b61f5215bc429056d07560a181d4856f0c9c15b85948a4f143c3f9825d111d143e12f825b0fc1042608481fd0b4a1c8a084c4370a6e097c37780cb02121bb2272c72f04be1bca271c297044601944c044c38b4a0792256c8ad04b623da255c8af04b623e224dc25b0e3510ce292850308660c12249c96902b5114622989de85c30b84228447b840a16a45be43458a1210a42ea8345049d11b647c885d12f6201c17d88ae88670af4236405b80b610ca10cc3bd043111d61e8887085c30b8422c42198de608643974467879a1d82197c50904da185c17684e50a2a145c197886486471c5c12d872a832f0f4c1e887a2832303f429e8323032e064222dc4af17a511661e9874c84ab0f4c12a445187a61d3a212c859072a219220cc0f904850bf61e988aa84b30bf412c440f87a61d2210fc66d043d102e1948612880f0974444401380261822201c3d3106d0fa61e883d310ad0f3e1e7825f04b61f121e7c82504ba1f1a1e2c3d30e450eee29b83c487172e1432582df17a619bc1374387893619e448f43858eaa231a1c0c3d10e090de61e8876886df0f4c37f41e787a61b7a041c08303cd0d961ed835883230644300434987be03f406c85bd06b60cdc3044347893a123c3fe433b879a1d72189c3d110250c3e1e888c4861b0c3412d825f0fc50c363fa825d11210bf612d825f0fb90bee0dc840885e30f4c1e889708417128c50c417585f6082a074c0e909c5011e227844b02ea140c0238484853f229c1cc88a8852b0c4c47f839511e50a2e40a839f138d09ce2b9874684d70f443b34083810607a2056c42f015909a612f86f084b31fbc12e888a84ab0f343a2424d8126276a125c2910f4d087e4b0896c84171e841cc87a28407097c3ed41d1807e046a09ec553070d04c6113874481c30f9c0704105842a316a06ec4870d6609ba030c33b0865017e1e6873680a30a440c2853c805f012c3a0804b005e254447688a512ae142c429805f1272126407e83df11da229412d885300a204c409e8407027e080c5e5405f8a160f3c24c805184b614740a6816504ee30b44a4894318720f840e8402f8096255c01784990a1601441c787410aa62294476825b10a614741ee805d07a6037449c405d80ba30b2028c04b0e8200bc2a9804b11da2294429895b01ba255c246825b0466142c49c8061129214c402a87ff07a6178a025c03d005e110408286fd00be014439087390096102c2ed405188820da42b2870f0c7e02bc028405f84160f6c2a9838f00be1072105c56507c207261d5855307b61072082c03d08821cec24c856906a9033e2d1868c813f1ebc125403d813e00f406781050392087c472820b178a238210fc517043e09341c780f301aa0a445e285db009617542058378849b08cc1ef8b850c82314c12a8178843f252c10587be83930414067803d04b6239407e820b0c4a0e9c4704105805e083c01e40cf805e00f4107889b04162f1444b403d813e00f40e4821f019e04120e8c3d905e21682082c5090b0e126400e827a819f08cc28b85350a6e100c12d86ab0d4e284c47282690a5217bc10583e107ca0fa4320863f11c2238c629836d0b6a0f642d080cf048e047412c816f020a163c2c2829503a1)) (q (ReplayFast.packedGroup 6 0x1440b580ff0a2e103c1df80370c2903fe02580510066068407f82e10a2e0dec3208c530946192c16f819506ea0db409581090e2504ae3a7831f0e6503fe01981a1032a012c02889cf0a2e0dec3208c530946192c16f819506ea04ac07f41a1803a05ac0d0804b00a20b820d0c3c70aa6272c1318a5f023202720b5c04b00a2068418240db846a05aa025c033003a03c41ee813f021610842f4805100960004015811b0196207c06d83bd03d9036e28b837b0c820db418c86170b0a15a2065c001032a03ac2428081065a03ec25a855d09f208e427480db08e60a0c05281db0d1d012e019851706f61904629801d01e20f7409f811d021e014410c86030096032c07b82fc8197145c06586170682096210cc0330a2e0dec3208c53003a03c41ee813f023a043c028821905d60bf210cc0330a2e0dec3208c53003a03c41ee813f023a043c24780510196185c1bd863f131619041b682190b3e09e44674219805a012c1a084e28197145c17580ca82130654084412b8a2e0dec31f85fd0c8e0afc389870f02561c620fcc6df13da1bb20dec615030a0dd20d0c51706f618fc3208509091a16a40f282b70341028629b852c803b014428b80a1003a1674192859d0a2e0dec320836d09d606540f281a102130a6c3d3401d8142014428b803306f6192c16f801d091e16a40cb800104f9007600e80330a6a14dc18c825f04b6145c1bd863f131631343ed401d81e20284028851700660dec32582df0c82314c0ca84a3090a0dd4281844d052200040848457003a0c7c178410986f619041b6853706a622a43d388b281430144019851703f2180c006859d0432042430b400d8c06145c00680a103790036078851706f6190428484290c2a06141218231001a18e419385570b52065c4f681cf100507e6028851703f2167417a83058646115a17ac48d0986185a0fcc0510a2e00cc1bd864118a603c417a81f9060a043c08e813f061f0f1c22b4305861e115a0fcc0f10a2e0dec32582df0c82314c31f848d077e185430b8185032e090c118834503f209f629682f083f312841ba8299112905ae295827d098207e40b542f58066096c28b837b0c7e262c18282eb81ee00ba150c5a51151014601982a100a107461ed80f913f60742150c51701f20f6c1d58361052217541038337066a09a41ed83610b721824222809916d109a607c82070a0a13f427b83db07560d8423480d30676114410cc60304d2185a069c3ab0c41034601c89fc80a300cc28b805101a604b427580330a2e0dec02880d3025a03e4077864b05be034410c855a845b181c1fe40d180660344237838a825b03e411640d381f203bc28b837b0c820bac629814303220d240ea83df0a720a441508609000204740968145103e043c03c80d305ea174c16d87d8860b0c1445a405180a203e41898517069e1b3c275434f8a2e12341df86150b520a440c283c707610d36284828f0c290c4e28b837b0c7e262c1a68757189a1d92028c517006601441a783130c0602842d44313869e00cc28b80510626261c1dd848f02b50c4e28b837b0c82314c1898411021d0d3e28b803307be050c07c837b0c82186c12d802f069e0d7c18982910baa22d21a7c64504b10c4e1ef814301f2145c1bd863f13160d7c14885d5060b313446242c38e860e6c060428985c216a2113c51706f61a24284848f044e16a41e8875a81ff145c1bd8647057e1d2c36f80ff058507b61e9846c81ff1d0c3a582b30e65038e01584b903d903860708987074624f2070c39b189a252a050c30f05f60c4a019c0e101420a24019851706f619041b687250e46088c390403387560f6c07c80e301b20cdc07f86710c1200ca151c647057e0a8a14dc34f0522037c14d847e858b03e407184fd07fd0b0e21582c485471b740f3872c85130a24070872a8513145c214848d173206141bd86410512038428482a3048608c431c82c30e490a8e07087250a2e0a2406f80e106f619041b683c5069e0a8a161c327054712341e281e50c2d0a2605080e1075603e41ed83610a2e1482125c18d051108ee0c684b481432dfc07085170a521924050823b0ab2092c39282a30c2e124437442a38e461ca416185f48497038428b8b7f0a52028411d85590c8e0afc12581a105460e2448342a3832a273c48181e70f25092e05080e10a2e08ec2ac84eb032a15645bf85290c820db415184850a060794125847e854715645bf85290c820db406f834f03c90a6e2818484847703e4365848f08f608b61ce80ef847617dc0ca80ef090a036415183048143145c5bf84d50a52190430d80a111c2240411688ee8143038426a85590a2e2dfc294863f0bfa19041b6829b08f6123405088e7086a23d214dc51716fe14a414d864089ab145c070841781f2163c5bf841709a9163e3dd85830a430a442ea872a89ab123c23d4417869a0d7648a831d11cd0d3629486410c3619142204325891e0e7430b428f89aa0586214861b0c720994192835c81c3145c0708161051e148424783d30c2d0cb629883dd0002128c0ca84850a8e020425a80fb099e141420b82851411058628b832d0686058429486410c360db41a1858f045a17aa0e8c3dd075603544d081d0852b0f740a280810a5e0eac32880d4851f03841ee85170a6e0dec320836d052a04ec2908161000203c40a2813f0216) (q (ReplayFast.packedGroup 6 0xd402fc05f014100d628b837b0c7e262c32382bf0c8205c41b68537018a121c257873d0ebe0e8401a40c58e96079c36f40a1891e04c2028c51706f618fc4c586410c360074006836500a205f405080c10b5207941c189d30ee103061b282e081430144006801d06ca145c01e837b0c7e262c3208c530c3603c417f811d021e03fc1c1859f119d014600e800d075205ac028805f0a2e0dec320861b0189014600e800d075205ac2a984a106ca145c01e837b0c960b7c31f898b03ca037201ec01d001a014402d803d078a028422b405b832a17dc25183a901d603c40b580fb13b2108423983ad0a0a13fc04084cf00b60fcc2304051814200f422b80510789028601e801d001a0ea428b80c1019204bc0f28441074214a4320836d063e0282064c0c9032a030428b837b139e0a8a064c0c1007a145c318861b03ca03161c183228183007400683a90bd203c4210808100a2065407584b509d20eb414284b680a3007400683a902d600f430f86410c36014447c83831241028647c88eb084e2442028c63f131627e44e8404b879a1c9a01ec00d06ca0072006c01d001a014401e839d00960a2c2ce85a88097012c1d188150b520f1c1ac404b86b20f1c1a385a8807b0144006801d0a2e2f14050804b06f61904629803d00be200c2d688a8814315a41cf840704b6080a028c01d00a20284060859d08ad0306187835881430144006801d0a2e0284060874707421ce2060c39f03c902861c780f90b020a4406d85d50645014600e800d0a2e2f14025837b0c82192c62982df00a20284251819506ea0312050c51706f6192c16f863f0b6a190430d803d091e16a40cb805f12da22a4184859905550146025825b003a2f14062800c8097003400e8bc5127500f62478244801b007428b8051007a00341ce80c10b3a017c095400d80a200f400e8bc5001a012c247805f0b520f4440182fb1151012e12d825f0fb60c84000830c807b01445c2864b05be19046298517007a0284251819501b60dd42ce804b01ee1c52050c03d003a145c05080c10b3a012a060c0f90b92089a050c03d003a2e1432085170142130c19140a1874e03e41a68765063a1cea01ec01d00a22e1432582df0c820db46298bc501e200f4251819501c212141ba850308fe0a4400080a1091e124a050c0a100ca226418f88c08143116c255403d803a2f140288b850c960b7c01e80c102fa16a417880a1032d030601e801d178a01442508b850c960b7c3208c530a2e123c02f85a907a225b40de82a0807b014428b803d04b6231418e889c806b0ca43088065138a0b6c1da803501920544091405f891e0f4c2d440518a2e030424780510d960e741024051891e007428b8bc50a521904028820500be0f44479405181820144000830d063e1782060c0c10d96145c02580c10e5203de18e8440818300740288517178a065407882430a0614a423f8641052203841b680c100ca242c18e88e281c30654078824309fe128c1ec854700021552060c8f3063a237a02fc50907a609ea028c51700a21b2c0258051003a0c8c28b85290c8218540c284c3074e0382028c51706ba00f607b803c8097123c102403381e21084085813e803b123c019801d00a20e3c06080d10096017c0968289034216a2096c25f02ce0e54377405f871e03e42c4812d091e017a096c25f087a0e6c377405f8a2e0dec34485090b52017c1cd857c8183014400e851700660dec3208c5301821644145825f0b5a16a41e9829e8183012c00e838f01f216241a4812d044d012e028801d071e145c019837b0c82012c06080d102c204ac0fc840e82c3186c0c440d187ba03c421080d1027d030607c826907b61e62025c6030096087c2c889ed02e9012e1c7851706f6190428480f90096196c214828f1731012e1c785170096076c2d34051803a08641d08051071e05840f680db0181086600e8051071e05840f680db058507b607882ff0842042e085837c82c30c5406dc0f901dd014600e838f0a2e00cc1bd86410c36036c0be805102c207b40c4851706f618fc4c589d30e9d07b607c85b904d2076e0c285d882c3014406d801d0a2e00cc1bd863f1316190462980f101a60bfc08e810f01fe0e544e988b881ff274c4574051803a0e3c28b8051078e03fc0b0865a81ff0074028853701b60e3c28b803306f6192c16f80f10096175414880d502ea14b44b240db839a00741c78033094203fc016816b058a095406d825b08ad036e28b837b0c82186c06d8189872a0e0c3ab40db8a2e0dec3208beb0c7e142424786730e861d2436f8745085217545cc818906560b6c14980db049d05ae016862e81ff00741c7851700a20f1c07f86cf02c316742ea80f913d103fe00e805107a614cc1c7851700660dec32582df0c82314c078804b085217545cc8291030a03541ba829e80a300741c7851706f61904028865b091a10a45cc818504e6038628480f908320582028c01d071e145c019837b0c82186c078804b091a10a42ea86170522096c06a84b3053d012e28b837b0c7e262c070401d8066012c07f801d0a2e0dec32582df00a20ef401d86e080a30ef437a4037877a11b200ec16b006e012c00e80510343154c1e382550a6218b20b5c0ff0096014401985170256123c28b837b0c820db430b85d3087a088c377412b938e059c30b40378096) (ReplayFast.packedGroup 6 0xf600d8009091e00f40ad8617065e109428a829d10a900f6004803d107e096c417403d80360024009c5110baa0a74009401b801600241d583db01f20d841488365091e0cbc069800c802720dc12d882880170024005801b078e0fa41c0803d045a03cc009401b806a0134004801b06d2002404f883d04b620b204fc009001a19041b6804d001600241e784a3032a027c12d8829003a0384415409f8902002a026c03500160024026807381b6012a026c00901e603bc1e7400b8012002c1f48381178a03cc21b8515007a16242c1838f05220efc23a403d87a2260a006c5750df5002e2478355001a002401e800a809715cc37d400b8e0a1c1c00586fe807b003400480f9007a0e9c2c08575052220fc28885d4807b00242ba81fd082d00360068035891e0d52006c009079e0024006825b006a20a4416800b105d00d6078814307be0d7c14880090a221754438831d1099003641f883d001620dc5e2883903fa0e641df82991069002601a804b0012003428b803d06f61904629804d08b211a4233404d878e03c4026804f8b6604fa026c04f07a622b201ec3cd07a6243c397813911ed00d6039849d006a003401e804c80e7003401a86f3007b145c01e837b0c820db40258009006a00340788039009e03441c78001103e174c402880d04461ff2027c61d0275012e006804f06f2012a027c00d001203c402583c700e6027c1dc801383aa0364009404b806a0034293803d0a2e0dec32582df0c7e16d43208c530b52113c40a8233021e2e04155804f04e209bc0a481f102de058c0e9831b0a0d00f601a800d0a4e145c3f9849d0c2d002602580090079013627285a88097012c28b803d06f61904629800d07ba03c409f811d021e233401e851706f6190462980f100960f7409f811d021e108403c82e7006a0034050404b807a00d4006804d0ede139428b837b0c960b7c31f85b50c82314c1c2804b072e0ebc38d8233021e2e041558249029203343798125025200ec2cb8513019d012e27285170095013628b803d06f6192c16f864118a600d400680f10a1e01344668819021e2e04137811d03a6185c1e3813e809b00d4006804d007902863f0863d0f19013628785170c06013430b809f87a61022026c6030a1e03c428b837b0c960b7c3208c5305ce16a41dc85830b1214fc14881cb071e01e425d811d09ea043c31e87e0807b003448f8035070e003401a8517009a00f447b83d30b4a0e54482803909ca012e1bd868904d900f600680350a2e0eac234836501a2012c01e404d8a2e24641e8826a807b139430b40098a2e00341bd864b05be18fc2da898b0c82314c38d8233021e2e0402680091796316c12481f101720c2c12b4035801a00d428b809f06f6190401e8c530946192c16f819506ea1c6a01ec09f001a00d428b837b0d1200f422c876f0932126c136403d81b619ec3b7803d09320de424d85a8813f00d4006872e80bf0e542bb8108807b0eac1ed80f906be081c2dc833503260aa201ac03d006a016c07884210bd20bfc06581ec806b00f428b837b0c7e262c01a83a913f22f2a01ac0350a2e0dec3208c53007a003407882ff023a043c1b680d3115a22dc23188cc807b017c00680350a2e0dec320864b05be314c01e8495094606541ba800111b100f602f84a30a2e00d41bd864b05be1904629800d007a06541ba88c8807b017c251803d178a003401a851706f6190432582df06da314c1e880af073e06540708375003a22fa02fc03d178a003401a851706f61a2404f89ab12de12641e9805e813f00f45e283630a2e00d41bd863f0b6a190462981cd001a02842588499073e2334119810f17020aac2f7809f038102861e8803d178a003428b80a1073e02ba050c3d1007a003401a851701420dac0ad825b119902865e28517095a081201ec03d07a6028428b837b0c820db400680b313120e5408440b387a600d4006839f0946145c1bd864b05be19041b68c53032a04241ba88b68143145c1bd864106da00f400680a11312118c4d540a18a2e0dec31f898b06d631344c7403d8a2e0dec31f898b001a00f406d896f189a258a01ec00d007a25bc4b184b1014102be2568616814312b40e7405f935609b412d88c8807b050c1ef80f30a2e00d41bd863f1316003401e835f0142017c1c78bc30b4e13dc27e8505066e092a050c53707720f4405788c880bf056c12d88c90a2e0dec31f898b189a22da01ec499131e31344d54035806a00f402d800d007a2f1447b891f017e23a201ac00d006a249c1908918807b0034482803d1232017c09d88f7072a0f4c1b4864106da042202fc00d120a00f448c8517123e034c47b8051872a169201ec00d006a0c844934035801a145c01a8bc511ee000448f88e90742169201ac00d120a00d4000820f123e23dc50080b2806b003448c85170732170c294401d8c22019406f82910999003600e800d007a00d401c80c1103e145c30b801d001a00d41ce803987520f740788421027e00e408d81550752140201ec00d003a0d9401a83a90a2e142401e812f06f61a241ce805e807b154c1d483dd01e210741f983ac806b0074006803d00a2016c01a851706f6190462984a30c960b7c0ca83750c7e262c4e9871c806b145c01e837b0c82314c00e80510946192c16f819506ea00341d4805b025e0d943448509139e)))) (q (q (ReplayFast.packedGroup 6 0xf6024842d054e270c01e405b87ea0fdc24f85530a92016c09b80ce80b70fd41fb85490002127c2a980ab0106082426b403580020024341401d894a05ac004816f0aa6127c269846f00960f842bc80cd01ba01cc0a38519020e007420a862c803b012c06682b3084600d41ed80b501a60e4c19f85ff00b60db400e40738aa6017c2a9849f09a601cc0618c13022a17cc06a407387ee317c1d4846f00e60dfc0844073875202b408d80f5047e09042a0828d00e5049e0ff8002806b049c01a416f85c6127c2a9800502be08020b5c553094a127c26b4107820e264a0b2c1b901cd02860508b74820f10ac28c8107091e12bc314414980121d0204cc58b029101d604c807481f700244b940f3894e146c33340e1892206e411984828163002405840d38726147a04dc3df01fa0d7a025c8d7124a1ef404d81850eee012c40e8187136a07544bc80010a1a26fc1e982608097026c0c287bd124a096c06989b50a16126407085cd0a5a26fc250816b0096032c43e40e181a626d424c850b0f7a249412d827b009605ac4df821d0a5a17442b584a90989034e3bb80fb000211ca04dc7770f7a249412d816f013605ac4df821d01a605940708a0312f1034e492825b0f7a05bc04d816b137e14b42e6861b136a0c244de409b82de1ef4492825b135e026c4df852d0b9a034c07989b481a711cc07d409b800226d424c89b502de249412d86d5137a10a40b9897901fa026c148804b01a505ce4da892504b615120b7c7bd124a207408282150b9a0b9c0c089bc82d712840b585bb02de1dda023c195008d05be000847114ca01520b5c17302cf154c2508167014e0804269816b00aa1dda0b5c55309f6027406a847082cf00b42a984a10eee0f740b586d50a92057c0b3416b8376151a0b3c553083e1dda0b2c50d01c225e20b1c51d0299058620981dc8213098c039c07305a6042204bc44d02fe10bc02c405b92d60a5c4a44017802e0144131809c80a32ea404b8bd500b500f601080510079056e004895c82ab18cc4e94151891e194a0a7c3e70a75052638f87590a761cc206ac49f01aa113425c84d681ab049c26b405380a601bc1808c2880870f7c2c489f301aa0cdc021413b8992131a09ac25b04e904261658ab081cf0854073409b87be0d7a047c485032a140c23f4075811e01d434886af0d2a042404d86d8801f1ef43e0842b001d04ce3d287bd0f0204d43e0413182de07dc2834117894604ca038c4a30862063c226406380e2018c200400f8f561ecc08b87c08007127c160800f0006069a097c42b07f103ce285847c80970f444d740138096004a03fc3df01e601fa096c0a5014e12f2095cbc503a1045e1f58116802b005411d40fb832a03ea094c25b08b904960a78560822f0cac1fc40ff81e6045a02bc05701fe2a72014c03d0052141415e838c8247154c1f14045810e195c022410b966a2ca40d78aa6821308545a540e981d215ba07fc057154606b455540e98afe24ac2bf80e881ef267416d89b881cf097c0eb89e70075021607380f50051010604285e7008214f2077c25b0d1503ae24782f281d3085c3fb40e1832a11cc07440df835a091a06ec3cd0ec5036619383910a95011602284d680870514021813e818b031439840d38a1610ea064c0c91371031612d871e8087010c06240d1893209fa067c65702e503364ad84af12b1027e04f86f68197096c13d827f0b9a0b741ba40c19252096c46d40bf818202fa064c8d10372206a062c145010a024c5c440c184ba097c44940bf8fca096c3fb40b592fa12bc4bc401b92fa006c45840b38a620f0a057c495093226ea050c2cb05a62b0a04dc09b0d29012e18f804a813f097c3984073956a0b345b14061893e113202fc3a50b61016e29881ba80a30af41e0404d890a0654281834a807301341688038809b2abc1668b5c807b02d40308028802300f4152801106ae03f42d3862706b5012e4ae832112a100f61ef82a480730b1c5584037806e1dd454f81b1165900de59d84d9164d00d6222817e806726441f5899c803706e4404401392ba0c744d9400d8a460592005c0f305290026004800b0e120034005800900260f341e9886d0272216a009c00b00120034009801b006e21da00dc00b0012210c24c85110c2e096c41840138016002400688670026006c42d839506d219041b68223109d004e005800910ce0034288887700a2034c42d400d80160024427831d10e5002e0068009001600cc01a8013006e0dba006c009091e00e4288800c8073002c0198013006f016c01c4033806600d4004836f007900ce01e83d3007a0f1c009800b00660e3c0788145027e17a4065804b006a00da025c03d006a004c004800106dd00f60048013006a00f4026804b091e1bfc2a88700809b1bfc380851500bd00360068616807b004c005800907ba03c4019813f028a17a41c7800101961f3c1e7815a806b004c0058009003601cc234848f06aa0f34381401b978a04ea009c0090016004c00d836f0012002c009801b006a0f4c42c403581e2002c00480130036100c1e3813f023a10a4299851106f62e64320863f030a314c1218231068a05e4414401b878e14cc29b8509075611a407c83610522034c383826505da15ea009c01b0016002401e8035091e0ea4009883f04be1c1c3e5816b10f21e0c253821d0b8d) (q (ReplayFast.packedGroup 6 0x3ac13f402b80562f2a00fc9ad178a25dc3dc823300f20d8c1f281dd046e1a741d986630426086c0b8803105b2007a03cc25b11a101b619881ea802300442d5401d98b61ee410e8105137600b440d401b937626e42e5898b0b9a2fac2cf85430a360b5c25b89908033248c3dc855313720064038808f10360854156887a80330f74491825b075e022c08e801900c603dc00d85cd04de084408f806c80370f344dc892304b62fac13d84dd09be007400d40198f72206c0648563042a006403c814081170ebc4dc892304b6022c00e806301ee0f340c1408b8a3a21ea044c923003a01c44d6877304b60f64075805b13222f144bb805f05ba022a02dcc4d0057198c629808a803b0f3404883af1246096c00e89ad012a05342a784e10cc605c407b83b4803b248c00e8091075e03240db892304b6128402d899100661dcc278853b00aa08440f4802b0111024624789b880b7154c06484a107c601c40238977079607ac0db89b91246096c131805b042207a4015809d00aa1dca02dc66708ee2e8200ec7b91372096c4dd801d094e087429689910cce173426e805b07961dcc1988976811f1284059408b81e2013c43d408780122422032c50500c901c60048070810b0a64010407180e2021c042886113ea010e07e83ab0085021604388110f66021410a8912810b021c40888c304ba02144ce87b3030e1264285810d134d021e0388087011625aa043c8c30f6602144ce84990a160f4c04780871351023e437808f118602144ce84990a1612840658912811f02144ce808f12d60a744fa8185118612642858091057604d44894091810a267424c8366811f01c4045cbc5130a21bc46180711226096c07f8085133a1264285899b10c20032042c071010a06543d9800103aa26a44b589f5092a14344618087800e244a042c0871022230c4d381b9010a26a4253825d09961ecc10b808b13ea0ae417781d881171ecc40888c3134e06e4265807103aa06140738912810f02144d489a7094e2044461825d09be03844374085800201c2041c50b093201645d085fb176a15b427680de80f7098c5244073863e0082038c0090ec501b60168553094215e4045812080c3237425388da805f0abc14e82bb04c9008600488ed0042096c4524021805e056c47688530042087433a895a805f00bc3a0404d80c20132017c001005d01360e18195009a112c217808480c3065400080db036a0184036822500f6045a036c4a300c2038c2378009000201c4105807b17aa1b8c0398b2300da2cda039c04b033e1c2a038c17b035606a418884d680c3018421780710bee0214047406f801223ea036c1b31541015e02b843e803b096c00e4005891a12bc002406b83f61152032c4530c01018e075800303c1017e286845e80b7122c13d40578012015a02cc50b01a1015e34086a30d5a016402d8c3904b6017c36180470d7e14341e982770abe126402b86da80bf016c2e085f900be1afc11186bc80bf016402d85c50592017c09c86c680bf01ac03781530d7e011c11586c280b71ab4035806d0b25016634f86d10d5a1474035806d0d4603bc20681ee80af000c369404984b6003a023c0f90c3a2f140048741063a1db2022c25b087101060a1809a807b12440b240358f861e6c01a87b5007a0e8c010403d806a15543da856507ca1ec437080b3091204a43c74039879a102a01bc041010d007e1e58478802b007c00a40298a4a00a201ac6e107ba1f0c2c380f1027e04743c3879b18a6043c3c740178a62005c0e2402180121e7a00ec21d01e5006e247860a803300ec12f81f30b99003e00488ca800f08741b9400586ee0ad42354003893e048c004800f000a11bc001804b00021dec3a087510ec6001c14b81510c5617e4032838f0835003e00181c8800f1dec16d8762800b127c2a980070752001427985790012136c1088098800b098c00383ab093e00642248bbb001e0a9c010844b13861634002823c8033001c27d83ab093e10b42a9804709b6151c0bb813c801f035c22540078836000e1718553003600dc0af8005000610543d64003803200dc237812d093e154c26b8019006e006c237812d02ba05640528007028e007417183e10aa600240b38423001e041c1ed800301da00d41598b21168e2c1c58082f9017606740cf8124806f001c00c846f028e006c00e83e1093e154c0488317006e00240b3810700720f6c20a80ed006a0acc5ba80a1059e00fc5b64039800e006c20080a90aa60b8c13380050f5900d6025895b025e252200cc007006a127c2a980190036127c2a980a706a2078a00dc007093e154c031801b08de00dc09684d6806f0c5c26b401b800e018c24f855309b50066048860c800f006401a805b0aa600741fb83f5093e0b8c00381e3000201140bb8009006e00e406e855300be06d40df81771332000404f804b024e0f84099810b003614641f8403985c6111462f82e916c100de2a9803701a9006624f82e3006a001c0678019182600fc22680378752044405640198aa6127c26b82e3006a016c00383f5097a0834051805f03c6000400c8009013e03740998149006e105409d4037893e00dc04b83fb0596015a00cc3f505c600d40038553093e135c0f18001088a0b8c051815700121d0401c822f00b1001e2928779085a273c237849f003200f430e81a3000d) (ReplayFast.packedGroup 6 0xb4004850b0d92038a00fc4ff013a114c028400d800a011c00680ae8037007400d4005800a007c06f8029003e00b4024850d012a038c0038090805300c400fc049000a007c014809f0142023c10e802700c20552014c0ef003f001400f807301cd007e0028049003e025c05980790a1a0f4c003401f803e02c400280f105fe04740878c530b9a0f4c01582870065007e002807101e2012400f850d00e600aa00fc25b03be17c2002c005012200f4002801f0033028c0074005807a01340028029018a07ac0248009039a00c4194805b005a08cc28e809501fe2e6c2148018805300f4002804d03d6002400f802900de03b405a832907ca08cc28e83030852009a014c0b1009200e412d827b0b9a00a4057804500ad00a6078813f023a029200fc263002e0152002c03d009a07ac024805f01620014037825b006209dc01c8c3901e2013c0594005804e00f402f8075009a002414e802f01ee02240768069030a06340c9819b0a8a01ac30c80c5131616d405a851d046600145e5824900960f84080801f005101a601e805f005e03b4024804d001210a414e83d3070617ec06c8619018a021c4c585b5011203dc05a89d90a3a08cc00282470a9a08e40258199094a062c0408432805f00f402680090092096c017404d8942013202fc0750aa602dc4e5403d807a00c401e805f009201a4016839d0a1a09fc16e808b016901a61ce850d01ae00b413d85cd020a024201ec00100be002401e81eb00120124034851d017e017c1e9827f05ba022c14e8082811703bc0548465004d01a6034800103d501a605f805f0116002401e83d300d100f6056809b00de061c01e8026811702fc00180b100d3027c024827b0b9a026402f81050169017e02480890066022c12f805f05ba023c03c85ad004d0136034804c80d701bc035808681772a5c0618b1281730024053c4ef004d02961e483e504b6029c12984e7017101c601c8049891e009a01cc07107ba0f7c01c804900de03b4286816301690126024803900e20f7c05d80a50a1a137401580330a9e198429640bb807201c41ef800103d60124052c3c7185a139c05d405781f6143419480ba809300e41ee807107be0f1c1f280ed001e03ec286804904fe0b7c057852d014a000402b80088093126424a80090002029201cc3dd00e201241f283dd00920f7c03880c90136027c0ee866302e200e401340c987ba012412d80c909020022064c25b07be01bc1ee804900e20a7403780b514260582024c04901d9015e038832909320f7428583c700b20b7c05d804587ca0fbc1f680f901da011462d82130436015a05dcb9d004d00d601d8034803702ec00d402185aa0082061c2cd004103061d78b8880e30f6403840bb87ae01c205bc3d500e101d6298807080230d2400840698bee01d2014c0690051029e05b83b680c70f44057402d81ba04342348106801b01e4006808c804f00b401380db00c5009e01380cf01aa00b406180a3863a0082013c027005a018c02380bb01a6087406a800b0196053c051406380c601cc067406381aa029c01680010012180c285806300e2028c06083c90187083c06540638002180c05380a3005a0004004850b01820f4409c80ca805b00b4084802d09120324031804d01d5018e085802d805a029c068850d00c6028c060c0d304be09ec2e68105004d018e1e980d0805b03441e980d1004e034c05180c100c601c4286827b0872001c33180cf005a032c2068bcb0199018e06880630186032c28680cd0a3a03040a640c381d6042c084848901920132031c0630186180c001881e8187034c03180a704be03441e5850d04f6173401381050145018e03180a28173198c2a7406381a20f2c28680cd039a034c0618063003308cc28e825b04f609dc6168373008a16dc61c83ef07da02e4123813117010026004801880c3002403040638012018a03ac00900e9012e004804a81d7002407540dd80120372062c0090189004e00480128183002406040bf801202fa074c00901d104360048566821700240f0410980122662083c009080903fe004867c81f3002436640f780121aba07ac009132903ce00488ba81df002444940ed80122472073c0091255038e00486e281c300243b640df80121df206bc0090ded0356004877a81a7002449440d1801225f2067c00913810336004887e819700244d840c980121b62061c0090dad02ee0048992816b002442240b38012217a057c0090f6d02b600488088157002441140a980121fda053c0091041029600489b28147002446d40a18012237204fc0091065026e00488b0813300243e840978012220204ac0090e610246004871e811f00243c8408d80121eaa045c0090f010226004879c80f300243c4406d80121d6202dc0090e1500ce00487a4806300243a8402b801225fa013c0090f81007e0468070803b0ccc038401b82d201c200cc923003a1dcc3dc801b00e2234412d8019137614b416f801f066201b44bb83cb015e09fa00fc7b911a200743b980191376087400d8991006614ea00ec773135a007c4c8851b189a21ec3318c5311a2096c044833c802b009c00a401b8ee6248c1ec88d10036007c015401b91a2248c00c801b003900ae4c8805b1359008e0118570803f21ec4688079178a07ac058801f00e20f6419c802b07c2069408e8c4105ba))) (q (ReplayFast.packedGroup 4 0x2400580410032009c148825b09dd003e0078028801b0034005c0c5005a002a006c005003a001c009800d0012011c2ef8291002216fc1c78019002a14cc03180170a9e0f8400d84970a7d005e33186650cd6186c17b82df06ce00840d98c5a802b004c12d80b88017002404280a6800f001c2a9800507b6098c00b89cb001e00b405f8603008e16fc004850b07560172003c015000a002c003401582fa004c004850b001e02fc074802d1741004e04a80050026002c00a40138026005605180ec802702540218004801b0034007800d000a01041318023004a004c015801f06e2010403f803f01fa050c00a806513e60f7c1588343027613440618aa914fe07d405e853f0226110c05d8a8d1566052c063805305ca0392015c005008201fc01f80c3156d008e0068005028603f400a80650a5d003e0028047008603f40a183df002214e40a280370126093403e81c70046177c060835700ee006a006c0910052001c004850b005a03140248277131609d415d805905ba12fc0e68005008e02142df846b185a15342fd84ef06ce0c1c276816d05020942003c095018a05f4016800d0012142c002804709e203d4079800701190036002801d001a02841908221001d0036002801d018a05f4004850b005a0884006800701bd00a606b80950c06) (q (ReplayFast.packedGroup 2 0x1c0048003000203840028047001600041f3806c8017002c0008005008e16fc2a7866b05be025401d80e28017000406b40098012207c000839d005a09ec03985cd01ce00d40554009845203a403d4001800a001c1ef8001069207540c880e9045204ac08c84470206019a003c00f000a001c00683cd0026) (ReplayFast.packedGroup 0 0x2800701b6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20911 : (runProg 6 (evenMask 217) (s20911,get4 s20911 0) p20911).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4173 := (m.poolC true [19, 52] [2] 0 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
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
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6357 := (m.poolC false [17, 23] [57] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [23, 33] [57] 0 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h14 h28 h31 h38 h40 h52 h63 h64 h76 h80 h84 h90 h92 h93 h94 h100 h102 h104 h117 h127
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u91 := (R u92 (R u90 (R u76 Z1423 76) 90) 92)
  have u96 := (R u92 (R u90 (R u76 Z1432 76) 90) 92)
  have u124 := (R u92 (R u90 (R u76 Z1436 76) 90) 92)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s20911 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5268,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z1163 71),Z6204,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2453 u127 127),Z3722⟩,⟨⟨Z290,(R (R Z5506 u91 91) u124 124),Z290,Z290⟩,⟨(R u1 Z1678 1),Z6740,(R u1 Z1678 1),(R u1 Z1678 1)⟩,(R Z2740 u61 61),(R (R Z4115 u14 14) u124 124)⟩,⟨⟨Z493,(R Z5619 u96 96),Z493,Z493⟩,⟨(R u7 Z1990 7),Z7277,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u121 Z2961 121),(R (R Z4957 u14 14) u91 91)⟩,⟨⟨(R u65 Z854 65),Z5790,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2234,Z3385,(R (R Z5071 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5308 u117 117) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1205,(R Z6308 u80 80),Z1205,Z1205⟩,(R (R Z2505 u80 80) u104 104),Z3782⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5528 u93 93) u100 100) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1746,(R Z6809 u31 31),Z1746,Z1746⟩,(R u126 Z2813 126),(R (R Z4374 u93 93) u100 100)⟩,⟨⟨Z618,(R Z5640 u96 96),Z618,Z618⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z7473 u80 80),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,(R u57 Z3033 57),(R (R (R Z4979 u14 14) u96 96) u100 100)⟩,⟨⟨Z938,Z5829,Z938,Z938⟩,Z2256,Z3498,(R Z5148 u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5438 u91 91) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 (R u90 Z1328 90) 92),(R Z6460 u31 31),(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,Z2589,Z3859⟩,⟨⟨(R u71 Z363 71),(R Z5563 u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1814 u100 100),(R Z6867 u52 52),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2882,Z4594⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5677 u100 100),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u121 Z2128 121),Z7605,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3201 126),(R (R (R Z5000 u14 14) u100 100) u124 124)⟩,⟨⟨Z1046,(R (R Z5869 u117 117) u124 124),Z1046,Z1046⟩,Z2342,Z3593,(R (R (R Z5188 u84 84) u117 117) u124 124)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z5473 u91 91),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R (R Z1600 u91 91) u93 93) u96 96),(R Z6589 u31 31),(R (R (R Z1600 u91 91) u93 93) u96 96),(R (R (R Z1600 u91 91) u93 93) u96 96)⟩,Z2658,Z3881⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),(R (R Z5589 u96 96) u100 100),(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z7143 u31 31) u52 52),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,(R u57 Z2936 57),(R (R Z4918 u14 14) u84 84)⟩,⟨⟨(R Z754 u80 80),Z5755,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R Z2188 u122 122),(R Z7775 u31 31),(R Z2188 u122 122),(R Z2188 u122 122)⟩,Z3324,(R (R Z5032 u14 14) u117 117)⟩,⟨⟨Z1105,Z6040,Z1105,Z1105⟩,Z2401,Z3651,(R (R Z5231 u93 93) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5275 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1171 71),(R Z6228 u52 52),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R u40 Z2459 40),Z3738⟩,⟨⟨(R u7 Z309 7),(R (R Z5514 u93 93) u96 96),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u65 Z1695 65),Z6751,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2772,(R (R Z4173 u84 84) u117 117)⟩,⟨⟨(R u76 Z526 76),(R (R Z5623 u96 96) u124 124),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u7 Z1996 7),(R Z7404 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u62 (R u57 Z2966 57) 62),(R (R (R Z4962 u14 14) u91 91) u117 117)⟩,⟨⟨Z880,(R Z5798 u117 117),Z880,Z880⟩,Z2239,Z3413,(R (R (R Z5100 u84 84) u91 91) u124 124)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5421 u91 91) u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1230 u84 84) u96 96),Z6357,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,(R u57 Z2512 57),Z3803⟩,⟨⟨(R u71 Z332 71),(R Z5544 u93 93),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z6830 u31 31),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,(R u63 Z2830 63),(R (R Z4422 u96 96) u100 100)⟩,⟨⟨Z626,(R (R (R Z5648 u96 96) u117 117) u124 124),Z626,Z626⟩,⟨(R u57 Z2089 57),Z7511,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3092 u52 52) u64 64),(R (R Z4984 u14 14) u96 96)⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R Z5835 u124 124),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,(R u76 Z2275 76),Z3519,(R Z5158 u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5445 u91 91) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1364 u28 28) u31 31),(R Z6497 u31 31),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,(R Z2607 u122 122),Z3863⟩,⟨⟨(R u1 Z392 1),(R (R Z5568 u93 93) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1822,(R Z6881 u52 52),Z1822,Z1822⟩,Z2909,Z4654⟩,⟨⟨(R u7 Z707 7),(R (R Z5685 u100 100) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z2149,Z7627,Z2149,Z2149⟩,(R u63 Z3228 63),(R Z5015 u14 14)⟩,⟨⟨(R (R Z1074 u93 93) u117 117),Z5964,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,(R u62 Z2351 62),Z3613,(R Z5215 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5479 u91 91) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),Z6632,(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,Z2663,Z3885⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5594 u96 96) u100 100) u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u40 (R u38 Z1925 38) 40),Z7157,(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,(R u57 Z2941 57),(R (R Z4924 u14 14) u96 96)⟩,⟨⟨Z811,Z5761,Z811,Z811⟩,⟨Z2206,(R (R Z7792 u31 31) u52 52),Z2206,Z2206⟩,Z3333,(R (R Z5038 u14 14) u117 117)⟩,⟨⟨(R Z1126 u94 94),Z6056,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u63 Z2411 63),Z3672,(R Z5237 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5290 u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1182,Z6248,Z1182,Z1182⟩,(R u40 Z2472 40),Z3754⟩,⟨⟨(R u71 Z319 71),(R (R Z5518 u93 93) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1712,Z6757,Z1712,Z1712⟩,(R u62 Z2781 62),(R (R Z4184 u84 84) u124 124)⟩,⟨⟨(R u92 (R u76 Z580 76) 92),(R Z5629 u96 96),(R u92 (R u76 Z580 76) 92),(R u92 (R u76 Z580 76) 92)⟩,⟨(R u71 Z2019 71),(R (R Z7453 u31 31) u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z4969 u14 14) u93 93)⟩,⟨⟨(R u90 Z899 90),(R Z5805 u124 124),(R u90 Z899 90),(R u90 Z899 90)⟩,Z2243,Z3425,(R (R (R Z5113 u84 84) u93 93) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5427 u91 91) u93 93) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1235,Z6392,Z1235,Z1235⟩,(R u121 Z2542 121),Z3825⟩,⟨⟨(R u7 Z336 7),(R (R Z5549 u93 93) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1765,(R Z6849 u31 31),Z1765,Z1765⟩,Z2848,(R Z4482 u100 100)⟩,⟨⟨(R Z649 u93 93),(R Z5665 u100 100),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u121 Z2112 121),Z7548,(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R Z4989 u14 14) u96 96) u124 124)⟩,⟨⟨Z976,(R (R Z5848 u117 117) u124 124),Z976,Z976⟩,Z2302,Z3531,(R Z5169 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5451 u91 91) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1469 u31 31) u61 61),Z6509,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,Z2613,Z3873⟩,⟨⟨(R u1 Z405 1),(R (R Z5575 u93 93) u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u40 Z1831 40),Z7046,(R u40 Z1831 40),(R u40 Z1831 40)⟩,Z2922,(R Z4667 u124 124)⟩,⟨⟨(R u7 Z720 7),(R (R Z5691 u100 100) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z2164,(R Z7701 u31 31),Z2164,Z2164⟩,(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z5019 u14 14) u124 124)⟩,⟨⟨Z1079,Z5988,Z1079,Z1079⟩,(R u62 (R u38 Z2362 38) 62),Z3617,(R (R Z5220 u91 91) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5488 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),Z6664,(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,(R (R (R Z2716 u84 84) u100 100) u124 124),(R (R Z4072 u14 14) u96 96)⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z5609 u96 96),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨(R u38 Z1931 38),(R Z7239 u31 31),(R u38 Z1931 38),(R u38 Z1931 38)⟩,(R (R u57 Z2948 57) u61 61),(R Z4931 u14 14)⟩,⟨⟨(R u1 Z828 1),Z5771,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z2212,Z7827,Z2212,Z2212⟩,Z3351,(R Z5044 u14 14)⟩,⟨⟨(R u7 Z1132 7),(R Z6136 u31 31),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2423,Z3696,(R Z5242 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5299 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1197,Z6272,Z1197,Z1197⟩,(R Z2501 u104 104),Z3775⟩,⟨⟨(R u71 Z324 71),(R (R Z5524 u93 93) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u38 Z1724 38),(R Z6786 u80 80),(R u38 Z1724 38),(R u38 Z1724 38)⟩,(R u62 (R u38 Z2789 38) 62),(R (R Z4322 u91 91) u100 100)⟩,⟨⟨(R u92 (R u76 Z592 76) 92),(R (R Z5634 u96 96) u117 117),(R u92 (R u76 Z592 76) 92),(R u92 (R u76 Z592 76) 92)⟩,⟨(R Z2024 u104 104),(R (R (R Z7459 u31 31) u52 52) u80 80),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z4974 u14 14) u93 93)⟩,⟨⟨Z917,Z5820,Z917,Z917⟩,Z2248,Z3469,(R (R (R Z5123 u84 84) u96 96) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5434 u91 91) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z6424,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,(R Z2581 u52 52),Z3835⟩,⟨⟨(R u7 Z342 7),(R Z5556 u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1790,(R Z6855 u31 31),Z1790,Z1790⟩,(R (R Z2873 u117 117) u127 127),(R Z4502 u100 100)⟩,⟨⟨Z687,(R (R Z5670 u100 100) u124 124),Z687,Z687⟩,⟨(R u121 Z2121 121),Z7581,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z4995 u14 14) u100 100)⟩,⟨⟨Z1032,(R (R Z5858 u117 117) u124 124),Z1032,Z1032⟩,(R Z2320 u61 61),Z3575,(R (R Z5181 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5467 u91 91),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1473 u31 31) u61 61),(R Z6572 u31 31),(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩,Z2643,Z3877⟩,⟨⟨(R u65 Z424 65),(R (R Z5581 u93 93) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u38 Z1873 38),(R Z7119 u31 31),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R Z2929 u104 104),(R (R Z4716 u117 117) u124 124)⟩,⟨⟨(R u71 Z746 71),(R (R Z5700 u100 100) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z2180,(R Z7716 u52 52),Z2180,Z2180⟩,Z3319,(R (R Z5027 u14 14) u124 124)⟩,⟨⟨Z1100,Z6004,Z1100,Z1100⟩,(R u126 Z2384 126),Z3644,(R Z5227 u93 93)⟩⟩,⟨⟨⟨Z247,(R Z5496 u91 91),Z247,Z247⟩,⟨(R u1 Z1668 1),(R Z6712 u52 52),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2729,(R Z4094 u14 14)⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R Z5614 u96 96),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R (R Z7263 u31 31) u52 52),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R u121 Z2957 121),(R (R (R Z4952 u14 14) u91 91) u93 93)⟩,⟨⟨(R u65 Z847 65),(R Z5781 u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z2221,Z7837,Z2221,Z2221⟩,Z3373,(R (R Z5051 u14 14) u117 117)⟩,⟨⟨(R u7 Z1145 7),Z6184,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2448 u127 127),Z3710,(R Z5248 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5270,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z1165 71),Z6208,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2454,Z3733⟩,⟨⟨(R Z295 u102 102),(R (R (R Z5509 u93 93) u96 96) u100 100),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u65 Z1689 65),Z6741,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2741 u61 61),(R (R Z4116 u14 14) u124 124)⟩,⟨⟨(R Z514 u12 12),(R Z5620 u96 96),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u7 Z1992 7),(R Z7366 u31 31),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u121 Z2962 121),(R (R Z4958 u14 14) u91 91)⟩,⟨⟨(R u65 Z856 65),(R Z5792 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2236,Z3386,(R (R Z5096 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5310 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1212,(R (R Z6316 u31 31) u80 80),Z1212,Z1212⟩,(R (R Z2506 u80 80) u104 104),Z3784⟩,⟨⟨(R u71 Z329 71),(R (R Z5529 u93 93) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1758,Z6811,Z1758,Z1758⟩,(R u126 Z2816 126),(R (R Z4415 u93 93) u124 124)⟩,⟨⟨(R Z620 u14 14),(R (R Z5641 u96 96) u124 124),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u40 Z2055 40),(R Z7492 u31 31),(R u40 Z2055 40),(R u40 Z2055 40)⟩,(R u57 Z3034 57),(R (R Z4981 u14 14) u96 96)⟩,⟨⟨Z940,(R Z5830 u124 124),Z940,Z940⟩,Z2259,Z3501,(R Z5150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5439 u91 91) u96 96) u117 117),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z6468,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,Z2590,Z3860⟩,⟨⟨(R u71 Z366 71),(R (R Z5564 u93 93) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1815 u100 100),Z6868,(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u40 Z2888 40),(R Z4615 u124 124)⟩,⟨⟨(R Z703 u94 94),(R (R Z5678 u100 100) u124 124),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z2136,Z7614,Z2136,Z2136⟩,(R u126 Z3202 126),(R Z5012 u14 14)⟩,⟨⟨Z1049,Z5874,Z1049,Z1049⟩,Z2344,Z3594,(R (R Z5190 u84 84) u124 124)⟩⟩,⟨⟨⟨Z164,(R Z5474 u91 91),Z164,Z164⟩,⟨(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127),(R Z6592 u31 31),(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127),(R (R (R (R Z1601 u91 91) u93 93) u96 96) u127 127)⟩,Z2660,Z3882⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R Z5590 u96 96) u100 100),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨(R (R Z1921 u102 102) u117 117),Z7145,(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,(R u57 Z2937 57),(R (R (R Z4919 u14 14) u84 84) u124 124)⟩,⟨⟨Z778,(R Z5757 u117 117),Z778,Z778⟩,⟨Z2189,(R Z7778 u31 31),Z2189,Z2189⟩,Z3326,(R (R Z5034 u14 14) u124 124)⟩,⟨⟨Z1114,(R Z6044 u80 80),Z1114,Z1114⟩,Z2402,Z3654,(R Z5232 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5278,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1172 71),Z6232,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2461,Z3739⟩,⟨⟨(R u7 Z314 7),(R (R Z5515 u93 93) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u65 Z1698 65),Z6753,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 Z2774 62),(R (R Z4175 u84 84) u117 117)⟩,⟨⟨(R Z545 u91 91),(R Z5625 u96 96),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u7 Z1997 7),(R Z7416 u80 80),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u62 (R u57 Z2970 57) 62),(R (R (R Z4964 u14 14) u91 91) u124 124)⟩,⟨⟨(R Z885 u26 26),Z5799,(R Z885 u26 26),(R Z885 u26 26)⟩,Z2240,Z3415,(R (R (R Z5103 u84 84) u93 93) u100 100)⟩⟩,⟨⟨⟨Z35,(R (R Z5423 u91 91) u93 93),Z35,Z35⟩,⟨(R Z1231 u84 84),Z6360,(R Z1231 u84 84),(R Z1231 u84 84)⟩,(R u57 Z2518 57),Z3805⟩,⟨⟨(R u71 Z333 71),(R Z5545 u93 93),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1762 u100 100),Z6832,(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R u63 Z2833 63),(R (R Z4423 u96 96) u100 100)⟩,⟨⟨Z629,(R (R Z5650 u96 96) u124 124),Z629,Z629⟩,⟨(R u57 Z2095 57),Z7515,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4985 u14 14) u96 96)⟩,⟨⟨(R (R Z968 u84 84) u91 91),(R Z5839 u117 117),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,(R u76 Z2281 76),Z3521,(R (R Z5163 u84 84) u124 124)⟩⟩,⟨⟨⟨Z88,(R (R Z5447 u91 91) u100 100),Z88,Z88⟩,⟨(R Z1365 u28 28),(R Z6500 u31 31),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R Z2608 u122 122),Z3864⟩,⟨⟨(R u1 Z395 1),(R (R Z5570 u93 93) u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u40 Z1823 40),(R (R Z6937 u31 31) u80 80),(R u40 Z1823 40),(R u40 Z1823 40)⟩,Z2911,Z4662⟩,⟨⟨(R u7 Z710 7),(R Z5687 u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z2151,(R Z7634 u31 31),Z2151,Z2151⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z5016 u14 14)⟩,⟨⟨(R (R Z1075 u93 93) u117 117),Z5968,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,(R u62 Z2354 62),Z3614,(R Z5216 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5481 u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1605 u91 91) u93 93) u127 127),Z6644,(R (R (R Z1605 u91 91) u93 93) u127 127),(R (R (R Z1605 u91 91) u93 93) u127 127)⟩,Z2664,Z3886⟩,⟨⟨(R u90 Z472 90),(R (R Z5595 u96 96) u100 100),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z7179 u31 31),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,(R u57 Z2945 57),(R (R Z4925 u14 14) u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z5766 u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2207,Z7799,Z2207,Z2207⟩,Z3335,(R Z5039 u14 14)⟩,⟨⟨(R Z1127 u94 94),Z6057,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u63 Z2413 63),Z3689,(R Z5238 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5292,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1187,(R Z6260 u31 31),Z1187,Z1187⟩,(R Z2477 u64 64),Z3756⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5519 u93 93) u96 96) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u38 Z1718 38),Z6760,(R u38 Z1718 38),(R u38 Z1718 38)⟩,(R u62 Z2783 62),(R Z4206 u100 100)⟩,⟨⟨(R u92 (R u76 Z582 76) 92),(R (R Z5630 u96 96) u124 124),(R u92 (R u76 Z582 76) 92),(R u92 (R u76 Z582 76) 92)⟩,⟨(R u71 Z2021 71),(R (R Z7454 u31 31) u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3020 57),(R (R Z4970 u14 14) u93 93)⟩,⟨⟨(R u90 Z907 90),(R (R Z5812 u117 117) u124 124),(R u90 Z907 90),(R u90 Z907 90)⟩,Z2244,Z3427,(R (R Z5118 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5429 u91 91) u93 93) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u57 Z1248 57),Z6404,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u121 Z2547 121),Z3829⟩,⟨⟨(R u7 Z339 7),(R Z5552 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1773,(R Z6850 u31 31),Z1773,Z1773⟩,Z2857,(R Z4486 u100 100)⟩,⟨⟨(R Z650 u93 93),(R Z5666 u100 100),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u121 Z2115 121),Z7561,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 Z3191 62),(R (R Z4992 u14 14) u100 100)⟩,⟨⟨Z982,(R Z5850 u124 124),Z982,Z982⟩,Z2310,Z3545,(R (R Z5170 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5452 u91 91) u100 100) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1470 u31 31) u61 61),Z6512,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,Z2632,Z3874⟩,⟨⟨(R u65 Z418 65),(R (R Z5577 u93 93) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u40 Z1836 40),(R Z7075 u80 80),(R u40 Z1836 40),(R u40 Z1836 40)⟩,(R Z2925 u104 104),(R Z4687 u124 124)⟩,⟨⟨(R u7 Z723 7),(R (R Z5694 u100 100) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z2171,(R Z7704 u31 31),Z2171,Z2171⟩,(R u126 Z3304 126),(R Z5021 u14 14)⟩,⟨⟨Z1080,(R Z5996 u31 31),Z1080,Z1080⟩,(R u62 (R u38 Z2365 38) 62),Z3619,(R (R Z5223 u93 93) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5490 u91 91) u117 117),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6672,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,(R (R (R Z2717 u84 84) u100 100) u124 124),(R Z4081 u14 14)⟩,⟨⟨(R u76 Z479 76),(R Z5610 u96 96),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u40 (R u38 Z1937 38) 40),Z7241,(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,(R u121 Z2954 121),(R (R Z4933 u14 14) u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z5772 u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2213,(R Z7828 u52 52),Z2213,Z2213⟩,Z3352,(R (R Z5045 u14 14) u124 124)⟩,⟨⟨(R u7 Z1135 7),Z6172,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2428,Z3706,(R (R Z5243 u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5301 u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1199,Z6292,Z1199,Z1199⟩,(R (R Z2502 u80 80) u104 104),Z3776⟩,⟨⟨(R u71 Z325 71),(R (R Z5525 u93 93) u100 100),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1726,(R Z6789 u80 80),Z1726,Z1726⟩,(R u62 Z2790 62),(R (R Z4323 u91 91) u100 100)⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5635 u96 96),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z7461 u80 80),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,(R u63 (R u57 Z3030 57) 63),(R (R (R Z4975 u14 14) u93 93) u117 117)⟩,⟨⟨Z922,(R Z5821 u124 124),Z922,Z922⟩,Z2250,Z3470,(R (R Z5124 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5435 u91 91) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z6428,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,(R Z2582 u52 52),Z3837⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z5557 u93 93) u124 124),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1791,Z6856,Z1791,Z1791⟩,(R (R Z2875 u117 117) u127 127),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨Z696,(R Z5673 u100 100),Z696,Z696⟩,⟨(R u121 Z2123 121),Z7584,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 Z3195 126),(R (R Z4996 u14 14) u100 100)⟩,⟨⟨Z1038,(R Z5860 u124 124),Z1038,Z1038⟩,(R Z2321 u61 61),Z3579,(R Z5184 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5469 u91 91) u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u62 Z1504 62),(R Z6576 u31 31),(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2645,Z3878⟩,⟨⟨(R u65 Z430 65),(R (R (R Z5582 u93 93) u117 117) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u38 Z1879 38),Z7121,(R u38 Z1879 38),(R u38 Z1879 38)⟩,(R Z2930 u104 104),(R Z4723 u124 124)⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5703 u100 100) u117 117) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z2185 u122 122),Z7727,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3320,(R Z5029 u14 14)⟩,⟨⟨Z1101,Z6008,Z1101,Z1101⟩,(R u126 Z2386 126),Z3645,(R Z5228 u93 93)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R (R Z5497 u91 91) u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u1 Z1672 1),Z6731,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2732,(R (R Z4108 u14 14) u117 117)⟩,⟨⟨(R u90 Z483 90),(R (R Z5615 u96 96) u124 124),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z7265,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R u121 Z2958 121),(R (R (R Z4953 u14 14) u91 91) u96 96)⟩,⟨⟨(R u65 Z849 65),(R Z5783 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2224,Z7850,Z2224,Z2224⟩,Z3375,(R (R (R Z5052 u14 14) u117 117) u124 124)⟩,⟨⟨(R u7 Z1148 7),Z6188,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R Z2450 u127 127),Z3713,(R Z5251 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5273 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z1167 71),Z6212,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2455,Z3735⟩,⟨⟨(R Z296 u102 102),(R (R Z5511 u93 93) u96 96),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u65 Z1692 65),Z6744,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2743 u61 61),(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R Z515 u12 12),(R (R Z5621 u96 96) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u7 Z1993 7),(R Z7367 u31 31),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2963 121),(R (R Z4959 u14 14) u91 91)⟩,⟨⟨Z864,(R Z5794 u124 124),Z864,Z864⟩,Z2237,Z3388,(R (R (R Z5098 u84 84) u91 91) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5418 u91 91) u93 93) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1224,(R Z6340 u80 80),Z1224,Z1224⟩,Z2507,Z3789⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5530 u93 93) u100 100) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1759 u100 100) u102 102),Z6814,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,Z2825,(R (R Z4416 u93 93) u124 124)⟩,⟨⟨(R Z621 u14 14),(R (R Z5645 u96 96) u124 124),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z2083,Z7494,Z2083,Z2083⟩,(R u121 Z3058 121),(R (R Z4982 u14 14) u96 96)⟩,⟨⟨(R (R Z964 u84 84) u91 91),(R Z5832 u117 117),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,Z2269,Z3505,(R (R Z5155 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5441 u91 91) u96 96) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1355,Z6484,Z1355,Z1355⟩,Z2602,Z3861⟩,⟨⟨Z387,(R Z5566 u93 93),Z387,Z387⟩,⟨(R Z1816 u100 100),Z6878,(R Z1816 u100 100),(R Z1816 u100 100)⟩,(R (R Z2900 u52 52) u64 64),Z4624⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5681 u100 100),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z2141,(R Z7616 u52 52),Z2141,Z2141⟩,(R u126 Z3207 126),(R Z5013 u14 14)⟩,⟨⟨(R Z1072 u117 117),(R Z5918 u31 31),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2346,Z3595,(R (R Z5208 u91 91) u93 93)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5475 u91 91),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127),(R (R Z6596 u31 31) u52 52),(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127),(R (R (R (R Z1602 u91 91) u93 93) u96 96) u127 127)⟩,Z2661,Z3883⟩,⟨⟨(R (R (R Z463 u12 12) u14 14) u26 26),(R (R Z5591 u96 96) u100 100),(R (R (R Z463 u12 12) u14 14) u26 26),(R (R (R Z463 u12 12) u14 14) u26 26)⟩,⟨(R (R Z1922 u102 102) u117 117),Z7154,(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,(R u57 Z2939 57),(R (R Z4922 u14 14) u91 91)⟩,⟨⟨(R (R Z779 u12 12) u14 14),Z5758,(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z2196,(R Z7783 u31 31),Z2196,Z2196⟩,Z3327,(R Z5036 u14 14)⟩,⟨⟨Z1118,Z6048,Z1118,Z1118⟩,(R u63 Z2404 63),Z3663,(R (R Z5233 u93 93) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5281 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z1174 71),Z6240,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u40 Z2463 40),Z3741⟩,⟨⟨(R u7 Z317 7),(R (R Z5516 u93 93) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u65 Z1701 65),(R Z6755 u31 31),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u62 Z2777 62),(R Z4178 u84 84)⟩,⟨⟨(R u76 Z574 76),(R Z5626 u96 96),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u71 Z2016 71),(R (R Z7435 u31 31) u80 80),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u62 (R u57 Z2971 57) 62),(R (R (R Z4966 u14 14) u93 93) u96 96)⟩,⟨⟨(R u90 Z895 90),(R Z5800 u124 124),(R u90 Z895 90),(R u90 Z895 90)⟩,Z2241,Z3422,(R (R (R Z5111 u84 84) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5424 u91 91) u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1233 u84 84) u96 96),(R Z6368 u31 31),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,(R u121 Z2535 121),Z3806⟩,⟨⟨Z334,(R (R Z5547 u93 93) u117 117),Z334,Z334⟩,⟨(R Z1763 u102 102),Z6835,(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u63 Z2834 63),(R (R Z4463 u96 96) u124 124)⟩,⟨⟨Z632,(R Z5663 u100 100),Z632,Z632⟩,⟨(R u57 Z2099 57),Z7518,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R (R Z3094 u28 28) u64 64),(R (R Z4986 u14 14) u96 96)⟩,⟨⟨Z971,(R Z5841 u124 124),Z971,Z971⟩,(R (R Z2289 u100 100) u124 124),Z3525,(R Z5165 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5448 u91 91) u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1455,Z6501,Z1455,Z1455⟩,(R Z2611 u122 122),Z3866⟩,⟨⟨(R u1 Z398 1),(R (R Z5573 u93 93) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u40 Z1825 40),(R Z6939 u80 80),(R u40 Z1825 40),(R u40 Z1825 40)⟩,Z2913,(R Z4665 u124 124)⟩,⟨⟨(R u7 Z714 7),(R (R Z5689 u100 100) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z2157,(R Z7656 u31 31),Z2157,Z2157⟩,(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z5017 u14 14) u117 117)⟩,⟨⟨Z1076,(R Z5972 u80 80),Z1076,Z1076⟩,(R u62 (R u38 Z2356 38) 62),Z3615,(R (R Z5218 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5484 u91 91) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1620,(R Z6648 u52 52),Z1620,Z1620⟩,Z2665,(R Z3899 u14 14)⟩,⟨⟨Z473,(R (R (R Z5596 u96 96) u100 100) u124 124),Z473,Z473⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z7195 u80 80),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,(R u57 Z2946 57),(R Z4927 u14 14)⟩,⟨⟨(R u1 Z821 1),Z5768,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z2208,Z7802,Z2208,Z2208⟩,Z3339,(R (R Z5040 u14 14) u124 124)⟩,⟨⟨(R Z1128 u94 94),(R Z6068 u31 31),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u63 Z2415 63),Z3690,(R Z5240 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5294 u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1193,Z6264,Z1193,Z1193⟩,Z2481,Z3760⟩,⟨⟨(R u71 Z321 71),(R (R Z5522 u93 93) u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1720,(R Z6762 u52 52),Z1720,Z1720⟩,(R u62 (R u38 Z2786 38) 62),(R Z4248 u124 124)⟩,⟨⟨(R u92 (R u76 Z586 76) 92),(R Z5632 u96 96),(R u92 (R u76 Z586 76) 92),(R u92 (R u76 Z586 76) 92)⟩,⟨(R u71 Z2022 71),(R (R Z7457 u31 31) u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3021 57),(R (R Z4972 u14 14) u93 93)⟩,⟨⟨(R u90 Z908 90),(R Z5814 u124 124),(R u90 Z908 90),(R u90 Z908 90)⟩,Z2245,Z3443,(R (R Z5119 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5431 u91 91) u96 96) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u57 Z1251 57),Z6408,(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u121 Z2548 121),Z3830⟩,⟨⟨(R u7 Z340 7),(R Z5553 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1787,(R Z6852 u31 31),Z1787,Z1787⟩,Z2858,(R Z4490 u100 100)⟩,⟨⟨(R Z651 u93 93),(R (R Z5668 u100 100) u117 117),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u121 Z2117 121),Z7577,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 Z3192 62),(R (R Z4993 u14 14) u100 100)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z5855 u124 124),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R Z2316 u61 61),Z3572,(R Z5175 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5464 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1471 u31 31) u61 61),(R Z6525 u52 52),(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R Z2635 u52 52),Z3875⟩,⟨⟨(R u65 Z421 65),(R Z5578 u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1842 u52 52),Z7088,(R Z1842 u52 52),(R Z1842 u52 52)⟩,(R Z2927 u104 104),(R Z4704 u124 124)⟩,⟨⟨(R u71 Z742 71),(R Z5695 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z2173,Z7705,Z2173,Z2173⟩,(R (R (R Z3315 u96 96) u124 124) u127 127),(R Z5022 u14 14)⟩,⟨⟨Z1082,Z6000,Z1082,Z1082⟩,(R u126 Z2377 126),Z3620,(R Z5225 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5492 u91 91) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1659,(R Z6704 u52 52),Z1659,Z1659⟩,(R (R (R Z2718 u84 84) u100 100) u124 124),(R Z4082 u14 14)⟩,⟨⟨(R u90 (R u76 Z480 76) 90),(R Z5611 u96 96),(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨(R u38 Z1949 38),(R Z7261 u31 31),(R u38 Z1949 38),(R u38 Z1949 38)⟩,(R u121 Z2955 121),(R Z4934 u14 14)⟩,⟨⟨(R u65 Z843 65),(R Z5775 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2217,Z7829,Z2217,Z2217⟩,Z3353,(R (R Z5047 u14 14) u117 117)⟩,⟨⟨(R u7 Z1139 7),(R Z6176 u80 80),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2432,Z3707,(R Z5244 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5305 u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1200,(R Z6300 u80 80),Z1200,Z1200⟩,(R Z2503 u80 80),Z3778⟩,⟨⟨(R u71 Z326 71),(R (R Z5526 u93 93) u100 100),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u38 Z1729 38),Z6799,(R u38 Z1729 38),(R u38 Z1729 38)⟩,(R u62 (R u38 Z2792 38) 62),(R (R Z4355 u91 91) u117 117)⟩,⟨⟨Z599,(R (R Z5636 u96 96) u124 124),Z599,Z599⟩,⟨(R u40 (R u38 Z2041 38) 40),(R Z7470 u80 80),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,(R u63 (R u57 Z3031 57) 63),(R (R Z4976 u14 14) u93 93)⟩,⟨⟨Z924,(R Z5826 u124 124),Z924,Z924⟩,Z2253,Z3471,(R (R (R Z5125 u84 84) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5436 u91 91) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z6440,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,Z2585,Z3854⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z5559 u93 93),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1805,Z6859,Z1805,Z1805⟩,(R (R Z2877 u117 117) u127 127),(R (R Z4507 u100 100) u124 124)⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5674 u100 100),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u121 Z2125 121),(R Z7597 u31 31),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u126 Z3197 126),(R (R Z4997 u14 14) u100 100)⟩,⟨⟨Z1041,(R (R Z5864 u117 117) u124 124),Z1041,Z1041⟩,Z2334,Z3589,(R (R Z5185 u84 84) u124 124)⟩⟩,⟨⟨⟨Z141,(R Z5470 u91 91),Z141,Z141⟩,⟨(R u62 Z1509 62),(R Z6580 u31 31),(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2646,Z3879⟩,⟨⟨(R u65 Z431 65),(R (R Z5584 u93 93) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1897,(R Z7137 u31 31),Z1897,Z1897⟩,(R u57 Z2933 57),(R (R (R Z4908 u14 14) u84 84) u96 96)⟩,⟨⟨(R u71 Z749 71),(R (R Z5705 u100 100) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z2186 u122 122),(R Z7769 u31 31),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3321,(R Z5030 u14 14)⟩,⟨⟨Z1102,Z6016,Z1102,Z1102⟩,(R u126 Z2390 126),Z3647,(R Z5229 u93 93)⟩⟩,⟨⟨⟨Z284,(R (R Z5501 u91 91) u124 124),Z284,Z284⟩,⟨(R u1 Z1674 1),(R Z6733 u80 80),(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2735,(R (R Z4113 u14 14) u124 124)⟩,⟨⟨(R u90 Z485 90),(R Z5617 u96 96),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z7274,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u121 Z2959 121),(R (R (R Z4954 u14 14) u91 91) u100 100)⟩,⟨⟨(R u65 Z851 65),(R (R Z5784 u117 117) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2232,Z3382,(R (R Z5054 u14 14) u124 124)⟩,⟨⟨(R u71 Z1158 71),Z6192,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R Z2451 u127 127),Z3716,(R (R Z5254 u100 100) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z5274,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z1169 71),Z6224,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2458,Z3737⟩,⟨⟨(R Z297 u102 102),(R (R Z5513 u93 93) u96 96),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u65 Z1694 65),Z6750,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2744 u61 61),(R Z4162 u84 84)⟩,⟨⟨Z519,(R Z5622 u96 96),Z519,Z519⟩,⟨(R u7 Z1995 7),Z7382,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R u121 Z2964 121) u122 122),(R (R Z4960 u14 14) u91 91)⟩,⟨⟨Z877,Z5796,Z877,Z877⟩,Z2238,Z3390,(R (R Z5099 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5419 u91 91) u93 93) u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1229 u84 84) u96 96),Z6352,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,(R u57 Z2509 57),Z3801⟩,⟨⟨(R u71 Z331 71),(R Z5542 u93 93),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1760 u100 100) u102 102),Z6828,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u63 Z2827 63),(R (R Z4421 u96 96) u100 100)⟩,⟨⟨Z625,(R (R Z5647 u96 96) u117 117),Z625,Z625⟩,⟨(R u57 Z2086 57),Z7497,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R (R (R Z3069 u91 91) u124 124) u127 127),(R (R Z4983 u14 14) u96 96)⟩,⟨⟨(R Z966 u84 84),(R (R Z5833 u117 117) u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,(R u76 Z2272 76),Z3512,(R Z5157 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5444 u91 91) u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z6488 u52 52),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,Z2605,Z3862⟩,⟨⟨(R u1 Z389 1),(R Z5567 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u40 Z1819 40),(R Z6879 u52 52),(R u40 Z1819 40),(R u40 Z1819 40)⟩,Z2905,(R Z4643 u124 124)⟩,⟨⟨Z705,(R (R Z5683 u100 100) u117 117),Z705,Z705⟩,⟨Z2147,Z7617,Z2147,Z2147⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z5014 u14 14)⟩,⟨⟨(R (R Z1073 u93 93) u117 117),Z5960,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,Z2348,Z3596,(R (R Z5209 u91 91) u96 96)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5477 u91 91) u117 117),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),(R Z6600 u31 31),(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,Z2662,Z3884⟩,⟨⟨(R u90 (R u76 Z469 76) 90),(R (R Z5592 u96 96) u100 100),(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨(R Z1923 u117 117),(R Z7156 u52 52),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u57 Z2940 57),(R (R Z4923 u14 14) u93 93)⟩,⟨⟨(R (R Z780 u12 12) u14 14),(R Z5759 u124 124),(R (R Z780 u12 12) u14 14),(R (R Z780 u12 12) u14 14)⟩,⟨Z2200,(R Z7791 u31 31),Z2200,Z2200⟩,Z3328,(R Z5037 u14 14)⟩,⟨⟨(R Z1124 u94 94),Z6052,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u63 Z2407 63),Z3665,(R (R Z5235 u96 96) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5285,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z1175 71),Z6244,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2467,Z3752⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5517 u93 93) u96 96) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1706,Z6756,Z1706,Z1706⟩,(R u62 (R u38 Z2780 38) 62),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u92 (R u76 Z575 76) 92),(R (R Z5628 u96 96) u117 117),(R u92 (R u76 Z575 76) 92),(R u92 (R u76 Z575 76) 92)⟩,⟨(R u71 Z2018 71),(R Z7437 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3018,(R (R (R Z4967 u14 14) u93 93) u100 100)⟩,⟨⟨Z897,(R Z5803 u117 117),Z897,Z897⟩,Z2242,Z3424,(R (R Z5112 u84 84) u93 93)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5425 u91 91) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1234 u84 84) u96 96),Z6376,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,(R u121 Z2541 121),Z3823⟩,⟨⟨(R u7 Z335 7),(R Z5548 u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1764 u100 100) u102 102),(R Z6848 u31 31),(R (R Z1764 u100 100) u102 102),(R (R Z1764 u100 100) u102 102)⟩,(R u63 Z2836 63),(R (R Z4464 u96 96) u124 124)⟩,⟨⟨(R Z646 u93 93),(R Z5664 u100 100),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z2105,(R Z7535 u31 31),Z2105,Z2105⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z4987 u14 14) u96 96) u117 117)⟩,⟨⟨Z973,(R Z5845 u124 124),Z973,Z973⟩,Z2295,Z3528,(R (R Z5168 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5450 u91 91) u100 100) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1464,Z6508,Z1464,Z1464⟩,(R Z2612 u122 122),Z3868⟩,⟨⟨(R u1 Z402 1),(R Z5574 u93 93),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u40 Z1829 40),(R Z7003 u31 31),(R u40 Z1829 40),(R u40 Z1829 40)⟩,Z2917,(R Z4666 u124 124)⟩,⟨⟨(R u7 Z716 7),(R Z5690 u100 100),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z2159,(R Z7699 u31 31),Z2159,Z2159⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R Z5018 u14 14)⟩,⟨⟨Z1077,Z5984,Z1077,Z1077⟩,(R u62 Z2360 62),Z3616,(R Z5219 u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5486 u91 91) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z6652,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,Z2693,Z3947⟩,⟨⟨(R u90 Z476 90),(R Z5608 u96 96),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u40 (R u38 Z1928 38) 40),Z7220,(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,(R u57 Z2947 57),(R Z4928 u14 14)⟩,⟨⟨(R u1 Z823 1),(R Z5770 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2210,Z7822,Z2210,Z2210⟩,Z3341,(R (R Z5043 u14 14) u117 117)⟩,⟨⟨Z1129,Z6076,Z1129,Z1129⟩,(R u63 Z2417 63),Z3691,(R Z5241 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5296 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1195,Z6268,Z1195,Z1195⟩,Z2486,Z3763⟩,⟨⟨(R u71 Z322 71),(R (R Z5523 u93 93) u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u38 Z1723 38),(R (R Z6784 u31 31) u80 80),(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u62 Z2787 62),(R (R Z4321 u91 91) u100 100)⟩,⟨⟨(R u92 (R u76 Z588 76) 92),(R Z5633 u96 96),(R u92 (R u76 Z588 76) 92),(R u92 (R u76 Z588 76) 92)⟩,⟨(R u71 Z2023 71),(R (R Z7458 u31 31) u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3022 57),(R (R Z4973 u14 14) u93 93)⟩,⟨⟨(R u90 Z910 90),(R Z5819 u117 117),(R u90 Z910 90),(R u90 Z910 90)⟩,Z2247,Z3445,(R (R Z5120 u84 84) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5433 u91 91) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1254 57),(R Z6416 u31 31),(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2560,Z3833⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z5555 u93 93) u117 117),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1788,(R (R Z6854 u31 31) u52 52),Z1788,Z1788⟩,(R (R Z2872 u117 117) u127 127),(R (R Z4498 u100 100) u117 117)⟩,⟨⟨Z683,(R Z5669 u100 100),Z683,Z683⟩,⟨(R u121 Z2119 121),(R Z7579 u31 31),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 Z3193 62),(R (R Z4994 u14 14) u100 100)⟩,⟨⟨Z1023,(R Z5857 u117 117),Z1023,Z1023⟩,(R Z2318 u61 61),Z3574,(R (R Z5176 u84 84) u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5466 u91 91),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1472 u61 61),(R Z6528 u52 52),(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R Z2637 u52 52),Z3876⟩,⟨⟨(R u65 Z422 65),(R (R Z5579 u93 93) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1871,Z7100,Z1871,Z1871⟩,(R Z2928 u104 104),(R (R Z4713 u117 117) u124 124)⟩,⟨⟨(R u71 Z745 71),(R (R Z5696 u100 100) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z2177,Z7714,Z2177,Z2177⟩,Z3318,(R Z5023 u14 14)⟩,⟨⟨Z1098,Z6001,Z1098,Z1098⟩,(R u126 Z2380 126),Z3642,(R Z5226 u93 93)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5495 u91 91) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u1 Z1666 1),Z6708,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2723,(R Z4086 u14 14)⟩,⟨⟨(R u76 Z481 76),(R (R Z5613 u96 96) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1977,(R Z7262 u31 31),Z1977,Z1977⟩,(R u121 Z2956 121),(R (R Z4935 u14 14) u124 124)⟩,⟨⟨(R u65 Z845 65),(R Z5777 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2220,(R Z7830 u52 52),Z2220,Z2220⟩,Z3372,(R (R Z5049 u14 14) u124 124)⟩,⟨⟨(R u7 Z1141 7),Z6180,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2434,Z3708,(R (R Z5245 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5307 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1202,(R Z6304 u80 80),Z1202,Z1202⟩,(R (R Z2504 u80 80) u104 104),Z3780⟩,⟨⟨(R u71 Z327 71),(R (R Z5527 u93 93) u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1732,Z6802,Z1732,Z1732⟩,(R u126 Z2809 126),(R (R Z4363 u91 91) u124 124)⟩,⟨⟨Z615,(R (R Z5639 u96 96) u117 117),Z615,Z615⟩,⟨(R u40 (R u38 Z2042 38) 40),(R (R Z7472 u52 52) u80 80),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,(R u57 Z3032 57),(R (R (R Z4977 u14 14) u93 93) u124 124)⟩,⟨⟨Z926,(R Z5828 u117 117),Z926,Z926⟩,Z2254,Z3488,(R (R (R Z5136 u84 84) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5437 u91 91) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z6452,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,(R Z2586 u52 52),Z3858⟩,⟨⟨(R u71 Z361 71),(R (R Z5562 u93 93) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1813 u100 100),Z6865,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2878,(R Z4583 u124 124)⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5676 u100 100) u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u121 Z2126 121),(R Z7604 u31 31),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 Z3198 126),(R (R Z4999 u14 14) u100 100)⟩,⟨⟨Z1044,(R Z5866 u124 124),Z1044,Z1044⟩,Z2336,Z3591,(R (R Z5187 u84 84) u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5471 u91 91) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u62 Z1515 62),(R Z6588 u31 31),(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2649,Z3880⟩,⟨⟨Z440,(R (R Z5588 u96 96) u100 100),Z440,Z440⟩,⟨(R (R Z1918 u102 102) u117 117),(R Z7141 u31 31),(R (R Z1918 u102 102) u117 117),(R (R Z1918 u102 102) u117 117)⟩,(R u57 Z2935 57),(R (R Z4911 u14 14) u84 84)⟩,⟨⟨(R u71 Z751 71),Z5754,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z2187 u122 122),(R (R Z7774 u31 31) u52 52),(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3322,(R Z5031 u14 14)⟩,⟨⟨Z1103,Z6020,Z1103,Z1103⟩,(R u126 Z2393 126),Z3649,(R Z5230 u93 93)⟩⟩,⟨⟨⟨Z287,(R (R (R Z5504 u91 91) u117 117) u124 124),Z287,Z287⟩,⟨(R u1 Z1677 1),(R Z6739 u31 31),(R u1 Z1677 1),(R u1 Z1677 1)⟩,Z2738,(R (R Z4114 u14 14) u124 124)⟩,⟨⟨(R u90 Z486 90),(R Z5618 u96 96),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z7276 u52 52),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u121 Z2960 121),(R (R Z4956 u14 14) u91 91)⟩,⟨⟨(R u65 Z853 65),(R Z5786 u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2233,Z3384,(R (R Z5069 u84 84) u117 117)⟩,⟨⟨(R u71 Z1161 71),(R Z6200 u31 31),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2452 u127 127),Z3718,(R (R Z5256 u100 100) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20911 ok20911)
