import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s24462 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469851164) (lf 57349) (lf 57349)) (node (lf 15369347237) (lf 1026926274868150326) (lf 15369347237) (lf 15369347237)) (node (lf 1695823) (lf 666609717644263436) (lf 1695823) (lf 1695823)) (lf 140204243271870)) (node (node (lf 1269899) (lf 125358016593996) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 9371900858127027437632) (lf 7449485359) (lf 7449485359)) (node (lf 6376022039) (lf 882786897804951572) (lf 6376022039) (lf 6376022039)) (lf 3162431)) (node (node (lf 10403111059) (lf 9150449837458353291292) (lf 10403111059) (lf 10403111059)) (node (lf 136352328261812) (lf 9150621013826612281444) (lf 136352328261812) (lf 136352328261812)) (node (lf 15369789635) (lf 8191147090228696973344) (lf 15369789635) (lf 15369789635)) (lf 1106026)) (node (node (lf 1302559) (lf 1035922479409578028) (lf 1302559) (lf 1302559)) (node (lf 15235326147) (lf 7010501413119470108680) (lf 15235326147) (lf 15235326147)) (node (lf 140203907735759) (lf 8191264192615101841456) (lf 140203907735759) (lf 140203907735759)) (lf 139647305891894))) (node (node (node (lf 1335431) (lf 139649520484396) (lf 1335431) (lf 1335431)) (node (lf 11879637157) (lf 1080980466318344246) (lf 11879637157) (lf 11879637157)) (node (lf 16040845519) (lf 7969714092754625363980) (lf 16040845519) (lf 16040845519)) (lf 3293449)) (node (node (lf 7527046286980976582794) (lf 131956025983066) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 16040583343) (lf 9372062987713613070400) (lf 16040583343) (lf 16040583343)) (node (lf 51683154083914) (lf 7231889371298733047830) (lf 51683154083914) (lf 51683154083914)) (lf 3260747)) (node (node (lf 117108525670533) (lf 9371954881531346681884) (lf 117108525670533) (lf 117108525670533)) (node (lf 1581213) (lf 7010393326728413020168) (lf 1581213) (lf 1581213)) (node (lf 125909249589412) (lf 7305676356389798494246) (lf 125909249589412) (lf 125909249589412)) (lf 864776899690758172)) (node (node (lf 12819095707) (lf 7527136372163099492404) (lf 12819095707) (lf 12819095707)) (node (lf 15369609413) (lf 7010528434717234380808) (lf 15369609413) (lf 15369609413)) (node (lf 974931) (lf 891817186803892286) (lf 974931) (lf 974931)) (lf 1035940073810214988))) (node (node (node (lf 4630618117) (lf 13690830902) (lf 4630618117) (lf 4630618117)) (node (lf 1400875) (lf 1080990361923141686) (lf 1400875) (lf 1400875)) (node (lf 696403) (lf 5682272796012252938260) (lf 696403) (lf 696403)) (lf 3326229)) (node (node (lf 1302663) (lf 139653412798566) (lf 1302663) (lf 1302663)) (node (lf 132503030833297) (lf 9371981929517390020684) (lf 132503030833297) (lf 132503030833297)) (node (lf 69825364451407) (lf 891795196571336726) (lf 69825364451407) (lf 69825364451407)) (lf 136348770959367)) (node (node (lf 85232590831888008332066826) (lf 9150395803058917769260) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 96114251527134608856825886) (lf 8191020976244990836744) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 135805189808295) (lf 101166210678822) (lf 135805189808295) (lf 135805189808295)) (lf 94567328989228)) (node (node (lf 864779649745649808) (lf 8855392017465150701620) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14564253833) (lf 101164197412872) (lf 14564253833) (lf 14564253833)) (node (lf 991351) (lf 8781650089261079969866) (lf 991351) (lf 991351)) (lf 1026943869671735392))) (node (node (node (lf 1237127) (lf 12483117114) (lf 1237127) (lf 1237127)) (node (lf 26941055131661) (lf 9371900854828492554298) (lf 26941055131661) (lf 26941055131661)) (node (lf 48384216547348) (lf 7969714097152671875092) (lf 48384216547348) (lf 48384216547348)) (lf 3162407)) (node (node (lf 11879456909) (lf 7822230220953321111580) (lf 11879456909) (lf 11879456909)) (node (lf 1482805) (lf 8855464095949909688410) (lf 1482805) (lf 1482805)) (node (lf 6510329944) (lf 828753601236353050) (lf 6510329944) (lf 6510329944)) (lf 13691314252)) (node (node (lf 18143888236565) (lf 8265096202707324796972) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362469408) (lf 6272586614173472079880) (lf 4362469408) (lf 4362469408)) (node (lf 60480320979018) (lf 7305703380186586021930) (lf 60480320979018) (lf 60480320979018)) (lf 1116991671687872523)) (node (node (lf 12013854883) (lf 9371972909123995729972) (lf 12013854883) (lf 12013854883)) (node (lf 120410282221763) (lf 972852293282758664) (lf 120410282221763) (lf 120410282221763)) (lf 8121139288) (lf 136348770959466)))) (node (node (node (node (lf 548869) (lf 98967589650476) (lf 548869) (lf 548869)) (node (lf 125905692565637) (lf 1144019866924613686) (lf 125905692565637) (lf 125905692565637)) (node (lf 6375989319) (lf 6125012663782550487052) (lf 6375989319) (lf 6375989319)) (lf 3195139)) (node (node (lf 24740957921293) (lf 119860995244116) (lf 24740957921293) (lf 24740957921293)) (node (lf 4228243495) (lf 8486511185782886891584) (lf 4228243495) (lf 4228243495)) (node (lf 6510288981) (lf 6272586621870053474326) (lf 6510288981) (lf 6510288981)) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 9150503880653881835548) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34088820293658) (lf 1080990361923174502) (lf 34088820293658) (lf 34088820293658)) (node (lf 1035953273856082082) (lf 999887085186564128) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 16107266160)) (node (node (lf 6375612447) (lf 918833285130797108) (lf 6375612447) (lf 6375612447)) (node (lf 1613893) (lf 8781388844198808289288) (lf 1613893) (lf 1613893)) (node (lf 1144046262788341966) (lf 972881985465417790) (lf 1144046262788341966) (lf 1144046262788341966)) (lf 1008908580441292858))) (node (node (node (lf 1597579) (lf 112162266251316) (lf 1597579) (lf 1597579)) (node (lf 11879637129) (lf 1035947767908483126) (lf 11879637129) (lf 11879637129)) (node (lf 1843405) (lf 828753600296828940) (lf 1843405) (lf 1843405)) (lf 3244301)) (node (node (lf 647185) (lf 126458870415456) (lf 647185) (lf 647185)) (node (lf 62126769446957) (lf 8855392030659290234956) (lf 62126769446957) (lf 62126769446957)) (node (lf 122610245001371) (lf 8191147084731138834454) (lf 122610245001371) (lf 122610245001371)) (lf 3211625)) (node (node (lf 954848892909928580) (lf 9150611967044938924060) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 864793395117523100) (lf 8190984947447971807240) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 61029942616135) (lf 828759099599880230) (lf 61029942616135) (lf 61029942616135)) (lf 1035913685531148316)) (node (node (lf 14966841503) (lf 8855301945472603127860) (lf 14966841503) (lf 14966841503)) (node (lf 125908377247941) (lf 8781415865796572561416) (lf 125908377247941) (lf 125908377247941)) (node (lf 679987) (lf 972881980096708670) (lf 679987) (lf 679987)) (lf 116557561544788))) (node (node (node (lf 10000343173) (lf 15301640246) (lf 10000343173) (lf 10000343173)) (node (lf 58827831861283) (lf 136347495776310) (lf 58827831861283) (lf 58827831861283)) (node (lf 14698586323) (lf 6272586620770541846548) (lf 14698586323) (lf 14698586323)) (lf 3293463)) (node (node (lf 1695903) (lf 136355548954736) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 8855446078252865290324) (lf 1466419) (lf 1466419)) (node (lf 140202833862863) (lf 8781623039076013375510) (lf 140202833862863) (lf 140202833862863)) (lf 11543830572)) (node (node (lf 120407060603027) (lf 1026915279751790636) (lf 120407060603027) (lf 120407060603027)) (node (lf 140200686117023) (lf 6124994647185017716744) (lf 140200686117023) (lf 140200686117023)) (node (lf 1108012517094375590) (lf 8191237165519779430438) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1144008872681259052)) (node (node (lf 1008911880453079184) (lf 8486484157588052852788) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1777801) (lf 7969849198544423469064) (lf 1777801) (lf 1777801)) (lf 8523800631) (lf 1144037459983581280))) (node (node (node (lf 1188959098322862084) (lf 116561118134336) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26391299309580) (lf 8855464078357723643962) (lf 26391299309580) (lf 26391299309580)) (node (lf 119311307530389) (lf 828753600833699860) (lf 119311307530389) (lf 119311307530389)) (lf 3309863)) (node (node (lf 1187977) (lf 8855247889082935050268) (lf 1187977) (lf 1187977)) (node (lf 3557064724) (lf 1117012562409242714) (lf 3557064724) (lf 3557064724)) (node (lf 6510280736) (lf 7010528444612839030810) (lf 6510280736) (lf 6510280736)) (lf 14228217940)) (node (node (lf 17594132414476) (lf 8855392013067104190508) (lf 17594132414476) (lf 17594132414476)) (node (lf 106115691389089) (lf 7305604282303086018568) (lf 106115691389089) (lf 106115691389089)) (node (lf 1957999) (lf 7305766430581369323562) (lf 1957999) (lf 1957999)) (lf 112159514787894)) (node (node (lf 1351717) (lf 9371981916323250487348) (lf 1351717) (lf 1351717)) (node (lf 981896882577490058) (lf 5903624713299868942348) (lf 981896882577490058) (lf 981896882577490058)) (lf 136905708208312) (lf 1144050654123114616)))) (node (node (node (node (lf 548899) (lf 112161729380396) (lf 548899) (lf 548899)) (node (lf 10846928735012479320070) (lf 112157300195382) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1695943) (lf 7305604284502109274124) (lf 1695943) (lf 1695943)) (lf 3260675)) (node (node (lf 80999653353768227677749252) (lf 14227947604) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702695) (lf 8855464081656258527296) (lf 11879702695) (lf 11879702695)) (node (lf 15101272277) (lf 6493974572352735019030) (lf 15101272277) (lf 15101272277)) (lf 3342661)) (node (node (lf 46732801122323) (lf 8486457122796149047324) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015911211163) (lf 5534653800828964536328) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731139018789) (lf 7010555471708161441828) (lf 57731139018789) (lf 57731139018789)) (lf 16644137080)) (node (node (lf 4228112407) (lf 1080962874132054068) (lf 4228112407) (lf 4228112407)) (node (lf 11953940561512599404548) (lf 7010510420318724866056) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9372026984762097385646) (lf 108864000032838) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 1080966174479351866))) (node (node (node (lf 7158066364012550996100) (lf 125356405981236) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416491657) (lf 1080987063388209206) (lf 12416491657) (lf 12416491657)) (node (lf 15101173905) (lf 7453250294686092181516) (lf 15101173905) (lf 15101173905)) (lf 3211535)) (node (node (lf 1187979) (lf 139653010145376) (lf 1187979) (lf 1187979)) (node (lf 11216124826914795126800) (lf 8412724216084984234060) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 120410617757850) (lf 999900282413105174) (lf 120410617757850) (lf 120410617757850)) (lf 3285391)) (node (node (lf 10256632915856606773254) (lf 9371981903129110954012) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356244511) (lf 5903624711100845686792) (lf 35738356244511) (lf 35738356244511)) (node (lf 61029808136231) (lf 8191147093527231856678) (lf 61029808136231) (lf 61029808136231)) (lf 810742500255236140)) (node (node (lf 53330676293661) (lf 8486421107193269551156) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736546106338197510) (lf 7453277314084833198088) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023603) (lf 909834883848290372) (lf 2023603) (lf 2023603)) (lf 1008926172627337306))) (node (node (node (lf 11074183301) (lf 16643981366) (lf 11074183301) (lf 11074183301)) (node (lf 96218878664867) (lf 8265006138411358617658) (lf 96218878664867) (lf 96218878664867)) (node (lf 14698569875) (lf 7453178241490100633620) (lf 14698569875) (lf 14698569875)) (lf 3277083)) (node (node (lf 1140957193) (lf 774704901438930972) (lf 1140957193) (lf 1140957193)) (node (lf 3959873587) (lf 1035944469642133588) (lf 3959873587) (lf 3959873587)) (node (lf 1144037465621479630) (lf 828750302701420570) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 12080734260)) (node (node (lf 120409073901723) (lf 9371810775139363586092) (lf 120409073901723) (lf 120409073901723)) (node (lf 1144019871287689390) (lf 7231799291609604079624) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 66528037642343) (lf 909818391173873702) (lf 66528037642343) (lf 66528037642343)) (lf 864790093830291508)) (node (node (lf 2885984291) (lf 8486511179185817124916) (lf 2885984291) (lf 2885984291)) (node (lf 58829174317131) (lf 7453376393276635529224) (lf 58829174317131) (lf 58829174317131)) (lf 17114800375) (lf 1117018059967332363))) (node (node (node (lf 145136608681990) (lf 126456722931776) (lf 145136608681990) (lf 145136608681990)) (node (lf 97318390292621) (lf 1116994970223198266) (lf 97318390292621) (lf 97318390292621)) (node (lf 118761551708308) (lf 828759098391920660) (lf 118761551708308) (lf 118761551708308)) (lf 3244331)) (node (node (lf 1204243) (lf 1026906483658768412) (lf 1204243) (lf 1204243)) (node (lf 828761849185206420) (lf 8855464099248444571744) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15101272225) (lf 7305766421785276301338) (lf 15101272225) (lf 15101272225)) (lf 15033171979)) (node (node (lf 88521223397517) (lf 9150566939844758159404) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288670369) (lf 6493974564656153624584) (lf 106115288670369) (lf 106115288670369)) (node (lf 69826572574823) (lf 7305793452179133595690) (lf 69826572574823) (lf 69826572574823)) (lf 125351036895239)) (node (node (lf 10773348923200854310916) (lf 1008908577555300406) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5167988804) (lf 6493920523659648335884) (lf 5167988804) (lf 5167988804)) (lf 69826908110942) (lf 102265050841116)))) (node (node (node (node (lf 1204357) (lf 125355869110316) (lf 1204357) (lf 1204357)) (node (lf 11745419427) (lf 981901273039798326) (lf 11745419427) (lf 11745419427)) (node (lf 14966972619) (lf 828750301761896460) (lf 14966972619) (lf 14966972619)) (lf 3178761)) (node (node (lf 112711552835717) (lf 123159932829786) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819226795) (lf 9371981922920320254016) (lf 12819226795) (lf 12819226795)) (node (lf 136354476007636) (lf 828753600967917590) (lf 136354476007636) (lf 136354476007636)) (lf 3293511)) (node (node (lf 46732801122309) (lf 9371900838335818137628) (lf 46732801122309) (lf 46732801122309)) (node (lf 1532077) (lf 6124949611188743929864) (lf 1532077) (lf 1532077)) (node (lf 57181383196708) (lf 6494019617145101828134) (lf 57181383196708) (lf 57181383196708)) (lf 810733704162213916)) (node (node (lf 10805829783) (lf 8412553066105004310580) (lf 10805829783) (lf 10805829783)) (node (lf 15369543875) (lf 8191102041038283653128) (lf 15369543875) (lf 15369543875)) (node (lf 7584202856) (lf 1071978769453793374) (lf 7584202856) (lf 7584202856)) (lf 105562445267008))) (node (node (node (lf 2483101701) (lf 136351522422836) (lf 2483101701) (lf 2483101701)) (node (lf 96768164659336) (lf 1080989262411497526) (lf 96768164659336) (lf 96768164659336)) (node (lf 1974417) (lf 7969849200743446724620) (lf 1974417) (lf 1974417)) (lf 3326223)) (node (node (lf 1695889) (lf 136354743648356) (lf 1695889) (lf 1695889)) (node (lf 16174686383) (lf 9150611993433217990732) (lf 16174686383) (lf 16174686383)) (node (lf 69825498701915) (lf 7969849206241004863510) (lf 69825498701915) (lf 69825498701915)) (lf 3187075)) (node (node (lf 10604437638) (lf 8412526040109193527340) (lf 10604437638) (lf 10604437638)) (node (lf 69823350956063) (lf 7231790284410349322248) (lf 69823350956063) (lf 69823350956063)) (node (lf 127008828350631) (lf 891813892429758502) (lf 127008828350631) (lf 127008828350631)) (lf 981879286095626284)) (node (node (lf 10625756967207516225552) (lf 9371864822732938641460) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14564253893) (lf 855785093397463048) (lf 14564253893) (lf 14564253893)) (node (lf 135255098540210) (lf 972886378143219782) (lf 135255098540210) (lf 135255098540210)) (lf 1080983766665396314))) (node (node (node (lf 188423) (lf 119859250413626) (lf 188423) (lf 188423)) (node (lf 837764100167843978) (lf 9371810782835944980538) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 48933972369429) (lf 828750302298767380) (lf 48933972369429) (lf 48933972369429)) (lf 3244321)) (node (node (lf 3288473609) (lf 774704904928591900) (lf 3288473609) (lf 3288473609)) (node (lf 12148170899) (lf 8412724223781565628506) (lf 12148170899) (lf 12148170899)) (node (lf 1144037465621381278) (lf 720660609754202138) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 12483387450)) (node (node (lf 8043618172539944263818) (lf 918828889097732140) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1581121) (lf 8781325793804024987656) (lf 1581121) (lf 1581121)) (node (lf 1621361843598311524) (lf 999890383721447462) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 1026919680415924276)) (node (node (lf 11476967587) (lf 8486529193584326639668) (lf 11476967587) (lf 11476967587)) (node (lf 58829979639883) (lf 7969903241739952013320) (lf 58829979639883) (lf 58829979639883)) (lf 2039929) (lf 1080990363735162982))) (node (node (node (lf 221195) (lf 139650862661696) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 8265096213702441074752) (lf 1433647) (lf 1433647)) (node (lf 6376071251) (lf 909828289731313684) (lf 6376071251) (lf 6376071251)) (lf 3178801)) (node (node (lf 10134659219) (lf 1116978477548355612) (lf 10134659219) (lf 10134659219)) (node (lf 531454995955236886) (lf 9371981940512506298464) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 7181475939) (lf 828753601639006240) (lf 7181475939) (lf 7181475939)) (lf 15301959780)) (node (node (lf 10805813397) (lf 1026915280154820652) (lf 10805813397) (lf 10805813397)) (node (lf 5033746499) (lf 8191075019440519381000) (lf 5033746499) (lf 5033746499)) (node (lf 110620845065368920025317422) (lf 7305766433879904206896) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 126453166161974)) (node (node (lf 125905692565667) (lf 1080966172666970166) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758980293) (lf 7305577262904345001996) (lf 13758980293) (lf 13758980293)) (lf 140204310388959) (lf 119857237147676))))) (node (node (node (node (node (lf 90117) (lf 131951865233436) (lf 90117) (lf 90117)) (node (lf 12148056197) (lf 1035933474257109046) (lf 12148056197) (lf 12148056197)) (node (lf 5302214727) (lf 8781316788803793485836) (lf 5302214727) (lf 5302214727)) (lf 140204243140798)) (node (node (lf 1400971) (lf 13691076684) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 8412697187890150195264) (lf 3154468903) (lf 3154468903)) (node (lf 6375923735) (lf 909808495569223700) (lf 6375923735) (lf 6375923735)) (lf 3244351)) (node (node (lf 14161207443) (lf 8412634117704157593628) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 9371981942711529554020) (lf 1531963) (lf 1531963)) (node (lf 15369789603) (lf 855785095008075808) (lf 15369789603) (lf 15369789603)) (lf 1138794)) (node (node (lf 2214846491) (lf 9371981911925203976236) (lf 2214846491) (lf 2214846491)) (node (lf 13624729795) (lf 7305649318299359805448) (lf 13624729795) (lf 13624729795)) (node (lf 140203907735727) (lf 972874283515314224) (lf 140203907735727) (lf 140203907735727)) (lf 864793392365174842))) (node (node (node (lf 1597575) (lf 12080037940) (lf 1597575) (lf 1597575)) (node (lf 12416508069) (lf 1117009263874179126) (lf 12416508069) (lf 12416508069)) (node (lf 1695949) (lf 720652913172807692) (lf 1695949) (lf 1695949)) (lf 3326217)) (node (node (lf 7527046286980775231620) (lf 136354072559706) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450033) (lf 8412670172889455689804) (lf 1450033) (lf 1450033)) (node (lf 51683154083866) (lf 7453250300183650320406) (lf 51683154083866) (lf 51683154083866)) (lf 3293515)) (node (node (lf 117110136348821) (lf 8486529180390187106332) (lf 117110136348821) (lf 117110136348821)) (node (lf 1482925) (lf 7305541231908302716936) (lf 1482925) (lf 1482925)) (node (lf 125909249589412) (lf 7453250308979743342630) (lf 125909249589412) (lf 125909249589412)) (lf 954848892238331932)) (node (node (lf 14966579355) (lf 7822284277342989189172) (lf 14966579355) (lf 14966579355)) (node (lf 15369674949) (lf 7305676339897124077576) (lf 15369674949) (lf 15369674949)) (node (lf 974899) (lf 7969903271426765963326) (lf 974899) (lf 974899)) (lf 1080976070084001868))) (node (node (node (lf 2483200005) (lf 14227767350) (lf 2483200005) (lf 2483200005)) (node (lf 32438613270563) (lf 1117019159478976566) (lf 32438613270563) (lf 32438613270563)) (node (lf 6107603027) (lf 5903633724897170210836) (lf 6107603027) (lf 6107603027)) (lf 3162391)) (node (node (lf 1433735) (lf 16107044970) (lf 1433735) (lf 1433735)) (node (lf 16174817457) (lf 9150666036628746534988) (lf 16174817457) (lf 16174817457)) (node (lf 8523604047) (lf 8781541974282720559126) (lf 8523604047) (lf 8523604047)) (lf 10470088732)) (node (node (lf 85232590957989897477251082) (lf 864785690750533676) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 96114251522628260181950494) (lf 5682272789415183171592) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1108016365720846534) (lf 1071957877524906022) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1080958477897957420)) (node (node (lf 1008894837821505680) (lf 9150539922645040398388) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1777861) (lf 1071957875511640072) (lf 1777861) (lf 1777861)) (node (lf 8121147447) (lf 1071967769371410506) (lf 8121147447) (lf 8121147447)) (lf 1035951068926492768))) (node (node (node (lf 1368199) (lf 136351925076026) (lf 1368199) (lf 1368199)) (node (lf 24741897609229) (lf 9150566947541339553850) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734747664404) (lf 720657311219318804) (lf 46734747664404) (lf 46734747664404)) (lf 3211559)) (node (node (lf 1187981) (lf 8412526031313100505116) (lf 1187981) (lf 1187981)) (node (lf 3557179428) (lf 9150612001129799385178) (lf 3557179428) (lf 3557179428)) (node (lf 53332622901280) (lf 7010510430214329516058) (lf 53332622901280) (lf 53332622901280)) (lf 13691347020)) (node (node (lf 18143888236557) (lf 8412670155297269645356) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575609) (lf 6493947543058389352456) (lf 12953575609) (lf 12953575609)) (node (lf 60480320978986) (lf 7453277332776530870314) (lf 60480320978986) (lf 60480320978986)) (lf 1116991672963498036)) (node (node (lf 15235080355) (lf 1035926877456089140) (lf 15235080355) (lf 15235080355)) (node (lf 8043708269824413548682) (lf 999873891047030792) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8121024600) (lf 139647305891946)))) (node (node (node (node (lf 286731) (lf 11543167020) (lf 286731) (lf 286731)) (node (lf 125906229436549) (lf 954875276826345526) (lf 125906229436549) (lf 125906229436549)) (node (lf 7449731143) (lf 6272586616372495335436) (lf 7449731143) (lf 7449731143)) (lf 3219847)) (node (node (lf 24740957888517) (lf 123159530176596) (lf 24740957888517) (lf 24740957888517)) (node (lf 7449468967) (lf 9371954901322555981888) (lf 7449468967) (lf 7449468967)) (node (lf 8120901717) (lf 828747003898052630) (lf 8120901717) (lf 8120901717)) (lf 3178821)) (node (node (lf 1220629) (lf 9371864809538799108124) (lf 1220629) (lf 1220629)) (node (lf 32438948806682) (lf 1144040757645885542) (lf 32438948806682) (lf 32438948806682)) (node (lf 1876069) (lf 828753601907441700) (lf 1876069) (lf 1876069)) (lf 16643981319)) (node (node (lf 2080595991) (lf 954862082686631988) (lf 2080595991) (lf 2080595991)) (node (lf 46734412128323) (lf 6272640657369000624136) (lf 46734412128323) (lf 46734412128323)) (node (lf 1144046262788341934) (lf 999903583229689918) (lf 1144046262788341934) (lf 1144046262788341934)) (lf 1026922978950807610))) (node (node (node (lf 1335443) (lf 116560312827956) (lf 1335443) (lf 1335443)) (node (lf 12416508041) (lf 1080983764853276726) (lf 12416508041) (lf 12416508041)) (node (lf 1974477) (lf 7969741114352389636108) (lf 1974477) (lf 1974477)) (lf 3260685)) (node (node (lf 647199) (lf 15033253984) (lf 647199) (lf 647199)) (node (lf 62125695672337) (lf 9150539935839179931724) (lf 62125695672337) (lf 62125695672337)) (node (lf 122060489244874) (lf 792716004769005590) (lf 122060489244874) (lf 122060489244874)) (lf 3228009)) (node (node (lf 954862087519248530) (lf 9371972895929856196636) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564735) (lf 8781280757807751200776) (lf 1564735) (lf 1564735)) (node (lf 61029942616103) (lf 7010555472807673069606) (lf 61029942616103) (lf 61029942616103)) (lf 1080949681804935196)) (node (node (lf 8191210140627843104918) (lf 7822338320538517733428) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377182341) (lf 828759097586614280) (lf 125908377182341) (lf 125908377182341)) (node (lf 64877763379250) (lf 999903577860980798) (lf 64877763379250) (lf 64877763379250)) (lf 1080980466318344203))) (node (node (node (lf 10000375941) (lf 15435874358) (lf 10000375941) (lf 10000375941)) (node (lf 90067113590792198824411146) (lf 1144046255204073526) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14295916739) (lf 828747003763834900) (lf 14295916739) (lf 14295916739)) (lf 3162395)) (node (node (lf 1695919) (lf 139654083887216) (lf 1695919) (lf 1695919)) (node (lf 3691421747) (lf 9371954912317672259668) (lf 3691421747) (lf 3691421747)) (node (lf 140202833862815) (lf 999881587628425238) (lf 140202833862815) (lf 140202833862815)) (lf 11543085067)) (node (node (lf 120409073885339) (lf 1035922479140749356) (lf 120409073885339) (lf 120409073885339)) (node (lf 140200551866543) (lf 6272568599774962565128) (lf 140200551866543) (lf 140200551866543)) (node (lf 1108016365720617126) (lf 7453376409769309945894) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 98965375074356)) (node (node (lf 1008911880453062800) (lf 8855419039062914973748) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 118760544960648) (lf 8191210127429340741640) (lf 118760544960648) (lf 118760544960648)) (lf 974951) (lf 1035953267949748324))) (node (node (node (lf 1188959098322862084) (lf 119859653066816) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 24741830492172) (lf 9371972912422530613306) (lf 24741830492172) (lf 24741830492172)) (node (lf 117112149942421) (lf 7969741118750436147220) (lf 117112149942421) (lf 117112149942421)) (lf 3326247)) (node (node (lf 11879587985) (lf 9150395794262824747036) (lf 11879587985) (lf 11879587985)) (node (lf 12148170917) (lf 9372063002007264231514) (lf 12148170917) (lf 12148170917)) (node (lf 15101321433) (lf 828759098794573850) (lf 15101321433) (lf 15101321433)) (lf 14630469643)) (node (node (lf 15944663597068) (lf 9150539918246993887276) (lf 15944663597068) (lf 15944663597068)) (node (lf 106115691323553) (lf 7453178234893030866952) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129856929895) (lf 7453340383171314171946) (lf 62129856929895) (lf 62129856929895)) (lf 116557561364534)) (node (node (lf 29140078338083) (lf 9150666023434607001652) (lf 29140078338083) (lf 29140078338083)) (node (lf 981897982089117834) (lf 6051198665889813790732) (lf 981897982089117834) (lf 981897982089117834)) (lf 16711876792) (lf 94568469331996)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116559775957036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 1080976068271767606) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1827023) (lf 7453178237092054122508) (lf 1827023) (lf 1827023)) (lf 3293443)) (node (node (lf 81000833945388945089052676) (lf 131955623329876) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819243183) (lf 9371972915721065496640) (lf 12819243183) (lf 12819243183)) (node (lf 136904298930389) (lf 8191075027137100775446) (lf 136904298930389) (lf 136904298930389)) (lf 3162439)) (node (node (lf 29139004465157) (lf 954848890023739420) (lf 29139004465157) (lf 29139004465157)) (node (lf 855786745484361882) (lf 5682227753418909384712) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 57181383442500) (lf 7453277329477995986980) (lf 57181383442500) (lf 57181383442500)) (lf 17046757502)) (node (node (lf 6375596055) (lf 1116991671687888948) (lf 6375596055) (lf 6375596055)) (node (lf 11953940565910645915652) (lf 7305658325498614562824) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1144045712428351662) (lf 1071965575314260038) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 1116994971498381370))) (node (node (node (lf 1089541) (lf 126455917625396) (lf 1089541) (lf 1089541)) (node (lf 12416589961) (lf 1144037459110920246) (lf 12416589961) (lf 12416589961)) (node (lf 16174915729) (lf 7010555458514021908492) (lf 16174915729) (lf 16174915729)) (lf 3244303)) (node (node (lf 1187975) (lf 126459138850916) (lf 1187975) (lf 1187975)) (node (lf 11216124835161333678096) (lf 8486529206778466173004) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 999919527894007962) (lf 101165136936982) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309935)) (node (node (lf 86871553228934) (lf 1116978477548781596) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823350956091) (lf 6124985639985762959368) (lf 69823350956091) (lf 69823350956091)) (node (lf 4353927053985891008550) (lf 8781442903887011250214) (lf 4353927053985891008550) (lf 4353927053985891008550)) (lf 94567328563244)) (node (node (lf 53330676293649) (lf 918833287144243252) (lf 53330676293649) (lf 53330676293649)) (node (lf 15503843527) (lf 7969786148149640167432) (lf 15503843527) (lf 15503843527)) (node (lf 1859795) (lf 999906876395864132) (lf 1859795) (lf 1859795)) (lf 1026940571136852058))) (node (node (node (lf 13221666949) (lf 17046683702) (lf 13221666949) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 8412580091001303466042) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 981901281160872082) (lf 8781343814799604269076) (lf 981901281160872082) (lf 981901281160872082)) (lf 3293467)) (node (node (lf 2214731789) (lf 7527046286976412385308) (lf 2214731789) (lf 2214731789)) (node (lf 3959840803) (lf 8855473099850629562452) (lf 3959840803) (lf 3959840803)) (node (lf 1008928926708908190) (lf 7010483408616565243930) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 1105974)) (node (node (lf 120409073868947) (lf 8265060173910305767468) (lf 120409073868947) (lf 120409073868947)) (node (lf 1144019871287689374) (lf 7305586267904576503816) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 66528037642341) (lf 8781559997477323096102) (lf 66528037642341) (lf 66528037642341)) (lf 918833289358835764)) (node (node (lf 6644080675) (lf 8855446060660679245876) (lf 6644080675) (lf 6644080675)) (node (lf 50032947060803) (lf 7969885227341442498568) (lf 50032947060803) (lf 50032947060803)) (lf 16712130791) (lf 1117018061242564708))) (node (node (node (lf 1122437) (lf 12885770304) (lf 1122437) (lf 1122437)) (node (lf 97318390243469) (lf 9372062984415078187066) (lf 97318390243469) (lf 97318390243469)) (node (lf 972894631594852500) (lf 7969786154746709934100) (lf 972894631594852500) (lf 972894631594852500)) (lf 3260715)) (node (node (lf 1543675923) (lf 1035913683047727132) (lf 1543675923) (lf 1543675923)) (node (lf 34638307581975) (lf 9371972933313251541088) (lf 34638307581975) (lf 34638307581975)) (node (lf 123709958062240) (lf 8191210137324945391642) (lf 123709958062240) (lf 123709958062240)) (lf 15033524320)) (node (node (lf 10805813403) (lf 8412724198492798189612) (lf 10805813403) (lf 10805813403)) (node (lf 869299194036617376) (lf 7305631303900850290696) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 69826438324327) (lf 882798992432857130) (lf 69826438324327) (lf 69826438324327)) (lf 125351036895243)) (node (node (lf 11611185315) (lf 1026922976333217846) (lf 11611185315) (lf 11611185315)) (node (lf 5167988748) (lf 828743704692031500) (lf 5167988748) (lf 5167988748)) (lf 69826908110910) (lf 105563585773596)))) (node (node (node (node (lf 1335429) (lf 126455380754476) (lf 1335429) (lf 1335429)) (node (lf 15503515811) (lf 1008922871206674486) (lf 15503515811) (lf 15503515811)) (node (lf 16040714443) (lf 7010483400919983849484) (lf 16040714443) (lf 16040714443)) (lf 3211529)) (node (node (lf 6346382602072256233604) (lf 125358956118106) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452267) (lf 1080969471202246720) (lf 16040452267) (lf 16040452267)) (node (lf 1794139) (lf 7305658333195195957270) (lf 1794139) (lf 1794139)) (lf 3162443)) (node (node (lf 10182981046450943836164) (lf 9150566931048665137180) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1532061) (lf 6272523563778688778248) (lf 1532061) (lf 1532061)) (node (lf 125909316706469) (lf 828755801064947750) (lf 125909316706469) (lf 125909316706469)) (lf 85771235541020)) (node (node (lf 12819112095) (lf 8486340042399976734772) (lf 12819112095) (lf 12819112095)) (node (lf 117111747289283) (lf 8781397851398063046664) (lf 117111747289283) (lf 117111747289283)) (node (lf 7584202800) (lf 130854232637544) (lf 7584202800) (lf 7584202800)) (lf 1116998270033264704))) (node (node (node (lf 4630585349) (lf 139650057355316) (lf 4630585349) (lf 4630585349)) (node (lf 101166211170440) (lf 1117018059967332406) (lf 101166211170440) (lf 101166211170440)) (node (lf 16175079569) (lf 8191210129628363997196) (lf 16175079569) (lf 16175079569)) (lf 3178773)) (node (node (lf 1302667) (lf 139653278580836) (lf 1302667) (lf 1302667)) (node (lf 12953460909) (lf 9371972922318135263308) (lf 12953460909) (lf 12953460909)) (node (lf 8523620447) (lf 8191210135125922136086) (lf 8523620447) (lf 8523620447)) (lf 3219847)) (node (node (lf 1269787) (lf 8486313016404165951532) (lf 1269787) (lf 1269787)) (node (lf 69823216705591) (lf 7305577260705321746440) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805726941383) (lf 909828290939273254) (lf 135805726941383) (lf 135805726941383)) (lf 1008900880973791239)) (node (node (lf 123705863954589) (lf 8265096207105371308084) (lf 123705863954589) (lf 123705863954589)) (node (lf 13356277897) (lf 891813890416492552) (lf 13356277897) (lf 13356277897)) (node (lf 2023543) (lf 8781623065464292442182) (lf 2023543) (lf 2023543)) (lf 1117012562409111559))) (node (node (node (lf 319495) (lf 123157785346106) (lf 319495) (lf 319495)) (node (lf 837765199679471754) (lf 8486457139288823463994) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 46734814781461) (lf 7010483405318030360596) (lf 46734814781461) (lf 46734814781461)) (lf 3277089)) (node (node (lf 3288604689) (lf 8855211860285916020764) (lf 3288604689) (lf 3288604689)) (node (lf 12550824099) (lf 8855446081551400173658) (lf 12550824099) (lf 12550824099)) (node (lf 1144036915530023070) (lf 828752501724708890) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 12886007872)) (node (node (lf 8043618171440365453450) (lf 8855355984270085161004) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738356162593) (lf 5903651732698609958920) (lf 35738356162593) (lf 35738356162593)) (node (lf 1621361844068098150) (lf 8781650069469870669862) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 1035926879670681652)) (node (node (lf 12013838499) (lf 1026919678201331764) (lf 12013838499) (lf 12013838499)) (node (lf 58829979607107) (lf 8191264170624869285896) (lf 58829979607107) (lf 58829979607107)) (lf 66528440295513) (lf 1117019160754192486))) (node (node (node (lf 352267) (lf 116561923440716) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 8486457142587358347328) (lf 3288719403) (lf 3288719403)) (node (lf 6376071239) (lf 999900282278887444) (lf 6376071239) (lf 6376071239)) (lf 3211569)) (node (node (lf 10403094675) (lf 1144000075715231772) (lf 10403094675) (lf 10403094675)) (node (lf 12953526453) (lf 1080987063388291168) (lf 12953526453) (lf 12953526453)) (node (lf 7181492323) (lf 7453232291282698944544) (lf 7181492323) (lf 7181492323)) (lf 15436144742)) (node (node (lf 10805813389) (lf 8855464070661142249516) (lf 10805813389) (lf 10805813389)) (node (lf 13356277955) (lf 6125057697579801018376) (lf 13356277955) (lf 13356277955)) (node (lf 110621361578709332299202606) (lf 7453340386469849055280) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 9329000502)) (node (node (lf 125906229436579) (lf 1116994970222805046) (lf 125906229436579) (lf 125906229436579)) (node (lf 13758980237) (lf 7453151215494289850380) (lf 13758980237) (lf 13758980237)) (lf 140204310388927) (lf 123155772080156))))) (node (node (node (node (node (lf 155653) (lf 136349911810076) (lf 155653) (lf 155653)) (node (lf 15369412773) (lf 1080969471201902646) (lf 15369412773) (lf 15369412773)) (node (lf 6375989323) (lf 5682272791614206427148) (lf 6375989323) (lf 6375989323)) (lf 140203706269886)) (node (node (lf 1663115) (lf 136353133035596) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 9150566950839874437184) (lf 4228243499) (lf 4228243499)) (node (lf 531476438982475846) (lf 1071938082557460500) (lf 531476438982475846) (lf 531476438982475846)) (lf 3277119)) (node (node (lf 12013756563) (lf 8486421093999130017820) (lf 12013756563) (lf 12013756563)) (node (lf 34638576050203) (lf 1080989262411546724) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504007363) (lf 8191210140623480274976) (lf 15504007363) (lf 15504007363)) (lf 16107233392)) (node (node (lf 2214846487) (lf 1080958476085968940) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 7453223270889304653832) (lf 14161633475) (lf 14161633475)) (node (lf 140203773452495) (lf 891817192172601406) (lf 140203773452495) (lf 140203773452495)) (lf 954865381221548043))) (node (node (node (lf 1204363) (lf 102266661453876) (lf 1204363) (lf 1204363)) (node (lf 11208532105) (lf 1144030862041055286) (lf 11208532105) (lf 11208532105)) (node (lf 1843407) (lf 7010501415318493364236) (lf 1843407) (lf 1843407)) (lf 3178765)) (node (node (lf 253969) (lf 139652607492186) (lf 253969) (lf 253969)) (node (lf 35737416622125) (lf 8486457149184428113996) (lf 35737416622125) (lf 35737416622125)) (node (lf 50033282596890) (lf 7305703369191469744150) (lf 50033282596890) (lf 50033282596890)) (lf 3342667)) (node (node (lf 117110136283269) (lf 1026906484061798428) (lf 117110136283269) (lf 117110136283269)) (node (lf 1482909) (lf 7453115184498247565320) (lf 1482909) (lf 1482909)) (node (lf 15369535652) (lf 8191120071929467584550) (lf 15369535652) (lf 15369535652)) (lf 1008892087766876188)) (node (node (lf 12819095703) (lf 8412580087702768582708) (lf 12819095703) (lf 12819095703)) (node (lf 14295801989) (lf 7453250292487068925960) (lf 14295801989) (lf 14295801989)) (node (lf 811091) (lf 909831585313407038) (lf 811091) (lf 811091)) (lf 1117004865827602443))) (node (node (node (lf 4630683653) (lf 14630469686) (lf 4630683653) (lf 4630683653)) (node (lf 58827831877675) (lf 1144040757645852726) (lf 58827831877675) (lf 58827831877675)) (node (lf 745555) (lf 7969669061156398088212) (lf 745555) (lf 745555)) (lf 3227927)) (node (node (lf 1695879) (lf 16643981418) (lf 1695879) (lf 1695879)) (node (lf 16174686353) (lf 9150566961834990714964) (lf 16174686353) (lf 16174686353)) (node (lf 123710025195727) (lf 8191327228716233981974) (lf 123710025195727) (lf 123710025195727)) (lf 10469212171)) (node (node (lf 85232590957989897410068490) (lf 954857684640120876) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200686117051) (lf 5903633718300100444168) (lf 140200686117051) (lf 140200686117051)) (node (lf 1108016365720846502) (lf 7969849215037097885734) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1116987273641295883)) (node (node (lf 1008911880453079196) (lf 9371900851529957670964) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1613961) (lf 7305766411889671651336) (lf 1613961) (lf 1613961)) (node (lf 8523800679) (lf 1071978764487688286) (lf 8523800679) (lf 8523800679)) (lf 1080987065200279648))) (node (node (node (lf 1630343) (lf 139650460008506) (lf 1630343) (lf 1630343)) (node (lf 26941055082509) (lf 9371954898024021098554) (lf 26941055082509) (lf 26941055082509)) (node (lf 48384216432660) (lf 8781370836397368541204) (lf 48384216432660) (lf 48384216432660)) (lf 3227943)) (node (node (lf 10805715081) (lf 8486313007608072929308) (lf 10805715081) (lf 10805715081)) (node (lf 3557179412) (lf 8855473103149164445786) (lf 3557179412) (lf 3557179412)) (node (lf 6510329888) (lf 747682207518474266) (lf 6510329888) (lf 6510329888)) (lf 14228185172)) (node (node (lf 15944730714125) (lf 8486457131592242069548) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953575585) (lf 828747002958528520) (lf 12953575585) (lf 12953575585)) (node (lf 60480320782378) (lf 8191147095726255112234) (lf 60480320782378) (lf 60480320782378)) (lf 102263909990454)) (node (node (lf 12013887651) (lf 8855473082258443518004) (lf 12013887651) (lf 12013887651)) (node (lf 927853687049044106) (lf 5534689831825006821388) (lf 927853687049044106) (lf 927853687049044106)) (lf 16712122584) (lf 1117024658312331376)))) (node (node (node (node (lf 548875) (lf 102266124582956) (lf 548875) (lf 548875)) (node (lf 8412526040113556504708) (lf 1026932871938015286) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7449862223) (lf 828747003226963980) (lf 7449862223) (lf 7449862223)) (lf 3227907)) (node (node (lf 42333143932933) (lf 125358553464916) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449600047) (lf 8486529200181396406336) (lf 7449600047) (lf 7449600047)) (node (lf 8120967257) (lf 7010456384819777716246) (lf 8120967257) (lf 8120967257)) (lf 3195205)) (node (node (lf 29139004465171) (lf 8265096193911231774748) (lf 29139004465171) (lf 29139004465171)) (node (lf 12819325083) (lf 9372026979807314968678) (lf 12819325083) (lf 12819325083)) (node (lf 57731139264549) (lf 7010528450110397169700) (lf 57731139264549) (lf 57731139264549)) (lf 16644104312)) (node (node (lf 4228112411) (lf 1008905279020384308) (lf 4228112411) (lf 4228112411)) (node (lf 55531042086981) (lf 6494001586253917896712) (lf 55531042086981) (lf 55531042086981)) (node (lf 1080995317645164718) (lf 104465953521726) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1035930178205564986))) (node (node (node (lf 1597587) (lf 119858847760436) (lf 1597587) (lf 1597587)) (node (lf 12416589989) (lf 1026943867054456886) (lf 12416589989) (lf 12416589989)) (node (lf 1679505) (lf 828755799320117260) (lf 1679505) (lf 1679505)) (lf 3293453)) (node (node (lf 647215) (lf 131956428636256) (lf 647215) (lf 647215)) (node (lf 62126769446929) (lf 9371900864724097204300) (lf 62126769446929) (lf 62126769446929)) (node (lf 122060489244826) (lf 855785094336987158) (lf 122060489244826) (lf 122060489244826)) (lf 3309929)) (node (node (lf 954862087049461892) (lf 1035913683316555804) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 35738356244535) (lf 5534689829625983565832) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731273252903) (lf 7305703377987562766374) (lf 57731273252903) (lf 57731273252903)) (lf 1116978477548142603)) (node (node (lf 1318945) (lf 8265060178308352278580) (lf 1318945) (lf 1318945)) (node (lf 8412670172895966150788) (lf 7010555456314998652936) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2023651) (lf 8781650082664010203198) (lf 2023651) (lf 2023651)) (lf 1117009263874179083))) (node (node (node (lf 11074117765) (lf 868406) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 1144050653250650166) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14295916691) (lf 7010456383720266088468) (lf 14295916691) (lf 14295916691)) (lf 3195163)) (node (node (lf 7600842271574581133446) (lf 139654620758136) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 8486529211176512684116) (lf 3959857203) (lf 3959857203)) (node (lf 140202699612367) (lf 6125039693076896153626) (lf 140202699612367) (lf 140202699612367)) (lf 11543863340)) (node (node (lf 102815008776339) (lf 1080958476085542956) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200551866527) (lf 6493929528659879837704) (lf 140200551866527) (lf 140200551866527)) (node (lf 62129454243941) (lf 7969885243834116915238) (lf 62129454243941) (lf 62129454243941)) (lf 837768490630152203)) (node (node (lf 1335331) (lf 9150566944242804670516) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 8781505937789120135176) (lf 1663051) (lf 1663051)) (lf 7986798647) (lf 125353654567012))) (node (node (node (lf 1188959098322862084) (lf 123158187999296) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 26391299260428) (lf 8855473085556978401338) (lf 26391299260428) (lf 26391299260428)) (node (lf 119311307415701) (lf 828755799856988180) (lf 119311307415701) (lf 119311307415701)) (lf 3162411)) (node (node (lf 1319057) (lf 918820090991263772) (lf 1319057) (lf 1319057)) (node (lf 101716973625493) (lf 8486529217773582450784) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025179297) (lf 8191147086930162090010) (lf 123710025179297) (lf 123710025179297)) (lf 14630871130)) (node (node (lf 17594132365324) (lf 9371900847131911159852) (lf 17594132365324) (lf 17594132365324)) (node (lf 12953526433) (lf 8191047997842755108872) (lf 12953526433) (lf 12953526433)) (node (lf 69826572574827) (lf 8191210146121038413866) (lf 69826572574827) (lf 69826572574827)) (lf 119856096297014)) (node (node (lf 55528894341157) (lf 9372026952319524274228) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 6124985642184786214924) (lf 1679437) (lf 1679437)) (lf 2089087) (lf 98966515908636)))) (node (node (node (node (lf 1106053) (lf 119858310889516) (lf 1106053) (lf 1106053)) (node (lf 10847144912193109417990) (lf 1117004865827602486) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1958095) (lf 6125039685380314759180) (lf 1958095) (lf 1958095)) (lf 3318163)) (node (node (lf 81000834017446539126980612) (lf 136353669906516) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 1035933474525855808) (lf 16040468655) (lf 16040468655)) (node (lf 16711885013) (lf 6272640665065582018582) (lf 16711885013) (lf 16711885013)) (lf 3211591)) (node (node (lf 46731190509573) (lf 8855392004271011168284) (lf 46731190509573) (lf 46731190509573)) (node (lf 1581243) (lf 5903588682303826657288) (lf 1581243) (lf 1581243)) (node (lf 57181383442468) (lf 855785095276511268) (lf 57181383442468) (lf 57181383442468)) (lf 17046790270)) (node (node (lf 6375858207) (lf 7822257255745224917044) (lf 6375858207) (lf 6375858207)) (node (lf 11953940565911115702276) (lf 7453232278088559411208) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1974385) (lf 999917876880851032) (lf 1974385) (lf 1974385)) (lf 1144016569262653498))) (node (node (node (lf 872488965) (lf 12080463924) (lf 872488965) (lf 872488965)) (node (lf 828759099600830600) (lf 1035953265466703926) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1974497) (lf 7969786150348663422988) (lf 1974497) (lf 1974497)) (lf 3260687)) (node (node (lf 1302673) (lf 15301689444) (lf 1302673) (lf 1302673)) (node (lf 11879702701) (lf 1026932872340865100) (lf 11879702701) (lf 11879702701)) (node (lf 1826911) (lf 1071957876451164182) (lf 1826911) (lf 1826911)) (lf 3342703)) (node (node (lf 86871553228934) (lf 810742494550982700) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356211759) (lf 828743704423596040) (lf 35738356211759) (lf 35738356211759)) (node (lf 131407143526599) (lf 855785095410728998) (lf 131407143526599) (lf 131407143526599)) (lf 837764098019508268)) (node (node (lf 10625612834976808796176) (lf 8855355988668131672116) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1035941177349128326) (lf 8191147077034557440008) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1859763) (lf 909835983359918150) (lf 1859763) (lf 1859763)) (lf 1035947770391609434))) (node (node (node (lf 13221798021) (lf 105565599039546) (lf 13221798021) (lf 13221798021)) (node (lf 783720904639398026) (lf 8486367067296275890234) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1744981) (lf 6125039689778361270292) (lf 1744981) (lf 1744981)) (lf 3178785)) (node (node (lf 3288473613) (lf 7822194192156302082076) (lf 3288473613) (lf 3288473613)) (node (lf 3959840787) (lf 9371981933915436531796) (lf 3959840787) (lf 3959840787)) (node (lf 1144037465621479582) (lf 7305631313796454940698) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 1138742)) (node (node (lf 6862900449933387776138) (lf 8412634126500250615852) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1144019871287591070) (lf 7453160220494521352200) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 13282196226605860044900) (lf 8191327237512327004198) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 981883684142137396)) (node (node (lf 2886000675) (lf 9150593965840568942644) (lf 2886000675) (lf 2886000675)) (node (lf 58829040083011) (lf 8191246156226359771144) (lf 58829040083011) (lf 58829040083011)) (lf 17114783975) (lf 1144039659006836836))) (node (node (node (lf 1138699) (lf 131954281152576) (lf 1138699) (lf 1138699)) (node (lf 11879686285) (lf 7822338327135587500096) (lf 11879686285) (lf 11879686285)) (node (lf 117112082825364) (lf 882806691967041556) (lf 117112082825364) (lf 117112082825364)) (lf 3309867)) (node (node (lf 1812111379) (lf 85769020948508) (lf 1812111379) (lf 1812111379)) (node (lf 531458844581576742) (lf 8855473106447699329120) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 1859683) (lf 855768598575562778) (lf 1859683) (lf 1859683)) (lf 15301927012)) (node (node (lf 10537361557) (lf 9371954890327439704108) (lf 10537361557) (lf 10537361557)) (node (lf 4765294659) (lf 7453205256490795139080) (lf 4765294659) (lf 4765294659)) (node (lf 61030076833839) (lf 8781541985277836836906) (lf 61030076833839) (lf 61030076833839)) (lf 125353654517814)) (node (node (lf 12148056227) (lf 1035930175722176566) (lf 12148056227) (lf 12148056227)) (node (lf 42336164282380) (lf 7010429357724455305228) (lf 42336164282380) (lf 42336164282380)) (lf 69826907979838) (lf 112160655638556)))) (node (node (node (node (lf 1597573) (lf 131952938975276) (lf 1597573) (lf 1597573)) (node (lf 15503581351) (lf 1026937269984591926) (lf 15503581351) (lf 15503581351)) (node (lf 14966972615) (lf 7305631306099873546252) (lf 14966972615) (lf 14966972615)) (lf 3227913)) (node (node (lf 7526974222789667537028) (lf 126458467762266) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12819226791) (lf 1116998268758081600) (lf 12819226791) (lf 12819226791)) (node (lf 52232909840411) (lf 8191102048734865047574) (lf 52232909840411) (lf 52232909840411)) (lf 3195211)) (node (node (lf 117108525670547) (lf 8412724189696705167388) (lf 117108525670547) (lf 117108525670547)) (node (lf 1581237) (lf 6493884492663606050824) (lf 1581237) (lf 1581237)) (node (lf 15369781444) (lf 7010528451209908797478) (lf 15369781444) (lf 15369781444)) (lf 837755296490422283)) (node (node (lf 14966595743) (lf 8855274923874838855732) (lf 14966595743) (lf 14966595743)) (node (lf 125908377182403) (lf 6494019600652427411464) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175194289) (lf 7969885257028256448574) (lf 16175194289) (lf 16175194289)) (lf 1144019867797536832))) (node (node (node (lf 1409392645) (lf 12482723894) (lf 1409392645) (lf 1409392645)) (node (lf 101166882275464) (lf 1144039658134208566) (lf 101166882275464) (lf 101166882275464)) (node (lf 1080987069697327248) (lf 8191246158425383026700) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3195157)) (node (node (lf 1433739) (lf 131956831289446) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 8855473095452583051340) (lf 11879686289) (lf 11879686289)) (node (lf 6376087631) (lf 855766399552307222) (lf 6376087631) (lf 6376087631)) (lf 85771235328007)) (node (node (lf 50031738724379) (lf 810742498040643628) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823216672815) (lf 7453151213295266594824) (lf 69823216672815) (lf 69823216672815)) (node (lf 135805726941351) (lf 972878685722574886) (lf 135805726941351) (lf 135805726941351)) (lf 1008900880973791243)) (node (node (lf 123705863938193) (lf 8412670159695316156468) (lf 123705863938193) (lf 123705863938193)) (node (lf 1777863) (lf 909828288926007304) (lf 1777863) (lf 1777863)) (node (lf 8523817079) (lf 999907975907491910) (lf 8523817079) (lf 8523817079)) (lf 1117012563684425818))) (node (node (node (lf 581639) (lf 125356808634426) (lf 581639) (lf 581639)) (node (lf 1417261) (lf 8855392020763685584954) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 7305631310497920057364) (lf 48933972254741) (lf 48933972254741)) (lf 3195173)) (node (node (lf 9731940489) (lf 810733698457960476) (lf 9731940489) (lf 9731940489)) (node (lf 12550824083) (lf 9150593986731289870426) (lf 12550824083) (lf 12550824083)) (node (lf 1843297) (lf 6272640667264605274138) (lf 1843297) (lf 1843297)) (lf 12885426187)) (node (node (lf 8043618172539877081226) (lf 9150503889449974857772) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 4362584112) (lf 6051225685288554807304) (lf 4362584112) (lf 4362584112)) (node (lf 1621361844068098148) (lf 828759099868315690) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 98965375500340)) (node (node (lf 15235063971) (lf 8855464075059188760628) (lf 15235063971) (lf 15235063971)) (node (lf 99739700883462732043010058) (lf 909801898499457032) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 66528373178456) (lf 1144040758518464614))) (node (node (node (lf 614411) (lf 119860458373196) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 8855392024062220468288) (lf 3288719399) (lf 3288719399)) (node (lf 6376071191) (lf 101165002719252) (lf 6376071191) (lf 6376071191)) (lf 3244337)) (node (node (lf 12013707411) (lf 7822284264148849655836) (lf 12013707411) (lf 12013707411)) (node (lf 16711622837) (lf 9372063005305799114848) (lf 16711622837) (lf 16711622837)) (node (lf 7181459523) (lf 8191102054232423186464) (lf 7181459523) (lf 7181459523)) (lf 15435874315)) (node (node (lf 10537312397) (lf 9150611975841031946284) (lf 10537312397) (lf 10537312397)) (node (lf 13624713411) (lf 6272631650169745866760) (lf 13624713411) (lf 13624713411)) (node (lf 140203907735783) (lf 7969849220534656024624) (lf 140203907735783) (lf 140203907735783)) (lf 131950724382774)) (node (node (lf 12148121765) (lf 954868679756480566) (lf 12148121765) (lf 12148121765)) (node (lf 13758931085) (lf 7969660049559096819724) (lf 13758931085) (lf 13758931085)) (lf 140203773386943) (lf 125354795368476))))) (node (node (node (node (node (lf 286725) (lf 139648446742556) (lf 286725) (lf 286725)) (node (lf 15369281669) (lf 1116998268757737526) (lf 15369281669) (lf 15369281669)) (node (lf 7449731147) (lf 7969669056758351577100) (lf 7449731147) (lf 7449731147)) (lf 3187075)) (node (node (lf 1155085) (lf 139651667968076) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 8412724209487914467392) (lf 7449468971) (lf 7449468971)) (node (lf 1777753) (lf 5903651740395191353366) (lf 1777753) (lf 1777753)) (lf 3309887)) (node (node (lf 14161240211) (lf 918820093004709916) (lf 14161240211) (lf 14161240211)) (node (lf 34088820293674) (lf 9372026978707803340900) (lf 34088820293674) (lf 34088820293674)) (node (lf 15504007331) (lf 972865487422292000) (lf 15504007331) (lf 15504007331)) (lf 16107044875)) (node (node (lf 4228128799) (lf 9372062976718496792620) (lf 4228128799) (lf 4228128799)) (node (lf 15235375299) (lf 8191093033839028895752) (lf 15235375299) (lf 15235375299)) (node (lf 140203773452463) (lf 909831590682116158) (lf 140203773452463) (lf 140203773452463)) (lf 981886982677020730))) (node (node (node (lf 1335435) (lf 105565196386356) (lf 1335435) (lf 1335435)) (node (lf 12416589991) (lf 1026940568519524406) (lf 12416589991) (lf 12416589991)) (node (lf 1974479) (lf 7453223273088327909388) (lf 1974479) (lf 1974479)) (lf 3195149)) (node (node (lf 385041) (lf 125359358771296) (lf 385041) (lf 385041)) (node (lf 35737416605713) (lf 954875278302806092) (lf 35737416605713) (lf 35737416605713)) (node (lf 122610245066907) (lf 7453277321781414592534) (lf 122610245066907) (lf 122610245066907)) (lf 3318163)) (node (node (lf 810733704834072708) (lf 8855464061865049227292) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1417373) (lf 7969624018563054534664) (lf 1417373) (lf 1417373)) (node (lf 1892455) (lf 8781415882289246978086) (lf 1892455) (lf 1892455)) (lf 1026906486276390940)) (node (node (lf 14966579351) (lf 8486367063997741006900) (lf 14966579351) (lf 14966579351)) (node (lf 15369543813) (lf 8191120055436793167880) (lf 15369543813) (lf 15369543813)) (node (lf 811059) (lf 8191327250706466537534) (lf 811059) (lf 811059)) (lf 1117004867103031372))) (node (node (node (lf 9463472261) (lf 15033172022) (lf 9463472261) (lf 9463472261)) (node (lf 58827831894059) (lf 131948912394294) (lf 58827831894059) (lf 58827831894059)) (node (lf 6107586627) (lf 6125012668180596998164) (lf 6107586627) (lf 6107586627)) (lf 3277079)) (node (node (lf 1433759) (lf 17046683754) (lf 1433759) (lf 1433759)) (node (lf 8855301943827497320592) (lf 8486511196778003169364) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 140202833862875) (lf 972859989864153110) (lf 140202833862875) (lf 140202833862875)) (lf 10470121500)) (node (node (lf 120407194837147) (lf 1008900880973873196) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200686117039) (lf 6051207670890045292552) (lf 140200686117039) (lf 140200686117039)) (node (lf 1071983720075411622) (lf 8191210143922015158310) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1116987274916986924)) (node (node (lf 8265006124671624773776) (lf 8412697181293080428596) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14564237449) (lf 7453340364479616499720) (lf 14564237449) (lf 14564237449)) (lf 1040503) (lf 1117015862219309152))) (node (node (node (lf 1122313) (lf 112163071557696) (lf 1122313) (lf 1122313)) (node (lf 26391299309604) (lf 8486529196882861523002) (lf 26391299309604) (lf 26391299309604)) (node (lf 119311307530437) (lf 738671709728833556) (lf 119311307530437) (lf 119311307530437)) (lf 3260711)) (node (node (lf 11879456905) (lf 810733701947621404) (lf 11879456905) (lf 11879456905)) (node (lf 29140413874196) (lf 9150621008329054142554) (lf 29140413874196) (lf 29140413874196)) (node (lf 53332622901280) (lf 828755800259641370) (lf 53332622901280) (lf 53332622901280)) (lf 14227767307)) (node (node (lf 18143888187405) (lf 954857686116761644) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691389105) (lf 7010456377123196321800) (lf 106115691389105) (lf 106115691389105)) (node (lf 58830449360938) (lf 855785095679164458) (lf 58830449360938) (lf 58830449360938)) (lf 105562444922934)) (node (node (lf 15235113123) (lf 9150620987438333214772) (lf 15235113123) (lf 15235113123)) (node (lf 981897982156300426) (lf 5682263784414951669772) (lf 981897982156300426) (lf 981897982156300426)) (lf 16712122552) (lf 1144046256076603504)))) (node (node (node (node (lf 286739) (lf 105564659515436) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 1035940071326974006) (lf 1368103) (lf 1368103)) (node (lf 1695947) (lf 7010456379322219577356) (lf 1695947) (lf 1695947)) (lf 3252619)) (node (node (lf 42334217805837) (lf 126458065109076) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702699) (lf 1026926275271098432) (lf 11879702699) (lf 11879702699)) (node (lf 66526963769429) (lf 8191048005539336503318) (lf 66526963769429) (lf 66526963769429)) (lf 3227973)) (node (node (lf 46731190509587) (lf 8412670146501176623132) (lf 46731190509587) (lf 46731190509587)) (node (lf 105015911276699) (lf 5460866824533992112136) (lf 105015911276699) (lf 105015911276699)) (node (lf 55531981545509) (lf 7453250307880231714852) (lf 55531981545509) (lf 55531981545509)) (lf 16643981323)) (node (node (lf 6375596059) (lf 1026919677798301748) (lf 6375596059) (lf 6375596059)) (node (lf 11953868503918561476612) (lf 828753600028393480) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1144046262788145326) (lf 999907981276201030) (lf 1144046262788145326) (lf 1144046262788145326)) (lf 102263910383674))) (node (node (node (lf 1597603) (lf 123157382692916) (lf 1597603) (lf 1597603)) (node (lf 11879620745) (lf 1035951066443415606) (lf 11879620745) (lf 11879620745)) (node (lf 16175079629) (lf 7010528436916257636364) (lf 16175079629) (lf 16175079629)) (lf 3162383)) (node (node (lf 81605370723245044590002182) (lf 136354475212896) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215908654132681342992) (lf 9150566957436944203852) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122060489179290) (lf 909828289865531414) (lf 122060489179290) (lf 122060489179290)) (lf 3342697)) (node (node (lf 954862087519248516) (lf 8855473069064303984668) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35738356244527) (lf 5682263782215928414216) (lf 35738356244527) (lf 35738356244527)) (node (lf 61029808365607) (lf 7453277330577507614758) (lf 61029808365607) (lf 61029808365607)) (lf 1116978478823964700)) (node (node (lf 35736342749213) (lf 8412634130898297126964) (lf 35736342749213) (lf 35736342749213)) (node (lf 1630279) (lf 7305703361494888349704) (lf 1630279) (lf 1630279)) (node (lf 2023635) (lf 1071961172301643838) (lf 2023635) (lf 2023635)) (lf 1117009265149542484))) (node (node (node (lf 13221601413) (lf 16107044918) (lf 13221601413) (lf 13221601413)) (node (lf 90068884532267569981440010) (lf 7822284280641524072506) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14698569923) (lf 7305604288900155785236) (lf 14698569923) (lf 14698569923)) (lf 3244315)) (node (node (lf 1187857) (lf 6641602571436743295004) (lf 1187857) (lf 1187857)) (node (lf 3557187603) (lf 8855464092651374805076) (lf 3557187603) (lf 3557187603)) (node (lf 140202699612319) (lf 6272613645666841002010) (lf 140202699612319) (lf 140202699612319)) (lf 12080701492)) (node (node (lf 120407194820755) (lf 7822284272944942678060) (lf 120407194820755) (lf 120407194820755)) (node (lf 864796144299262110) (lf 7010438362724686807048) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 66527500755045) (lf 8191246172719034187814) (lf 66527500755045) (lf 66527500755045)) (lf 837768496066019380)) (node (node (lf 2617548835) (lf 8412724202890844700724) (lf 2617548835) (lf 2617548835)) (node (lf 50033081294923) (lf 7305793433487435923464) (lf 50033081294923) (lf 50033081294923)) (lf 974903) (lf 1080989264223535204))) (node (node (node (lf 145136138895364) (lf 125357211287616) (lf 145136138895364) (lf 145136138895364)) (node (lf 97318390292645) (lf 9371981919621785370682) (lf 97318390292645) (lf 97318390292645)) (node (lf 118761551708356) (lf 765693307493105684) (lf 118761551708356) (lf 118761551708356)) (lf 3195179)) (node (node (lf 1450129) (lf 954848888547098652) (lf 1450129) (lf 1450129)) (node (lf 12148056213) (lf 1026943867457142880) (lf 12148056213) (lf 12148056213)) (node (lf 15101321377) (lf 999900282681540634) (lf 15101321377) (lf 15101321377)) (lf 15033491552)) (node (node (lf 88521223397525) (lf 8855419034664868462636) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953460897) (lf 6272613635771236352008) (lf 12953460897) (lf 12953460897)) (node (lf 62129856929839) (lf 8781505956480817807402) (lf 62129856929839) (lf 62129856929839)) (lf 123154631229494)) (node (node (lf 10773132750418740527108) (lf 954865381221548086) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 42336231399437) (lf 6272559594774731063308) (lf 42336231399437) (lf 42336231399437)) (lf 69826438225983) (lf 10469425180)))) (node (node (node (node (lf 1138821) (lf 123156845821996) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952352403462) (lf 1144026463994478646) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198023) (lf 6272613637970259607564) (lf 13893198023) (lf 13893198023)) (lf 3326211)) (node (node (lf 81000834017453136398098442) (lf 139652204838996) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11745452199) (lf 8855473088855513284672) (lf 11745452199) (lf 11745452199)) (node (lf 16711950553) (lf 6494001593950499291158) (lf 16711950553) (lf 16711950553)) (lf 3227975)) (node (node (lf 46732801187861) (lf 9150539909450900865052) (lf 46732801187861) (lf 46732801187861)) (node (lf 1532085) (lf 6051162634893771505672) (lf 1532085) (lf 1532085)) (node (lf 55531914428452) (lf 101166076461092) (lf 55531914428452) (lf 55531914428452)) (lf 774704907143184412)) (node (node (lf 10805829787) (lf 8264979113515059462196) (lf 10805829787) (lf 10805829787)) (node (lf 14295802051) (lf 7969741112153366380552) (lf 14295802051) (lf 14295802051)) (node (lf 62129856913457) (lf 122058139566174) (lf 62129856913457) (lf 62129856913457)) (lf 1035933476740448320))) (node (node (node (lf 1409359877) (lf 131953475846196) (lf 1409359877) (lf 1409359877)) (node (lf 101166882275492) (lf 125351439925302) (lf 101166882275492) (lf 101166882275492)) (node (lf 1843345) (lf 855785093665898508) (lf 1843345) (lf 1843345)) (lf 3293455)) (node (node (lf 1433745) (lf 131956697071716) (lf 1433745) (lf 1433745)) (node (lf 132503030849709) (lf 8855464088253328293964) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510338139) (lf 7305766419586253045782) (lf 6510338139) (lf 6510338139)) (lf 3252619)) (node (node (lf 10134634630) (lf 7822230229749414133804) (lf 10134634630) (lf 10134634630)) (node (lf 69823350956087) (lf 7010429355525432049672) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407143526567) (lf 882806693175001126) (lf 131407143526567) (lf 131407143526567)) (lf 864785695783780396)) (node (node (lf 10625756950164884652048) (lf 9150503893848021368884) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1630405) (lf 8781442887394336833544) (lf 1630405) (lf 1630405)) (node (lf 1728691) (lf 8781560015069509140550) (lf 1728691) (lf 1728691)) (lf 119856096428122))) (node (node (node (lf 73735) (lf 116560715481146) (lf 73735) (lf 73735)) (node (lf 837765199746654346) (lf 9150449853951027707962) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 48933972369477) (lf 6272613642368306118676) (lf 48933972369477) (lf 48933972369477)) (lf 3211553)) (node (node (lf 2214731785) (lf 8412490002516081475612) (lf 2214731785) (lf 2214731785)) (node (lf 12148170915) (lf 1117009263874359380) (lf 12148170915) (lf 12148170915)) (node (lf 9371954918371161129118) (lf 7453205266386399789082) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 12482723851)) (node (node (lf 8043492070650799079562) (lf 8486421102795223040044) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1144019321196232862) (lf 8191029983444245594120) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1621357445551800420) (lf 972868785957175334) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 1008905281906409524)) (node (node (lf 11208532131) (lf 9371954894725486215220) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 8781541966586139164680) (lf 58829979623499) (lf 58829979623499)) (lf 139654621749478) (lf 126453166194790))) (node (node (node (lf 106507) (lf 136352327729216) (lf 106507) (lf 106507)) (node (lf 792728653582860428) (lf 9150503900445091135552) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 118761551593620) (lf 891813891221798932) (lf 118761551593620) (lf 118761551593620)) (lf 3326251)) (node (node (lf 1812127763) (lf 1080949679992520732) (lf 1812127763) (lf 1812127763)) (node (lf 531458844581576726) (lf 9150621011627589025888) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 6913040483) (lf 882790196339834906) (lf 6913040483) (lf 6913040483)) (lf 15301640203)) (node (node (lf 88521223348365) (lf 8486529189186280128556) (lf 88521223348365) (lf 88521223348365)) (node (lf 5033730115) (lf 7969714090555602108424) (lf 5033730115) (lf 5033730115)) (node (lf 69826438324303) (lf 855785096081817648) (lf 69826438324303) (lf 69826438324303)) (lf 126452897726518)) (node (node (lf 15369281699) (lf 102261695397942) (lf 15369281699) (lf 15369281699)) (node (lf 5167939596) (lf 7231790286609372577804) (lf 5167939596) (lf 5167939596)) (lf 69826371108926) (lf 116558702215196)))) (node (node (node (node (lf 1204359) (lf 136350985551916) (lf 1204359) (lf 1204359)) (node (lf 1035923583015338118) (lf 1035944469373550646) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714439) (lf 7453205258689818394636) (lf 16040714439) (lf 16040714439)) (lf 3260681)) (node (node (lf 7527046280383705464964) (lf 14630600794) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 1144019866924957760) (lf 16040452263) (lf 16040452263)) (node (lf 50033349713947) (lf 6494019608349008805910) (lf 50033349713947) (lf 50033349713947)) (lf 3244363)) (node (node (lf 117110136283283) (lf 8855446047466539712540) (lf 117110136283283) (lf 117110136283283)) (node (lf 1581229) (lf 828739306377019400) (lf 1581229) (lf 1581229)) (node (lf 15369781412) (lf 7231889380094826070054) (lf 15369781412) (lf 15369781412)) (lf 837755301926486044)) (node (node (lf 10671579287) (lf 9150422829054728552500) (lf 10671579287) (lf 10671579287)) (node (lf 14295867589) (lf 828755799051681800) (lf 14295867589) (lf 14295867589)) (node (lf 16175186096) (lf 8191246185913173721150) (lf 16175186096) (lf 16175186096)) (lf 1026932874555457612))) (node (node (node (lf 2483134469) (lf 12885426230) (lf 2483134469) (lf 2483134469)) (node (lf 101166882259080) (lf 126450951569462) (lf 101166882259080) (lf 101166882259080)) (node (lf 1728595) (lf 909804097522712588) (lf 1728595) (lf 1728595)) (lf 3227925)) (node (node (lf 1695883) (lf 136354877866086) (lf 1695883) (lf 1695883)) (node (lf 16174686381) (lf 9150621000632472748108) (lf 16174686381) (lf 16174686381)) (node (lf 8523604059) (lf 8191246163922941165590) (lf 8523604059) (lf 8523604059)) (lf 9328574471)) (node (node (lf 85231410240267290920763402) (lf 8855247897879028072492) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 7969660047360073564168) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 131407143297191) (lf 999900283486847014) (lf 131407143297191) (lf 131407143297191)) (lf 1035922481624170540)) (node (node (lf 123708011454621) (lf 8486457135990288580660) (lf 123708011454621) (lf 123708011454621)) (node (lf 1630345) (lf 999900281473581064) (lf 1630345) (lf 1630345)) (node (lf 8121147495) (lf 8781650087062056714310) (lf 8121147495) (lf 8121147495)) (lf 1144034161448697946))) (node (node (node (lf 1122439) (lf 126456320278586) (lf 1122439) (lf 1122439)) (node (lf 26941055131685) (lf 9150539925943575281722) (lf 26941055131685) (lf 26941055131685)) (node (lf 48384216547396) (lf 7453205263087864905748) (lf 48384216547396) (lf 48384216547396)) (lf 3227941)) (node (node (lf 10805715085) (lf 7527082315773431414812) (lf 10805715085) (lf 10805715085)) (node (lf 837768498751226002) (lf 8486529214475047567450) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 53332690018337) (lf 6494001596149522546714) (lf 53332690018337) (lf 53332690018337)) (lf 12886040640)) (node (node (lf 1286173) (lf 9371864818334892130348) (lf 1286173) (lf 1286173)) (node (lf 4362584096) (lf 6125012661583527231496) (lf 4362584096) (lf 4362584096)) (node (lf 61030076604459) (lf 7010555475006696325162) (lf 61030076604459) (lf 61030076604459)) (lf 1080962875944468532)) (node (node (lf 11476983971) (lf 9150611980239078457396) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 8191327221019652587528) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 8121139304) (lf 131950724382826))) (node (node (node (lf 1155211) (lf 123158993305676) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 9150539929242110165056) (lf 4228259887) (lf 4228259887)) (node (lf 5973270551) (lf 7969849205141493235732) (lf 5973270551) (lf 5973270551)) (lf 3309873)) (node (node (lf 14161191059) (lf 8412580074508629049372) (lf 14161191059) (lf 14161191059)) (node (lf 16711688377) (lf 1035953265735155812) (lf 16711688377) (lf 16711688377)) (node (lf 15504023779) (lf 7305703374689027883040) (lf 15504023779) (lf 15504023779)) (lf 15436177510)) (node (node (lf 720662262378037388) (lf 9371972904725949218860) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161584323) (lf 6493992579054663139336) (lf 14161584323) (lf 14161584323)) (node (lf 132507192058031) (lf 8191237171017337569328) (lf 132507192058031) (lf 132507192058031)) (lf 136348770959414)) (node (node (lf 11611185285) (lf 1008911876090232886) (lf 11611185285) (lf 11611185285)) (node (lf 112713499443340) (lf 8191020978444014092300) (lf 112713499443340) (lf 112713499443340)) (lf 140204243271902) (lf 126454307012636))))))
set_option maxRecDepth 524288 in
private def p24462 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x93e03d824e87bf01f41ef460d8d6e1832355c6b70d55197e35b865e8c7f1adc31f46af8d7239fa34dc6b90d351a2634486b48d5b1a2435746918d121a42353c6a70d651a3635386ac8cb71ac432d46098d76182232ec6bb0d19185e35d865c8027185c00946138c26004a308c6110025183630680128c131824009406981ae015c0344ec3860a0634142833e9d2b016c74a4e3181ee01647184eb983063ae2760c5d31c1137ee0418dfa9bef020c6fb4df9810637e21f1c08507c5028e03f80a2813f01fc04f4dd580c637521f2c08507c90fa604283e8843f018c10f425b8106096a129c08304a50956041825484b3020c12c409d80fe027204dc07f0135028603f80a0826b018409a4dd1810237420abc08102ad0556040815482b702040ad4ebf8ba617926e4c0631b913af61508e568cdb19b41264e698b9a16aa034ce6900d13aee0cc8e2b80c238aa75cc07901ea058409f4eb781f204de0308136826701840994c5f98be058c0b08bfa98bf307c0b28c5e8cf709fc06d835b055d04e60308199027119be33d866e9ccb063402d82f31cc9378e2778de29d6b13c40e24eb380ae01a2737c4bf097a39bc1a14eb1833a13b40e14eaf89da07121dac065076939762768e19833a1362343c6a70d0d1996144818d060a38641a186650d6e1a0a657cd3b05e632ba352c6890d49192e35c864a9bdf38641228dee8cd3004c72e86689d5b03cc0984eab805a0eb2099c19902653aa60cc80cc9bb3020c6ec46358b9216aa24fc49f0b55084e02d8212815f18d40574ea781de3a9620880cc9d4711146ed4ea181de3a7e20980cc9d3b0ae40664e9b86b606d274cc6930c313a5e07780cc9d030de474046618cc202ba74ac2831c313a4e0778e908d3b1aec34e4e9181060a3c06643e7810a0f9a317c05700db02bc31786b90c3201b40038e1a85830b0406643eb810a0faa747c06305220332746c2f31c513a2e2e785aa9d1300d404a4e8781b2100c3074e8581b21024296860e8c7318e40574e838bde0d0a740c55f07bd183e02b860e9cff18bc0574e1b9c36084a71dc2f31c7539be73780ae9bcf01446f34e7780ae39da73ec61d0cf901c670980709cf7035c73cc05700e139de01c80689ceb035c13e8e289ce7015c719417780ae05da738c35b056538ee1448e2980ae38ec35386690422003c0038e289c77015c31086491c75198633082149cdf18d4342c6b10d0938b600980af1c5a182233ac6a70ce939b607c8e6b80c2069c09a468f8d6e1a3a318c631015d39a672581b480d7015c068809100d6399e30e86289ccb03dc098424b860a092a731c445096e128a56fcadf07ae2aca730c07b049518b633a86a70c59397e44881171001397635386128c6f18dc0574ded859a0b92336c66d1bda0aba72dc5c71cb312ec2fa4177807601b206fc0df02ed18f631e86bb0c35395e20a80cc9cab01840d281329ca70b341714e518d7219b2727c1d50a62085a726c6b70cc9392e32c861d8d6e1872724c0ed1c8f13c40e44e3f8cde19ec15846278d76189a70ace15056138d603d805b03aa38fc12686630d2f1aec33746619c6a199230ac05b1c7d181e0c18163015e024c31786b90c49002633086690c0e185430c8699001118ce31980ae8c1f02bc31786330c0e183c30c8697001300240364e45815e0ec43198e438d6e1a5a720c6690d4e1a6271fc1d5042538f603081389c7701a400281308cf71aec33d4e39810a38de20780cc9c23384405746458d6e191271ac6b70c65384631a8deb026119fe30a867e801300241d8417780fe05dc70846438d72190a305c0590c1538ce0348e13815e384c30c46518d6219426f7cdef055d389671286609c63062c0984e2f8d721982326c6bb0c991a4e35c86929c5b1aec318415981020562305c0f7015e18bc31886070c16195432681b7096e0502715c0f90265191e32386b10ccd38a609880691c4f190c712c6b90c31388e32b8e218d7618f212bc08304ad37a60428de89c3f18543344e1d89f2158270dc669015e185431b42578532095a0aec08102b938660ea821082bb04040ae4e17855e385605786791c271ae43174e118096026a707c5c50be50d4e040815c86a30d4c0638350998715f430041e3873e11ba0f0c1e103c616e2660ccc3193614ac6604e0d8ba2382e17f85e69c1312542f24e0783b600c2702c5c90be9380e0d8835e9c0317443004dff8b7237f6015802d0a1137ee0f3829b04a937e614c82529bef0a5c12a4df5892617926f9c5c9066e0bd26eec44108bd2b0e1c18ddc957f021420b838307d52af66f98abd0a9a154c55f4abd9586153c55e4df395722adc2a88ab28003001c000827d042637c61588def8cc237b635c86788d031ae43404deb8d62191a0eec0bf018a00c20edc1db03ba16e26f4c41907d5379e17681269bcb10840664de38826072e0ce84d2838b072c05a81c49bc3125c2f54ddf8ba217a26eec085082e0f8a26ac2050a49082e042837d0415134626a80c909a1135e0ce84ef0826135a105c3f9081e0f8a0fdc20b03f600c26edc3d70941376614d82569baf0f5c2524dd58a7e37226e9c425086e03326e8c10702ad2b26246848b1591373e2e185e09b9b112c22680309b9717842d182e29b5b0b4419683069a8f36b46cf85311a8d37260ef8297043d371e25b84450941) (q (ReplayFast.packedGroup 6 0x3edc3d44fcf863a1c6416885c31ca60b947e885e103d2042c393848708e216cc28f47a98d9a3ed41908fcf0f520914168807f004a005c041830b185a05940948c6c8f533f143d44fcf9f8a1c8a7b4c33b1ed13f367e68fce9fa307b47294fcf86421b1a7e6cfcd1f9e1dac7d8876d027a398a7e7c5c3091a17827e6c48f1f9717042f04fc9840a147a625cc591896058c5f94fc7891e17827dacfb5063e1b327e2c5c31e61321e60b8cd3060a321a7e1c49108dd3f062a986f89f7f080413b4fbd85960b927dac6d906423ed264fcc9f05e634627ddc4070af61a9c31b4fb586da3ed27dcc2450ef53ede7d886ec9f6b1b1c17d8025002e049c60b8d11848a1c0a643c07f0102321c6694c3384c6097c6194c25984a0984688451589f2145262bc245182d31260428081098e12ba60bc0831892305c0b1816518ad305e624807f01062fbc0b08c169f67123c79f4fb1810a02047d54c438d8e1b4408b86e8988331045f281631885348e01280170251328e12283d71ad6328c1798d229f5f13e412283d70acd3eb612287e09f5711242584c879f560bcc6208c8702ce30127d5c07f0102333462381671811333e122830a989301fc04180811816333c0b38c489f530cec3ce4fa38f7e0cec3b64f1988063c62669c07f0102303e6078c1b9f46316c0b28c1a981f303c6694e6780fe02046688c0d02ce312a359c0351d66399c3594fa7865a0d7a7d2c025017604d2626c48f1b9d303e6268167181d3e8e0b0816317e93e8627a85aa9f3f15cc70741e7848a0c1a0f2c1e503ce16e27cec07b04f618da7cdcf57064e02727ccc4d9016a10f27cbc0ef08793e5603e84050d5d3e4e14481950c653e4606a80db162903860708271013d3e3e075826f83360332129c28f04de0764129436b83360a4c1b5834e9f1b13e428b4f8b9b9208e27c4c2a906b93e1e27b84fb146d18b6130862c8cef1a2433b4f8580a204b2316c0910c5a39827c1c53f043d3e060c580f7027d3dfe73380909d9701147654f7d81060a64066463d88ba18f47594f7b81e603dc5f3463d8c7a046a7bcc05500613dde0e882631cc119be13d82af0cde39827bac27b03a2097c1264f73881614a41d84f71833e3dbe08081349edb06841888299069d37e61888df887ef023c1fb4f6b81c2027a7b4c2450ada35ba260c4c10aee17c27b3c441091211827b2c4f70a293d8e17f85ea825f03ec0aa412b825e00640954f618ada17ca7afc3a10a393d762d9851c9eb711240f14f59889211ba7abc0e3013d3d562f285ad0a3d3d4e16582e29ea311242384f4f889211d27a6c2c30b3d3d2e1d184769e9312d42f842f785960cdc17b4f478752148a7a2c48b08c13d0e25d84e09e8316f42f04f3f88c23cf62d085e09e77140c28080309e7311242554f378b5e12aa2b2c07d00f61592160c2b7058106f62c180cc837706f40dd80cc9e6b121c2f04269855209a2799c11702d53cc624585e09e5f0e8c2374f2d86560d7a795c2cd06153ca614d8f2783b20952792c48d0b761782791c07900ee3c860d881689e3f104c21d80cc9e3b13e42b34f1b88861292721c05b0d32390c70f86330016084a679c07d080e1aba647c04f01393236646818b1e3532366478c8d032633ca647c191031a06546474ee581da3b9278dc18f031a32ea78cc3791d313c5e0ce80ed1d3d3c560b380909e2709fc1ad833e9e2300ec06c8eb29e1f09fc1ad86370d0e0cfa786c03b1d330ec474c8eb2983f3c345ba80d1183d3c3606b80d316493c2e023809c9e130a542ce8f07882a1632782c10102653c0e0cf810102a937462538dd09e0302e405b858e9dff0d6c0c380689dfb0644179813082b305540ac8107095519a612f81d11c7d09d6334821281bf09d406f4efb8336072276cc49b09a514ee20984d88a6b14d429d85b89ccb063c76c4d879c4a084a323c2f31cca191c1084caf995e361a77cc31b069d3bde2c085fe9deb16b42f34ef383360d3a778c4ef03913bbe7598eed9cce024a754c0611d513bae06381c09dd30a1c3194ee789360512772c4ef038d3b8e0d4834e9dc30c140c6813e9dbf066c0e04edd852606a47504edb8352379276cc4091c353af60d280611d793b3e2108ece9daf09f429585970af137961508de49dab18fc3144ecf8bfa3b3a769c61d1d6518466f586109da30b441844df184fa14ac2cb8df104253b3e15085909d9b00ac1064ecb88ba046a756cead069d3b2629383b49d8f17f426d4ec583b60832756c2a10bfd3a9e20883b49d130a84743c41f019938fe13d8e3f04993a162fe82a106a93a061818359069d389e07183fd013d19b6071809a870301ec12f81d10cd90dfe1c0837f0b71197e7598e271c6107be0f7865f0ce139fe10a8e419c820ec2737c1951cdd37be02d8dee8c17063c305466d84f619b270dc05b1c35198602d86608c0f034c3034e7580fa3a1a738c27d1d09002602e80088ccb016c332424b80f6092a727c27f1ce138d603e8e808d770174727406b80ee01aa35cc1851d591ade0328ea68d6b061473a46b380ee3a22358c2831c6901be02b806e827f01e409f421180b6084204ac0770129093603d824c828301e40a0414580f205121d8c05d0761024603b8090828701e40a1421780b6085a10ac05b042904c602c813087bb01f41ee409380ee024a04bc077012d) (ReplayFast.packedGroup 6 0x100c71a46bb850e1aea035c03500d53f8e0d18fe29f2303647c84f83853e3e0a742c1a91d093e6e0718f9a9dcb0674772435383460d4a6e8c1a31ba1406e1f383e508920df423a50198a62002280bc14b095d405620783e4a02701e403d8f2aa023108414d80cc8acf13ec2b3500f83d20e2427a8520a01b07b4135500b82963fca804c5e70bca15142a183b904461482803c5c70be140162e98e0aa0070c4c18c8dfa9ddf0344777500181b200227ffc0e301413ff612f867a998b106c14d858c80133314004421783aa085a62dc32d0362316a533c5530aa2299a7fdc38d1f193fe61c683f69fef1c4424586e89feb12fc7514353820e0d4a6f2c05f01ba3792785c0dd1e15235e46988d7071a23524b0c973071a25827f9c44909593fc60d1812e9fdf141c0184fed86ae0c541aa4df783be37da2c5c1d7043d16262c480cb0b153fae03c80f7031638b27f4c5bf0bbd3f9e16585aa8ca714c432944438886117a7f2c66304253b662758ed89fc712a40ab4fe19cc219d47ce4fdf97be1c327eec2a906c13f6e116851e9fb301ec0ea86089faf16bc2384c1d807a034c60e4fd58b6611d27e9c27d05062e727e7c2f30d693f3630c8eb2812b099404a4fb9848a36b27dbc571066e383a7d1c483198d3d7e0ea8e1a9e1b0a0c7bb4ed583da0ba230ac2830c293a661328e1499ab0d3c5e24ccb8b460b9234ec4ff0a3d181e03c86068a971a7433145478a9616b42a34c1d82ce332a608cc1119aa059460e4c1182ce05846084dc58b7a17c26cac1cf1ccd35562ea8f5e9a9f0de41ee4b159a9e2c540b28b5a9a9f059c0b08b129997024c76a811a998b00440038e98997f0b2c3b44391872232c632e861a993b0dd47864c939cfa0ac25efcbdf19263e8c2f24c93818a03046e24bdf99620bfc7d1806317be35540308cc50186030436982f31b2a369a5efcfa31a9e3edc5ef8061018202cc0e48c9301ae1bbc24486e500c2019465f8063193a176406280b300be39e41e58ccb0c420e7c296868d087a16542ad4fb785fe32c26a7ccb105fe11fc7d180650182018c6a780c30da60bcc6cf8d95985a0d525efc06500c2017c5ef8b5708fe2f52658cfa31f6e32c26c7c5c50ae217c2658c06100ca36546c7847f19613ede06280c10bd237162e884d89b7f04a4192812c9ab736f46ac8d4f0a52356a6decdc51b7a14ac6df4dc58a5a14c46e24fad866e38127d1c48709c21bba7b4c2a304713d7e03280630afa152a78dc3d707e53c4e27f85489d5738042e883670bcd3a0e0c38f129ccf09f470d40098012084a48ec48d1239362e0e786538516084a253c0b9016e17f42c94353894e0d4a316c30504c2194c09f8005001e18b2329c6530ca219d4315824b000e02426c3c49d028935760ca828d1d0518b613d862c99df0e1c2dc4ceb89522b0a10bc283042d339e0ef82548d63040c09a42ab80fa157c0ea8e1b04261ac433582ab0d1215e266dc41b070e0f92667c8310ffa045c4464cc38d861b9408b86ce9917202c04787ee9913212c2a78848985b17442f24c058afa1f262ea85fe8f7f3a9c1e547b1892a078a3d7c4f90a251ea60cd8f7c8edb1db42d2856088b7169422d85168edf13fc28e476d8972128235cc56b074f13ec2b0439987320e9c01845dd80323aaa242c33706bd0f4e02780a28617346c69d855f1a850b4e045807f01060aec0fe82768487361c759408b8db21b54169808b0d9a0c843638fb5064202fc05d80810486126c09e830b0bd2174426d8cef07a6091425f87e287a7020c0408ce68617009400b8493025213c473342439f6a3e941218d110615090e19d824318921c52121c32b090a0c847d185d1048617a42768602861702f405d80831ace0d5c62486ec81170b4c19086d501163ed405f80bd0176020c3a3872f061610bc3f283d30f7a31241ab87e90b1e3da43f043d38e8e0c8439782d1027a333c3f0430b8f4e023c7d6807f010630b2169c6d505a2022c16983d30fc21d1c1228fb10f7a0c2c09e85dc87a7022c16987470daa0b443d783d30d721f84122861103ce1fa419587690fb6175430085690ac613d427c8f5f0fa51da62e684fb0b551c6e2ea8cc28d7f0cac30046b9810a020421f844309621ef2308c2d10676079a1e9c08b05a61d1c05f80b1087a1f843d383d3048a09ac04785dd86421cba1e9c08b0fc2022c3a38fb5048a3d3403f80830b3a0f4c1328c2c87a7020c6ae42d39f6a0f4c25a856f09460b4a2b7c085010212ba1e9cfb50daa0f4c251c5d10bcd0f4e7da80bf017a02ec1ab84d907a5121605e8027043e0f6e2e985e687a7362c19d871485a70b4c3d884bb0f7d0b4e25b84bf0f91090e0128017190e0c74093411586f238b2087c6ed096e1bca045cfb51f4a021404086cd1f9a0c843d4871b0ede322c3b5808b0eda312425784b10f0212d421f85af0b66170424584850be217741d785290ad2150c3bc408b8ed61afc03f80750106020409e84431e36128c0458769011e0f4c6058c0502d605a41218115021e184435c408b880a04f435f807f00ea020c040842f0efa1dec12283db1816322418580890116064c2d382d505a6158c304856f0c61322e7d8876d027a020c0408fb919cd1ea63668fa51f6a0c843d48fcf05a201fc0408fb7027a0c2c6068c8b04c2098c1848ceb19b60bcc1108ce09f6f))) (q (ReplayFast.packedGroup 6 0x88c2f34a3b896e138250ac4bb200d284625d8dc492fb10fc2d4897c88cf16bc23385e493bf0f5c1f8497f897e37124bed06508e925e60f4852092c713fc29048ff8b8a15c447f49618096026a489c37d202908d615c823485930b2417241ef83de244a4afc50303ee147a4aecccb0bc1255e28181f90a3d25560478f2083df10ac0f784492016421c207906707c9254e4d7808f1271253e0288474927b0cdc1ae492992520952499c5b10a9124b62468ac692571a9c34c49298a064102492c5bf0bc124662b985c50be107be0f789138856242a487c5b10b6a150a485c40f07cd24262418bfe920f28741658ccf05c92416346869885cf16a41734903822e420247fc4bb0be1237e2d7860291b3121c61648d5891e2742355c6ab0c65234e7ed85e6919f045c7b345cd8b7a3f1a2d2c3371cb5168e17482e50b52168c23185110bbd07be21581ee88b70b1474e43f5836220ba0f7c319063642241fa81ef11aa23bc48788e711c111662e885fe83df0c640f7908907ea0f3422c8967212a2a9a22cc315079a11644a7909514e911661e684591c3a15a4302832b21160d7222ccaa3212a258a1fac31903de0c6c60283f508b6116448388d9125a24941c681ed09ee145a22cc3cd0636301422c8c050b4a42144a988d28b4b248c2d2892888b31164842895d11a5116649188f109f617341658fe70bc21164172445b86360f3446f908511c50fd60f7831907ea255c18c81ef07ea0c541e6903d022e116c8428e1d0ad217fc2e88fbd1429116e08b845b119e023c0b688ff1f7a280247fc1b11f7a28ec51688fd8ba2235e24b85e4919f3ef44a4445b9f7a28321fac3cd127a30141e683f5180a116c84289d913be169627d85d10bfe15a42b0445b936e26bc2e890770bfd0fd61fa9095136230cc4d743f5927230cc49d41ef863607bc1fa891911c2116c844890e88b70f3448989b9122241ec70e85690a8e083c7a688fd0b4223ba1fac31903de0fd44b38aa7011e0f341f943f5a11207bc18c83f48147013405143f5879a41ec1fa845b0b4a425455181ed05c60b2c50545a59372258c4b28e1d0ad2151c2d28f4d129d169610789450b430b2c6f9445b955a42544b643f5926e42544d541ef86360c640f788cf07ea241c46c845b2112249222dc1ed071a116c49985170b4a13dc22f892d090e3afa22dc5170b4a122c22f43f5a1120c6418d81ef119e168446783cd11ae23fc22d83f5125624a44dc90051245116e481890b12aa23b427c81ed08b618d6165863491ff41ec1e6890507ea24ac47f89291372103c49183e50ba60e1c2a188f10ad24182482d07b079a2424481890b081e38744dc83e50ad224141c3904a91af0f3446988d707e1168618d85a092bb240c4a9c8ed11cf07b47a945a189161682467c8cf21120f3447388df11c60fd61c68f1d07ea098c7fd41efa1120c640f7895312af045c1e68957212a284455a4959870a33ba4abc959210625e24a9c3cd211224f20f7d08903dd178e0f4869c83df07bc18c85e312a6045c4aa808f1e6604ec83c4955879a25844dc8ed5157240845594953822e0f344a9908512fe25f44dc902112ed254e83d83cd12aa257c4ae8e1d137215a44ab904b070e40522f1c5e3022e254c0478f33027612b421f8f4492a710d44a949619daa2aea4a9c1171f660ba40f68ab08bc710d42f18fb312a5178e08b8fb305ca25842f141ef83de422682c9014937313ec2b9856083df0c641e690990606425c4dc838d1c3a0a1c1fa8ffb011e02340e881ef1eed26e684b83cd20f602144dc90891c3a15a42a3859f081e03bc1f28e8f070a05442565097879a425a84dc13b1e41426678e9097935e24e484ac08f07e528464ac8a1103da0b2c1735093883603324edc5af095926ce047826a927b24f44ed89b3071a424604783f4a11f013404e508d9c0626ea845c2a30b3d178e2d484628b4317842d085bd0bc6372c22f8511125542264d789b10ae63872810cebf090e4082632d05907c9314e6298c6502c6300a843c45102a612b2842c38d07e1420e1c690818882118a230c44108c13cfe08b8f3ea0ff110483ec38d08bd41ee1c1841707c941e62568385202941de2b48e1ca0eb0fe4207846f089611241f550738362229a838c5c7097e17d2837c40f07d541b60648354a0d706c44005067803a0df4833506981f6049a833c12708e9419608582e4a0c710b406650618b920cdc2f9505f8b86177a82cc38720b141761d0876ea0b70e2428e505986fa147282bc3a12059415627f904aa0a706c40b6505189ee1534289504f89ee39a61658e68a09b06c4272504b8ba6150a54aca9b0ae22a52824c117100d411e2b6857313c9411608b87f2a07b110481e5043891a3f2a820c1d90a4540fe1998e5aa07b045c7a24fb3822e3eca81dc48b1f9540e608b8460a06f045c7de50358ae2383a819c197019940c608b87faa05f045c174502d84021492815c1df052e096a814c11703623182813c3bd0a8d40962e88602a047065c0e3502188c216a4172501f891e20e27f4c1b109d118b613f862c9867153c7f44c25986630927c9c05b1f25407606b81b69f33104c7cc46478512191a801c5b52005379603f8de4812b00fc04a4fd980b63f623b6c56d0ed9361e0c78d869f1f0a4c7c74f15807a3c52125c2850495393e06d8e4e9c6b) (q (ReplayFast.packedGroup 6 0x44428b9c167181930260b38161181136166c2852d1a6939fe13e852d0019295629682891cfd280e54c8a550676280a80cc40b20310e4601d837707de0e446e1c0d11d6536de2c4858d0842180a6dac29b04b5354e88786029a9703b42794c5d8aa61eba62acc4f1aa236d42988dc2989f313c6a585291aa5313e296852b1b6d311e6238bf8983330645f64c4798ba058c6274c19988e058c62a4c0d983205846064cd182ca334266cc16702ca33628b8c7d30e8e07b43b1516f8056049a048c0350121244e1fc8912977f12745df516d97aa12745e84069830a01a20abc49b02ad39f673e82aea2d714b4004516986f2100c1d85167811e207a8b2c1a302a919be0e8825f0cdd0e065f88beb07022fba8b1cd3905e636128b0c82f097620ea8afc04902592c0607281c8959b2bb4566848f1601457620b83830769390e2958d8b0cd61ab42ab400d9c860ec400680111c35456e43c88b10362201a8acc37d201524ae49585789fcb016402d82f89fb33f647f25157898e12b2262c4c5081e12aa8aac0d919263aca8a9c29f0b1545462be8542a29f01541064ef585fa081477a851e870f16cc25684b1070e402a8a6c817091e204a8a5cdcd08dd4526161869d0b3e149420a8593053e0f1411c514780aa43c2796cc2d090e3cb2613c24104c6309a8a2c48b1e81450e24e8ce0a28314c42958d90a00309f48004e37832e02040768e36a27f065c0aa409786f2100c02e807d031618e431886a50d2e189c1ee8e61027a025a87fc03701ea058406b814121fe3aca89ec083052e033280ec4df0312407289dc1011fc5340604e801d07c918f601b863c99ff038c20783fb013a00741f14c919a0233fc2418c90a27307a47a94fdf9fbe44e461691378dde44dc246870ca2731b4c89c84870b9e1b3c16584950dca1104171845f0b560e240f484f50a1e148437a5139890e44de7e5870ca267083411c513182163d3a7efd1331fbd2f7e8988bde9fbf1c4c37784bb1fbd44ce82186ee9c83102c0e78e409e4b1bbc792913286130b341845133a2661c3289ace4b1d6544ce3778bdf0ba244c625d8712a25f0e8c28e512d890e3f2a895c11705c944a608b8464a24f01940318546a24b0e8c3b74de58352379204ac0d501293c560698f149cdf01647374fbb80fa3eea708c0591c213c3e0c38f0e9bdf091c6f7460b80f2182a804c5d3201139062988e410ca5448e333861f1d66001c1095121885e0f9288fc5d10bfe0a84812511d84021a7288dc49109e5446627585e4a22f17542c38600a22b42ec38d51138a3a257c1cc511181da395a0dec5810379443e1a4834701993f2627f8fc8a21b12e4702510b818e03242c7510980fe02141ff51078102021425850d7810201fc05880bb21ad44162d785b10211037606e809e873b14041ce851ca2070eac7ed5101859a16aa87fc64d0c3543f605d84d8a1f714f42dc50f9866620f287bc301047d29365268aa084cf09141334d1384be0d72687c39d089611d2613cc271a2609846874c25984a357c61782651a1943c604290f0a1eb30dc1328d14a1e7076412c4f2b848a3caa878c37d006143be2af824c870b0e141f150c985c6394c16589fa9b0712fc25d8adc9a0f02d48644be18542164a539cd0717c2360c66386b51aad0bde2e482f6949b29cc1968a4ca1db0ccc1af50eb85e61992874c45102920774873d00b0961077625584ad07ca05240ee50dd888a11045624a07a1ba281a86ac2cd03cd389e1998f9e85b30b5c16c8030809f013c7134e0f816e02e42c942ab85160aaa57bc29f043d281e52b833b140d2b9e86a88768bef17dc7078ae709722bda872ca611ca62712871c48f13dd43861968864a1bf12ec25f8898949f293c19d89fca1bb0cdc19989fa828f051c25850db86660c1a07ec0fd01fe16e286cc2cd059627c286bc1c902fd43562458868a1a7113c1f249e58a9e154c4f250d18b5e11ba867c10b05d1433605b80b506a9432e2e988d6a19302e426d50c78696160c30050c59b9e28b2861cf4113c1419616590651b9d43060858fbca17f154c5185065890e41942384fef8a0a3fba85ec48b111542be0f682e905c6042c2d390af08e93da61c48476840707d4101803085eb3d4c511420f85ea0d741078f68a17715f46028edd0b3d3f8613d8fe0a1733e2440f50b7892a30b2853d025214e134a745c2cb1d1542d625b88a4a16712d42fa50b1891241fa857c3890a2d42b619b8a369997332c2fa4f2d9e5a138a855c29b1c0142a627c8562a14f38042109024a14b106426950638846418a743c0651d0d428e0178452a14307b41714fab82963eaa796c4b51e5a409284fc48908bd42760f68ffaa1330bf42515097a10a1792845c04b025942161e1851c9d3b3a7425850838ad230b422c8487200d420607780cb058d402627f9008a0f3040c09b5077819210f2837c3d71109419e154859aa09715b483050418712117a810c56d0b9217c2805c41907c9401e25a84e092f313fc4bc4fdb840e14927e3cdc5097222227a2c489091a2252790c11d08e93c7620c841b08b13b5627d856b0ac53a7620c84d89c4712344174dc1897215cc1eb8dc099df10840e54ac785b60b74018497992f23d4a55dc3d71b8d2ae683783fe956b032c269411b8236388c0db4ab386fa0f92551c56d1b891db61eb876c94eb) (ReplayFast.packedGroup 6 0x45a45ed47d38c5a2d3c2418bca8c5b174c88c80bf21f9182e19b8bb8807f149c0d9860b0e362cac31687e1007e182618f8315011500fe3e982e10f362cb418c879300ba021403f8075010602043bf8fa5065a2c845e38b67169e2e84201837901ee09241d886950c12010401f8f8c965b1e6c3f280bd0162005c01382c70e8e08348b882a916fd18b6251862d14ab0c547da462d894630b404180810c5a0c4c2db9107185a409405d84eb214d18b605d8025026a0b84293808500ea020c040862d044e08b436c8a5516c22e945d08b6f17162df40c68403039e0a2470d4a55810a01fc0408a5516422f1c5b38b4f17222e041bc80f70506075401f8fd894ab0214040830516be2dac5a1840306f20bcc52a462d8a4e02045b88b450c5a2eb45b183050db118b62938b71168a02ec0128135016201fc00b808121963b040e4812d02fe310c5968b2f16622c3c59b818b02c618b25a2c05d010a01d4041808116c22e945d08b9d08060de40c6827f1c892cae59584a305fa1b42595c7e10ec60c5c16985270f36020418b879300ba021403f807501061dfc7d2832d16422f1c5b38b4f1742100c1bc80f7048a09241d887470d2a07f4304803f1701182e30584a30fc202140418b9f177a2cac2af8bc29657182c0428bbd01022d9425185fd0ade2efc3de460b8366182c59583451f692cae59585ed0a4e017405e80bb016200940418081179e2e141a78bb70446089c09a8b470bfa0c6c0e08b5d16c22e745d48b4505022f5a5aec1d116ba2e245bf8b45050e2f5e2cb8fba968f2f5c0e88b8709062d1a5ebc0831696120c5d34bcf985a2edc1138b71817601fc5b88b1d1c923e425b8c0d501a639245b84b6f817602c403f80831636034c7238b6e970b2cac1bc840300ba02ec03f8025010602045c28b6116362f3c2fe85471752088c5be8227007e04d45ce8b4b05023faa5e7c083170a02ec0128ba7026a120c5a54b85970a2ede2a3857d176d2f163a187df048a1e425dbc0bd017602c400b802705fa0d3c18c82c722652e1603f80830446089c13b8b85163a2dfc13186cc970b01fc366826104be2c5a595cc2d010a01fc0418b25174a2cac5db8223170a089c13182770d992ede0418085174a02045b5852700ea2e542a3828303aa17f47328bda9657021403f80bb183e0da4724460b83661f4c3f084f90c1615a42b087e10c1617f42b787bd0a4e01fc201837907621a5434c86271c3e2cac30a83d7176e12745948b990446089c5c3809517692ede03f808116be2c4c111822716ba02545b14b2b810a020c0408b61174e12745eb460b80fe020c2a38223044e09dc3a3860b1656157c5b9cb1b16fa09945ce4b2b96562edc1328b888c17021403f8083164a309c5d241b38366182c0408b6901062e8c05e80b119aa2f3c5b985fd0afa2f143f283050f260c5418c879b058e1d1c1548bae979f33545e7910722db02fc05d84da9e1b0c145e24bcf817a02ec2db8b73179e17f47f64bcf81022da40418ba3178a0c4c5e74cd581022da4042916c97af12bc3de4bcf860a1e4a5b9c083174602145e88bd70abe1f82305c5d30bce020c5d1807f200a0bf4305822704462ebc13b8b8304be1b32305c52701022da40418ba3017a02ec00b80271726075430a86630d2e182c5c1820d04ba0c641258cd48c17020c5d181d501022da403f8b23017a02ec1318f0d04960c0c66a41b3817a009c37f8bcf2336467417f821f172614ac5eb80831746075414180bb004a04d45a9808116d201fc591808517a202c432386df086a2f140e486f31d0a2dcc5ea81b302c61014305519d8df215343844bcf80fe2c8c0428bd10fa615343f287e1233a2f3c1f7842b0f4d46762158029002e1e9c1d683d71f621ef28b6c4af22da1ef28cdc4a3017e02f40138593043e46665eb852b1725459605f80bd185a3afc2c9505581062e8c0428bd117ae157c3f090550fad3f56017802d05bd3d1e1d48fd51e8d140e2589165095507e628181f91e8d0b3e167810d05c9465e4118843022e1fba8cac345063e022a8c9c9e513b215444ee51918952072a1fec1bf09e5038e07183fd191d144e27b8512a31f154445b518d907207b445c518b891e22a245ec54f1179083e16585c9066e3d4c0f4820ea313160c2cf51878aa2154c5665185a20e134a85ad0df216a22c28c1c5c9067617ca88acdc50b3d417e6a08cb305e6363282dc5510bbd402680488a720b622b488a905f115d445688a9009114e0bf4423882f1d82173c44584411156460627c8fe6a22b445480488a720b622b482fc55320bd45fe2588ff10955445625188ae8d7f15a435f505b8dde1bcc88a5009a0ba13fc37786f3201222bc423905b1f8a222a82dc3a30a4207dc1038dcf1b9a121c2375009a0b61bbc3799115115a40242b4859aa0b721fc37786f3222a22b427f917f10da175470588af20b6226442385c30bc2121c245888b07463d6282dc4ff20b60fc41eb88aaa0bf417c423517f8552205c8bec2010a3d45ee1d4846ea2f30c0411b49e380ae45e24cdc93b133609144f14d33850e0a0c13d8d32a2f3016402e8b52968b062c0c18b449cfb39f473b4dc588b23b74700411b89723712079c0f3030a046a06ec04701b945ce0268f5680a7014c2374cd18ada158a606d17319a230328bbc0fb01fe12b28bac0830536)))) (q (q (ReplayFast.packedGroup 6 0x100c0c58e668ca301fc33986510d832c8c2968b188ce72ebc2968b8c8ca3278c05f80bd010a01d40418081049614a42968b8b172a2d7c5a48b9b04c209ec201818b0b1a165470a424b93c60214041808117a22e8c5b48b9316a60a0c0ea8261031603dc3a08e611fc219cc1ec86510289092605e80bb069e0c7c3cf4247817a009c04b821f011a0c5c0d983450ece1d44165823903d20b8a0d9c24b0119025e046803f017a02ec04b82250ab61e8c7f6879f068a1e6c39b84a3044606ca112c0bd01763c4c2ea8fec812f00fc27f808d065602f405d835906aa17542a185490afa156c04b822b09461f947c48746812f00fc04680bd01760d641aa84ff0baa150c2be855b069e0c5c3a48096836701fc0418b7303662c5c12f8b1c836709841318b7e812f01fc041877f0ec61f943a382a9173a2c741318f52811b00fc042807f00ea020c0408609044a06cc360877f0fc21e6c24f87251f4a1e4c3bd832d16ce2e845908bc7175a2d3c1238245049203542018379031603dc04b80af1c5a0f5c328808d02811c9603f808306321dd43a3869d04462e7c58f82611755127e01f879b0efe02f4041802701021f6c10f82c90f260c5c18987630b6a44e428f42c98ef60cb42968b90836700fc1128609017a009c1648749043e1e5c3168c2d204a127c3c1877b0a5a06cc5c8449f89d602fc05d808301020c4c2db9184859300fc112849f0f3a409425a8c2d090e182427582c909c21c9418d8788859313ac243815f1dca01fc0408b151fd2020c0408789062e0c4c16487568f3b00fc11280bf017a1d242c9862d0b3e1df2316c0bd017e164c013821f0c5a46623bec0bd017e164c3ec87dd0ef21f5c2b683371799127e01f82250606127c3bd87490113022431687d68ef7020c0408ba31e1a2da2316c52d0c591d2627f85d30a9229d434e449fa04a30b430480bb0162021403f8025002e020477a849f1de2421428d9109092a04b40bf8c430dc62cf458783ef1671127e05e802704721a7410f42258efa08941eec79d094508961ee87b31f4a021404180810e920ccc3e0877b05a2172477a87c30462089489c85e7195e1d742e986a1048a1d543ad8ce909f6127a3e1c07f010630923bdc07f01061dec1228c2f1abe099468682311acd1f062ad86cc8e931e043e0855b0e911f067dc87e28f671ecc36c43dd8f6618241ee87828f67020c04083130b6216d42f382310a3d0f7630487670ab61e6439b824507ba1e761188f55078e14921eec799017e02f404184a30bce1e742e9833b07ba1e5a3bec0bd004e1df410f87a3844a1a723bec55b0e8e18243cd87e10efe1df43ed84ff0eea15243c985d505a2091486d87e88efb1e6c04180810f461df41968793062616d428f47a383d208143d0cf530ec5156e03f80831f7d00fe2ad803e8efb01fc0418d8504621df22adc55b0e211e7e05e80bb01160d3a3bec277184a1d1a3bac54701060204189900312651c9e03f808102fe1dd43938c870f15156e2ad82fd0d29156e2ad8695879217aa2adc695004a0bfc2ad877d22be125470485af078a11ba3bec0bb00fe02040bf84351601156e17f822b0d2a005c0588595017600940e081270ab6310c24a8e090b5e0f14239455b802e009409386c700fe020460b8c19188e14b430a855b0d5a19aa34ac6950e870f2461646a397d614445fb46a1810a02042d784b08d2b021404086a10b5e1a54258916c8d2b009405d86a1026a02f401385d3043e162404080830b623fb418985af010a01fc25983c90bd608cc1188fb505fa09dc34a84290e863154351877d07ae1ecc2a687b88efb1f342a687de8e8702f4013821f010a020c3da878d0ef21e843eb8ca30e7d1a5604285af010212cc04180bd017616c47f683130ba6162403f80250d2a2c043d8915f02fe310c3a1878d0ef21f0c3cb8c5b0e511d0e3a187d50a9a1f9a3a1c79f0f9e1df43af88e70e851e7e03f808102fe15342b88c530e4d1a562c486948d430f242f246958d2a1a84351c79f0a9a1e8a350c0850d421f9c3e287df1b821ee2350c54d0faa1f043e6876d0f651a563ec87c30fae1f743da876d0f410f762c985731add06ce041808117160c145af403f807e06cc1ee862d0a5a1f2c3bc87d70d2a0c5c3ad831911ce1cfa34ac0bd01760d5c0444675817a02fc2c9462d817a02fc2c980bd004e087c0428b95010618b21eec0bd004e087c042808307ba19d45ca862d8c5a2e6c29487d687bb0f7433ac52d0dfd0f7601280bb017a009c10f83dd026a2d221eec0bd004e087c0428b95080601fc58c808116be020c5c5805d017e02ec03a80f70316120c5cc85fd17220a14182847f172e13ac269849b028a194405780d51e122e32044cfa5017a009c10f80bf0106164c04483dd0c5a14b43bc87dd06761e32316cb8b0abe2e6a1eecba10abe2f32044c0bd004e087c0428bc716aa2e5462782f30ef100fe01f8089049702f405d8fec82c7058c0db4089807e06cc02e808500fe01d404180810e223e943e9862d191a1a545a18b1116962d5c5aa849d08120de40448e3507ba2d641f7916507862d42044c285093a0c1435186a10d4a19d432886391b0e050c044800f04951a561ed8fa50fa6149c03f8025010602042418b2916da2e9c182828516561a5434b864d1eee3e045c3815f02ca379c5a04b2b810a) (q (ReplayFast.packedGroup 6 0x49c0948323059205ac371808f0d99168e05e86088abb01fc040817f0e562f1460b40bd817a0c9405e810f064e1cc418d83210e9e1d443ae82451b5a1d2a05ec0bd05a7043c36840bd812e0b4c05f831703fa157405e85a28b53025c18b81fd017b1b6405f80bd01760d3c669832d0da9168e1698fb10e4640ec01f455d83fa1c8460b83170f060c8c2ae82450f31157618e873685a710ac0878097004a005c1698127037d0b4e21583230dda1b1c366831705a6344436c42d3862e1b8c042807f010602040478c3118160f5c09e878e837f1d5438c87530eba0f5c0df410f821e0b8404b8025002e0b4c7d8855d02be049c0df842b0dda1b8c1eb8702837f021403f808118be06fc66b81671825157604b807f01021b1c0bf810b063637b436c42d385c2005c012812d05a6025c03f808102fe310c01f86f905ca0b2c2d1876a85a7025c1708017004a04b403f808102fe310c17285a905960ba40f485250712118c3b541bf810a01fc0408c5f18a1043e04b803f05a6043c1708017004a04b403f808102fe310c4ae410f807e1c242a88609037e3ec41708025002e049c37687030dfe41742ad86e3021e3a8a2aac3a31eba3f0a169c03f0bb23fdc01f87090aa60b840128017037e049c37c84871e950b261d49108837f00fc3848551012e01fc040817f02160c6c17282cd05d21e342f182c8812f157438481bf007e154c04b86f8849700fc3af85530aa21d6482e875a837f15740d680bb016206fc0e083270e121b347ee86de837f15540df862d0496005c01282d3024e310c2adc4911e95092e00b802505a615540df8127049629541b7807f17e6021463c808318da31c42ad82610e821ce41eb88108c5b1574304c7091f8200fa2aac0bb016215522aec0bb016210d42aac1c903860c7c18d808a811b005c013808c893f124423842d3817602c40fe832503810b2601f878b0aa61e42125c0bb0162092c30481c0849700fc12581bf189215bc25a8fb10e2a0b247d686de859316f4798876a849702ec0588321039102fe7d88025002e36fa01fc03f0e21023615f820c807f00fc05f8029011a0ed2124c2851c21023601f83bd1d7d022615f859e807f15541248317017a02ec013821f03fa0d3c01f87930f061e3417e84a30f2a0b246c2403f849207f42aa803f00ce02343cd80890f2d07f618b82d2811b1554124803f00ce0d6424f8711011302f405d8317069e009c10f80bf010a020c04082fd094608ec2ae81fd0496179c35084db0b2631540448d47093a023439c449f817a02ec124831706b20d3c2aa8027043e00fc03387db0ef20bf4196823b093e07f439f82450fad155612485550c170bf41ed455d8aba3ea43b3455d85920cb43c0449f80fe020c24f45558a4e092418b803f00fe020c3c9877f0646022c3a3879f0f360cb43f08245093f30bc01a80d1010a020c6b58f191ad10f7601a855d1b861ab4311424984921c42164c333066e1d92125ccf10a5a338a124c609017a02ec03f8025002e0204124824b02fe0c6c085812d069e3ec42aa8c2d048e4092125c609017602c40e4824b05920f742f285d3093d155636886ed0dbe1c5436c84bf0666332a24fc31b0dbe1c5436c86ff1c4e1c0a1eec0bb1c910b2661684ed2049092e05e80bb1df1092630480bb0162070400b8025024e092462184950495092600b8025024e0924125cc2d017a02ec03f80810d8e1c547b186d506aa1b7c19b8c0e8493125424b86e91ece1bca123c0bf01763ec424984d2822b100c08a422583620d8204bc3a1221102363c382450f6d0226044852b0a523482044cd750a5a349a03ac165182900fe01f807501120234117869c811b13fc8be8097062a023434e82210449025e27f809722fa022a04bc4ff017a02ec1a7917d011b02f405882c70d3a1c6c11687490efe1e6c30587e8811301d401f80bd00fe020c013821f011a025c30482490f3e0224123822d04961b041ee849f04c61ccc39a82c90e6d127e5c1852d16f50f765d1852d1715092e3cf80830f1a1de43cb87d70e7e09141968ba08113025c124879f007e01d404680bf017a164c316808920a9092601f80750c12023404180810492127c18985b10b6a234a124c03f016202f404b80750c120c6c18b808d004e087c05d8025002e0d54123822d024e070437f807f01060204360824b0a5a2e8c5c182491675092e03f808301022e2c5bd8b330493098c58a8716848f00fc03a808d017a009c10f84a30fb62e3c2968bba812f00fc03a808d017e02f405d831f22fa0afc2d6858d06320d3c300862d0efa1e5a046c22f04660a8c304851f0b6a16b404685e7017a02ec1a78027043e1dfc3cd87930fb60cb46c2408d817a02ec041808106260cac1aa84a306ba1e6a03ac03f017a02ec0468097049201d412383451fd9091e1248317017a02ec1aa83dd017a009c10f877f0ec644e48bc41b39822311a03ac08d012e092418b80bd004e087c11c81e900ea1e843bf4075807e156c0468097049206cc1a28247060602f4013821f0176021403a802501060204616813516e2194439f867304962ebc5d88b9d16c62e345a68403050607540c58e1a8497278c01f850b010a01d40418081054a0984154824b16c22e945a585550316100c3554673810a01fc03a808301022c6c5928b2316262c7458c8b1103aa) (ReplayFast.packedGroup 6 0x2fdc73c803b0c36188432e868d0ab2300c02d828304fa2fbc5f883951e11016e0ef8bed00b60604719807917ce067c0d083348ab30a2c2ae43958a4e0edc5fb83bd17fa41ec1f6869903b21a8c2ac848b07291a66063825584b60c6412a464383ca096a0e6c0a9097a2ffc2048bf9039a186473c44bd83be2fb40c081a703522f9471d8bf4866b1ccc5fa41cd9c5e192c05681df17da0cd42938615042608545f781cd001e12f45f282f317ea06a45ff847d0eb512f60c080c9018e067c0d38be717fe10145fd838304b60fac1818ee6866b02a40ef8bed030212f45fa833517fe069c71d8be4897b06a45ff8335880a45745fd41df8f12077c157c0db01b22fa41d88b0e83bf031c5f9822b04462c3c5f587970c4219fc0ef8bf5055e2f940cc8be91ffa19ec5f7825d19cd0abe5f9822b03be2fd413f8b0f0f2e188433f873f17fe187402b822317d61e6432586430d321e446018be9066a0abc241825f17f237545f741df834a1e745f28bf90d32300c0ef8f82866b06040cc819703361e545f28be71ef62fd419a832d00f2051425e86328f3b06940d4890917c91e6630c87970f310ace14082b28f2f1e2406c8e788f2b06640cb879517c91cfe0d4819d0f2d1a6634c819b0e7e2fa23ccc3c1161d1a661e0869900f22f9c0cb87978f222fa234ccb0f17ea0a343c88be9032e06745f38bff081a1e5c01c8beb04421a6406c8bf08f2f06745ff840d051a01640c08e3301b21e263c58bf08e7f0f040d48bff081a06845f38181161e035c3c4873e8f231e2c3c847959c622f9a3c8c0c70f1f2fc43c6cb0f17ea0d6c13f80d70e562fac73e825d04be339c5f7478b844e2fca159c59705651a6603c81810d3239ca39fc4830e7e2fe23c4c28d17ea06940d48be517fe120c23e8bf90eb70ef45fe473f80f239cc23e803b17fa0ee45fb466b8d5e001c7e6461780ca00fc0668f7d04f20a741498bef17da2fc40ea86170426036433586891dae157c39f8bfa83bf077c5f781d717d6009c01087890a7e07c43ad8bf88f1300bc3af8bf9090611fc5ff8bfd0ed706a43b5475f883e0ed239bc27900c600fc39b85271b92087c5f7802b04f62fc472a8be5090603bc76d8bfe8e6f029c78c869980721df22bccbf706ea15e21d8c3b1078308ac5f943b18e6e2ff41d883c117f10ec639b8bfd0ebe2ffc1e38bf70f122fb4600803f00be14b41ba840907621a6470f861517de0a6c3c58be5033244423c5c73717fa1d7c484473798020efc5fc8789007e039402f878b018e11fc39b478b882a3c5c7548be508fa2ffa3c4c3c518022fb4601878b0e721e223c5cc010b2e1d623c4cbeb0d46390a30bc03f0a5a14ac5fc8e8918050fe603d81d51ccd0aae20382aa83e307c40748b0e83e307440f4853f17f2300429380cf017200e47598f190c362fec077861717e2097c0f886a306fa0fe41f2478789ba06e21b3c3671d091e0e13d825f1cfa3a0473047819cf22c3a3becbf304462faa3bdc73917d5039e02f80e701991de60c3827f0d5d1dd613e828317e23a4c5f7476b882a17f427584d88ecf08443b2ce251cf10dfe1bf8f788ebf03940ce84ed1d620c84580475d830206140c18be51ede2f9a392c52d1801064e0c9818f0e4a2f923adcedb12110dc61b88bf28eb32fc4119c23317e51d5e29682128cef097c15845798a521a8c7b989050aad0936143824d0cee15e23aac07b1ebd1d4e5f78f6d17cd1d464898bf68e9f3b6c3a5c03f18011d062548abe8abb14ac121855c8e7f105c032852b1efa2fbc0ea86151be238bc12f861917d641ec1fc8bf71e222c3c39cc23117e51cde71e8be48487000c00582428e6b0194600803f1e2e161c0ce841d09de1362399ce8d17c91cc609a8be48e57088c5f944338816300c76d85fd19b610cc7804729830238f2392cf7117cd1c8e01f859717e20a4c35b4721819a1c7e2098ef68e330b14074823e8bef17cc2de85f68e2f0b440f34709981a312a37fca0314de0cb452246f9947a2a4c1968a6a8dbf1b7c500833b14a51b7e19b833313e51b465018337066627d2366c2d321c221e2360c58b047d0b4e16988528d67281c52646ab8d560ccc0fe833721c51aae527848f0d4327fc19d8a508ce72a04545848f154119464c38975091e25b2316c0d7036918268a6881e8497092c44b45e390261fac08b88088b530dd47b9424980f609222d1c0d10d651576145862e85a743e441f424ba09220ea0fec333066e27c20dfc4eb01da0db40ce81c8824704140aa410f944a29841968a80817b14342d540978b6616bc8a8403f807e01fc0408097021e02f42d18123037e07f43aa875f0eba02fc2a8817f0eb61c6427f8c1722fa091439841fd8246168c05e803f03fa02fc30487b90aa21a743da41fd8b460c8c0df8303017a025c2ae803e837f048c16983170f0e0c940fe871f0b521e0a091c10f004a005c24d812304961d3c0df831b024d092e09185a3017a00fc18b87910aa23f243c641238936048c2f181bf812e01fc040817f017a043c12581be8bc7048c18185a3012e0c8c01f80bd0abb15742a88fc900fe02040bf87290fae315c39f4123817a043c2f181230ebe0c9439541238bc6168c087803f004a005c2a881231b7d182610285a28247048c892875a8247048c39482050746258a2f1c10b0b46009400b815f027a))) (q (q (ReplayFast.packedGroup 6 0x3c4003828f05262fbc5fa830505e6120c23f86bb17fe2ff4331864d1db20512083c107015e2fe4205810517da15745f2818b00f201640f886371c3e090c5f8873f0ca619ac58742438aba2f940828bed17e602bc5fc840b031607c403c80590c6e387c298822d1b162faa119c0af17f2102c2ae8be5031607c403c810517da14c43304107815e2fe42ae8be5003e009400380cf019a104c48441058056041408382af17e208ae148821e820f0414083855d17ca062c03c80af17f207c41198c0317e608ac6008b0f0a52183a119c10500562bda083c0af17f200ac2058af71805041609d855d015e041409d8107053a08cc2ae8be5031601e40578bf900b207c400f8025000e105406683950c321abc20484bd0bfa2ffa119c0af0aba191c082413f815e2fe42ae8be500f2062c07881f108fe2ff42418bff00b218dc34386310c9a3c3c19f813f17d20d640af8eae843b02bc5fc855d17ca01e40c580f103e211fc5fe848317fe016431b86870c62193477083051d86057c78783591d5e2fa2083c13b015e157400f8025000e041414f81070802033407680ef01d21e3c5f441078aba02bc09d8105053e191c293855d17ca062c03c80af17f207c45f9822b0c1e2c3a082d105121e150c2d98108815f15745f2805903e2093c1a18527015e08cc5f6853f180630040828be700f2062c12186370cfe1a9c0838bf50f162fc42cb82b3066e15ea083c55d17ca0164057834304662fb40828be7031607c403c82430c6e1a9c318864d180214fc601821d0a82149c078802d0032007c01280070e46041c1818ac70a7211440a2857b0f322afc2f684db0589090e1a1823317da087400f8025000e033c752410786ae17b42ff857b083a1a2406680cf0c71041608281070a7108ce1198b0f0686149c127855d17ca0bcc1218bf517e602940c2818b17d22f9c1b48f6d083f2fbc3b28614848700942ae8be5049e0bcc5fa81f10686149c05783f9000e090c35b8bf0848708cc58780af0686149c0f882af048618ba1fcc29305322fc45f782af0ea908ce127855d17ca107c0038343015e15745f283b117d2061411985270526087414c8bf117da2fbc15783f8883f2fd417983c187822fb2057c0af077e2c3a057c0af015239e2057c4010aba2f941a1824f000e0ef45fe8c0108fa2ffc1558bf1015e10dc26984d91ea230b47a29008815f188433f86191c5e02a42008343049e007c0128007019a107c5f6853f053a44f46018bf517de0acc19680ae883f0d0c293824f0aba2f9400f800705e618545fa8f7d17dd0aae2ae8be5003e009400382aa868700b475342ab9dba03bc5fa8e8f05e62fb2127c411055637ac30f83bf161e093c5f882af1cf10aae2ae8be5005a001c1558bf5068602ac0c2818b17d22f9c1d88105020e2c3c1da853501da1a6460143438aba2f940788130855715745f280f1032204c2127c55d17ca03c4127829505220a4c1478c0317da2fd45f78c010a56085c70f86491df9093e01280070d6d02be1558bf1015e039e3c58bec815f15745f2819100f601640f882f301ce100420e841f015e2ffc60186851ab9039e2ae8be505e607541558bf1032201ec02c81f1005a1cd433886830c66093c1a185771806039c7148b0e855715745f2819100f601640f8802d05562f9c2618bfb0e822fb4179875b0e6a1a0c319833f06863a0c20283590bda2fa45ff8ee50292135a3adc401083a107c7ce8bff0eb6300a3a0c2ab17ce041c082802b0a721d04065821e8eb71a1c6ae474185562f9c08281070a721d6a261c2ab17ce041c082802d082e130c5f685390769130e20b82ab17ce15745f2819100f601640f8802d05e61cd4341863306861d042618bfe8e6b39347648216855715745f2819101e21e440a2849b0f2a03c42ae8be503221e440a281f100f6126c3cc879717da0bcc7378bff005a0ed429382ab042e300c33387350d0a3a0c5f44799883a105c5ff849d17f51e5e03d87970aba2f940c8805903e218cc30e8bf30456088c5878e7717d51e5e01684010f2e14fc1da47979806101c3cacabf17f51e46327861d077e1e023bac64f1c9a0754108c2f304211d6e01683b48e7f0abc2988d950ef515662ac8c008d47001c34cc6171801191e00f8025000e033c72b455d800e38f229cc5390a8216e229bc30304b512f6003848317fe11fc26c84eb17f90e5607487808467007c01280e91d4907c611981f118060a043c442c597fe361c5fd41f1882a08cc13c801f004a00ac00380cd072a096c5f7827b17e20b140f8877c858b0b142c64395804a09e400f8233005a00640158ac7072a087c29b90fa872b00b4012801f00322b1c11982790056001c0818451020e2f9410f853f17f20cd42418ec717fd0cd618c8df7062508ce00f8bed03bf0a2c6018007082a1dd2073c41f000e0a543a580e6839b0a5472b405b81ae3aca006c28721dd001e0068bf1000e08cc587400d9802001c58783b117d2077c5f6818104fa036c1e483bf17fa2fe4296800d08122ffc0d3847f17c9001e60081df17da016c06b8be90332065c0cd8be517ce2fd417987950c8e37ac003861f00dd016e0e681df17da060402d8bf90a5a0034144879d17e9016e02d8bfb00fa077c5f684bd17fe07341de8bfd1cf218747c98bf5034a11f45f2405b83be2fb40e68181076e) (ReplayFast.packedGroup 6 0x18c0328be500ce2fb45fc81cd0eee0bcc5fa8bf3045a2fac01c8eb30c3200440e78c02839b2fcc00281cd00ca018c2a38bf900c22f940e7c367121107360988b0f00c62fb4030806717ea0a24052400581ce0734601803f0262001c0e78e91019a2fbc00286151c5e18640988780839f0a2c01f8131161e001c0658401039e002435b8bf8839f04c4587855d00cd073601f800701e10526140863282631d6439c8c010292300c01f805f01d2001c0988411019a2fac1e08c010b2e09e415783b117d214ac0e782131be2393412f867d17de393c14c8bf48293300401f805f01d2001c0988411019a0abc15183b117d202bc14f829b05422fb45f78bf506b61ce45f583810cde37bc1798730826303a4600803f07622fa402f800717f204c40a48c03082a033414f829b05422fb45f78bf50c2a393433e8ffd0ef505265fc8c010b2e1ce41e28578826303a4600803f00be001c296852917da300c14f8e56802338bc349865300223dca052cbe503221cca033cbe5007e0abc5f8800700ce001435b8bf901ae2fa406780a51de22422052c2af17e2035c1b88be8800b2c3c2ae8be5055e2fc41488bed05262fd41798295180614ac1478bef0c2a38bc30c86671bd60294098800500dd0416600803f076e2fdc587805700ca02bc0038bed03be04145fd8149180603c45f88f110c3238bc0e68bf503e22fa48ba8bef1d2a0bcc0998be483e30abc0578007030e04d439941cd800e300401f806501e22fc415784110542444406690631ba62fa421c81cb17fe17f47cc41cb83123e520a4c10517f601945f68b0f076e2fdc600803f0822001c2038149019a033c07685590eba2fa20a4cc0117da14ac2038b0f0076001c05b861717ea072c5f7828f17e20abc2ac813f83221ca45f2410580ca2fb40ef8b0f076e2fdc01d8c01020a300c295813f02922fc41478bef03971854717861900dd05266008bed0a562c3c15182af1e22165c11c86190c4207a4717867f0c2a09ac158413f980200fc0328007027d04161c18065180200fc0038105027f418c83d4105961e30041db8bf7000e00fc03280f117e23c4430c8e2f05362fbc30a85270ebd03c607781cc81532fa458780f1020a2fc45f982b3015202ac03181079c762fb2078c74b000e03c414a8ea0820b02a4055800700c62fb47e78bf51cf23a1430f83590cb606e426e810481e32fa45878bf1020e2fb409f8b0f01e21e3209fcbe9161e041c5f68401000e03c42fe84d9000e13ac78f8bfd1d9e14fc23f8bf8820f03c405480ab015a001c7e78bf51d0a0d6408284dd1e3e06e4767865b0a4e448a082c5fd08021362078c29f05422fb47e78bf4815f00b40578bf901e22f9c08284010812100c1628bfe820b04fc5f6824317fe02bc5fc855d17ca001c23f8bfd020a0abc0838bf1019613ac1558295051e134c6018bef0a62085c2a5824e820b02bc5fc855d17ca11fc5fe824317fe03c45f3801f004a04140c2819117d22fd478b84ed016e032c72e81cb068e05248114105846604fc5f6810517ea02bc5fc8725027e2fb40788be70aba2f9402c81f100561d5470d8bef039e0c446fc8f6d17d6094c12e83591c2e2fc2082c0af17f215745f2813f17da0bcc10a833f1806041439281f1027e19845f6433f827e2fb40578bf903e214c4330823384862ffc0788be7005a01f45fd8419046508561218bff01e22f9c01680cb042a01f4162cbfb046712a41f54215827e2fb42ae8be500b207c43198e4d042a300c14d8e9517dd08560578bf903e214c410a413f84862ffc09f829717de0a7c601807b03e20a445f882af0aba2f9402c829d17ea064431c86a5049e1abc32a80cb000e08cc5f4835b03221e1c269424f81e22f9c0578bf9093612a471a8bfa846704fc14b8bef00f607c41488bf1055e15745f28059053a2fd40c886390d4a0a7c60180cb04862ffc0788be7015e2fe423f8bfd09da08740e58bfb093638d210ec419232104fe1218bff020e03c45f380af17f215745f2805903e2007c01280071e2e104c5f480cd030a11fc5fe84eb09a612a45fd807d0d5e18641ca4107803e009400380cf1d3d04160788be7005a00ac03d807d17de2fec20d825b02a60faa078c0af17f215745f28909027e2fd401282c5003e0874082855d027644140578bf901e2100c5fd84330a9103c60838c03027e2fd42fe8025058a2fc4119801f000e0abc12780cd0aba2f940c5807900b207c407886310c9a0d5c18181450936341a09fc2c517e204145f6855d17ca0bcc09f42c5820e300c00f8025000e0a541278e9685670d9c5fa424f820e300c2ae8be5015e093c5fc421d820e300c2ae8be5015e2fe410e824f88422422121c0af17f215742418be4843b02bc5fc855d17ca001c0838c0317e208cc10e810517da0bcc5fa8909004a007c25380cc843b2fc409f8bf5020e300c2ae8be5015e2fe400f802509062ffc2538eda827f08cc157810517da00ac121821d027e14dc5f742438aba2f9400f8025000e100406680e901da2c3c7e78be884670abc0838c03020a2fb42ae8be5031602bc5fc81f101e200b406582a105362fd45f782f3060a1dd410e81450806126c1f58bfa820f04145f6855d17ca062c0578bf903e214c4205810704862fc4157823305e60fe45fa4243820e032c0578bf9020a2fb42ae8be50316)) (q (ReplayFast.packedGroup 6 0x224a2c2c08320210c3e0d0830f0245000613e80d9000245522bdc0d919263c422bcc4bf15e515de6cd91411a8115764018117106d1566421848b10a1152e23f8d3889af00dc02d439989ae255c1cc454988f611f465b45419e720f9409f901a8a7f02e406481c08a7312447e18477089a049a29bc327100914c615f859f064e0804298902c8a6b080415f85250b3e14c64ab80e30515135e26b851c89db042c6f644db804a049a26bcf3b04121492266c889022e20b2264cd4b038213ca261c895100a045c41c44bd94ba154452d44a7824637fc0aa4433939e238c0d889a481330264093441f85120a1468d42c5858a22aa20ed0d905c90fe60b090ec87831b7c37c430986660c221d8cd8315d5058e0c18162852303b41484395830643fa0efc03b03bd0e060ce8ef086d300ac1b4436786ce1c6a1bdc4031a9d0016077800486e300d46e1415d833e05721b4c01921d10d9e6aa90ba86af1b0411e40e78952039a1a1c0511c0d058e0698162867f09f43ab409184c2024206ac0d51d310c46090811d1fdd0b4e2458ddc843b301410e871a858b41ac43942b98f6216bc70442b3899a3bda157c5d30d3a088c789410381f2040c23842ab8d6238ac238429b8ae2166214bcf5912263ce2148c41500450a3e047826c851709dc18c8db484df10d424c40ad8ae202b2135cd1b060a34d212fc29d043d094e0c281b6849f175426485850bfd09361d08524848731fc6398c45167e31847e78c6a82b705540ad81a3095508ce00d802b0251087614e8ee2842f02dc77542158ffe223c08b88328427175430142119d5a180a0f8c51100de32c41c941dfa03a392c02d41d781ea18f208ac07d0229073e1228ed4839b012c04e41bf9b062bf20dccf3b0a41064e15c91888293444c4af8f3b07323f6a09fc02d003a049a09ac08500c60a7c8494131881e0fec1f34107a31624b2082c0cf115e122444a40e783464292067c48d217902be43d887f091e2212056c54d0b3102a61cf8476814b355c1798cc680db11c41e1847480cf06a426c40338cda0ffa011c2a104dd002e06d8148800f0b4c366833706762152002c2950b3a0b1a001c00300162fb40028bf504fe1e22002c00b17da1e2c0058bed02622c3c00180ad000a033c5f8828104f6001c6018bef17f230046e487370a4e2fec64e87508017000c00280b303bd001e001827b17de0a04601827d1baa2fb2001c00501da000c0988be900662fe4082877d02622c3c0118bf1000a033c05b80071cee18643108e510cfe019c5f78ffd00162fd2033c6210cfe008c5f8800300662fe400280cf1baa300c600859701ce0ac2019c55d17ca0014098840b081203b460180a917fd002e0e887828007002c2ae8be5000a033c0988b0f00ae00cc1ac80030c32187c033865b17d2061431686af00f205aa001c005019e04c45878eb3014a000c036406786d22fca019c00b0aba2f94002803300ce01b2052c0050aba2f94033c18500cd01b600280cf026201c4587403380f601e43a9402381de0012005c55d17ca00140678131161e2fd40c881070f1200140678131161e15745f28bf50322041c2ae8be517ea06440988b0f00ae0014067800b0d5e18640118bf700da00cc01c8beb03ae001405b80b3016204c458780af043e149c01890f106f62fec73a8bf880db15745f28bf5032204c45878057000a033c0058e32804704c4587803b00d9002e5fa855d17ca000c005802317d601b430c8e2f04221cac5f6406d800a033c0988eb3161d008e0028bf50046019e0768be8804704c4587807917ce01f45fd80030aba2f940c88005019e02bc003835b1dfe39dc0af86190c3e05547f186810cb60c0c5ff81b909760d02004c4ed04390016011800917f20194002806717da09f40988b0f055e015c003841100da300401f80cd05362fbc03d80a50c66187478883b717ed0296036800917f201942088007180200fc06682a1027e2fd2036c067000e0014601806d17ea2fb413e8131161e0abc0578135014901b60048bf90822008c09886a3161d008e0048bf900ca00140338bed04fa04c458782af000e10042ae80a517ea3df45f7802318060edc5fb803b1d6618646008e2f0a561852011c02317fe00140338bed04fa0abc0988b0f0aba02945fa800917f201943a74023800a019c5f6827d055e04c4587855d014a2fd40048bf900ca001c206840518062fec1508e38801302bc0038009015604d4011400982622c3c00282af00ce2fb413e87250011008e002806717da09f40988b0f055e2f945f980230a4e01b4601800908122ffc054847f037e2ff2036c131161e00140338bed04fa0abc80c4023800a019c5f6827d02622c3c15780570046300c298840b0dfa01b2011cbe5000a019c5f6827d02622c3c1578007180214b437e90011cea39c45fd8bff0152107c8ba8cc5004610ac805407180ae01c2033c193052e2fbc14f8c03000a0abc0988b0f1802165c3958beb0cd2019c2af867d17f618744898f1117ed064e03180071c722fec0e6819317f107360318007082207320c9c063000e064c5ff8413039b1d2c066419380c630040028131161e001c01f80cd082a300c2948281032639d2073c25d1bed019e13d86768023157c126400597e230040738005007e001c295852d18062fe414a8e86800b04c4587800500c2) (ReplayFast.packedGroup 6 0xf5c42245058abe0fca219c4330a0a23843e6871b180a0cac0d48347086a42344d147cd926e20d44c589c50c22265418a8f41086a1f0a3e5c9fd1c06286a282c433120e10cc28287c59ea6210a282c1ed0a0a2512219c7c50fda1f1421587cb0e36301419581a9068e10d41698433071a268470189ac886710cc1af89a48f971f1441887cb08561f1441a8ffb10511f2e3e2848b218614446ee47c5a07a10ac3e28f53085640f428287c591da23c447a909d11a10d1e01f83470ea10b9e08b82e720711f0e4e289a309be26ea282c2cb0a0a0b923e0c2cb0ed21ee621f90648f6f121c6e747b59b9e28d23c3cad30f0e2bd23d9c5071ea1137e7d6833709be0d7a187c4c7061e180a031c245096a018a3d8c3d7048a023c61844f3866e13ca3d4ca0111e2380c51647a3929223c41fb8a0c8f3b372c0f4879c8f430e244b1479f9b9e26423cec963071237723ccc9c5230626523cbc03f06cd1e566e78a388f2320d43c4855113620f5c4e4478b874612443bac03f0eea1e2c237478f83d21dd23c6cf350ec91e2e225844d0f051e264da883507ae272a3c3cfb3125d1e0e10381f700611dd629085b308dd0eae05b80cb08790d0e00c83ab0eea0e7401f851d0b6616b41a147819b9627123bec48d091629e23bdc7ff036222a23bbd00b03dd1dd601f85250a3e0eac36d476587523d748bd475f9bfa03f23aec95311c51d6e245888e8eb32b7c57f4757914e123c44647558bea39642bc8ad88bc73fcc20c8507889245fa282cccf03da178a239c4490b71049601f85450a8e16cc2838505024a11ca188c5b3062201b2239d027076e11ca3a9c0d719391d4621384390199046e543811b15051cc6227845107ca44fc2574125824a1cc23a7c43b0199014e029847086870d0c23a474b891620aa3a0c48b112d1cfe24688b08e7306a4066473784fe455239ac48d11591cce82189d28e63047c018472b89162232394c1e91b951c9622090388e47249c5678fb313b91c8619d910c89e70d7c0d690b309e51c4e0d8808f02d91c36267902503423fca252c4d3042104f61eb8445027a1292382cdb70c010a4614885fe8e0306a455a834e857b0ad415e80cc8df73bcc30246f98a7e163237ac79f0d851bbe3018cef0c0118f62e8829108b1005600a863c8b0b00542c24653802a194a124c01504910a4600a8290868700541a14399802a0e62188c0150621116e00a845a837300540dc46e5802a38e21bfc01506fd1b8600a914681e300540784023802a008a36fc0150e411b6e00a8f3a8da700546a946cf802a3712366c01522291b2600a914a8d87005488746bb802a38da0dec0150379052600a814885b3005416c4203802a080a35bc0150f511ac600a8e908d4f00547be46a5802a3e3a160c015058106ee00a81ba8d47005478b4699802a3b6a344c0151db907ee00a81fa819b00540664687802a374a018c015006119de00a8dcc8ce310bc2dfc4c722ae434c2574591895e113c80a458f9e6e02ca1cdc1b11e590db60ac84ae86c700542ea824f1aa50a6612d8db505321802183c32d1f110bee01590a285770e3446c8442848736cc6d8849d19ed031600a84c718920a44059c4c70bfd019626384f280c7175410985ff065615a418385a70ac5017e0cb816f038100861cd846e803f03bc74740158166005417f8687002a125c2f5801581660c843868015003e018c093802101660aec032805f0d921b0c3698dcf090e03141e580a907120fdc3704063863a02ca030c375071d0086031805f047a1c3417d912d016600841908cc3002a007c09680b300c6018402f836d06c60314121402180ca017c1e58063047200841d1914f063e02ca17dc0b300c6017c17d823c818b122c37240c39bea124c7eb40c189360f8a059c67701663f7c17e80c10e1902ce06080b3092e1c32060c0b3090e373c36940b38166170406185e0816702cc060858f185a1c32061c06500be122c24686e50dde1a641e540b381661bea060c0b30182355437d40c18cee030438984350dde02cc03280630df6151c2b48a110e19030621a82fd1fbd02ce2df80b3086a19c2059c0b30dea16fc61680c301820d5429380c50b221b6c38287130da615342b883371b5d16fe2df870c816716fc386868900be01941e583a10166031421e88d70b5a19dc061806305fa45f4163823903d21b4c7a986ce8d1316fc21a870d0ce33c942f245bf8b7e19c482d87048ce330cc2df806500be17841e586710dea0e8c3724685865a344c6d646839f3605fa317c62f1975177e2e085de8cef019402f86850dca1a1c24883cb0d061c3434286e507120e8c37a8c330df619dc6aa86888cef1a14372868709221c4c33b86d28d330e241d186f5086a1a263828c5d0e011a1e34191368d0b1a0c3868fc50da519de36d80c301820cdc1aa80610cee32b423f8d888cef019403180610ced1a0e2518de117be1bba33bd163196d19c624784350ddd163e06280c30b1e449a337c483199119ae3178cb88cd3123c4eb466783d20932331c5af092a3cba330cd971b22120c6594653810240ca324c08f0005191e24884768c7b373423a462f8c5e120c23e8d9c8c5f367c23f8da68c5b01742058e448c4311740228392849311442278030832306441244617a106166a148c603052213ca30aceb306e200dc001460f8916))))) (q (q (q (ReplayFast.packedGroup 6 0x293a1e0c09706ba0f042a8903b14f90f0654c914514f50ce63918af08437447419c821a81330e7c0f180a91eb6112c226809915710ce621485c1012e12e42f0421b8672137c22884df1f96121c88e80970672086c1db86471eb2042c18c83c10aa620dc1728ded059627e21d2c8bb10920cdc437421b812e176401f821b0a8e442c07883010479086e18c83391f96121c1e583a50982137c88e8097007e086c33b849f021645fc1e08553106e37b483289f887830f0445d90711135137e04b8fcb223a12e639a84b38aa612344534485952228e41078b0688a301cc1e28538883b3ce420785408673447416ec0971f960a2e39585530c1d06be5108553143906ae1e4823c828b2b242a98756812f025c1918097063e025c1938427087210ac04b8435057e0a2c0a285d9007e14d416e833903fe07cc33b82c100da37f407c80fb038a03f42eb85f90bf606ac0d7434384fa455219cd1791b920a7c13b821f00363e6a16ec089012d0b0e2a390270a8a0edc8684011880e0042145c42b05150b060938031072e0052145c09706460c7c04b83270582025c3cb8351086a05142ec803f051607fc0f98677011201b42bf8751038a049c09f8eb701f640540d5850709a10a2e15f91790112086c1458f0b21ed0b0618c8096834b069c0d28602843b0ecc2a789cf091e26f20d7c03f058206f42cf409f8da21bfa04bc145013e00fc21a80970746052421c84270326135449480cd023617048218f351e96042c2f0841d1c45025e04b814fa086229c2a788a8829b0c041ab4145886a0b0a08dc2dd069a0534189410788a2133c0a784b2819f06cc29680759832302403a8ccc813f10d408d8339043a041c18d85c10bb200fc21584390292006404f83250bc21944067814503d245241a883010ce606bc87a835c843b00fc89783a3068616cc79086da820f10d408d832508560ce408d831b012e17042ec803f1e82182408384390292257c00c802d06d2096404f821d06a20c0435585f3186e359c295826104c634d46bb82211a2908767a691490ad207a42ec821d0bee211c7a9833b132d0ce621a811b0672025c7e58c89064a137c25c848489bf153c40d88e710650ce604b8339086a025c2198f40898341ec48983ca823710d408d43399182153c45d411b8b82046c39f85e082370b0c7a0848702360c461d1877482373d0404b82c306723224260854f062226e448c8573079a12d48308f390235130643883370ef60d7a19cc0971e82322418e82c30672153c25cc8310f8222d219ccc89067212162468aec86730c7419c88328867041c2a7875686230c448568a8e876723544df4347945e123c50f43118f522bbc26f8a8e858717640828fca843b123c7e34125858602be11f823d0b160a7c2cf4097812e02bc092831b068e15f42ea803f043a0c442a24125886a025c19280af1f96025c89281250e7e0c6c24385db1c460ecc6f68e5302163d44238843f220214341e08754876721741d988e710190ece24689f085b30e941cb82d8815f10d401f8367015d05168728f530cd1033e519848f144902be06780af0ede1a741c481e9040a3d046ee8780815f10ac05741258642025a057cf3d1e8217842e18849142e41f45124097812e3f2404b8145015e0494602871b035200fc2ea90c70ea1049621a857d180a12d42ea85d9043a049408284e1201102be21a80af0766410c49043b3876617640578f41090e041421987ee876705143f980af886a025c18b80ae86c3322c42040af828a0ecc05783611b9e121c219915b000e0d7a219cfad096a0a5c86f4361876605140038e03108d02be1d981450866373c1b080af035e380c81d8aca835f0cb4087848f14c902be2e185951f5a0cdc26f85f3090a103414080db035e10ac057873d0e763852057c5d9015e222c7fc907286c324f41ae8361065a06c453244339f9610cc81d87ca88671aac087848f14650ece0a28433107e170c00385e10766381424384b5052e42d2219c4330b861df42f04433941227fc2e689fc8767296450489510e2e2a7a0a2c31d012f025c82e876f071205141d98433086a00fc2e1876f07120d9c89285e105a61f0a219c097028a0c54892803f06ce41743b7838907663d342b482d30f310ece4c488dd07ee24d20a2c097007e1a740f48367224a05147a988ef228a23ea0a2c0970d3a07a43b7838920ba44947a981e9205e25141fb8a0a812f025c0a285c30bc210d47114145886a410c4c64097812e10d482187fa812f10cc0a283b3086a025c8324447891a2bba1d9c433086a051416585c30856149c2ca83390aae178434682e5090e042c08681131fca0b8c7a888bb076607ac40c43b3910222d445386f7113612e430984471bb50ce616585c305c61434153c7b90b5505162198505028a1c6c21a832b012e1ea485789430fa60d7a04bc71b180a06a404b8449054b0ecc26941458a0a10ac29385950b4e155c51e8a0d129228dc3b9877114021aa435685bd059e023c32687cf06c243b41af8169054a0a9c19c8145098218e23e7c1b1086a28b22d3c5a720861f3a3e9c1b10f9f10d44a345a7886607b46e582e905c6121c08585a71ed2145a1a3c71b06920d1a282c433086a10ac28287cda08628b2282c80b03da1414729831513ed14160f682e91b96042c2438f511082023c4d985051c3a) (q (ReplayFast.packedGroup 6 0x25c0098429029e043c0a283b30aa2086a087c14f002610b42148423017a025c01f810f13ca08742a889d913a2239427083a10a3a3fa425a85ad0da6269a10ec0970f3d06be27089d2829f004c21485d9029e05140d785510aa62b3412681e905cd06be04b82750cce0f020a2c429012e41740a2414f802610a4087814f0aa2154c6e782e70cce28d20a7c09708a209d46e7854f03d2093451c410f8026108c2168429012e41740a7803f017a175436984b5043a373c27090be802706bc00988e11f8a2372009c1af0026043c2a88fcb059e122c4df42cf890e00fc05e8099084a0b7415a81e9091626ac49b89a305520a3a0d7c10f0aa23f2c0d782cf09162442167c0bd00263f2c0d782cf090e0b7489c82b4859f122c47741af9f96043c2a8875b1f96121c05e80130132175416e80c5056a07a48178f53035d0ad627f85d5007e258c1db82910a86132c2c38686835f21344a28a0b143204360478f1a8027004c0868113891a122c4dd410d8026010e6e788228027043c04c8113035e004c246890c8027154415a82cb0bb6154c7de8f53008604340f48fe5059e1bf44b28ad1154a07ac84a83f707aa004a167c69d07810ad62468a1a835f044c6e788428227122c0878f3f022615446e7879d11e5044e19c810f8132025c089850b093e17040878dcf05963d4c7de8fe500860ad481b82cf155225a43d5808f07ee07ac1f983770027004c34883928227026404b81ae817b02f408982f9225a1d9217cc0bd02260e8428e84f5049a07a404b842920ba026417c855105ce20d44f4893b208e3344833899b062a269a173cf5311e6287c1a382e685f307a413a88351322270447489ed208e274c8c1848f1fd2267418a89a884eb09d448a891f189a23da13acf531462288424782e6822702f408985c107463cd43ba420f896a3a8a0e9cdcf0596121c3c782e28227044c81d882a8227083c2a88099017a170426f81131b9e122c3fb41138596373c7de912b022604347a981e905f2074c5688aa704ea259a17cc96d155a2b5413ac7a107ed074e810856d1ec2159419e82cb1fca11e423e863505f2074c27e827489bf137c81d88ee89bf137c81e8a2489bf17642ac8f40841f025c087820f093f40ec4e0420f9b9e083c15ac48b1229083e81b8892821f2644510903d11ed02f605e855305ba043c214820f056a10de6e784870a19083e51e8a2d041e28da087c2dd013202f42a9810f106a263c4d789e10eba40841f984b507ae10744e3410f85ba043c24880bd0132154c24f9065089210da24fc7a3147a28dc1c4856d1eb225fc513410f85ba02f42a980971f3210740878dcf091a2bbc5798ad90af24082087ca3d145a283451b876d144d02f626f810f012e10a41cf85c10a0a02f44f689d3097a3d0a05ec49f05963d4c4be80bc8a0b28c452584851e85127e24f879489bf043c04b85c10132137c49f8835136a277447489ed07ee023c28883f313661e242af8f490839137e04b8099021e170426f8dcf1f7a3d4c243810b1ea214141c485110c8e127a282c50511ce26144ad89df12dd141655b8539124d137e4a68a3911ee284c5238a4b03da023c4d983f30abe0f5c2f88a2b096a1072087c097013206bc214810e835f06bc26f893f136a277428289c089bf0b2c7a984df03da144446d890312d106be51c894d035e23dc7fc8a128a730fdc4bd450da18202a2282cff911d1137e567912b124d10de45a888111763fd444d42a7906e0b2c46188b709f20a9a212c425086e1b0c1b184cb222e1a1a04cc31f013113067e580970e6912162468a3088a3373c52043c1812e051219cc553043b373c10e42b5906a273c4f0820f8ada284204cc099056a083c2aa82d389420b4c21480970bb22af422883c107120ce42a885530eb20fc219cc0970b82124401f84850a9e0ce44f244a1892200fc2ea829109961a1c2c39117053a0b0c2a385b3076e3f0a19ccb0915ca0ce45204485956e27745828a3915c211141eb84a120ca12d42d7829085a710a4263841c841f083c82b82b5041e0b4c2a98485090e02a4085848d139e3ef45164485a0864312169c09705a5083e15a820f056a13042a981e3090e247424689cf145a2ac457782cb05ca042c7a88ad9088a0f5c2428dd68983025c15a82d385a6176c25cc49f097212f624689d28973121c2468a3115f63ef48c0810b088a3d4456d449f891a2bc2169c0970bc2170c5028a311fd223da15ac2b50852415c04b8145029d0ad604c80970bb200fc16e911d205a45f410080e30b5a0b4c15a8f09093e1a1c38281a90bfd127e78485ad012e3e5c20985fe8517025c145448582ca0fca19cc445230108765168a1d131e3ecc478421b93a6123c4e0414f829e078e2a985e10b8628b45008fe911e1053e04b85e10b8606bc4c88a311f6623da087c097028a3f2a04cc21b021e10a40a7839f013244b40f1844b0f7d02661e48098829f415c2e085d9012e178410e91870f0e153c19c410f821e053c107c3a32059053e10d810f029e124422884c107820e2424280970bb22af410783f0890b12442248f51063245fa1e0c4910f7e112c7e1420f812e0f043c887590aa62a5c586820f14810f062a78551090a2772087c21b0bb20b74100902d0712038c18c82d30546025c08783c085a709dc6e49178821f0b4c25e810f0666) (ReplayFast.packedGroup 6 0x25c45f42bd871a414211fc323063a02f417e83170611088615e823883eb2314464856d119903f61a28804817b0b1c07e815b085602f20adc2050a3e16d417840bd86460c9411083d301fa0b7418e8317017a17741678de10bd6179c1e385af047e07d4370850302b60c3a167c2c7086a02f411085dd078a0c7419281c5044203f416e831706a20c4411f81f5059d08fe11f82f0817b0b74163833d01fa175c21a8221072e0c5c19c82d9017a0bc42dc81f50a110b3e17582ce84430b1c21582d30bd60f24163832505ba10ac16985eb062e03f42f385b105e20ef418e8de106a2001c6c680af044207146c282f91a050b4e16982c709aa03f416e8323064a0c5c18e8393086a0d4400381c51b1a0ec4177439381461c6405042ef900a22bc442881f10ee306c4aa42d3867a03f418e831706a20c941c98097010201fc05880bb0d661cbc0e08c0e81fb0c9407e82ef05ba0b4c11983c504550b4e07e83c505ba03f4169846b05de08ec11585d703c103f619283a104660ad4177852505ba08ac03981290a1203f434a85d6876310cc7e543a186460c5c18e8309067b12542f542dd863a0c5c30583a085a717ac24a860b064a0bbc11983c704550b1e18e831706460c941d88de10c16179c2f585af076643cc00383c9058e0cf416982dd02763b4442d8e5b10c90ece1d885eb092a179c2d883250c160bc411983c904550ec618e831707430c8c1844393817a11d21abc0e906ad0e062b7824909590dfe2f5810486fb032c836436994ca2a2c1968a3285af10243a9423f85ae08ae11f822b04750b4e003835105a60da441e42d3800e0d440e284d1216a0b4c6828d6d048a0b121b4c1c509a242d46828e0522b50d862a688c8868f02d483b4345915e06c443b43399f620ce219ec84f109640d442942c7818e0b1c1ab43398daa1bcc38a86d90e421bb2188c07f0102001c60786c6861f0d440e2800705a6303c40388010fe218443f74309812e218c42882d1012e001c40f886303ce2312163c0c7016a0b1a17cc77b10e10b9e46288a310c622e44428faf103d0b7674e84ac837f06fc25b83b085a7202c4068817102a1c84410407580ea0bcc60740a59b52029453942cf8bae0dfa160c2c10a5614b46c942c19a7214a46a142b5805a007409441c3816e031c0e14035806e00d400142a78ada166214bc4831b2507e66c98d430a5a366a00acf4705920ea46878ab9009a00540fc866c852300b40aa421d889208741be84b085170c241fc8dec84eb0a7c30042099e8e0ea40fc8209002909ce2228e6884ab0ea47a7421d8892439c7f94121a08a21a208ec121023a1b6a10dc55d1125081e12a831283f70fd43f641f1868a1bd2048c0d1012103562d880d483c703b41c041d3805a0da2097cfa50e4d00e601c81f0822b017408a411f806e3b4a087c0db0ef1043628383e5019204bc2f140d58b6e0c3c8ab40bd8b6e1134225820305e1026603b80d4812f004c2ef406394da153c53440138026025c031878b1f9617642ac40638026018c7e54097812e154c42480138b86178404b80bd0966043405e84910b86025c2a885530132004c45988b5094222ec5518f61096a0cdc1fe886e8133025c08680bd0aa2154c4598429063a22d40878491007e175404c8291096a154c44d8ea31101043e45a886f209622ea086c0bd0516373a05ec10d017a17640828dce821b0e8c3db8774817b02f4009810d0b861e2c2f084870bb21d2c7a981e906422b9c27982b50e8104363c580970aa21d6c6e740bd817a08146e7869d012e15443ad40bd807e0e8c2ad8fc30a4a047c22581fa812f025c0878097109e025c05e81d3021a0c942e082a683a71e2c05e413784e63daa086c10d012e04dc009814f0c1e373a0a7c3a309a904de04b884f012e074c0a74103820604da0e9c0bd0982025c24881d310ea078c25088ca83c73eb425f84b5052e22820e9c31d002506be2488f591eb6112426287b3072e0f920a7c8bd116d043e39a810e828b00b41f2410d812e213a062c361000502f604b860f1f9502662ea80c480c71234423401380c6004c3c580bd05a6004a031c063013204342a88832821b025c399409980c6004c04c8145090e176c0a78551035e0e8c3c68f5903a623cc507894b147e043451441af8aa2154c04b85d9146a248c4bb84371f7a2af408590951ea21d620a7c145090e004c04c8097029e0e8c7ac876503a6253447b8a13148e0434515414f812e053c0a2c063002605142a881af0746074c42541af8aa615443da414580c6025c492845080c7025c031905d028a3f2c25e8553091a273a0a2c09700c641740098145035e154c21b87cc835f10dc24240638026025c10d8063097a154c0d78487062106be82189ce80c702f42ea8013007e018c1d184ff12c6081c0fb801501fa0b02031c0970132004c10d81af0aa620d405e81e3139e24e418a84e100c626620d7c9b5127e23a40d7808f096a10743c483f28437004c0a284870622026400981450436154c48e8487043a0e8c4b181e9219e11da10ec7cd090e3ef40858f51043a111c2468ab1021a2b6210ec48d12e5086e0a280970026086c1d181d30909086e0a28097029f176c25c8012828b004c0a2810f0aa6026405e81e3062a373c4a48a37145a27cc03184e0828b0e8c3948962821f025c6e7884e8027))) (q (q (ReplayFast.packedGroup 6 0x50416a82e502260c22094c17d06c101661fa8d37004234ec02c80f9073e2e3c6a083910252012c028832f18510e461fa8d37004201641cf8b8f007634ec0af839118520dc406883ef1dd90e4602c80f9004202f48454059993234ec02c837f1a790cbe6858511072101661de8d3908060f245c78d4100b201f41fa8d370042120c69f841308aa057c0348cf9097a3862034c413007634e401f8059093e035c0c2806902ee327430c82c10c961abc3b582791a6a033419781a31f02338222ac3bd1a72100c1fa8d3707922e3c01d8d4100fa127c21186190d2645a429382c10ed634d47588cf9021e3c24694437f890e00841bf442380de2e3a1fac02107860dfc69e43b59d7632621cfc0f9009236fa1b0c02109950c4630e817680c3018469e42c38586463c45c42c38a9e0d820dfcd3f01bf34e423d8d3c8043037c0df8d3b06223d6469e8d3700420b0c6ef839f18520fbc43f848d11090e7e010849f009607341938f56870b152c64c431181be34dc0df8d3b06ee008422a83c9092a2e3c6a080391a1634ec009888507de013461441bf804240540df8d3d07922e3c22a80df1a6e00846a083bd1a720dd401c8d0b07ea11a401780bd027e0c9c18842c389a242d469f41bf8042103c06f84871eb20e1423740df88da0edc69e8d3900c311fc23d8c991cda34fa010c06101be34e41db8411004234dc2378f590b660efc1da8b8f1a820b0c01f85af0bd206fc2898cf8837f127c6f180231a7e180c04b81be81bf018469e839f1eb211ec69f842309a6069c23f8c9880c30fb422a83c908da2e3c69b803b0a1a0ef469c80610d22188c1b88eb31852036406f8d288a1b34dc1e48b8f0a1a33e2289c3ed08aa00ec02d861b0cba0e3c1bb90751a75143606b803b077a3acc69c861b0cba0182283c4831a7114162778d3f0a0734f427ec3bf09e711ec69c44df826e08ea26ac47d1a7904ce0998c98899702f409544c58c3a39ea260c39519c112f62518498897318741b844b39ee23382250cf71193102562d1809504ba09846858f291a35127e07480ef0479123e0c481871a7e1dac69a448b8ba2116477186008433086412f4485833a07221adc32b0c06180425a856909ca0d6c2cd4479835a13a214bcd99052e32d2235c09709850ec647c811714450cee1d8866a85a3125c45582d108d611e446388731cb6213419d831510c10b4624a8891090e377421588830786125444884971156121c1c688b50ede121416882f0890b1c0c3668f43118d11e616888c7092e22ac72d833710990b46168846b8e0610e40de86cc85a3174424b849511221104243846b069a218442682d10b9e0f0c215888320fa22d47d0851c88d722ac24390070c05118e05e883488a3011c2148f9a889b104c39c444b8b6616d408440ad906220ec0568836888f122441744378a4a0f0c7aa44339f122022216c8311066153441b441d83f63cb2187c30f0839109600d916e883b02f441843af80f63ba2114c3af083a08a411782c11a2e35047208d9a883b2f0c2948bc08813126c26843fd88f63e8a1fccd4d08fa326a1fac51d0a0240521e3c05d00fa100c319405580aa0e8c1e343d5817a0c021e9c31b21e50f1e0ec80bd0419091640f824510c501360268f9a8783036413e916a83b70bec0ed419d8336067481243b39162211c19b886c8763152431743a18b3a1b3a1c9c0b7016a0d3c853436985263802019c04b00650d168c6881e867b00ac00c820c823b0e8c08e851c81ab035422c40a1903e221409584c3014219244024311841a453c4a7430f93d615344f3430993aa407c4e142fd8f5e1464289883503da2602178c0c70192164a177c0511d9a049a173c61b00dd0b761c68462811f023c1eb8c3e8043112c01042bd8cc6382215ac0810e9d0a9605e8ec485230a4480a427593b617fa137cfd512b1095678385fe847f14d4194411d8b66047423a4233827e0432115c1a30199078617d81e083cb15f40f24205a0de228a101c24503ce1afc2b14137809a04da0f2c5d50f9218042a181a90549056e0f28298829f173c2e58a42802b095400a40bd862e02f4305831d012e0c8c18440bd817a0bf4251823e817b0c5c1928323017a0c7404b814f10ee10bc16e414f812e0c74177887681ab447c2c640bd864a0c5c13780d5017904f622c87011c01035684c80d5063a04f404b810b06460c3a09ec0d5027a09bc2638c4922ee06bc15a82030455035684c813d012e03540a28105029e09d20a2c44900d90356137813d012e0c7406a82f1040a06bc0a282bc829f09bc0ad413d84de128c04b813d06460b9a09ec323029e09bc0ad810b063a025c77a813d06221104231838909a908ae11984c722ee04a4024822a867325ac555808f122d09d613a88b88623288c56b896b1f72297a13ac88520fe2252137c3230621097e10f825f04e905160a2826f00c90516263853f0e6216fc2558145227d04f64808a7714ae2a1409e8a9c857b232444288bf112a0af445c431185fa025c18e831706110c3e43b881f110a201438988ae85df0bbc46442579bb2095c30042dd915e201416e8e028613218c40f885110ee3ee446242ef85ba42e2175c1a30c050b76431832d10a10b666108c35164e30ac6038fcf1871018e533806285a7207c428871711890b3e04b886283fb0da40fe86a0858f) (ReplayFast.packedGroup 6 0x31a424f81a908261a9c68d80411a6e011422e837700b22e3c02b80d70286186c30e865d071e0fbc614807f0d32350c1d78183030a33840358c9880b30084634800b1a7a010469b845d1a7e002469d849f00b2350c6f28699185202041f78c1d00c303d46704059804231a40208d37008a34fc0d4849f08261a9c68d81ad001234ec14380590d12020403f8ce102fe1c2461486bd07de181a02ccd291a360a1c0048d3b0abe34dc6a08597009616a4294892a808334fc0d4849f08261a9c68d80091a760edc69c83791a8200fc34c86891a860c2c69982c11a523dcc2cb892a8027393c0878678801734fc1e180091a760ef469c840300ba01f40108c69093e34dc20983c9171e350406b8c9d02ee00fc1608619091e1abc13c80cd0346069c6708c9902c201a2004c00b077a0164614800919f200846348167002634dc022800b00820fb41e48eef171d01661fd800919f2002c1de80408013127c0048c2907f6103c0bd8d0080130084005801318d20024670816507922e3c69b8045010a3bbc1f681128013002c7828c99001234fc28383bd0015004e1e1800b80c2025400583bb1a6d002e06c815f012a0e0c20b805919c2002c69f818f004231a407a8013185234f4765863b0c96050424d83fb07c503660098c2900c2011c24f83fb0139025600581be80c3002c69f8013185234f41e6809501b213ca005c01318520fec005801d2015002e8ac8d3708320084634805919c203d40098c291a7a127c04e815f1d9618ec325800b19f20f9c0e9849b0282062c099400b804231a469e805919c203d4765863f0016069c030406b820239aa02cc0131852016469f83fb025101662548130802734f40108c69007a004c67c80d302ce05bc69f805919c212a41058d3708ba01ac64c80f309ba039a035c4a901f244ea02cc01319f205bc69f802118d2059c69e8061034e002c31f80588017196400540139a7a02140108c6900262e3c068837102c633840b281d700d6024c69b416380260f340b18d3f0952378a009cd3d004231a41e28d371a8211742f58477002505be1e6850302c72e3c068809481b30fec1df8b8f01b2137c6944095812a34ea0aec02118d206640cf84c119f1025669e8b8f02ba04a4207802118d200dc24f83ed07f630a47598eef0c32186c0af816702ca1a043138cf919c211f43299023193209e41ac836f06ca3c0c6948d35060602540ca83410bde350a0aec429025312d469e847d193211ec69c8ac31ee241e4256411f876e34e2035c02118d2059407a86190c36192c313806b0281044e0108c6919c205945c780f506e2186430d864b0c4e01ac0a0849b121501ae0108c6902ca127c0c7818d1a7e34d420c86b70d4a01aa07cc31b02b9010602083c9171d010607c8d39004231a406b81130c32187c349865b023e057c0b38c2919fe12a40208d3e823f103c24f83c31a6e047c21e8d410b52350c2ce848f01fe34a437280490251047e26e84eb036e062469f41138042135c63440f9804231a41e48b8f006e035c89a83c9171e035c0108c6919c2060c0b083cd036e371c1ca4059804231a40b080f51a7a03e47658059171d002e24f86e5081e0084634864f1d72002c69486b1052609aa005c02118d203d40c1864f0282126c24f86e501fe350c0058abf1a71002e0c1807900ba102c00540ff852a0a8469480491a6903e60108c6901ae075c69b820b09360e52030c183004231a407a8061171e035c08f81d70c9e34dc0a080938936082a030cc9908fe012e1df8d388093036c74d404189061282009c013112900860308d39022634dc01083bf171e00ec2114021893e01040108429039a30a430f865b0092326426e8ebb19f2058c2594049809203e408980ff08de024a024c04102de33840be804b00922e3a025ccf9022634dc020802109ba127c0a1861f0cb6058c614804b12c20c8c093417d804205f42778d3e8093012405e812682df05bc69f817d81f213520b7c11301f201046e88ff108de0c5c09541438076016a094c1a11a69044e1db8d3900c3018407cc0210922024e2658041808205f46144091878a2e3a020c04102ea3382035cd1b012234a2020c06b19f201045c7802109ba058c25c865880d700841da84ef09e2135469f4041808201661e28d368083008402080d101a62e3c67c83c90a09010601080411a7a016464c83c902be13745c784f119f201ac1294059808234f4010815f09ba03e47358d3f00b22e3c2788cf9031206dc035c3110cb10166248839e8083121c0208c9900b201ac5c78103073d01ae670802109ba0dc430f865b02c63aec67c405989420106020815f0042137423f847d1a7234fc02c816f19f2094c32b862701260fb41f78ceb1a750166020815f0042137402c83ed012618ac32d825309de33e202ccce100420c84020815f09ba016404986290c4a18ac322864b0cb638c47c082531f4e219a02cc3ef20f634ea010c02107ea34dc02c836102be01ac1f683fb185201047778b8f07920efc1cf83851a7901ae1b0806b02f233e2035cd4100b2103c24f843d025230a41b0815f07ea34dc010810b022634e41ba837f1a7a0f245c7837100d6186412e86931ee6350c2ce8d2904ca098468583d31a35044e614815f077a0efc5618d3d0bd62e3c24d837103be186469f864b19d633840c18143064a)) (q (ReplayFast.packedGroup 6 0x182071c42f0b19036626383150192103c190836c81a712548968491115e036421580df0786034a06fc8a300de371a06cd12d092a232424888af01b222e407180df096a12ec79c88cd079a231470e85690ad61f2445f40dfa25a125424880df115d038e8968495114644b424a8491115e038625b80df890e138206cd12d092a1244457848701b228ec45140d98746034e89684951e9e042c056c851017a02ae7de80388083010418d804390be32fc41e40418ffe32fc3f7403d817a00e601b80411062025c41c8c2d007a125401c4041812e20e415e8097107200e447e8037808600dc06c88371076034c01b82bd015500de06c883b006e20c404b88390156010201bc037090e02b47b18042815b209c06c88371076208c19b8433104e20ec41180d9106e44747db8832806f00dc41d80df22fa16b446b80ac81bf00dc40480d9106e037c41382a9107624f441140df9076037405640d981b2037c41d40dd892e3d8a06cc83b00860af424a80ab01b2037206fc435015900e601c80ad107500e64178e0d0072209a056c82b105e111c7a140418a1617b40568041106503762e385ed22c217d206cc0971072208c19b8f63104d034e04b88390bda45846c78ec11065010675f84870bda0102055d0cb106220cc01e883b086a20dc216829a807b3834055803d106502ae47e8c331071029e14881588137149428e85010f0502566d18d7d179236746a284030781024665e8da108fe36a2047c7c5105501be10288c480d7025c41a8e5314e101a605e823e80c3025c050405da0b237a202dc3b11325016601f87470e5e1f843d3808f0f79015e44291671009012e1608576802701f4201801280930a14695404789123d0a01cc0390636107201ec8271d82432c01e4039904e00e4412404589fe14741dc82ae8087025c41c4041905e3d0c41d403d905e3cb401c8825063607ea01cc82f105600f481f883b00723cb201ed01f006d00e60fd8327101220d47dc8822806f010c41c40318b66146c23a402f805e00741064021a3260c3a007c4c701660a84301400d807a45040fc400b8176068c225803080130034007802118d200f45c7803705ce008463480411a7a117401e8b8f001234ec1bb80371a8200e4685800b19f2127c32e8e21071e0fb41f78c29211e057c0b880611d9501061de800c807b0efc006c00b19f204e469c8c99001a00846348b8f006e00f464c80091a7634e40058cf9090634fc6f1849b06f61a7c30e806e807b32640048d3b1a72002c67c849f07da00f469b83ef185201fc00684831a7e104c27786a3087a013411a400d8792003201ecc991a720f0c006c47f1a79002e0058189001234ec0108c69001a34dc022803d00820f241de8b8f1a72035c759861d078d010669e80091a7601f40068d37001610140c4803d00b213f45c7403d807a2e3c00583bf0792037a01ec0a704f2003469b80091a76002c20280471a7232742418c99007a01046a08d29007e03c41604047893e0ef42088d3d1a8211f401f8c99019a01060048d3b033e450c0ae403d893e09fc13d82811a6a346c6a180831d790036006803d19c20204020819f0122002469d800b080a06240108c69093e015c01b80d71d66186430f86930d36072c32d8279036e033420a84111a8634e41bc9169096e15d41ef404180163264241811e807b002c0048d3b004231a424e8395012100360108c6902be059c0718c288017002469d800d080634e4005800f876e34da005cd3f0016002469d800d080e350c69e802118d2003c5c7803700b6187c32d861b0cba186472880ab0802127c22e8377071e0fb41f783d1079e30a41ca807f19c2068c2c280cd01e2346c07f8d2902be3dd48478d0a801f002469d800d0806012a006c00d1a86010469a8187001634f469f80091a7601f40108c69093e003c5c7803701ae016c04a861b0c3e09fc20f86270cb634a42c2803d034630a4670827102c2075c0278d36801f00346a180411a6a002c69e8d3f001234ec0108c69093e011c034800f04fe107c6948585045e068c6858ce101ea05841e28d411a6e14441bb8ecb0c421a4432040479a7e10840058d3d004231a406980db185234a42ce8d41045e0f142288d0b0a4a34dc7cb851101521174446400f9a7e00346a18421008234d40c3800b1a7a002469d807d004231a424f86310c6e1abc313867f0caa00f4614807f008e003c0af81610136338412e81a3019a0a5433d8d28801f061c0048d3b00fa18c431386af0caa00f461486330d1e012469483c51a82003c69b403d830e008463481671e2a01240da825d1a520d64002400d808234d40c380091a7601f40108c690ad20a340068d3700d630a401e80d302ce02541db8d3900ba0de43168cf3045219540248d28812b015c709805a80d7003469b804f064e038a006c0411a6a0a340c380091a7601f402c8b8f001a01a602e804a801b002469d807d001634f40208d35030e0a3402c8b8f001a034c06d8c291a523504007868b0d2616a4025400f801234ec1bb802118d211740228621071e14441f681371a1500360048d3b00fa061c1468059171e0ddc0108c6908ba0114319863119e618fc34786970caa0e3c1f683ef1852011c78580dd02be09740248ecb1a52003c070800d1a35016602b80d71c26050a020c00b1a7a34fc0048d3b0042) (ReplayFast.packedGroup 6 0x7a44b1838907e1038e154828f01470c6c402407d81e2233403e80f9112a038c16780bd00720c6c392880480fb01f405188b90892034c8bd407d81e2233407a8009017a01f207ac89501e2233400488af06b202f401c8105093203d407180fd86360b3a071c0bd0072038c276814481c702f401c8ded014622e405e8039112a130c08881170232038c3338e5281f3002408240e3910a23140718327103d038e03b80bd007203c446680091ca62254166849b0e163cac0f381eb06620504082864f1bba0e2c30640a381c603c44668009017a00e428580a281c7038c0698f5a81eb20140e2812b2051038e28580bd0072038c18d90c9064e0d12071c0bd01e22334004835907aa038a078c0f111922314825885081e7447445f40f181e20b3c05e8359085622140798435115e03d440f831b100a015c07e895502da04ec2618449211212c207ac42b01e61c4429a81d3073103ce07882cf01e60c6440f40f3917202f401c81ed1ea62142078c33305a60c9c05e803905162012071c12b038a03f407140a981a602a2051c8af110a22e405190b11129028e170807d915e034c06f84491ea23d6410e8053021603ec093814b01a101e6119812a80a307dc100825905da028c08581e9027e01441f484871f960ba441a89b711d627344cf87b11281014617680eb00a201e409584250d9101ee0e186a280f30bb41d1812a809741640254077812e01e403b80f10d9501de03b80f501e501de03b807b04d201f207acf230de103c605e831901e20102079c0f30d8901e603c86dc81e702f401c831b20261b5a03ec4350e0d01e603e870f1ec6124c373831d01ea01e403b8f33007101f603e86f100f2398c375407d80fa0c5407940f586421b12079c0bd1ec603c407984950f0903ce3a6807900ee3ccc190871c81e3404c01c407d80fa0c84396407d80fa02f43b0407d80f201dc18f87451e661eb40b59131071201f403b807b201a1f4484883a90f4903ae00b84da81cf0b8c01c40e59ca600e2071c4c318b1036627f81e481ab3744029906908e1034601c8ded008102de1828040816724c408b8ad4814f0a541b4406b8ba21292032c7eb101e06c440b40638ada28fa030c35b06b9010e78e83e480830b3c02080bd0072034c61685eb107a219417f800720e221648608f50808302f401c804110b6218442b8441059e432c021404190ae018442e84410072122481c90410072218441e89790081018642b80bd007220f4165912b0fe2239c193880c80430cdc49e835f055a0082025c42b0eed00ae1648208804717040a74021859641847d68f531be610340c48d94803f07b4154826d05d2059c7ee400f8ba6179c0228ebe801310a426380090426093c2ea80610b7e068400740099892131c01080090ba2409488f801f08761b7c0d08670803f131c004802101a9003e18682108013018405e801f001e00240328c49098e0c04011829f22a6087c00d802b223610d41e183c9077a06e4360800500960c9c2354023803e008401180c701cd012e63e8c7b166a31d463b8c5905860b5a011c01f189203c405e8061060200240d58064803f00840308c49098e11640598605017a16bc255915722ba0684180801f00960b1a00fc01f053a0d5c3724021898e103c20a858e801f10a401080230166105400785be8047131c2d784ab017a04fc80a400f898e180c00780b303420ad42c64021804216bc0ba91568043131c3018061004206840a58210804302cc20a800f098e19c412a400d81a23dfc30a40099892131c00484f10c790026030800d012e131c05e88bf0042066c03180b3004616bc25581ef22ba0d3c14e830122820022031c021033602f4030800d1892160415081bd0d4a03940a64023817a018426380b30b5e12ac8ab915d1ee20c0414b4021817a003462484c70c0618142d785810b0612ac8ab81bb03de44fc0169120801b01ac03084c7001a409430186050b5e15a42559157079a3dc40cb80ed026a025c45f80210586025c45f905f109a3e1c2b04021a04a0f52006c0a7098e003405b80b901ca035406c400d8336018462484c7001a008c150841b01e60d3a006c19b00d6029c071829d0696131c0308459017a0c0411e84c708b202f40308301016616bc8ab8f710956457411b800d0cc207a445f80211ca6018a071c4c7016616bc8ab80611892038c06640a780c203ac053836b03360c6c0e040f3a02e0702053c0eb098e180c30285af052a12ac20d80a680d710d403084c700d612bc25581970b5e084400780b302961be2035c061098e01ac302819b016616bc8ab8459012e22fc21a84f10d7613241a58327103e218c46281cf1191038e065853f02961bea035c435083601ac2c640d9817a01840a640a79892131c329802311be455a035c41b001e16bc8ab806b064e0c6489f802d20ae0f92035c41b016e003c2d79157098e447c03085ad018e15a41e680a7156601ac0a581c080d7025c45f80bd0a4207a41d3806a814f02f40308c49098e0f840b98329210e244c3c1852280c3036418f84c7062a0c8403082750c0a0d240f88431014d018619080d9062a131c03080b50862029c2df406186420364263831518921b4c2d7915700c2031c21480a680c3131c06c8c4906c6038c03040e7886a1632030c321062a06bc06c831f03e2131c81280bd0642)))) (q (q (ReplayFast.packedGroup 6 0x2e05e84350a62002c00a8e0d185a121c00780230856007a005c013086a14ec00981a7034602ec4af8435057a10ac0a484d1211200640168249028e04ac0059105212d012e23d866e8027004c025822d086d012e2f385ad0a3a0f0c2f5401380260f2400983bd12be1d2405782ff0b3e105429885d9086a142c2ca804b0a4a14747ed85b30a0210ac8b9804f063607740288be1000e42d402c40518a62004c24a842b086a121c028404f802612542158749015e0bfc2988435090e013c028c01f0045013e3a480af009614940f4859f00261254298842b22e610545f0867501360bc471e851d0b6602f409585b50212013c009843505fe121c2cf856907660144274404f817a10d42ec850b0b2a016401c8e53216a054c020404b8786004e2cf8415086a3d5475f85e5185a07a42d6851d076e2f841788e3d002602f47b18c2d057a0cec04784890765004e75f85e50b5a14741db85eb1eaa08c42cf8c2d05e238f44f184351c1e3d8c0e48913082a2f84298804f04461764285859505b2012c05283dd17662ddc5ec801317a5016661d8bcb07ba36aa028ca1522b5012e04a8da8808b222c8188dec8067167c30086890bfd00c68308fad081a0cdc165835d06be3d4c6f980db0312039a00fc193017a174438f8c65185a128c2ec8033008a10e484284f500721ba4447803104e6007a019cc2d05a202f401c8193017a174438f8c65185a121c0198439006201fc01f80bf21ae1b8c621846519060fbc0014033985a121c2e8804b03d2149428f838909ea44a4221881500a21fe2011c023185a005484284f5085602f401c884d1016174401980518636038c0204033817a465c0958fff0189008e04b80bd002a22fc0198a231326292427d802308821184880805b063627ea019c0331bba0e2429281e9009702f47a980388067005405e8097086a222c03b89c312d62b5c53f851f059613ec3b485b30b5a038c86e8a5f0636012c21584b1122e0ce484d40318292041c0664015885602f421a8015057a109c21c839d07ca00c400b802501760724028810b024e0c6c04b87931bda1d8a018c0310b3e44bc6fd8439002a04748979103006601a2018c031086a1c7c2ce80ef0c0217fc0d48293089a3ec4269405180fe3ec404b808102fe0162019c6db023606f2018c5ad225d00561d18321002a0c547a7844922fe4164215810c802b3d342c08015087207c200ac0f10642180c02e8031002a00cc1ff403181e210d43778f4d062a0c842ce83730a4a14747048051006103c62d6851c80ef07a405e82f51385008603b802080e301dc03840e780ee365206cc0771c29019e21085fd00cd02b60d081a3204902a632182fb04b502862f68099815a228445280ad012e028406c8ae30f7a10d457480bd08562abc073859f087206f40c0856915ba27343dd80f303d207b44b8832712360c7c54280f11c3a42a4701827f07a2090404c827720a6323c05440f3914a167c3de8569086a0d9c45f80f314c602f472989cc81e7172c56e84f9017a273418d891b062a2a1470e90a90a2e3fa40d883ef09ca05a423d8e031ea6199429940f195ba089454240e795d202f44e682a3057e25c40f68267051e298c18d891a81b3174470485e5090e10ac44d887d20fe2222050c0a1003f10d400f85ad0ba2147489790dd15ba0e2484f8ac4803f036400f40e3859a080a06cc0bd0072227c21a8e0901b2227444484410b9613ec7f3884481bf160c15b859e81430c7c19080a1057a0022050c0df087202f42158e0b0141037e21a80bd0b5a174489789cd15ba246c4678ac48153042c29b811701522b1200fc01f150902b645280ad01ab025c00440ada16e1744705886b017a00e46168487017a02b402088451bda0cb40688f89064e2052056c0ad0636034626687f8815b118444440a3a0ea0f9203ec53d043d01be01c90d901cd015e209822a801302f405680090892015c1e68f390962034c7a880d502163eac068405780fa2214056800907e20e240698f5880130024457807d01bd0026051807d01c6015c004806f07e62212071c01f063e21da056c0a3100a02f401c8895206e2142004c009086a2322004c01f10ee0c7c056813b001102b6051807d00ae207c4428805017a00e4799816b112a042c224847507120fda004c009119a23142b6807d0b8e17c425a85910959028e00f832110ed01f600f88770642007c43b807d062a0b3a03ec07d017a37b401c407d803e21dc05e80390216130c00a88b900fa01047e8831f103d01f600f831510ed007e03e88a3118a007c45c84f9017a00e42228e8b10a1007e051801f20ae221200fc07d1146007c4648435115e2aec46240a380fa02b4442806f0146015c1f940a3863601f4056806f118a02f401c8041048a028c7298567117207a434e88be815b007c21588c88153034c23b40a3903e02f401c802b9fa2010200fc8c5017a00e401588b90152028c40f83450552007c13380fd100902a601588b90b2a231403e88a3110a01bc70e856903ea15ac45f820f0f91028e05e80ad02160c9c05484c2805702f405180e30056034418c80a280570c9c085802b0985038e05188c500fa01bc35c80f2814723140518041048a36b442840a3903e0aa405e803901c6221433382e91fba09b40b380a281c7207c462807d11460f5c35c88bf01c6) (q (ReplayFast.packedGroup 6 0x3d8c50a8a88804f30b47b1802700522a1c54988ff151900a6616802900622c0a014cc2d1f6e22ea013c08f017a01dc7db89d8803f007c06a802711fa02f401b402781aa4304061401f874610d442588490a9a213a00ec40f0181006607380e4801312bc004401789620022009c1510011004620780a2801f0a7c03e4005801e00440028cc0802314a41fe400f8096330423e8dba800b0fe423e852b1b7100060028000801b179c06a4005800a004401190c704be0b6c006834d05d60cd2006c01104be009c3a840058632003c85b831b017a04ac002834d001e4094267800d015a174400885e5077a06940ce800b017a0c6c00e842b1ffe08e40f4802d0026465c0624013817a002405780751882333c10a80cf0a29003e006801d062a0f5411e400d800a02ec2ce8033069a18142d8801d016a031c02b831506263c9c11d83a107a900160c9875101fe02f4040807f016200fc18a8319063600140e38743012e03cc07880f901ea0b2c17281b119b2308a002c083062a00fc058808501fe02f418d81c7001a001406a85d10bca11641238c431a46318c6378c851906157c162400d802e009c05e823903d2083400580971ea603e2001cd591aa212746724001802203fc05e85ed0b2a035400585d10006002400980150726007c00c813d0b061604007806b0302067405681a501521794014848704ba0ef42ce83c908560f0c4f1823903d201bc00684b50352139c000802f171a2e4c5c58b9501b609ec01a402f93c63f4c0178b9d17462e9406d803588060362017c9e3005e2d8c5a690eb175900be0ea80db01b20ac471f867d07b239345ee833f17a1000606b802f006a0004141804901ae00ec73d82f30c3a35e41e38d7a807732ac6528ca7080645aa000c001193e357a000c343000200ec6b9852d1ae100d601a8d1f1a3a346401d8736806b010c01a8cdf016e34aa01ac0d7009100be06b802f006a010c02280498562131433e404581ae34b464b8cdf1a5e34ac07b84030321010e13d8048806b035c68f8cdd192a00ec32f402f805e0a24141827d1abd00be06b802f006a35846b1840300e100d61a186b500763282017c0d703aa1d9a006c00d005e2dd45ad849d16f100be25b8bd5176a2e645ed8be301b6100c73f400d84ba03fc2ca800d006a035c022802f008635946bf8ca91b0233b414181d5007603dc08a4045808a34c466f849d1a5d01160218d491a4a09ec2bd4043817a12dc0374035992200bc67e8ccd093a33ea017c343000200ec2968242801b097407f80bd064e04ac04e80350366003402184b7187900a600e80d50ba202f4008800b00060054014801f002608e40538005091500a60ed802f067a0b7c28480a4803b1d0c06a401b985a035200ad0b701a9000e06a85d11c1603542e885e50792004406a800b0ba200542158e090006019410881d3017a03fc00e82b308b600a400d8045047208643a84045854a0d4c0f186828037074c05e801b013601cc12f82df0b7208e41a9804d03c605fa014c0bd1f0a034409680670471007600b808b025a435a001c0d50ba23824215801d001602f403c8045002e00a403f803f18860eb464186e300060fbc6404045811a10ac06a85d1017a01e400a80650bca121c0058e090566004407f83a100f60f247ff8439077a1d440de8e0106561b0c14e802d047207a419e8155008a03347f48042819b21a439289a7134a033c7b2408d80ca0354215801d06d9019606a842b003a02b426784ae808b010c3f984e900ca07ec86a8040808700e4022885a803b174405e826f0085005621582bf01aa17442f283c9003a004400a827704723e6c033c01b04bd005606a81f303fe005405684cf0701005606a80df0022162c2e880bd064e01e407f8439063e121400a82b3001603341a7910718861b8c097843f05ba1ba200ac0d50ba2002c00880bd064e112438684a7070e12b400a8472803b03542e882b32056095c14c81d900ce40942678083003a03a41104067885603542e8815b01fe095c14c8251063e122c0338f6d089e010c257401180220402012c3db01a90046082857d020e3aac2ea8e090016149c07f80bd0b2a020c00b802500fe021401f808d025a435c6218c6719063214637800304c60744008410785461c6c1958105232a0d7407841058e361a2460241018afa167a07fc8fd01a903f602c8038812f025c3b140f9812e1dfa07ac0970e5d03ce04b87c681e3025c3cd40ef99ea36ac24e8da481cf112400440e589560022071cff3001103463af915e817f1a14729406185520182057c7fd0fee0aec3fa401d819a1a9c85540198036006400e809b05be029622985b881430ae406a409b80360074284409981ca0102004c09910d60c8400440998132211444f881500123ee404a4099864e002204ac31b0081002600488a1086a0252004c0bd001200e44358845014200844524095814221144528095216a3eb202cc059006102564358009812e00247b18495092e02642f684d1017a034409582ff113212ec63d408f817a269203bc0bd13c101a644590310071017622e8dec80b728f42b88a3880b3171427b8fe705ee01462408fac809f401406a40219f6e0082016c0bd106a397c05e88351f7a2132011c5d101a9007e0f0825e802b16dc0918fd521cd004e70680d4801f106c05e826f07d5) (ReplayFast.packedGroup 6 0x2f401c80210fdd003600780bd00720014006807b0fde201c0108802801b02f401c8903022e118422b8fbd10920b744204009804a17ca002c0030036121c05e80110012003c23084410026333c0028003017a006c07f84870072003c0068461022e01a401180610fd5004e001800f088202f48cb85cf00724604016400d8006003c03b80ab1ecd002600d84870012042c00180bd00c600e2004c003017a006c01c8487063601041668009010a01b42e78441001a01fc83e8e5308be16ac807807c801b02f401c832700d6394c0f481ed049a01f2004c00300360c6c02080bd002200e42438009064e003419685cf1f12204c22080031026394c7f3845f03d2143c1268818801b0b3440590a11ca6199c42440098022006c006831b008202f401c848701fe00244238327005d00261968f89064e000c40b88111026138476884b502760022008c003017a03fc44988ad1ece086c03c884f017a00e4193831b0065003600d848701fe003402684e11159003600d848701fe003451d8076801b000c05e803901fe00344238fbd00d20c9c18d8817060e0102007c00300950036070801a800b41048164003812e000c033803b08de10d401b801f071203fc00a4003803a00ec06984710022009c00180c9084e0c6c01a80d30036023405785b1007611bc01383190626013c02a8f8a8007004c00880d3007611bc00f8017004e0c6c007809300360edc178802706361024002859f001a000c0218dbd00523422007c027062e009c0698319011a00ec2388037084a0bbc075845b001e08e200bc03b01a611bc00f8389003600dc00ac02706320c5c01f401381a600ec0298471004e0c6c18b90688023004c00c915d01a60f2c1cb8010802700f401d8013002e457405080d315660f2a009c0270026005426c403b8b5e034c0464033808202fc40e402f90160aa40544027802a009a00ec0d3078a0072013c007004d001606980050039009e04180d30206034c04685af08de0edc00f8090803b00742374025804a15cc4264025804a15cc2314025804e00942b985710ad201c4044806a804b239c2b98027010e009c2b885730049009e16585c50b4214bc17b80510b5500960058070800b0014238801d8b5e0232002c3b700090036113800c800b001407680a300be038a002c3970142007400d80ed003e028c02f8005086a020418d8049000e03ba002c08d0b62028c07680bd004a006c2c4805f1d7605e405384250172087c1038004804b019405b806509e20c9c0328487011606b418d8027004a02d405284b509c64022013c065090e06b400084e9015a009a012c48709d202f4012402786be01da012c077007200944568021116100965188fdd128d003604e8027001a009401d80d303d2002c02e80bd005e00e402b82e9022e00ca017c00d03d202f418d8098801b009c01d800d0b5a0f0c2904027813a030405d8027013e211a013c03b090e009c0178f4300ed009e013807c8183034c01d40bb817a00e401d80d300ba02ec44b88bb10a6110482740bb80ba0094460409f808e210a04ec08f0075012604e8048800b020c19d809f000a356a01fc2fd007d00a601482f88017002c06a40b980523b7a05bc0291d6902d60ce80d4816300a41d240af80520df2056c02903f902ae014812080bf00a402f40a98c2e0352053c029042d02960148210813f00a404f40078052001a051c02903c5027601490cc81373d5406a40979d820352047c49701a902362f280d48117174c06a408780522a3a042c02910d1020e0148350810300a40e2407f8052219a03ec02910dd01ee01487f280f300a443a4077805221b203ac02910e501ce014887880e300a454d406f805221c2036c029107d01ae014880e80cf124c06a40659d7e0352031cfbd08c2210a027c0292101012e01987f6809300a477d403d819202e40658413009500ce019803d005221a444585a5108500f601480d50066225c434839b111500ce06a88fd0066289405e89c50596092c1724033805203544348033001600f44218059111900ce05e80391126210c014802110d100a606a82ff00c600cc190803d00521fec81b88468053018c027805d007a1104014885311820b2c02d402981aa018c02783211ec6121c05e804900520854230402991fe00a2031c029009200cc027805d1116223c47f8896805300a40248063112500a606a8f63079200a2031c033064202f4024821b1ece22b2007c00f0b3d017625180d480b71da4463402981aa401401440578ffe200c40388ff0ff5013625b88ac80971b9400c404981aa12547b14045901607b44244043897e12dc458403f917622dc15388b4807717ac06a4037857a0352004c009079a0fcc1f8808700ba11e40bf403581f6055a019c0dd01a9007e00f80d507863afa00fc0d5003e119c05e806d021602aa017c0bd01f9009e2d288a6803f009c427801f078a00a617f8124803f007c42380011c1216ec0148853107e1fbc25d904c8053000418d8853000e3962013c01f004e1254014854d185a28bc5228063142900a624a8c2d004e165400f83a3146a28b451e805b1429009e00f83b7071202841e183a3185a009c2a68029158202f44f48b0b07e23ef41eb810b01ce11c2014cc2d0b2a3d8c050834707560d54014856d152a0cdc7d684b505560cea014c54d20c2))) (q (q (ReplayFast.packedGroup 4 0x4401c800301560b94165806c802301f418d8327007200ac035400d80020012005c011001a13dc01c800b002a11042448635000a000421a88b0802b000c006800b002a00e2008c003001a002c01c8011002b003c7a981ed064e204a008c005088213dc31a84410002117c1c6842b110d003600580050002001c45d807d004a4182005c00b0006210a005c005086a00140048047108d00260008852800f002c002c003017a001400680070022225c220800910a600e4165911d00b62302004c003112e00e441088530596231c7dc912b0011004605e80070022005401c80170ada419c010880a802f008442640158022001c05e8015000600e41938021232d0056006820101360c9c2438461001d004600288cb000e02f401c884f066e230c7cf80308013010418d8806800f00340028011063201cc0368007223a1724004806e802302f40028073007201b4001806b010a40dc03d80750c220252006c0bd0072004403e800d00d607b47a9806c80230044006c32700190046008800d000a02f404a80391ca6011401080bf1041004e2e784412302231a008c005017a00e4465884f116e016403c400d817a00440068003001e00e408b812b00263ef44244013801e045c4818429010240bc7de851100da211c0d88c628023200c002880700f6) (ReplayFast.packedGroup 3 0x2c00188a9008e008a001c00b017a00e400d800d003200840018460804300e4010800d064e260c0f68e53063629ba010c007001a2c0a00dc01b000a10d4010401b890e006a010c48700ca00642448af8803b001c00e808f000a02f401c80010026229c0588e5b1175004e00280010042011c009885280430014000808f11620164423401d800e02f4008400b817a002a00ac0390022002c01083270636007401881ed1ca6005200ec039001600c400e4021802200e400580310041000e00180b2804b000c12540238006223a010c0031439007e001896c803b000c4a2401980062b5200bc0031119005600189ee8023)) (q (ReplayFast.packedGroup 1 0xe400980648003001400088c70b9e02f401c82cb00160014000918121423ef4220801f064e0092005c0070006019400e80168007000c21a80048007) (ReplayFast.packedGroup 0 0x1c05e8001000600540074001800200240024003800e002c00180bd0022))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24462 : (runProg 6 (evenMask 217) (s24462,get4 s24462 0) p24462).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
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
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h91 h94 h100 h104 h107 h110 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s24462 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z903 84),(R Z5437 u91 91),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1977,(R Z6899 u116 116),Z1977,Z1977⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4853 u12 12) u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),Z5616,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u43 Z2202 43),(R Z7150 u116 116),(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3606⟩,⟨⟨(R u65 Z424 65),Z4989,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1443 u76 76) u91 91),Z5855,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u121 Z2541 121),Z7441,(R u121 Z2541 121),(R u121 Z2541 121)⟩,(R (R (R Z4034 u12 12) u76 76) u117 117)⟩,⟨⟨Z705,(R Z5303 u117 117),Z705,Z705⟩,⟨(R u65 Z1695 65),Z6797,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2859,Z7720,Z2859,Z2859⟩,(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4783 u12 12) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z997 84),(R Z5470 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2023 71),Z6942,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3357⟩,⟨⟨Z297,(R (R Z4880 u12 12) u76 76),Z297,Z297⟩,⟨(R u71 Z1175 71),Z5652,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7230,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3666⟩,⟨⟨Z484,Z5041,Z484,Z484⟩,⟨(R u126 (R u94 Z1542 94) 126),Z6722,(R u126 (R u94 Z1542 94) 126),(R u126 (R u94 Z1542 94) 126)⟩,⟨(R (R Z2610 u116 116) u122 122),Z7571,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z4072⟩,⟨⟨(R u71 Z745 71),Z5341,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u100 Z1750 100),Z6820,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u57 Z2940 57),(R Z7780 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4536⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4802 u12 12) u76 76) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1023,(R Z5500 u91 91),Z1023,Z1023⟩,⟨(R u57 (R u43 Z2086 43) 57),Z7037,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,Z3420⟩,⟨⟨(R u71 Z327 71),(R (R Z4897 u12 12) u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1224,Z5746,Z1224,Z1224⟩,⟨Z2415,(R Z7276 u116 116),Z2415,Z2415⟩,Z3966⟩,⟨⟨Z621,Z5206,Z621,Z621⟩,⟨Z1577,Z6745,Z1577,Z1577⟩,⟨Z2659,(R (R Z7595 u28 28) u116 116),Z2659,Z2659⟩,(R Z4240 u117 117)⟩,⟨⟨(R Z805 u76 76),Z5379,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u100 Z1853 100),(R (R Z6846 u28 28) u116 116),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u57 (R u43 Z3021 43) 57),Z7841,(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,Z4652⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4822 u12 12) u76 76) u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1079,Z5550,Z1079,Z1079⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7078,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3498⟩,⟨⟨(R u71 Z363 71),Z4942,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1288,Z5825,Z1288,Z1288⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R Z7322 u28 28),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,(R (R Z4006 u12 12) u76 76)⟩,⟨⟨Z653,Z5270,Z653,Z653⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6767,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7636,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4307⟩,⟨⟨(R u65 Z851 65),Z5407,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1902,(R Z6879 u116 116),Z1902,Z1902⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z4716 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4768 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,(R Z5442 u91 91),Z909,Z909⟩,⟨(R u7 Z1995 7),Z6919,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3319⟩,⟨⟨Z261,(R (R Z4860 u12 12) u76 76),Z261,Z261⟩,⟨(R u7 Z1146 7),Z5633,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2243 43),Z7176,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3613⟩,⟨⟨Z436,Z5010,Z436,Z436⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5863 u117 117),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R Z2556 u117 117),(R Z7486 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,(R (R Z4040 u12 12) u76 76)⟩,⟨⟨(R u7 Z714 7),(R Z5316 u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1712,Z6805,Z1712,Z1712⟩,⟨(R Z2872 u117 117),(R Z7737 u28 28),(R Z2872 u117 117),(R Z2872 u117 117)⟩,Z4396⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4788 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1002 84),(R Z5483 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u104 (R u100 Z2067 100) 104),(R Z6961 u28 28),(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,Z3375⟩,⟨⟨(R u7 Z306 7),(R (R Z4884 u12 12) u76 76),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1197,Z5714,Z1197,Z1197⟩,⟨Z2336,Z7245,Z2336,Z2336⟩,Z3794⟩,⟨⟨(R Z488 u76 76),Z5045,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u94 Z1547 94),Z6728,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨Z2619,(R Z7578 u28 28),Z2619,Z2619⟩,Z4104⟩,⟨⟨(R u71 Z751 71),Z5349,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1755,Z6828,Z1755,Z1755⟩,⟨(R u57 Z2947 57),(R Z7792 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4576 u117 117)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4807 u12 12) u76 76) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1041,(R (R Z5504 u91 91) u117 117),Z1041,Z1041⟩,⟨(R u121 Z2115 121),Z7056,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3428⟩,⟨⟨(R u71 Z331 71),(R (R Z4901 u12 12) u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,Z5771,Z1235,Z1235⟩,⟨Z2435,Z7289,Z2435,Z2435⟩,(R (R Z3982 u12 12) u76 76)⟩,⟨⟨Z632,(R Z5216 u91 91),Z632,Z632⟩,⟨Z1589,Z6751,Z1589,Z1589⟩,⟨(R Z2663 u116 116),Z7609,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4252⟩,⟨⟨(R Z809 u76 76),Z5392,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u104 (R u100 Z1862 100) 104),Z6852,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,(R u57 Z3031 57),Z4672⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4828 u12 12) u76 76),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5574,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z2166,(R Z7097 u28 28),Z2166,Z2166⟩,Z3505⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4949,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5833 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z7334,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,(R (R Z4012 u12 12) u76 76)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5274,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1638,Z6772,Z1638,Z1638⟩,⟨Z2825,Z7653,Z2825,Z2825⟩,(R Z4328 u91 91)⟩,⟨⟨Z864,Z5411,Z864,Z864⟩,⟨(R Z1922 u117 117),Z6886,(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R (R Z3120 u122 122) u128 128),Z4732⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4773 u12 12) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z938 u20 20),(R (R Z5460 u91 91) u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6925,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3323⟩,⟨⟨Z268,(R (R (R Z4864 u12 12) u76 76) u117 117),Z268,Z268⟩,⟨(R u71 Z1161 71),Z5640,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u100 Z2279 100),Z7191,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3641⟩,⟨⟨Z450,Z5016,Z450,Z450⟩,⟨Z1487,Z6714,Z1487,Z1487⟩,⟨Z2576,Z7513,Z2576,Z2576⟩,(R (R Z4044 u12 12) u76 76)⟩,⟨⟨(R u7 Z722 7),(R Z5324 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1735 u36 36),Z6809,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2876,(R (R Z7752 u28 28) u116 116),Z2876,Z2876⟩,Z4412⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4793 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1010 84),(R Z5491 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z2071 104),Z6976,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3384⟩,⟨⟨(R u71 Z318 71),(R (R Z4888 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1205 u20 20),Z5732,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7254 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3823⟩,⟨⟨(R Z514 u12 12),Z5050,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1556,Z6733,Z1556,Z1556⟩,⟨Z2632,Z7585,Z2632,Z2632⟩,Z4192⟩,⟨⟨Z774,Z5368,Z774,Z774⟩,⟨(R Z1788 u36 36),Z6833,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u121 Z2957 121),(R Z7806 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4624⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4811 u12 12) u76 76) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1050,Z5514,Z1050,Z1050⟩,⟨(R u121 Z2128 121),Z7062,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3446⟩,⟨⟨(R u7 Z335 7),(R Z4922 u91 91),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1248 57),(R Z5779 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2448 u107 107),(R Z7297 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,(R (R Z3988 u12 12) u76 76)⟩,⟨⟨Z641,Z5246,Z641,Z641⟩,⟨(R Z1601 u91 91),Z6756,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨Z2671,(R Z7621 u116 116),Z2671,Z2671⟩,Z4264⟩,⟨⟨(R u1 Z817 1),Z5398,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1874,Z6863,Z1874,Z1874⟩,(R u121 Z3045 121),Z4687⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R (R Z4833 u12 12) u76 76),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1105,(R Z5582 u117 117),Z1105,Z1105⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7118 u28 28),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3521⟩,⟨⟨Z387,(R Z4960 u91 91),Z387,Z387⟩,⟨(R Z1338 u122 122),Z5840,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u104 Z2498 104),Z7363,(R u104 Z2498 104),(R u104 Z2498 104)⟩,(R (R Z4023 u12 12) u76 76)⟩,⟨⟨Z680,Z5290,Z680,Z680⟩,⟨Z1649,Z6782,Z1649,Z1649⟩,⟨Z2830,Z7660,Z2830,Z2830⟩,(R Z4345 u91 91)⟩,⟨⟨(R Z887 u20 20),(R Z5424 u91 91),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6890,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z4737 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4778 u12 12) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z944 84),(R Z5465 u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u71 Z2018 71),(R Z6936 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3351⟩,⟨⟨Z292,(R (R Z4876 u12 12) u76 76),Z292,Z292⟩,⟨(R u71 Z1169 71),Z5646,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z7217 u28 28),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3649⟩,⟨⟨Z460,Z5020,Z460,Z460⟩,⟨(R u126 (R u94 Z1535 94) 126),Z6718,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z7567,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,Z4060⟩,⟨⟨(R u71 Z736 71),Z5334,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u100 Z1741 100),Z6815,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7767 u28 28),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩,(R Z4456 u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4797 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5496 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z7005,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z3390⟩,⟨⟨(R u71 Z322 71),(R (R Z4892 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1215 84),Z5741,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2404,Z7261,Z2404,Z2404⟩,Z3866⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5202,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1563,Z6740,Z1563,Z1563⟩,⟨Z2655,(R Z7590 u28 28),Z2655,Z2655⟩,Z4224⟩,⟨⟨(R Z783 u12 12),Z5372,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u100 Z1846 100),(R Z6839 u28 28),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7828 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,Z4640⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4818 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1074 u117 117),Z5520,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2140,(R Z7072 u28 28),Z2140,Z2140⟩,Z3471⟩,⟨⟨(R u7 Z340 7),(R Z4933 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),Z5817,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2452 u107 107),(R Z7305 u116 116),(R Z2452 u107 107),(R Z2452 u107 107)⟩,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨Z649,(R Z5264 u117 117),Z649,Z649⟩,⟨Z1606,Z6763,Z1606,Z1606⟩,⟨(R (R Z2690 u20 20) u36 36),(R Z7630 u116 116),(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,Z4292⟩,⟨⟨(R u65 Z843 65),Z5403,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1885,Z6870,Z1885,Z1885⟩,Z3071,Z4700⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4837 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,Z5610,Z1129,Z1129⟩,⟨(R u43 Z2190 43),(R Z7131 u28 28),(R u43 Z2190 43),(R u43 Z2190 43)⟩,Z3545⟩,⟨⟨(R u65 Z415 65),(R Z4964 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1365 u28 28) u155 155),Z5846,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u57 Z2512 57),(R Z7413 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R (R Z4028 u12 12) u76 76)⟩,⟨⟨(R u94 Z690 94),(R Z5299 u117 117),(R u94 Z690 94),(R u94 Z690 94)⟩,⟨(R u1 Z1672 1),Z6790,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2848,Z7698,Z2848,Z2848⟩,(R Z4352 u91 91)⟩,⟨⟨Z897,(R Z5428 u91 91),Z897,Z897⟩,⟨(R u104 Z1951 104),Z6894,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3254,(R (R Z4743 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4748 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z904 84),(R Z5438 u91 91),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1990 7),Z6900,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),Z5626,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2207 43),(R Z7161 u116 116),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3609⟩,⟨⟨(R u65 Z428 65),Z5006,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,Z5856,Z1447,Z1447⟩,⟨(R u121 Z2542 121),(R Z7444 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R (R (R Z4036 u12 12) u76 76) u117 117)⟩,⟨⟨(R u7 Z707 7),Z5306,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1698 65),Z6799,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2860,(R Z7728 u116 116),Z2860,Z2860⟩,Z4372⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z4784 u12 12) u76 76) u91 91),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z998 84),(R Z5471 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z6944 u116 116),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,Z3359⟩,⟨⟨Z298,(R (R Z4881 u12 12) u76 76),Z298,Z298⟩,⟨Z1182,Z5711,Z1182,Z1182⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7232,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3668⟩,⟨⟨Z485,Z5042,Z485,Z485⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6724,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7572,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,Z4084⟩,⟨⟨(R u71 Z746 71),Z5342,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1752 100),Z6822,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2941 57),Z7783,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4544⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4803 u12 12) u76 76) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1028,(R Z5501 u91 91),Z1028,Z1028⟩,⟨(R u57 Z2089 57),Z7038,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3422⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4898 u12 12) u76 76) u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1226 84),Z5750,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u43 Z2418 43),Z7277,(R u43 Z2418 43),(R u43 Z2418 43)⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨Z623,(R Z5209 u91 91),Z623,Z623⟩,⟨Z1579,Z6748,Z1579,Z1579⟩,⟨(R Z2660 u116 116),(R Z7596 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4244⟩,⟨⟨(R Z806 u76 76),Z5380,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z6847 u28 28),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u57 Z3022 57),(R Z7842 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4656⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4824 u12 12) u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1082,Z5564,Z1082,Z1082⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7080 u116 116),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3500⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4946,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5826,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z7323,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R (R Z4008 u12 12) u76 76)⟩,⟨⟨Z654,Z5271,Z654,Z654⟩,⟨(R u94 Z1633 94),Z6768,(R u94 Z1633 94),(R u94 Z1633 94)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7637,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4308⟩,⟨⟨(R u65 Z853 65),(R Z5408 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1919,(R Z6881 u116 116),Z1919,Z1919⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z4720 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4769 u12 12) u76 76) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z910,(R Z5454 u91 91),Z910,Z910⟩,⟨(R u7 Z1996 7),Z6920,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3320⟩,⟨⟨Z264,(R (R Z4861 u12 12) u76 76),Z264,Z264⟩,⟨(R u7 Z1148 7),Z5637,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2245 43),(R Z7178 u28 28),(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3632⟩,⟨⟨Z440,Z5011,Z440,Z440⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5865 u117 117),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2560,(R Z7491 u28 28),Z2560,Z2560⟩,(R (R Z4041 u12 12) u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z5317 u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1717,Z6806,Z1717,Z1717⟩,⟨(R Z2873 u117 117),(R Z7738 u28 28),(R Z2873 u117 117),(R Z2873 u117 117)⟩,Z4400⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4789 u12 12) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1004 84),(R Z5485 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z6967,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,Z3376⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4885 u12 12) u76 76) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1198,Z5715,Z1198,Z1198⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7246 u116 116),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3795⟩,⟨⟨(R Z489 u76 76),Z5046,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1553,Z6730,Z1553,Z1553⟩,⟨Z2620,Z7579,Z2620,Z2620⟩,Z4112⟩,⟨⟨Z754,Z5363,Z754,Z754⟩,⟨Z1758,(R Z6829 u28 28),Z1758,Z1758⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7794 u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,Z4579⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4808 u12 12) u76 76) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1044,(R Z5507 u91 91),Z1044,Z1044⟩,⟨(R u121 Z2117 121),(R Z7058 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3441⟩,⟨⟨(R u71 Z332 71),(R (R Z4902 u12 12) u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1239 57),Z5773,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2437,(R Z7290 u116 116),Z2437,Z2437⟩,(R (R Z3983 u12 12) u76 76)⟩,⟨⟨Z635,(R Z5217 u91 91),Z635,Z635⟩,⟨Z1594,Z6752,Z1594,Z1594⟩,⟨(R Z2664 u116 116),Z7612,(R Z2664 u116 116),(R Z2664 u116 116)⟩,(R Z4256 u91 91)⟩,⟨⟨(R Z810 u76 76),Z5394,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R u100 Z1868 100) u116 116),Z6853,(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,(R u57 (R u43 Z3032 43) 57),Z4676⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R Z4830 u12 12) u76 76),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5576,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2171,Z7103,Z2171,Z2171⟩,Z3506⟩,⟨⟨(R u71 Z368 71),Z4950,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u94 Z1319 94),Z5837,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u104 Z2485 104),(R Z7343 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,(R (R Z4019 u12 12) u76 76)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5275,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1640,Z6773,Z1640,Z1640⟩,⟨Z2826,Z7654,Z2826,Z2826⟩,(R Z4332 u91 91)⟩,⟨⟨Z869,Z5415,Z869,Z869⟩,⟨(R Z1923 u117 117),Z6887,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z4734 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4774 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R Z5461 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6926,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3325⟩,⟨⟨Z269,(R (R Z4865 u12 12) u76 76),Z269,Z269⟩,⟨(R u71 Z1163 71),Z5642,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2280,Z7199,Z2280,Z2280⟩,Z3642⟩,⟨⟨Z457,(R Z5017 u117 117),Z457,Z457⟩,⟨(R Z1499 u125 125),Z6715,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z7516,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,(R (R Z4046 u12 12) u76 76)⟩,⟨⟨(R u7 Z723 7),(R Z5325 u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1736 u36 36),Z6811,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2877 u117 117),(R Z7753 u28 28),(R Z2877 u117 117),(R Z2877 u117 117)⟩,Z4416⟩⟩,⟨⟨⟨Z35,(R (R Z4794 u12 12) u76 76),Z35,Z35⟩,⟨(R u84 Z1013 84),(R Z5493 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u104 Z2072 104),Z6983,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3385⟩,⟨⟨(R u71 Z319 71),(R (R Z4889 u12 12) u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1207 u20 20),Z5738,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2347 u125 125),(R (R Z7255 u28 28) u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3824⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5052 u117 117),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1557,Z6735,Z1557,Z1557⟩,⟨(R Z2639 u179 179),Z7587,(R Z2639 u179 179),(R Z2639 u179 179)⟩,(R Z4196 u91 91)⟩,⟨⟨Z778,(R Z5369 u117 117),Z778,Z778⟩,⟨(R u100 Z1797 100),Z6835,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2961 121),(R Z7815 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4628⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4812 u12 12) u76 76) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1070,Z5515,Z1070,Z1070⟩,⟨(R Z2131 u107 107),Z7067,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3447⟩,⟨⟨(R u7 Z336 7),Z4926,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u57 Z1253 57),Z5780,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2449 u107 107),Z7298,(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R (R (R Z3990 u12 12) u76 76) u91 91)⟩,⟨⟨Z644,Z5261,Z644,Z644⟩,⟨(R Z1602 u91 91),Z6757,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨Z2677,Z7622,Z2677,Z2677⟩,Z4272⟩,⟨⟨(R u1 Z821 1),Z5400,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1876,Z6865,Z1876,Z1876⟩,(R u121 Z3046 121),Z4688⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z1114,Z5586,Z1114,Z1114⟩,⟨(R Z2186 u122 122),Z7124,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3522⟩,⟨⟨(R u1 Z389 1),(R Z4961 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1358,Z5842,Z1358,Z1358⟩,⟨(R (R Z2503 u110 110) u128 128),Z7367,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨(R u94 Z681 94),Z5292,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R Z1657 u128 128),Z6786,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2836,(R Z7665 u116 116),Z2836,Z2836⟩,(R Z4347 u91 91)⟩,⟨⟨(R u84 Z891 84),(R Z5425 u91 91),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R Z6891 u28 28),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R Z4738 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4779 u12 12) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z947 84),(R Z5466 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u71 Z2019 71),Z6937,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3352⟩,⟨⟨Z294,(R (R Z4877 u12 12) u76 76),Z294,Z294⟩,⟨(R u71 Z1171 71),(R Z5647 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2295,Z7220,Z2295,Z2295⟩,Z3661⟩,⟨⟨(R Z462 u12 12),Z5034,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u126 (R u94 Z1536 94) 126),Z6719,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2596,(R Z7568 u28 28),Z2596,Z2596⟩,(R Z4064 u91 91)⟩,⟨⟨(R u71 Z739 71),Z5335,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1743,Z6817,Z1743,Z1743⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R Z7768 u28 28) u116 116),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩,Z4464⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4798 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5497 u91 91),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 Z2076 104),Z7006,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3412⟩,⟨⟨(R u71 Z324 71),(R (R Z4893 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1219 84),Z5742,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u43 Z2407 43),Z7262,(R u43 Z2407 43),(R u43 Z2407 43)⟩,Z3868⟩,⟨⟨Z599,Z5203,Z599,Z599⟩,⟨Z1566,Z6741,Z1566,Z1566⟩,⟨Z2656,(R Z7591 u28 28),Z2656,Z2656⟩,Z4225⟩,⟨⟨Z788,Z5375,Z788,Z788⟩,⟨(R u100 Z1848 100),(R Z6841 u28 28),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z3018,Z7829,Z3018,Z3018⟩,Z4641⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4819 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1075 u117 117),Z5546,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2145,Z7073,Z2145,Z2145⟩,Z3472⟩,⟨⟨(R u7 Z342 7),Z4934,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 Z1279 121),Z5820,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2453 u107 107),(R Z7310 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,(R (R Z3998 u12 12) u76 76)⟩,⟨⟨Z650,Z5265,Z650,Z650⟩,⟨Z1614,Z6764,Z1614,Z1614⟩,⟨(R (R Z2691 u20 20) u36 36),Z7631,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩,Z4296⟩,⟨⟨(R u65 Z845 65),(R Z5404 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1888,Z6871,Z1888,Z1888⟩,Z3079,Z4704⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4849 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z5612,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u43 Z2194 43),(R Z7134 u28 28),(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3546⟩,⟨⟨(R u65 Z418 65),(R Z4965 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1431 84),(R Z5847 u117 117),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2518 57),Z7417,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R u94 Z692 94),Z5300,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R u65 Z1689 65),Z6793,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2850,Z7699,Z2850,Z2850⟩,(R (R Z4356 u91 91) u117 117)⟩,⟨⟨Z899,(R Z5429 u91 91),Z899,Z899⟩,⟨(R u104 Z1954 104),Z6895,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3255,(R (R Z4744 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4749 u12 12) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z905 84),(R Z5440 u91 91),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1992 7),Z6901,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4857 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),Z5630,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u43 Z2210 43) u171 171),(R Z7172 u116 116),(R (R u43 Z2210 43) u171 171),(R (R u43 Z2210 43) u171 171)⟩,Z3610⟩,⟨⟨(R u65 Z430 65),Z5007,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1461,(R Z5857 u117 117),Z1461,Z1461⟩,⟨(R u121 Z2547 121),Z7458,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R (R Z4038 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),(R Z5307 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),Z6800,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2868,(R Z7734 u28 28),Z2868,Z2868⟩,Z4383⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4785 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z999 84),(R Z5472 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6950,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,Z3372⟩,⟨⟨(R u7 Z304 7),(R (R Z4882 u12 12) u76 76),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1184,Z5712,Z1184,Z1184⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7241,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3670⟩,⟨⟨Z486,(R Z5043 u117 117),Z486,Z486⟩,⟨(R u126 (R u94 Z1545 94) 126),Z6725,(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7575,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,Z4096⟩,⟨⟨(R u71 Z748 71),Z5346,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1753 100),Z6823,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2945 57),(R Z7785 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4547⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4805 u12 12) u76 76) u91 91),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1032,(R Z5502 u91 91),Z1032,Z1032⟩,⟨(R u57 (R u43 Z2095 43) 57),Z7049,(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,Z3425⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4899 u12 12) u76 76) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1227 84),Z5766,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2429,Z7287,Z2429,Z2429⟩,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨Z625,(R Z5212 u91 91),Z625,Z625⟩,⟨Z1583,Z6749,Z1583,Z1583⟩,⟨(R Z2661 u116 116),Z7601,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4247⟩,⟨⟨(R Z807 u76 76),Z5381,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6849,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u57 Z3029 57),(R Z7852 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4664⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4825 u12 12) u76 76),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1088,Z5571,Z1088,Z1088⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7081,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3501⟩,⟨⟨(R u71 Z365 71),Z4947,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5829,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z7330 u116 116),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,(R (R Z4010 u12 12) u76 76)⟩,⟨⟨Z657,Z5272,Z657,Z657⟩,⟨(R u94 Z1635 94),(R Z6769 u28 28),(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7640,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4316 u91 91)⟩,⟨⟨(R u65 Z854 65),Z5409,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1920 u117 117),Z6884,(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),Z4724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4770 u12 12) u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z915,(R Z5458 u91 91),Z915,Z915⟩,⟨(R u7 Z1997 7),(R Z6922 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3321⟩,⟨⟨Z265,(R (R Z4862 u12 12) u76 76),Z265,Z265⟩,⟨(R u7 Z1149 7),Z5638,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2248 43),Z7179,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3633⟩,⟨⟨Z446,Z5014,Z446,Z446⟩,⟨(R u94 Z1476 94),Z5867,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2564,Z7503,Z2564,Z2564⟩,(R (R Z4042 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),(R Z5320 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1729,Z6807,Z1729,Z1729⟩,⟨(R Z2874 u117 117),(R (R Z7739 u28 28) u116 116),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4404⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4791 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1007 84),(R Z5488 u91 91),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 (R u100 Z2069 100) 104),(R Z6972 u28 28),(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,Z3378⟩,⟨⟨(R u7 Z316 7),(R (R Z4886 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1202,Z5716,Z1202,Z1202⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7248 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3799⟩,⟨⟨(R Z490 u76 76),(R Z5047 u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1554,Z6731,Z1554,Z1554⟩,⟨Z2623,Z7581,Z2623,Z2623⟩,Z4115⟩,⟨⟨Z758,Z5366,Z758,Z758⟩,⟨Z1763,Z6830,Z1763,Z1763⟩,⟨(R u121 Z2955 121),Z7795,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4583⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z4809 u12 12) u76 76) u91 91) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,(R Z5508 u91 91),Z1046,Z1046⟩,⟨(R u121 Z2119 121),Z7059,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3443⟩,⟨⟨(R u71 Z333 71),(R (R Z4903 u12 12) u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),Z5774,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2441,Z7294,Z2441,Z2441⟩,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨Z637,(R Z5219 u91 91),Z637,Z637⟩,⟨Z1595,Z6753,Z1595,Z1595⟩,⟨Z2667,Z7614,Z2667,Z2667⟩,Z4259⟩,⟨⟨Z811,Z5395,Z811,Z811⟩,⟨Z1871,Z6855,Z1871,Z1871⟩,(R u57 Z3033 57),(R Z4680 u117 117)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4831 u12 12) u76 76),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5578,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z2177,(R Z7108 u28 28),Z2177,Z2177⟩,Z3517⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4955 u91 91),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1328,Z5838,Z1328,Z1328⟩,⟨Z2487,Z7350,Z2487,Z2487⟩,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5276,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u94 Z1644 94),Z6776,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨Z2827,Z7657,Z2827,Z2827⟩,(R Z4340 u91 91)⟩,⟨⟨Z882,Z5416,Z882,Z882⟩,⟨Z1924,Z6888,Z1924,Z1924⟩,Z3211,(R (R Z4735 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4776 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z942 u20 20),(R Z5462 u91 91),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6933,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3326⟩,⟨⟨Z270,(R (R Z4866 u12 12) u76 76),Z270,Z270⟩,⟨(R u71 Z1165 71),(R Z5643 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u100 Z2282 100),Z7215,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3644⟩,⟨⟨Z458,Z5018,Z458,Z458⟩,⟨(R u126 (R u94 Z1530 94) 126),Z6716,(R u126 (R u94 Z1530 94) 126),(R u126 (R u94 Z1530 94) 126)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7522 u28 28),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R (R Z4048 u12 12) u76 76)⟩,⟨⟨(R u7 Z725 7),Z5330,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1738 u36 36),Z6812,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2878,(R Z7763 u28 28),Z2878,Z2878⟩,Z4420⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4795 u12 12) u76 76) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1017 84),(R Z5494 u91 91),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6988,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,Z3386⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4890 u12 12) u76 76) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1209 84),(R Z5739 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2401,(R Z7256 u28 28),Z2401,Z2401⟩,Z3825⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5193 u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1558,(R Z6738 u28 28),Z1558,Z1558⟩,⟨Z2651,(R Z7588 u28 28),Z2651,Z2651⟩,Z4200⟩,⟨⟨(R Z779 u12 12),Z5370,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1817 u107 107),Z6836,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u121 Z2962 121),(R Z7821 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4632⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4813 u12 12) u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1072 u117 117),Z5516,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2136,Z7069,Z2136,Z2136⟩,Z3469⟩,⟨⟨(R u7 Z337 7),Z4927,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1254 57),Z5782,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2450 u107 107),Z7300,(R Z2450 u107 107),(R Z2450 u107 107)⟩,(R (R (R Z3992 u12 12) u76 76) u91 91)⟩,⟨⟨Z646,Z5262,Z646,Z646⟩,⟨(R Z1604 u91 91),Z6758,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R Z2688 u20 20),Z7627,(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z4284⟩,⟨⟨(R u1 Z823 1),Z5401,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1877,Z6866,Z1877,Z1877⟩,(R u121 Z3055 121),Z4692⟩⟩,⟨⟨⟨Z194,(R (R Z4835 u12 12) u76 76),Z194,Z194⟩,⟨(R u94 Z1116 94),Z5598,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7129 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3524⟩,⟨⟨(R u1 Z392 1),(R (R Z4962 u91 91) u117 117),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1363 u28 28) u155 155),Z5844,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2507,(R Z7368 u116 116),Z2507,Z2507⟩,(R (R Z4026 u12 12) u76 76)⟩,⟨⟨(R u94 Z684 94),Z5297,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u1 Z1663 1),Z6787,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2838,Z7672,Z2838,Z2838⟩,(R Z4348 u91 91)⟩,⟨⟨(R u84 Z892 84),(R Z5426 u91 91),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6892,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R Z4740 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4781 u12 12) u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z950 84),(R Z5467 u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u71 Z2021 71),Z6939,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3353⟩,⟨⟨Z295,(R (R Z4878 u12 12) u76 76),Z295,Z295⟩,⟨(R u71 Z1172 71),(R Z5648 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2310,Z7224,Z2310,Z2310⟩,Z3663⟩,⟨⟨Z473,Z5036,Z473,Z473⟩,⟨(R u126 (R u94 Z1539 94) 126),Z6720,(R u126 (R u94 Z1539 94) 126),(R u126 (R u94 Z1539 94) 126)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7569,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z4067⟩,⟨⟨(R u71 Z740 71),Z5337,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1746,Z6818,Z1746,Z1746⟩,⟨(R u104 Z2914 104),Z7778,(R u104 Z2914 104),(R u104 Z2914 104)⟩,Z4468⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4799 u12 12) u76 76) u91 91),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5498 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 Z2080 104),Z7019,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3413⟩,⟨⟨(R u71 Z325 71),(R (R Z4895 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1220 84),Z5744,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u43 Z2412 43),(R Z7263 u116 116),(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z3898⟩,⟨⟨Z609,(R Z5204 u117 117),Z609,Z609⟩,⟨Z1571,Z6742,Z1571,Z1571⟩,⟨Z2657,(R Z7593 u28 28),Z2657,Z2657⟩,Z4227⟩,⟨⟨Z799,Z5376,Z799,Z799⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z6842 u28 28),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R u57 Z3019 57),(R Z7830 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4644⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4820 u12 12) u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1076,Z5548,Z1076,Z1076⟩,⟨Z2151,Z7075,Z2151,Z2151⟩,Z3489⟩,⟨⟨(R u71 Z361 71),(R Z4937 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1280 121),Z5821,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2454,Z7320,Z2454,Z2454⟩,(R (R Z3999 u12 12) u76 76)⟩,⟨⟨Z651,Z5266,Z651,Z651⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6765,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R Z2692 u20 20) u36 36),(R Z7633 u28 28),(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩,(R Z4300 u117 117)⟩,⟨⟨(R u65 Z847 65),Z5405,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1893,(R Z6872 u116 116),Z1893,Z1893⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),Z4708⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4851 u12 12) u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),Z5614,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u43 Z2196 43),(R (R Z7135 u28 28) u116 116),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3547⟩,⟨⟨(R u65 Z421 65),Z4981,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1435 84),Z5852,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u57 Z2524 57),Z7420,(R u57 Z2524 57),(R u57 Z2524 57)⟩,(R (R Z4031 u12 12) u76 76)⟩,⟨⟨(R u94 Z695 94),Z5301,(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R u65 Z1692 65),Z6794,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2856,Z7701,Z2856,Z2856⟩,(R Z4360 u91 91)⟩,⟨⟨(R u84 Z901 84),(R Z5433 u91 91),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u104 Z1963 104),Z6897,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3257,(R (R Z4745 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4750 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z906 84),(R Z5441 u91 91),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1993 7),Z6913,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3318⟩,⟨⟨Z247,(R (R Z4858 u12 12) u76 76),Z247,Z247⟩,⟨(R u7 Z1145 7),Z5632,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2242,Z7173,Z2242,Z2242⟩,Z3611⟩,⟨⟨(R u65 Z431 65),(R Z5008 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5861,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2548 121),(R Z7484 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R (R Z4039 u12 12) u76 76)⟩,⟨⟨(R u7 Z713 7),Z5312,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1704 65),Z6803,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2869,(R Z7735 u28 28),Z2869,Z2869⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4786 u12 12) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1001 84),(R Z5482 u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6953,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,Z3373⟩,⟨⟨(R u7 Z305 7),(R (R Z4883 u12 12) u76 76),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1196,(R Z5713 u117 117),Z1196,Z1196⟩,⟨Z2334,Z7242,Z2334,Z2334⟩,Z3756⟩,⟨⟨(R Z487 u76 76),Z5044,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u126 (R u94 Z1546 94) 126),Z6727,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨Z2613,Z7577,Z2613,Z2613⟩,Z4100⟩,⟨⟨(R u71 Z749 71),Z5347,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1754 100),Z6826,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u57 Z2946 57),Z7791,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4548⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4806 u12 12) u76 76) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1038,(R (R Z5503 u91 91) u117 117),Z1038,Z1038⟩,⟨(R u57 Z2100 57),Z7055,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3427⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4900 u12 12) u76 76) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1232,Z5769,Z1232,Z1232⟩,⟨Z2430,(R Z7288 u116 116),Z2430,Z2430⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z629,(R Z5215 u91 91),Z629,Z629⟩,⟨Z1588,Z6750,Z1588,Z1588⟩,⟨(R Z2662 u116 116),Z7602,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4248⟩,⟨⟨Z808,Z5391,Z808,Z808⟩,⟨(R u100 Z1859 100),Z6850,(R u100 Z1859 100),(R u100 Z1859 100)⟩,(R u57 (R u43 Z3030 43) 57),Z4668⟩⟩,⟨⟨⟨Z141,(R (R Z4827 u12 12) u76 76),Z141,Z141⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5572,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z2164,(R Z7093 u116 116),Z2164,Z2164⟩,Z3503⟩,⟨⟨(R u71 Z366 71),(R Z4948 u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5830,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R (R (R Z2479 u40 40) u64 64) u176 176),(R Z7333 u28 28),(R (R (R Z2479 u40 40) u64 64) u176 176),(R (R (R Z2479 u40 40) u64 64) u176 176)⟩,(R (R Z4011 u12 12) u76 76)⟩,⟨⟨Z663,(R Z5273 u117 117),Z663,Z663⟩,⟨Z1637,Z6770,Z1637,Z1637⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7643 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,(R Z4320 u91 91)⟩,⟨⟨(R u65 Z856 65),Z5410,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1921 u117 117),Z6885,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),Z4728⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4771 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z917,(R Z5459 u91 91),Z917,Z917⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6923,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3322⟩,⟨⟨Z267,(R (R Z4863 u12 12) u76 76),Z267,Z267⟩,⟨(R u71 Z1158 71),(R Z5639 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2254,Z7185,Z2254,Z2254⟩,Z3635⟩,⟨⟨Z447,Z5015,Z447,Z447⟩,⟨Z1485,Z6713,Z1485,Z1485⟩,⟨Z2570,Z7506,Z2570,Z2570⟩,(R (R Z4043 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z5321 u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1734 u36 36),(R Z6808 u28 28),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2875 u117 117),(R Z7751 u28 28),(R Z2875 u117 117),(R Z2875 u117 117)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4792 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1008 84),(R Z5489 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z2070 104),Z6973,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3382⟩,⟨⟨(R u7 Z317 7),(R (R Z4887 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1203 u20 20),Z5730,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7251 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3800⟩,⟨⟨(R Z492 u76 76),Z5048,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1555,Z6732,Z1555,Z1555⟩,⟨Z2626,Z7582,Z2626,Z2626⟩,Z4116⟩,⟨⟨Z761,Z5367,Z761,Z761⟩,⟨Z1765,Z6832,Z1765,Z1765⟩,⟨(R u121 Z2956 121),(R Z7796 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4584⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4810 u12 12) u76 76) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1049,Z5511,Z1049,Z1049⟩,⟨(R u121 Z2126 121),Z7061,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3445⟩,⟨⟨Z334,Z4921,Z334,Z334⟩,⟨(R u57 Z1245 57),Z5776,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2443,Z7295,Z2443,Z2443⟩,(R (R Z3986 u12 12) u76 76)⟩,⟨⟨Z638,Z5237,Z638,Z638⟩,⟨(R Z1600 u91 91),Z6755,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2668,Z7615,Z2668,Z2668⟩,Z4260⟩,⟨⟨(R u1 Z814 1),Z5397,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1873,Z6856,Z1873,Z1873⟩,(R u57 (R u43 Z3034 43) 57),Z4684⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R Z4832 u12 12) u76 76),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1103,Z5580,Z1103,Z1103⟩,⟨(R (R Z2183 u110 110) u122 122),(R Z7116 u116 116),(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3519⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4956 u91 91),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u94 Z1331 94),(R Z5839 u117 117),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u104 Z2489 104),(R Z7359 u28 28),(R u104 Z2489 104),(R u104 Z2489 104)⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨Z679,Z5289,Z679,Z679⟩,⟨(R u94 Z1646 94),Z6781,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2829,Z7659,Z2829,Z2829⟩,(R Z4344 u91 91)⟩,⟨⟨(R Z885 u20 20),(R Z5421 u91 91),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1931,Z6889,Z1931,Z1931⟩,Z3231,(R (R (R Z4736 u12 12) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4777 u12 12) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z943,(R Z5463 u91 91),Z943,Z943⟩,⟨(R u71 Z2016 71),Z6934,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3327⟩,⟨⟨Z271,(R (R Z4867 u12 12) u76 76),Z271,Z271⟩,⟨(R u71 Z1167 71),Z5644,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u100 Z2285 100),Z7216,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3645⟩,⟨⟨Z459,Z5019,Z459,Z459⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6717,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z7529 u28 28) u116 116),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4056⟩,⟨⟨(R u71 Z733 71),Z5333,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u100 Z1740 100),Z6814,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2885,(R (R Z7766 u28 28) u116 116),Z2885,Z2885⟩,Z4452⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4796 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5495 u91 91) u117 117),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6992 u28 28),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,Z3388⟩,⟨⟨(R u71 Z321 71),(R (R Z4891 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1212,Z5740,Z1212,Z1212⟩,⟨(R u43 Z2402 43),Z7258,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3854⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5198,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1560,Z6739,Z1560,Z1560⟩,⟨Z2652,(R Z7589 u28 28),Z2652,Z2652⟩,Z4204⟩,⟨⟨(R Z780 u12 12),Z5371,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6838,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u121 Z2963 121),Z7822,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4816 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1073 u117 117),Z5519,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z2138,Z7070,Z2138,Z2138⟩,Z3470⟩,⟨⟨(R u7 Z339 7),Z4931,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1270 121),(R Z5784 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2451,Z7301,Z2451,Z2451⟩,(R (R Z3995 u12 12) u76 76)⟩,⟨⟨Z647,Z5263,Z647,Z647⟩,⟨(R Z1605 u91 91),Z6761,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z7628 u116 116),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩,Z4288⟩,⟨⟨(R u65 Z840 65),Z5402,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z6868,Z1879,Z1879⟩,(R (R Z3069 u91 91) u107 107),(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4836 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1125 u118 118),Z5606,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z7130 u28 28),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3525⟩,⟨⟨(R u1 Z398 1),(R Z4963 u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1364 u28 28) u155 155),Z5845,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R u57 Z2509 57),(R Z7375 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R (R Z4027 u12 12) u76 76)⟩,⟨⟨Z689,Z5298,Z689,Z689⟩,⟨(R u1 Z1666 1),Z6789,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2839,(R Z7688 u28 28),Z2839,Z2839⟩,(R Z4350 u91 91)⟩,⟨⟨(R u84 Z894 84),(R (R Z5427 u91 91) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6893,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,(R (R (R Z3235 u61 61) u64 64) u191 191),(R (R Z4741 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4782 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z969 u91 91),(R Z5468 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u71 Z2022 71),Z6940,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3355⟩,⟨⟨Z296,(R (R (R Z4879 u12 12) u76 76) u117 117),Z296,Z296⟩,⟨(R u71 Z1174 71),(R Z5649 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2313,Z7227,Z2313,Z2313⟩,Z3665⟩,⟨⟨Z476,Z5039,Z476,Z476⟩,⟨(R u126 (R u94 Z1541 94) 126),(R Z6721 u28 28),(R u126 (R u94 Z1541 94) 126),(R u126 (R u94 Z1541 94) 126)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z7570,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,Z4068⟩,⟨⟨(R u71 Z742 71),Z5338,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u100 Z1749 100),(R Z6819 u28 28),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7779,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩,Z4532⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4800 u12 12) u76 76) u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5499 u91 91) u117 117),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2083,(R Z7025 u116 116),Z2083,Z2083⟩,Z3415⟩,⟨⟨(R u71 Z326 71),(R (R Z4896 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1221 84),Z5745,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u43 Z2413 43),Z7275,(R u43 Z2413 43),(R u43 Z2413 43)⟩,(R Z3914 u91 91)⟩,⟨⟨Z620,Z5205,Z620,Z620⟩,⟨Z1574,Z6744,Z1574,Z1574⟩,⟨Z2658,(R Z7594 u28 28),Z2658,Z2658⟩,Z4236⟩,⟨⟨Z800,Z5377,Z800,Z800⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z6845 u28 28),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨(R u57 Z3020 57),Z7831,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4648⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4821 u12 12) u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1077,Z5549,Z1077,Z1077⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7076,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3491⟩,⟨⟨(R u71 Z362 71),Z4941,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1282 u91 91),Z5823,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2461,Z7321,Z2461,Z2461⟩,(R (R Z4000 u12 12) u76 76)⟩,⟨⟨Z652,Z5267,Z652,Z652⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6766,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2735,Z7634,Z2735,Z2735⟩,Z4304⟩,⟨⟨(R u65 Z849 65),Z5406,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,Z6878,Z1897,Z1897⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R Z4712 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4852 u12 12) u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),Z5615,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u43 Z2198 43),Z7141,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3550⟩,⟨⟨(R u65 Z422 65),Z4985,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1438 84),(R Z5853 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u121 Z2535 121),Z7437,(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4032 u12 12) u76 76)⟩,⟨⟨(R Z700 u110 110),Z5302,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1694 65),Z6795,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2858,Z7709,Z2858,Z2858⟩,(R Z4364 u91 91)⟩,⟨⟨(R u84 Z902 84),(R Z5436 u91 91),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1975 u110 110) u118 118),Z6898,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R (R Z3258 u125 125) u128 128),(R (R Z4746 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24462 ok24462)
