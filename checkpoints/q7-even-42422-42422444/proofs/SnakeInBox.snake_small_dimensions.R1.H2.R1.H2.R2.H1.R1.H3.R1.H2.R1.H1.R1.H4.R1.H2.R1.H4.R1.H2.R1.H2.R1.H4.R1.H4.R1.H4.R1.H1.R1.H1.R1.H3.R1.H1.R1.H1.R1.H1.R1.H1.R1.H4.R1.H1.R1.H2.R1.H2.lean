import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s28902 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 981883684142137396) (lf 7010555472807673069606) (lf 57349)) (node (lf 15235113123) (lf 1008900880974135340) (lf 15235113123) (lf 15235113123)) (node (lf 8634058124478159274122) (lf 8265123239698251857992) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986798679) (lf 101164197412872) (lf 7986798679) (lf 7986798679))) (node (node (lf 1269899) (lf 918839886428602432) (lf 972886384317087812) (lf 1269899)) (node (lf 3154468903) (lf 1144013269855010868) (lf 3154468903) (lf 3154468903)) (node (lf 8855446076609906933904) (lf 1144034160575987796) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3440925) (lf 828753600296828940) (lf 3440925) (lf 3440925))) (node (node (lf 12013707411) (lf 1026940568519524363) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814563866) (lf 125358016593996) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1843297) (lf 8855473108646722584676) (lf 1843297) (lf 1843297)) (node (lf 3211601) (lf 891813891221798932) (lf 3211601) (lf 3211601))) (node (node (lf 1279039888305635340) (lf 8633941003393546321948) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 125907840311491) (lf 9150611983537613340730) (lf 125907840311491) (lf 125907840311491)) (node (lf 199018786078794) (lf 6493929528659879837704) (lf 199018786078794) (lf 199018786078794)) (node (lf 3506557) (lf 936831192845123606) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1597573) (lf 13422878792) (lf 999890383721447462) (lf 1597573)) (node (lf 1324083581831888902) (lf 109963242962996) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 14027432133) (lf 9150620998433449492552) (lf 14027432133) (lf 14027432133)) (node (lf 3113076) (lf 8191246156226359771144) (lf 3113076) (lf 3113076))) (node (node (lf 7527046286980775231620) (lf 109960223178824) (lf 118761215295568) (lf 7527046286980775231620)) (node (lf 11216124835161333678124) (lf 8634085131775761973300) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 12618104422856248672326) (lf 1144050653250650196) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3260715) (lf 7453367388276404027404) (lf 3260715) (lf 3260715))) (node (node (lf 99516339626117) (lf 1117018060974129252) (lf 99516339626117) (lf 99516339626117)) (node (lf 11732696719070832476190) (lf 15301640278) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 123709622460577) (lf 747672312786239496) (lf 123709622460577) (lf 123709622460577)) (node (lf 3162463) (lf 7674755343157132083220) (lf 3162463) (lf 3162463))) (node (node (lf 6375612447) (lf 1035913683047972892) (lf 6375612447) (lf 6375612447)) (node (lf 113812943986883) (lf 9371864829330008408128) (lf 113812943986883) (lf 113812943986883)) (node (lf 17114734767) (lf 7305604282303086018568) (lf 17114734767) (lf 17114734767)) (node (lf 900805696441352220) (lf 999900282681540634) (lf 900805696441352220) (lf 900805696441352220)))) (node (node (node (lf 4630618117) (lf 15301927012) (lf 8191237171017337569328) (lf 4630618117)) (node (lf 1400875) (lf 864790090273521716) (lf 1400875) (lf 1400875)) (node (lf 14966972619) (lf 1117004865827684428) (lf 14966972619) (lf 14966972619)) (node (lf 3482023) (lf 828743704692031500) (lf 3482023) (lf 3482023))) (node (node (lf 1695879) (lf 112155958018059) (lf 1695879) (lf 1695879)) (node (lf 12953460881) (lf 12482936890) (lf 12953460881) (lf 12953460881)) (node (lf 14967070923) (lf 1053968763756265558) (lf 14967070923) (lf 14967070923)) (node (lf 3522869) (lf 675621314945531924) (lf 3522869) (lf 3522869))) (node (node (lf 2214764553) (lf 1144050654123114616) (lf 2214764553) (lf 2214764553)) (node (lf 175926223028272) (lf 131956428636256) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731139264581) (lf 5534653800828964536328) (lf 57731139264581) (lf 57731139264581)) (node (lf 3178857) (lf 7674566193072293806102) (lf 3178857) (lf 3178857))) (node (node (lf 14966841503) (lf 8634103132980131954716) (lf 14966841503) (lf 14966841503)) (node (lf 44535120437257) (lf 9150593972437638709312) (lf 44535120437257) (lf 44535120437257)) (node (lf 202317723664464) (lf 720650714149552136) (lf 202317723664464) (lf 202317723664464)) (node (lf 1116978477548142603) (lf 7453250305681208459296) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 1122439) (lf 102260353220619) (lf 108864000032838) (lf 1122439)) (node (lf 8633913991695749628042) (lf 8043699249423435006004) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 123709085573321) (lf 9150639015030982262860) (lf 123709085573321) (lf 123709085573321)) (node (lf 3244303) (lf 828747003226963980) (lf 3244303) (lf 3244303))) (node (node (lf 9731940489) (lf 136348502523988) (lf 9731940489) (lf 9731940489)) (node (lf 169332575739924) (lf 131954281152576) (lf 169332575739924) (lf 169332575739924)) (node (lf 53332690034775) (lf 9371972930014716657754) (lf 53332690034775) (lf 53332690034775)) (node (lf 3342661) (lf 7231844334202947633172) (lf 3342661) (lf 3342661))) (node (node (lf 120407194820755) (lf 102265050841116) (lf 120407194820755) (lf 120407194820755)) (node (lf 15235326147) (lf 7379562422871689527354) (lf 15235326147) (lf 15235326147)) (node (lf 1108012517094375590) (lf 6124985639985762959368) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424627) (lf 855785094336987158) (lf 3424627) (lf 3424627))) (node (node (lf 8265006124671624773776) (lf 8633886968994110799916) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 972891882211819656) (lf 9150503904843137646664) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2023635) (lf 972870987127537672) (lf 2023635) (lf 2023635)) (node (lf 1116987274916986924) (lf 972881983854592032) (lf 1116987274916986924) (lf 1116987274916986924))))) (node (node (node (node (lf 548869) (lf 1026919680415924276) (lf 882806693175001126) (lf 548869)) (node (lf 15369347235) (lf 9150566939844758159404) (lf 15369347235) (lf 15369347235)) (node (lf 42336231399437) (lf 8855419050058031251528) (lf 42336231399437) (lf 42336231399437)) (node (lf 139654621749478) (lf 7674701293364533772296) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 24740957921293) (lf 105562445103168) (lf 972891881875308612) (lf 24740957921293)) (node (lf 12819243183) (lf 1053941275965440052) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 1035953265466703956) (lf 6107603027) (lf 6107603027)) (node (lf 3178785) (lf 7453250294686092181516) (lf 3178785) (lf 3178785))) (node (node (lf 14161207443) (lf 1053962168901124186) (lf 14161207443) (lf 14161207443)) (node (lf 105015911211163) (lf 139651667968076) (lf 105015911211163) (lf 105015911211163)) (node (lf 1585320401457250336) (lf 9150639028225121796196) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375445) (lf 999900282278887444) (lf 3375445) (lf 3375445))) (node (node (lf 10805813403) (lf 7527172387765978988572) (lf 10805813403) (lf 10805813403)) (node (lf 918844288368394372) (lf 9372062984415078187066) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15772442827) (lf 7305586267904576503816) (lf 15772442827) (lf 15772442827)) (node (lf 3408255) (lf 6493974574551758274586) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1204363) (lf 1106004) (lf 8191147095726255112234) (lf 1204363)) (node (lf 15503581351) (lf 119858847760436) (lf 15503581351) (lf 15503581351)) (node (lf 1695823) (lf 9150666034429723279432) (lf 1695823) (lf 1695823)) (node (lf 1720444884563509310) (lf 909801898499457032) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 647215) (lf 1026930672914726919) (lf 647215) (lf 647215)) (node (lf 11216124835161333661712) (lf 8486529193584326639668) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 15034163400) (lf 1053962166686400598) (lf 15034163400) (lf 15034163400)) (node (lf 3457325) (lf 7674755338759085572108) (lf 3457325) (lf 3457325))) (node (node (lf 98966046916740) (lf 1053968765970890854) (lf 98966046916740) (lf 98966046916740)) (node (lf 140200686117039) (lf 16643981398) (lf 140200686117039) (lf 140200686117039)) (node (lf 7181475939) (lf 999883787524096026) (lf 7181475939) (lf 7181475939)) (node (lf 3375457) (lf 936830093333495828) (lf 3375457) (lf 3375457))) (node (node (lf 4228112407) (lf 1008892084881113116) (lf 4228112407) (lf 4228112407)) (node (lf 8486430125394151096454) (lf 1144019866924777536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114685647) (lf 693629116385280008) (lf 17114685647) (lf 17114685647)) (node (lf 85771235786780) (lf 6494001599448057430048) (lf 85771235786780) (lf 85771235786780)))) (node (node (node (lf 13221568645) (lf 15704612970) (lf 882809992917844030) (lf 13221568645)) (node (lf 90067113590792198824411146) (lf 8633941016587685855284) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1827023) (lf 9150566957436944203852) (lf 1827023) (lf 1827023)) (node (lf 3211529) (lf 7453151215494289850380) (lf 3211529) (lf 3211529))) (node (node (lf 7600842271574581133446) (lf 1053954472319729740) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 8855301943827497320592) (lf 125356808634426) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245066955) (lf 1144042956669141078) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522875) (lf 6493947549655459119124) (lf 3522875) (lf 3522875))) (node (node (lf 50031738724379) (lf 98966515908636) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691323553) (lf 128658162139236) (lf 106115691323553) (lf 106115691323553)) (node (lf 1603345245998456900) (lf 6272523563778688778248) (lf 1603345245998456900) (lf 1603345245998456900)) (node (lf 3342697) (lf 6494001593950499291158) (lf 3342697) (lf 3342697))) (node (node (lf 6509830173) (lf 9371981903129110954012) (lf 6509830173) (lf 6509830173)) (node (lf 119310502125765) (lf 8634112159970596012096) (lf 119310502125765) (lf 119310502125765)) (node (lf 16174940336) (lf 7010510420318724866056) (lf 16174940336) (lf 16174940336)) (node (lf 11543863340) (lf 8191147090228696973344) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 1122313) (lf 1008908580441292858) (lf 114361558171728) (lf 1122313)) (node (lf 1351106279510458380) (lf 8633995059783214399540) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 132505178579145) (lf 119852807929940) (lf 132505178579145) (lf 132505178579145)) (node (lf 3227927) (lf 7453178237092054122508) (lf 3227927) (lf 3227927))) (node (node (lf 10805715081) (lf 123154362794070) (lf 10805715081) (lf 10805715081)) (node (lf 12416622741) (lf 13422477384) (lf 12416622741) (lf 12416622741)) (node (lf 69825364451415) (lf 9371999951612480929882) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260743) (lf 972865490374623252) (lf 3260743) (lf 3260743))) (node (node (lf 8043492070650799079562) (lf 10469687324) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 14161633475) (lf 8412616119798322495546) (lf 14161633475) (lf 14161633475)) (node (lf 66528037642343) (lf 7010429355525432049672) (lf 66528037642343) (lf 66528037642343)) (node (lf 3424633) (lf 118759605059606) (lf 3424633) (lf 3424633))) (node (node (lf 2886000675) (lf 11543412780) (lf 2886000675) (lf 2886000675)) (node (lf 58829979639883) (lf 1008916274136907848) (lf 58829979639883) (lf 58829979639883)) (node (lf 1728691) (lf 7305703361494888349704) (lf 1728691) (lf 1728691)) (node (lf 12080734260) (lf 972885282389524512) (lf 12080734260) (lf 12080734260))))) (node (node (node (node (lf 548875) (lf 1116991672695062580) (lf 118759605190694) (lf 548875)) (node (lf 1876141) (lf 8634103141776224976940) (lf 1876141) (lf 1876141)) (node (lf 1495237412451287052) (lf 8634085142770878251080) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 206716307161204) (lf 7453367386077380771848) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 81000834017446539126980612) (lf 1026926277485690944) (lf 118760409989188) (lf 81000834017446539126980612)) (node (lf 1433771) (lf 8265123228703135580212) (lf 1433771) (lf 1433771)) (node (lf 119860928987282) (lf 1053968763756265556) (lf 119860928987282) (lf 119860928987282)) (node (lf 3211559) (lf 891813890684928012) (lf 3211559) (lf 3211559))) (node (node (lf 1220629) (lf 1144034160575987723) (lf 1220629) (lf 1220629)) (node (lf 104466155389082) (lf 15301640276) (lf 104466155389082) (lf 104466155389082)) (node (lf 15101321425) (lf 9372063007504822370404) (lf 15101321425) (lf 15101321425)) (node (lf 3490133) (lf 7453367392674450538516) (lf 3490133) (lf 3490133))) (node (node (lf 10805813397) (lf 8412616103305648078876) (lf 10805813397) (lf 10805813397)) (node (lf 1026932878649892996) (lf 9150485886046581620800) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 129207784521898) (lf 8191029983444245594120) (lf 129207784521898) (lf 129207784521898)) (node (lf 3539327) (lf 7305631313796454940698) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1597587) (lf 704523) (lf 101166479114282) (lf 1597587)) (node (lf 1368201) (lf 128654940913716) (lf 1368201) (lf 1368201)) (node (lf 5302214727) (lf 1008918473160163404) (lf 5302214727) (lf 5302214727)) (node (lf 17114587327) (lf 118756383457288) (lf 17114587327) (lf 17114587327))) (node (node (lf 1302673) (lf 1035937874786959432) (lf 1302673) (lf 1302673)) (node (lf 16174686383) (lf 8634112153373526245428) (lf 16174686383) (lf 16174686383)) (node (lf 136354476007624) (lf 1026943867054456918) (lf 136354476007624) (lf 136354476007624)) (node (lf 3244337) (lf 118756651892748) (lf 3244337) (lf 3244337))) (node (node (lf 10256777031044682629126) (lf 1117019160754192486) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 864796144299262110) (lf 126458467762266) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15772459235) (lf 101166210785318) (lf 15772459235) (lf 15772459235)) (node (lf 3514795) (lf 7010456384819777716246) (lf 3514795) (lf 3514795))) (node (node (lf 10805829783) (lf 9150566931048665137180) (lf 10805829783) (lf 10805829783)) (node (lf 1646665) (lf 1080969471202082880) (lf 1646665) (lf 1646665)) (node (lf 1144046262452797646) (lf 828750301493461000) (lf 1144046262452797646) (lf 1144046262452797646)) (node (lf 1008892087498440732) (lf 7305658338692754096160) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 1220741) (lf 16644137080) (lf 104465953521726) (lf 1220741)) (node (lf 129204361732267) (lf 8265042163909842763828) (lf 129204361732267) (lf 129204361732267)) (node (lf 53331750395977) (lf 9371954907919625748556) (lf 53331750395977) (lf 53331750395977)) (node (lf 3178765) (lf 666609717644263436) (lf 3178765) (lf 3178765))) (node (node (lf 3288473613) (lf 119856096297044) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 112163071557696) (lf 12148170915) (lf 12148170915)) (node (lf 1843419) (lf 8412724223781565628506) (lf 1843419) (lf 1843419)) (node (lf 3350935) (lf 7305604288900155785236) (lf 3350935) (lf 3350935))) (node (node (lf 85232590831888008332066826) (lf 810733700605444124) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 869299194036617376) (lf 131956831289446) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 57731273252903) (lf 7453115184498247565320) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457387) (lf 8191102048734865047574) (lf 3457387) (lf 3457387))) (node (node (lf 106113677910173) (lf 9150666010240467468316) (lf 106113677910173) (lf 106113677910173)) (node (lf 119310502125705) (lf 9372062987713613070400) (lf 119310502125705) (lf 119310502125705)) (node (lf 974947) (lf 7674593206973476683784) (lf 974947) (lf 974947)) (node (lf 94563637493771) (lf 909828290536620064) (lf 94563637493771) (lf 94563637493771)))) (node (node (node (lf 13490069641) (lf 1035930178205564986) (lf 972885284402790462) (lf 13490069641)) (node (lf 97318390292621) (lf 98961818550324) (lf 97318390292621) (lf 97318390292621)) (node (lf 132506252353737) (lf 136347495612500) (lf 132506252353737) (lf 132506252353737)) (node (lf 3522841) (lf 6493974566855176880140) (lf 3522841) (lf 3522841))) (node (node (lf 14027071633) (lf 131950455947350) (lf 14027071633) (lf 14027071633)) (node (lf 16711622837) (lf 126457259802696) (lf 16711622837) (lf 16711622837)) (node (lf 140202833862815) (lf 8634103170363527299168) (lf 140202833862815) (lf 140202833862815)) (node (lf 3195211) (lf 8191102047635353419796) (lf 3195211) (lf 3195211))) (node (node (lf 1286173) (lf 136349911810076) (lf 1286173) (lf 1286173)) (node (lf 46734412161093) (lf 9150503897146556252218) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454227529) (lf 7674512142180183867400) (lf 62129454227529) (lf 62129454227529)) (node (lf 3539321) (lf 8191210135125922136086) (lf 3539321) (lf 3539321))) (node (node (lf 1368227) (lf 9150485875051465343020) (lf 1368227) (lf 1368227)) (node (lf 99740291233317385788735498) (lf 1117002666804412488) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958549) (lf 8191147077034557440008) (lf 958549) (lf 958549)) (node (lf 900818890849321012) (lf 972886381901168672) (lf 900818890849321012) (lf 900818890849321012))))) (node (node (node (node (lf 1106053) (lf 12483387450) (lf 972885282792177702) (lf 1106053)) (node (lf 15369412781) (lf 9150666019036560490540) (lf 15369412781) (lf 15369412781)) (node (lf 114912724082829) (lf 8634103157169387765832) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712122552) (lf 882780300735184904) (lf 16712122552) (lf 16712122552))) (node (node (lf 6346382602072256233604) (lf 1116998269764829248) (lf 936857581124190278) (lf 6346382602072256233604)) (node (lf 1450033) (lf 8855419039062914973748) (lf 1450033) (lf 1450033)) (node (lf 1531287650685190164) (lf 1117021358502264916) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3326247) (lf 999900281742016524) (lf 3326247) (lf 3326247))) (node (node (lf 3556941829) (lf 1035951066443415563) (lf 3556941829) (lf 3556941829)) (node (lf 69823350956091) (lf 16643981396) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025113761) (lf 9372063008604333998182) (lf 123710025113761) (lf 123710025113761)) (node (lf 3391835) (lf 7674737328758622568468) (lf 3391835) (lf 3391835))) (node (node (lf 1302559) (lf 8633995046589074866204) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 8043699256020504772672) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16175161519) (lf 6272586614173472079880) (lf 16175161519) (lf 16175161519)) (node (lf 10470088732) (lf 828753601236353050) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 872488965) (lf 14630871130) (lf 118759605272624) (lf 872488965)) (node (lf 1450121) (lf 7379535397975390371892) (lf 1450121) (lf 1450121)) (node (lf 14027448519) (lf 1144026463994544204) (lf 14027448519) (lf 14027448519)) (node (lf 3252619) (lf 5903624713299868942348) (lf 3252619) (lf 3252619))) (node (node (lf 1433739) (lf 1117002668079775816) (lf 1433739) (lf 1433739)) (node (lf 16174686381) (lf 9150639001836842729524) (lf 16174686381) (lf 16174686381)) (node (lf 1558297154224275530) (lf 1144037459110920278) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3391797) (lf 828744804740546580) (lf 3391797) (lf 3391797))) (node (node (lf 10604437638) (lf 1117021359777448042) (lf 10604437638) (lf 10604437638)) (node (lf 1144019871287591070) (lf 139652607492186) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 15772442819) (lf 936859781019861066) (lf 15772442819) (lf 15772442819)) (node (lf 3424613) (lf 6493974572352735019030) (lf 3424613) (lf 3424613))) (node (node (lf 12819095707) (lf 8855446047466539712540) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874311) (lf 8855419045659984740416) (lf 57729796874311) (lf 57729796874311)) (node (lf 1144046262184165550) (lf 7453205256490795139080) (lf 1144046262184165550) (lf 1144046262184165550)) (node (lf 1035913683047514123) (lf 747685506053357600) (lf 1035913683047514123) (lf 1035913683047514123)))) (node (node (node (lf 73735) (lf 864793392365174842) (lf 107764488405060) (lf 73735)) (node (lf 6862972516324592599178) (lf 9150485879449511854132) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 101553901350691461298454544) (lf 9371972922318135263308) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3293453) (lf 972859992279531532) (lf 3293453) (lf 3293453))) (node (node (lf 5435957257) (lf 126452897726548) (lf 5435957257) (lf 5435957257)) (node (lf 837768498751226002) (lf 123158187999296) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1843357) (lf 9150593986731289870426) (lf 1843357) (lf 1843357)) (node (lf 3473729) (lf 6272613642368306118676) (lf 3473729) (lf 3473729))) (node (node (lf 102814874558611) (lf 8633886960198017777692) (lf 102814874558611) (lf 102814874558611)) (node (lf 5033746499) (lf 136355146301546) (lf 5033746499) (lf 5033746499)) (node (lf 16577781959) (lf 630578721601978376) (lf 16577781959) (lf 16577781959)) (node (lf 3457393) (lf 972870988067061782) (lf 3457393) (lf 3457393))) (node (node (lf 123708011454609) (lf 810742496564248620) (lf 123708011454609) (lf 123708011454609)) (node (lf 119311039013001) (lf 8412634141893413404744) (lf 119311039013001) (lf 119311039013001)) (node (lf 811059) (lf 7010528434717234380808) (lf 811059) (lf 811059)) (node (lf 1008900883859898412) (lf 101165808025632) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 221195) (lf 1144016569262653498) (lf 999917877283504190) (lf 221195)) (node (lf 1433647) (lf 1035926877187506228) (lf 1433647) (lf 1433647)) (node (lf 8855446076609906966728) (lf 1035947767908483156) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3277083) (lf 7305631306099873546252) (lf 3277083) (lf 3277083))) (node (node (lf 1812111379) (lf 139647037456470) (lf 1812111379) (lf 1812111379)) (node (lf 34638576050203) (lf 13690896460) (lf 34638576050203) (lf 34638576050203)) (node (lf 1144037465621479582) (lf 9150639026026098540640) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3342667) (lf 828759098391920660) (lf 3342667) (lf 3342667))) (node (node (lf 18143888187405) (lf 864776896133988380) (lf 18143888187405) (lf 18143888187405)) (node (lf 46734412128261) (lf 1116994970223018042) (lf 46734412128261) (lf 46734412128261)) (node (lf 13282160193960349040712) (lf 5682272789415183171592) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3391869) (lf 882787997316579350) (lf 3391869) (lf 3391869))) (node (node (lf 11476983971) (lf 981879282807242796) (lf 11476983971) (lf 11476983971)) (node (lf 8043708269824413548682) (lf 1026930672914841672) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121147495) (lf 909828288926007304) (lf 8121147495) (lf 8121147495)) (node (lf 98961684070411) (lf 118757994070048) (lf 98961684070411) (lf 98961684070411)))))) (node (node (node (node (node (lf 90117) (lf 1008905281637974068) (lf 7453277330577507614758) (lf 90117)) (node (lf 1417379) (lf 1053936877918928940) (lf 1417379) (lf 1417379)) (node (lf 1679437) (lf 8412697192288196706376) (lf 1679437) (lf 1679437)) (node (lf 17114800375) (lf 7231979435594699227144) (lf 17114800375) (lf 17114800375))) (node (node (lf 1400971) (lf 105558753935371) (lf 8191246189211708604484) (lf 1400971)) (node (lf 4228243499) (lf 981883680853770292) (lf 4228243499) (lf 4228243499)) (node (lf 8855446076609772716176) (lf 1053965465221333076) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3473693) (lf 7453232280287582666764) (lf 3473693) (lf 3473693))) (node (node (lf 14161191059) (lf 1026940571136852058) (lf 14161191059) (lf 14161191059)) (node (lf 1414162721943142426) (lf 126457528238156) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332689952801) (lf 9150621013826612281444) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244369) (lf 909828289731313684) (lf 3244369) (lf 3244369))) (node (node (lf 1279038238836817932) (lf 8855301932278463594524) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125907840344261) (lf 9150639005135377612858) (lf 125907840344261) (lf 125907840344261)) (node (lf 199018786078762) (lf 828744803935240200) (lf 199018786078762) (lf 199018786078762)) (node (lf 3539325) (lf 118757322981398) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1138823) (lf 13422911560) (lf 7010555475006696325162) (lf 1138823)) (node (lf 10847144907794593103878) (lf 112162266251316) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 114912724033677) (lf 8855491107652069310536) (lf 114912724033677) (lf 114912724033677)) (node (lf 2089087) (lf 891787499989942280) (lf 2089087) (lf 2089087))) (node (node (lf 647185) (lf 981894679258415176) (lf 122060287049822) (lf 647185)) (node (lf 11216124826914795126800) (lf 8855446060660679245876) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104422856248672278) (lf 1008926169741606998) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3309867) (lf 972885281047347212) (lf 3309867) (lf 3309867))) (node (node (lf 810733704834072708) (lf 1117018061242564708) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 106115691405487) (lf 15435874390) (lf 106115691405487) (lf 106115691405487)) (node (lf 1013431976446263456) (lf 891787500862357512) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211615) (lf 972888580119150612) (lf 3211615) (lf 3211615))) (node (node (lf 2080595991) (lf 1080949679992766492) (lf 2080595991) (lf 2080595991)) (node (lf 127007083520195) (lf 105558888316992) (lf 127007083520195) (lf 127007083520195)) (node (lf 17114685671) (lf 7674539163777948139528) (lf 17114685671) (lf 17114685671)) (node (lf 900805696709787676) (lf 8191210137324945391642) (lf 900805696709787676) (lf 900805696709787676)))) (node (node (node (lf 9463472261) (lf 15301959780) (lf 8191246178216592326704) (lf 9463472261)) (node (lf 58827831877675) (lf 8043645206227906461748) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695947) (lf 1144026463994560588) (lf 1695947) (lf 1695947)) (node (lf 3514795) (lf 7010429357724455305228) (lf 3514795) (lf 3514795))) (node (node (lf 1433759) (lf 981896878281670732) (lf 1433759) (lf 1433759)) (node (lf 16174817457) (lf 12482953274) (lf 16174817457) (lf 16174817457)) (node (lf 14967070875) (lf 1144040757645852758) (lf 14967070875) (lf 14967070875)) (node (lf 3359035) (lf 5903651739295679725588) (lf 3359035) (lf 3359035))) (node (node (lf 153933775552532) (lf 6641602571436743295004) (lf 153933775552532) (lf 153933775552532)) (node (lf 175926223028256) (lf 136354475212896) (lf 175926223028256) (lf 175926223028256)) (node (lf 13134604255219359170628) (lf 5682227753418909384712) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3211625) (lf 972865490508840982) (lf 3211625) (lf 3211625))) (node (node (lf 8191210140627843104918) (lf 9150611967044938924060) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 9371954901322555981888) (lf 57729259970569) (lf 57729259970569)) (node (lf 202317723664432) (lf 6272640657369000624136) (lf 202317723664432) (lf 202317723664432)) (node (lf 1116978478823964700) (lf 7010555469509138186272) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 1237127) (lf 102263910219834) (lf 936859785516154954) (lf 1237127)) (node (lf 1417261) (lf 8265060178308352278580) (lf 1417261) (lf 1417261)) (node (lf 132505178595529) (lf 9371999943915899535436) (lf 132505178595529) (lf 132505178595529)) (node (lf 3260687) (lf 7010456379322219577356) (lf 3260687) (lf 3260687))) (node (node (lf 10805715085) (lf 136347495596043) (lf 10805715085) (lf 10805715085)) (node (lf 12416622771) (lf 136352327729216) (lf 12416622771) (lf 12416622771)) (node (lf 53332690034767) (lf 9371981937213971415130) (lf 53332690034767) (lf 53332690034767)) (node (lf 3162439) (lf 7305631310497920057364) (lf 3162439) (lf 3162439))) (node (node (lf 120409073901723) (lf 105563585773596) (lf 120409073901723) (lf 120409073901723)) (node (lf 13624729795) (lf 8043645209526441345082) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243941) (lf 6272559592575707807752) (lf 62129454243941) (lf 62129454243941)) (node (lf 3252619) (lf 882806692101259286) (lf 3252619) (lf 3252619))) (node (node (lf 1008911880453079184) (lf 9150395803058917769260) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 972891882211803272) (lf 9371864833728054919240) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2023603) (lf 8191120055436793167880) (lf 2023603) (lf 2023603)) (node (lf 1144008872681259052) (lf 855771897110446112) (lf 1144008872681259052) (lf 1144008872681259052))))) (node (node (node (node (lf 548871) (lf 1035926879670681652) (lf 891813892429758502) (lf 548871)) (node (lf 15369412771) (lf 9371927868729675431980) (lf 15369412771) (lf 15369412771)) (node (lf 44535388872717) (lf 9150566955237920948296) (lf 44535388872717) (lf 44535388872717)) (node (lf 2039929) (lf 972881982243979272) (lf 2039929) (lf 2039929))) (node (node (lf 42334217805837) (lf 981890277923356683) (lf 8191291225207982391364) (lf 42334217805837)) (node (lf 1450159) (lf 1080962874132316212) (lf 1450159) (lf 1450159)) (node (lf 6107619411) (lf 1053967664244621396) (lf 6107619411) (lf 6107619411)) (node (lf 3277089) (lf 8191120057635816423436) (lf 3277089) (lf 3277089))) (node (node (lf 12013756563) (lf 1080983766665396314) (lf 12013756563) (lf 12013756563)) (node (lf 102816351084699) (lf 704596) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585320401457250336) (lf 9371999957110039068772) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391829) (lf 101165002719252) (lf 3391829) (lf 3391829))) (node (node (lf 10537361557) (lf 900805693018800156) (lf 10537361557) (lf 10537361557)) (node (lf 8412634141899923931268) (lf 7527172407557188288576) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15772442795) (lf 7453160220494521352200) (lf 15772442795) (lf 15772442795)) (node (lf 3441023) (lf 828750302701420570) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1335435) (lf 688139) (lf 855785095679164458) (lf 1335435)) (node (lf 1035923583015338118) (lf 123157382692916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5436465227) (lf 9372062992111659581512) (lf 5436465227) (lf 5436465227)) (node (lf 210015244501054) (lf 972891877848776712) (lf 210015244501054) (lf 210015244501054))) (node (node (lf 81605370723245044590002182) (lf 1026930675263766600) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702701) (lf 8634103146174271488052) (lf 11879702701) (lf 11879702701)) (node (lf 16644833497) (lf 1080983764853276758) (lf 16644833497) (lf 16644833497)) (node (lf 3522861) (lf 972888579582279692) (lf 3522861) (lf 3522861))) (node (node (lf 810733704834072708) (lf 1080990361923141643) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 140200686117023) (lf 17046683734) (lf 140200686117023) (lf 140200686117023)) (node (lf 7181492323) (lf 855771897982861344) (lf 7181492323) (lf 7181492323)) (node (lf 3408225) (lf 118757188763668) (lf 3408225) (lf 3408225))) (node (node (lf 6375596055) (lf 1053928081825906716) (lf 6375596055) (lf 6375596055)) (node (lf 1035937878814244998) (lf 981890277923536960) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17114685615) (lf 6125039683181291503624) (lf 17114685615) (lf 17114685615)) (node (lf 85771235803164) (lf 828753601639006240) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 10000375941) (lf 16107233392) (lf 936853188446388286) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 7527172400960118521908) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1712209) (lf 9371927886321861476428) (lf 1712209) (lf 1712209)) (node (lf 3227913) (lf 7674512144379207122956) (lf 3227913) (lf 3227913))) (node (node (lf 1187857) (lf 1080976070084001868) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 126456320278586) (lf 1466419) (lf 1466419)) (node (lf 122610245066907) (lf 1117024657037197398) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244351) (lf 828747003763834900) (lf 3244351) (lf 3244351))) (node (node (lf 50031738740763) (lf 7379508363183486566428) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115624272048) (lf 131956697071716) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789637) (lf 6493884492663606050824) (lf 15369789637) (lf 15369789637)) (node (lf 3359083) (lf 828753600967917590) (lf 3359083) (lf 3359083))) (node (node (lf 53330676293661) (lf 8855491083462813499420) (lf 53330676293661) (lf 53330676293661)) (node (lf 110514274869385) (lf 9371981922920320254016) (lf 110514274869385) (lf 110514274869385)) (node (lf 958563) (lf 7231871349203642138632) (lf 958563) (lf 958563)) (node (lf 837764098019508268) (lf 792721502327144480) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 4899020805) (lf 1026922976333217803) (lf 122060287705182) (lf 4899020805)) (node (lf 164929764409356) (lf 8855355988668131672116) (lf 164929764409356) (lf 164929764409356)) (node (lf 114912724066449) (lf 123151745466452) (lf 114912724066449) (lf 114912724066449)) (node (lf 3277079) (lf 972862191302819852) (lf 3277079) (lf 3277079))) (node (node (lf 11879456905) (lf 125353386082390) (lf 11879456905) (lf 11879456905)) (node (lf 101167217918100) (lf 119860189937736) (lf 101167217918100) (lf 101167217918100)) (node (lf 105785658228184424664121374) (lf 9150666044325327929434) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3293511) (lf 720657311219318804) (lf 3293511) (lf 3293511))) (node (node (lf 8043618172539944263818) (lf 119857237147676) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 15235375299) (lf 8633977048683239768122) (lf 15235375299) (lf 15235375299)) (node (lf 62129454243913) (lf 7231790284410349322248) (lf 62129454243913) (lf 62129454243913)) (node (lf 3449251) (lf 999900282413105174) (lf 3449251) (lf 3449251))) (node (node (lf 3422871587) (lf 136350985551916) (lf 3422871587) (lf 3422871587)) (node (lf 99739700883462732043010058) (lf 1026930672914825288) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135255098540210) (lf 7453277314084833198088) (lf 135255098540210) (lf 135255098540210)) (node (lf 837768496066019380) (lf 8191237162221244547104) (lf 837768496066019380) (lf 837768496066019380))))) (node (node (node (node (lf 286739) (lf 1116991671687872523) (lf 999900283486847014) (lf 286739)) (node (lf 1482885) (lf 9150611975841031946284) (lf 1482885) (lf 1482885)) (node (lf 1495239061920055308) (lf 9150593976835685220424) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 206716307144808) (lf 7674728314962298044424) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 81000834017453136398098442) (lf 1035933474257109003) (lf 999906876395864132) (lf 81000834017453136398098442)) (node (lf 12819226791) (lf 8412697181293080428596) (lf 12819226791) (lf 12819226791)) (node (lf 1531287650685304900) (lf 1117019159478976596) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3227943) (lf 909828289194442764) (lf 3227943) (lf 3227943))) (node (node (lf 3556941843) (lf 1026943867054456843) (lf 3556941843) (lf 3556941843)) (node (lf 102816283967642) (lf 15435874388) (lf 102816283967642) (lf 102816283967642)) (node (lf 15101321377) (lf 9150639029324633423974) (lf 15101321377) (lf 15101321377)) (node (lf 3539285) (lf 7674728321559367811092) (lf 3539285) (lf 3539285))) (node (node (lf 10805813389) (lf 9150485866255372320796) (lf 10805813389) (lf 10805813389)) (node (lf 1630279) (lf 9371846814931498893376) (lf 1630279) (lf 1630279)) (node (lf 16175161575) (lf 675614717875765256) (lf 16175161575) (lf 16175161575)) (node (lf 774704907143184412) (lf 7453205266386399789082) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 1597603) (lf 1138774) (lf 972881984525680682) (lf 1597603)) (node (lf 12416589991) (lf 131953475846196) (lf 12416589991) (lf 12416589991)) (node (lf 6375989323) (lf 1035940071327039564) (lf 6375989323) (lf 6375989323)) (node (lf 140204243140798) (lf 999873891047030792) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1433745) (lf 1053952273028038728) (lf 1433745) (lf 1433745)) (node (lf 132504104607919) (lf 9150620987438333214772) (lf 132504104607919) (lf 132504104607919)) (node (lf 1794139) (lf 1035951066443415638) (lf 1794139) (lf 1794139)) (node (lf 3260721) (lf 5682272796012252938260) (lf 3260721) (lf 3260721))) (node (node (lf 86871553228934) (lf 1144040758250029158) (lf 86871553228934) (lf 86871553228934)) (node (lf 1144019871287689390) (lf 128657491050586) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 15369789635) (lf 855777395541000234) (lf 15369789635) (lf 15369789635)) (node (lf 3539297) (lf 972862191973908502) (lf 3539297) (lf 3539297))) (node (node (lf 12819112095) (lf 8412724189696705167388) (lf 12819112095) (lf 12819112095)) (node (lf 44535120453701) (lf 1144019866924793920) (lf 44535120453701) (lf 44535120453701)) (node (lf 1144046262452797614) (lf 7010483398720960593928) (lf 1144046262452797614) (lf 1144046262452797614)) (node (lf 1008892087766876188) (lf 7453232291282698944544) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 13221666949) (lf 17046757502) (lf 909834889216999492) (lf 13221666949)) (node (lf 102815948431523) (lf 8412616116499787612212) (lf 102815948431523) (lf 102815948431523)) (node (lf 62128917192781) (lf 8486529206778466173004) (lf 62128917192781) (lf 62128917192781)) (node (lf 3195149) (lf 5903633720499123699724) (lf 3195149) (lf 3195149))) (node (node (lf 5435957261) (lf 123154631229524) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 12885590080) (lf 12148170899) (lf 12148170899)) (node (lf 1794253) (lf 8486511200076538052698) (lf 1794253) (lf 1794253)) (node (lf 3375425) (lf 7453178241490100633620) (lf 3375425) (lf 3375425))) (node (node (lf 85232590957989897477251082) (lf 8264952078723155656732) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115221553312) (lf 136354877866086) (lf 106115221553312) (lf 106115221553312)) (node (lf 15504007367) (lf 7674476113383164837896) (lf 15504007367) (lf 15504007367)) (node (lf 3506539) (lf 747680008495218710) (lf 3506539) (lf 3506539))) (node (node (lf 123708011454623) (lf 9372026939125384740892) (lf 123708011454623) (lf 123708011454623)) (node (lf 119311039013061) (lf 918844280784126024) (lf 119311039013061) (lf 119311039013061)) (node (lf 974931) (lf 972868788104249352) (lf 974931) (lf 974931)) (node (lf 94567328809004) (lf 936849888300892192) (lf 94567328809004) (lf 94567328809004)))) (node (node (node (lf 900799099506311300) (lf 1053944576715079738) (lf 8191237178713918963774) (lf 900799099506311300)) (node (lf 11611234445) (lf 981883680853753908) (lf 11611234445) (lf 11611234445)) (node (lf 123709085524113) (lf 139646433149012) (lf 123709085524113) (lf 123709085524113)) (node (lf 3162395) (lf 828750301761896460) (lf 3162395) (lf 3162395))) (node (node (lf 14027202705) (lf 131950724382806) (lf 14027202705) (lf 14027202705)) (node (lf 16711688377) (lf 131954818023496) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612319) (lf 9150612004428334268512) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244363) (lf 828755799856988180) (lf 3244363) (lf 3244363))) (node (node (lf 18143888236565) (lf 139648446742556) (lf 18143888236565) (lf 18143888236565)) (node (lf 55530505183301) (lf 102260353433658) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500738633) (lf 972858892499451912) (lf 66527500738633) (lf 66527500738633)) (node (lf 3187075) (lf 7305793441184017317910) (lf 3187075) (lf 3187075))) (node (node (lf 1400995) (lf 8633995055385167888428) (lf 1400995) (lf 1400995)) (node (lf 129206375243971) (lf 1144024264971288648) (lf 129206375243971) (lf 129206375243971)) (node (lf 958517) (lf 855785093397463048) (lf 958517) (lf 958517)) (node (lf 918833289090400308) (lf 891800694129475616) (lf 918833289090400308) (lf 918833289090400308))))) (node (node (node (node (lf 1138821) (lf 12886007872) (lf 8191237165519779430438) (lf 1138821)) (node (lf 15369347205) (lf 9372062976718496792620) (lf 15369347205) (lf 15369347205)) (node (lf 13758980293) (lf 8855464086054305038408) (lf 13758980293) (lf 13758980293)) (node (lf 136905708208312) (lf 7453376393276635529224) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 7526974222789667537028) (lf 918844284475113544) (lf 999917877820375110) (lf 7526974222789667537028)) (node (lf 35737416622125) (lf 9150566944242804670516) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232641470535) (lf 1144042956669141076) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162411) (lf 101164465848332) (lf 3162411) (lf 3162411))) (node (node (lf 5704687637) (lf 1053965465221333003) (lf 5704687637) (lf 5704687637)) (node (lf 11732417495893935505438) (lf 17046683732) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101272273) (lf 9150666053121420951658) (lf 15101272273) (lf 15101272273)) (node (lf 3440987) (lf 972886381095862292) (lf 3440987) (lf 3440987))) (node (node (lf 2214846491) (lf 9150503880653881835548) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 8412634137495366893632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114734823) (lf 6493947543058389352456) (lf 17114734823) (lf 17114734823)) (node (lf 10469212171) (lf 7453250302382673575962) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1409359877) (lf 15033491552) (lf 101166881767472) (lf 1409359877)) (node (lf 1515657) (lf 7379562419573154644020) (lf 1515657) (lf 1515657)) (node (lf 14966989007) (lf 981896874993303628) (lf 14966989007) (lf 14966989007)) (node (lf 3318163) (lf 6124985642184786214924) (lf 3318163) (lf 3318163))) (node (node (lf 1695883) (lf 1144024265575612488) (lf 1695883) (lf 1695883)) (node (lf 106114751766673) (lf 9371999930721760002100) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558297154224275482) (lf 1035953265466703958) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3424565) (lf 7305586274501646270484) (lf 3424565) (lf 3424565))) (node (node (lf 2214780949) (lf 1117024658043895920) (lf 2214780949) (lf 2214780949)) (node (lf 1144019321196232862) (lf 125359358771296) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 15772442787) (lf 999910175803162698) (lf 15772442787) (lf 15772442787)) (node (lf 3457381) (lf 828750302432985110) (lf 3457381) (lf 3457381))) (node (node (lf 14966579355) (lf 9150593952646429409308) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 9150566950839874437184) (lf 44535120453641) (lf 44535120453641)) (node (lf 1144042963649282222) (lf 7674566185375712411656) (lf 1144042963649282222) (lf 1144042963649282222)) (node (lf 1035913685531148316) (lf 6494019613846566944800) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 188423) (lf 918836587893719098) (lf 936857586492899398) (lf 188423)) (node (lf 8633859947400709554314) (lf 9371846808334429126708) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 101553901350691461164236816) (lf 8855473095452583051340) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3326221) (lf 5903651734897633214476) (lf 3326221) (lf 3326221))) (node (node (lf 3288604689) (lf 126450682986507) (lf 3288604689) (lf 3288604689)) (node (lf 1482805) (lf 125357211287616) (lf 1482805) (lf 1482805)) (node (lf 1679517) (lf 8486529214475047567450) (lf 1679517) (lf 1679517)) (node (lf 3506497) (lf 6493974571253223391252) (lf 3506497) (lf 3506497))) (node (node (lf 120407060603027) (lf 8855247889082935050268) (lf 120407060603027) (lf 120407060603027)) (node (lf 13356277955) (lf 139653681234026) (lf 13356277955) (lf 13356277955)) (node (lf 16577781927) (lf 5534689829625983565832) (lf 16577781927) (lf 16577781927)) (node (lf 3482023) (lf 7231916392896497319958) (lf 3482023) (lf 3482023))) (node (node (lf 864779649745649808) (lf 810742496698466348) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 972891882211819716) (lf 8486421118188385828936) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 679987) (lf 7305676339897124077576) (lf 679987) (lf 679987)) (node (lf 1035922481624170540) (lf 7231979448788838760480) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 352267) (lf 900825487650652224) (lf 118760007335998) (lf 352267)) (node (lf 3288719403) (lf 1053941275965423668) (lf 3288719403) (lf 3288719403)) (node (lf 8265082710607389065360) (lf 1053962166686400596) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3293467) (lf 7453205258689818394636) (lf 3293467) (lf 3293467))) (node (node (lf 1812127763) (lf 139646433148939) (lf 1812127763) (lf 1812127763)) (node (lf 32439015923739) (lf 13690912844) (lf 32439015923739) (lf 32439015923739)) (node (lf 9371954918371161129118) (lf 9150666047623862812768) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3457357) (lf 972874286467776532) (lf 3457357) (lf 3457357))) (node (node (lf 10477894764999764770828) (lf 8265006121918684200988) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 97926090784102505085681668) (lf 1080966172667199546) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282196226605860044872) (lf 5903633718300100444168) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3416479) (lf 7674737329858134196246) (lf 3416479) (lf 3416479))) (node (node (lf 12013854883) (lf 1026915279752036396) (lf 12013854883) (lf 12013854883)) (node (lf 8634004080183119200394) (lf 1080973869248593992) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8121147479) (lf 936849886690279432) (lf 8121147479) (lf 8121147479)) (node (lf 98965375320116) (lf 828755801064947750) (lf 98965375320116) (lf 98965375320116)))))) (node (node (node (node (node (lf 155653) (lf 1008905281906409524) (lf 8191147093527231856678) (lf 155653)) (node (lf 1482915) (lf 1116987273641639980) (lf 1482915) (lf 1482915)) (node (lf 44535388921925) (lf 8486484168583169130568) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130791) (lf 7305766411889671651336) (lf 16712130791) (lf 16712130791))) (node (node (lf 1663115) (lf 105562445086784) (lf 891820485338775620) (lf 1663115)) (node (lf 4228243495) (lf 1008905279020646452) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 1117015860944044116) (lf 1728595) (lf 1728595)) (node (lf 3490077) (lf 7010528436916257636364) (lf 3490077) (lf 3490077))) (node (node (lf 10403111059) (lf 1035947767908483083) (lf 10403111059) (lf 10403111059)) (node (lf 105015911276715) (lf 128656551526476) (lf 105015911276715) (lf 105015911276715)) (node (lf 193520556818512) (lf 9371981942711529554020) (lf 193520556818512) (lf 193520556818512)) (node (lf 3260753) (lf 936849887495585812) (lf 3260753) (lf 3260753))) (node (node (lf 1279039888305586188) (lf 9150449837458353291292) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907571875973) (lf 9150666026733141884986) (lf 125907571875973) (lf 125907571875973)) (node (lf 199018785882154) (lf 7010438362724686807048) (lf 199018785882154) (lf 199018785882154)) (node (lf 3359103) (lf 6125039693076896153626) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1204359) (lf 13690830859) (lf 7305703380186586021930) (lf 1204359)) (node (lf 1324114368157466630) (lf 12080283700) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 14027432077) (lf 9150639012831959007304) (lf 14027432077) (lf 14027432077)) (node (lf 210015244697694) (lf 972888579313844232) (lf 210015244697694) (lf 210015244697694))) (node (node (lf 385035) (lf 1008916276754251848) (lf 385035) (lf 385035)) (node (lf 91882494649641645491191824) (lf 9150593965840568942644) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 136904298930377) (lf 1026940568519524438) (lf 136904298930377) (lf 136904298930377)) (node (lf 3391789) (lf 7453376395475658784780) (lf 3391789) (lf 3391789))) (node (node (lf 85771907383428) (lf 1144039659006836836) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691405471) (lf 15704342614) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859683) (lf 720652914045222924) (lf 1859683) (lf 1859683)) (node (lf 3244383) (lf 909808495569223700) (lf 3244383) (lf 3244383))) (node (node (lf 4228112411) (lf 1116978477548601372) (lf 4228112411) (lf 4228112411)) (node (lf 127007486189767) (lf 981890277923520576) (lf 127007486189767) (lf 127007486189767)) (node (lf 15772475599) (lf 972862191034384392) (lf 15772475599) (lf 15772475599)) (node (lf 918820090991050763) (lf 882790196339834906) (lf 918820090991050763) (lf 918820090991050763)))) (node (node (node (lf 10000343173) (lf 15436144742) (lf 8191264192615101841456) (lf 10000343173)) (node (lf 58827831894059) (lf 8265006135112823734324) (lf 58827831894059) (lf 58827831894059)) (node (lf 14966972615) (lf 8265123241897275113548) (lf 14966972615) (lf 14966972615)) (node (lf 3383707) (lf 7231790286609372577804) (lf 3383707) (lf 3383707))) (node (node (lf 1695903) (lf 1026932874555457612) (lf 1695903) (lf 1695903)) (node (lf 16174686353) (lf 119859250413626) (lf 16174686353) (lf 16174686353)) (node (lf 14698569931) (lf 1080992560946430038) (lf 14698569931) (lf 14698569931)) (node (lf 3440955) (lf 6125012668180596998164) (lf 3440955) (lf 3440955))) (node (node (lf 153933775536136) (lf 774704903452196892) (lf 153933775536136) (lf 153933775536136)) (node (lf 175926222913568) (lf 139653010145376) (lf 175926222913568) (lf 175926222913568)) (node (lf 1603345245998456930) (lf 5903588682303826657288) (lf 1603345245998456930) (lf 1603345245998456930)) (node (lf 3228009) (lf 720658410730946582) (lf 3228009) (lf 3228009))) (node (node (lf 1318945) (lf 8634112140179386712092) (lf 1318945) (lf 1318945)) (node (lf 57729796874249) (lf 8634103152771341254720) (lf 57729796874249) (lf 57729796874249)) (node (lf 202317723467824) (lf 6494001586253917896712) (lf 202317723467824) (lf 202317723467824)) (node (lf 1144000076588236828) (lf 7305703374689027883040) (lf 1144000076588236828) (lf 1144000076588236828)))) (node (node (node (lf 1368199) (lf 981886979388424203) (lf 118761215950928) (lf 1368199)) (node (lf 26941055131661) (lf 8412634130898297126964) (lf 26941055131661) (lf 26941055131661)) (node (lf 132506252353743) (lf 9150666036628746534988) (lf 132506252353743) (lf 132506252353743)) (node (lf 3293455) (lf 7231817308207136849932) (lf 3293455) (lf 3293455))) (node (node (lf 11879456909) (lf 136348770959444) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740181) (lf 112163608428616) (lf 101716973740181) (lf 101716973740181)) (node (lf 69825498701915) (lf 8855491117547673960538) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211591) (lf 7453205263087864905748) (lf 3211591) (lf 3211591))) (node (node (lf 120409073868947) (lf 109961632350236) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161600707) (lf 900822185693216826) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755045) (lf 6493920521460625080328) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375481) (lf 891813891356016662) (lf 3375481) (lf 3375481))) (node (node (lf 1008911880453062800) (lf 105564659515436) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1663051) (lf 109956934828104) (lf 1663051) (lf 1663051)) (node (lf 1859795) (lf 7010555456314998652936) (lf 1859795) (lf 1859795)) (node (lf 12080701492) (lf 7305793446681575456800) (lf 12080701492) (lf 12080701492))))) (node (node (node (node (lf 155659) (lf 1053941278180196404) (lf 909828290939273254) (lf 155659)) (node (lf 1482925) (lf 9150593961442522431532) (lf 1482925) (lf 1482925)) (node (lf 1495239061920104516) (lf 9371927884122838220872) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1693419988264583272) (lf 8191210127429340741640) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 80999653353768227677749252) (lf 981890281211904064) (lf 936856481612562500) (lf 80999653353768227677749252)) (node (lf 11745452199) (lf 1116991671688151092) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 1117018059967332436) (lf 14698569923) (lf 14698569923)) (node (lf 3326241) (lf 7453277316283856453644) (lf 3326241) (lf 3326241))) (node (node (lf 14161240211) (lf 1117012562409111563) (lf 14161240211) (lf 14161240211)) (node (lf 104466155454634) (lf 14630469716) (lf 104466155454634) (lf 104466155454634)) (node (lf 193520556703776) (lf 9150666049822886068324) (lf 193520556703776) (lf 193520556703776)) (node (lf 3424597) (lf 972881983049285652) (lf 3424597) (lf 3424597))) (node (node (lf 10537361549) (lf 900805693153017884) (lf 10537361549) (lf 10537361549)) (node (lf 1026930679425286276) (lf 900825484362317888) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15772246187) (lf 7674521149379438624776) (lf 15772246187) (lf 15772246187)) (node (lf 3473791) (lf 7010483408616565243930) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1597579) (lf 1138772) (lf 909828291207708714) (lf 1597579)) (node (lf 1450151) (lf 125356405981236) (lf 1450151) (lf 1450151)) (node (lf 5436465223) (lf 112155958083660) (lf 5436465223) (lf 5436465223)) (node (lf 17114783967) (lf 936823496263729160) (lf 17114783967) (lf 17114783967))) (node (node (lf 1187979) (lf 1026930672914726923) (lf 1187979) (lf 1187979)) (node (lf 132503030849709) (lf 9150611980239078457396) (lf 132503030849709) (lf 132503030849709)) (node (lf 16644776136) (lf 1117012562409111638) (lf 16644776136) (lf 16644776136)) (node (lf 3178801) (lf 8191264172823892541452) (lf 3178801) (lf 3178801))) (node (node (lf 98966516703364) (lf 1117019160485757030) (lf 98966516703364) (lf 98966516703364)) (node (lf 140200551866543) (lf 123159932829786) (lf 140200551866543) (lf 140200551866543)) (node (lf 7181459523) (lf 909815093511405600) (lf 7181459523) (lf 7181459523)) (node (lf 3440993) (lf 999880488116797460) (lf 3440993) (lf 3440993))) (node (node (lf 6375858207) (lf 1116978477548617756) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177416278150) (lf 1008911876090413120) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 17114652879) (lf 6272613635771236352008) (lf 17114652879) (lf 17114652879)) (node (lf 981870486713761803) (lf 7010510433512864399392) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 1155205) (lf 16107266160) (lf 118760007991358) (lf 1155205)) (node (lf 90068884532267569981440010) (lf 900818887158333492) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843434569) (lf 8634085144969901506636) (lf 62127843434569) (lf 62127843434569)) (node (lf 3293449) (lf 972858892767887372) (lf 3293449) (lf 3293449))) (node (node (lf 1140957193) (lf 1117004867103031372) (lf 1140957193) (lf 1140957193)) (node (lf 3959857203) (lf 136351925076026) (lf 3959857203) (lf 3959857203)) (node (lf 122610245001371) (lf 1144046255204073558) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277119) (lf 7010456383720266088468) (lf 3277119) (lf 3277119))) (node (node (lf 50031738707987) (lf 7527082315773431414812) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115624272032) (lf 136354743648356) (lf 106115624272032) (lf 106115624272032)) (node (lf 15369781444) (lf 7010393326728413020168) (lf 15369781444) (lf 15369781444)) (node (lf 3391851) (lf 7231871356900223533078) (lf 3391851) (lf 3391851))) (node (node (lf 6510092321) (lf 9150638988642703196188) (lf 6510092321) (lf 6510092321)) (node (lf 119311039013063) (lf 9150639008433912496192) (lf 119311039013063) (lf 119311039013063)) (node (lf 958547) (lf 7305658325498614562824) (lf 958547) (lf 958547)) (node (lf 864785690750451723) (lf 855785095008075808) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 9740205138888510980100) (lf 1026922978950807610) (lf 14497022056) (lf 9740205138888510980100)) (node (lf 164929965760524) (lf 9150503893848021368884) (lf 164929965760524) (lf 164929965760524)) (node (lf 132506252353741) (lf 125351037157460) (lf 132506252353741) (lf 132506252353741)) (node (lf 3408153) (lf 6125039685380314759180) (lf 3408153) (lf 3408153))) (node (node (lf 14026940553) (lf 125353654517846) (lf 14026940553) (lf 14026940553)) (node (lf 12953526453) (lf 123158724870216) (lf 12953526453) (lf 12953526453)) (node (lf 105785658223678075989245982) (lf 9372026973210245202010) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3342663) (lf 828753600833699860) (lf 3342663) (lf 3342663))) (node (node (lf 8043618171440365453450) (lf 123155772080156) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8338874188302428700867) (lf 8855337977568157040698) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500755017) (lf 7305577260705321746440) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473785) (lf 101165136936982) (lf 3473785) (lf 3473785))) (node (node (lf 6644097059) (lf 139649520484396) (lf 6644097059) (lf 6644097059)) (node (lf 99740291179273090748661770) (lf 1035937872303784008) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991349) (lf 7674638242969750470664) (lf 991349) (lf 991349)) (node (lf 864790093830291508) (lf 882793494874718240) (lf 864790093830291508) (lf 864790093830291508))))) (node (node (node (node (lf 548899) (lf 1116991672963498036) (lf 101166210678822) (lf 548899)) (node (lf 1876149) (lf 9150620983040286703660) (lf 1876149) (lf 1876149)) (node (lf 114912724082885) (lf 9371954905720602493000) (lf 114912724082885) (lf 114912724082885)) (node (lf 136905775325369) (lf 972885280778911752) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 95118293082253) (lf 1035933476740448320) (lf 972891882009526342) (lf 95118293082253)) (node (lf 1433767) (lf 8486484157588052852788) (lf 1433767) (lf 1433767)) (node (lf 1531287650685304852) (lf 1144040757645852756) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3260711) (lf 936849886958714892) (lf 3260711) (lf 3260711))) (node (node (lf 3557007381) (lf 1026943869671735392) (lf 3557007381) (lf 3557007381)) (node (lf 855786745484361882) (lf 15704342612) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123710025179345) (lf 9150666050922397696102) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490135) (lf 972885281584218132) (lf 3490135) (lf 3490135))) (node (node (lf 10537312397) (lf 918820091528314908) (lf 10537312397) (lf 10537312397)) (node (lf 56630687899719) (lf 918839882737614912) (lf 56630687899719) (lf 56630687899719)) (node (lf 17114734827) (lf 5903651732698609958920) (lf 17114734827) (lf 17114734827)) (node (lf 810733698323546123) (lf 972865490777276442) (lf 810733698323546123) (lf 810733698323546123)))) (node (node (node (lf 7158066364012550996100) (lf 14630838362) (lf 8191210146121038413866) (lf 7158066364012550996100)) (node (lf 12416508041) (lf 136351522422836) (lf 12416508041) (lf 12416508041)) (node (lf 6375989319) (lf 1053954470104957004) (lf 6375989319) (lf 6375989319)) (node (lf 3187075) (lf 5534689831825006821388) (lf 3187075) (lf 3187075))) (node (node (lf 1695889) (lf 1080973870792310856) (lf 1695889) (lf 1695889)) (node (lf 12953460909) (lf 9371981916323250487348) (lf 12953460909) (lf 12953460909)) (node (lf 52232909840411) (lf 1080987063388209238) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309873) (lf 6124994653782087483412) (lf 3309873) (lf 3309873))) (node (node (lf 86871553228934) (lf 1144040757645852683) (lf 86871553228934) (lf 86871553228934)) (node (lf 1144019871287689374) (lf 131956025983066) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 15369789603) (lf 909823889604427824) (lf 15369789603) (lf 15369789603)) (node (lf 3375461) (lf 8191048005539336503318) (lf 3375461) (lf 3375461))) (node (node (lf 14966595743) (lf 8486511165991677591580) (lf 14966595743) (lf 14966595743)) (node (lf 57729259987013) (lf 8412697187890150195264) (lf 57729259987013) (lf 57729259987013)) (node (lf 1080992568866095278) (lf 7231844327605877866504) (lf 1080992568866095278) (lf 1080992568866095278)) (node (lf 1026906486276390940) (lf 972868789714862112) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1613957) (lf 17046683659) (lf 936856486981271620) (lf 1613957)) (node (lf 129205167038635) (lf 8486403092794760036404) (lf 129205167038635) (lf 129205167038635)) (node (lf 101553310987325458780586000) (lf 8855464088253328293964) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3244301) (lf 6272568601973985820684) (lf 3244301) (lf 3244301))) (node (node (lf 2214731785) (lf 125351037141003) (lf 2214731785) (lf 2214731785)) (node (lf 12550824099) (lf 12885606464) (lf 12550824099) (lf 12550824099)) (node (lf 1794205) (lf 8634085152666482901082) (lf 1794205) (lf 1794205)) (node (lf 3408193) (lf 972862191839690772) (lf 3408193) (lf 3408193))) (node (node (lf 85232590957989897410068490) (lf 8412526031313100505116) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4765294659) (lf 139653412798566) (lf 4765294659) (lf 4765294659)) (node (lf 15504007335) (lf 972854494452875272) (lf 15504007335) (lf 15504007335)) (node (lf 3285391) (lf 7231889371298733047830) (lf 3285391) (lf 3285391))) (node (node (lf 106113677893777) (lf 9372062967922403770396) (lf 106113677893777) (lf 106113677893777)) (node (lf 114912455598217) (lf 918844280918343752) (lf 114912455598217) (lf 114912455598217)) (node (lf 974899) (lf 8191102041038283653128) (lf 974899) (lf 974899)) (node (lf 94567328825388) (lf 118759605141536) (lf 94567328825388) (lf 94567328825388)))) (node (node (node (lf 1138699) (lf 1080966174479351866) (lf 972886383914434622) (lf 1138699)) (node (lf 11879686285) (lf 1008905279020630068) (lf 11879686285) (lf 11879686285)) (node (lf 132505178546321) (lf 1008926169741606996) (lf 132505178546321) (lf 132505178546321)) (node (lf 3195163) (lf 7010483400919983849484) (lf 3195163) (lf 3195163))) (node (node (lf 7674638256168252833928) (lf 136348502523990) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 136352328261812) (lf 136352864600136) (lf 136352328261812) (lf 136352328261812)) (node (lf 1144037465621479630) (lf 9371972933313251541088) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3260747) (lf 7453250299084138692628) (lf 3260747) (lf 3260747))) (node (node (lf 18143888236557) (lf 7379562406379015110684) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042054213) (lf 981886979388637242) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642313) (lf 8191020976244990836744) (lf 66528037642313) (lf 66528037642313)) (node (lf 3219847) (lf 7674728322658879438870) (lf 3219847) (lf 3219847))) (node (node (lf 1466531) (lf 9150503889449974857772) (lf 1466531) (lf 1466531)) (node (lf 129207314800843) (lf 981894675970048072) (lf 129207314800843) (lf 129207314800843)) (node (lf 2023543) (lf 882806691161735176) (lf 2023543) (lf 2023543)) (node (lf 918833289358835764) (lf 972888580924456992) (lf 918833289358835764) (lf 918833289358835764))))) (node (node (node (node (lf 1204357) (lf 12885426187) (lf 8191246172719034187814) (lf 1204357)) (node (lf 15369412741) (lf 102266661453876) (lf 15369412741) (lf 15369412741)) (node (lf 112713566560397) (lf 9150611991234194735176) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905708208312) (lf 7674737322161552801800) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 7527046280383705464964) (lf 109960223162440) (lf 118760544206918) (lf 7527046280383705464964)) (node (lf 62126769446957) (lf 9371927873127721943092) (lf 62126769446957) (lf 62126769446957)) (node (lf 65427317907527) (lf 1117024657037197396) (lf 65427317907527) (lf 65427317907527)) (node (lf 3195179) (lf 7453340366678639755276) (lf 3195179) (lf 3195179))) (node (node (lf 46732801187861) (lf 1117015861950873696) (lf 46732801187861) (lf 46732801187861)) (node (lf 96114251527134608856825886) (lf 14630469718) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 15101272225) (lf 9372063010803357253738) (lf 15101272225) (lf 15101272225)) (node (lf 3473755) (lf 8191246162823429537812) (lf 3473755) (lf 3473755))) (node (node (lf 2214846487) (lf 85767679016988) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768226848774) (lf 8633995066380284166208) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175128751) (lf 828747002958528520) (lf 16175128751) (lf 16175128751)) (node (lf 10470121500) (lf 8191147086930162090010) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 4630585349) (lf 15033171979) (lf 972881984928333872) (lf 4630585349)) (node (lf 12416589961) (lf 7527136372163099492404) (lf 12416589961) (lf 12416589961)) (node (lf 1712335) (lf 1008918473160179788) (lf 1712335) (lf 1712335)) (node (lf 3416479) (lf 6272559594774731063308) (lf 3416479) (lf 3416479))) (node (node (lf 1302663) (lf 112155823800331) (lf 1302663) (lf 1302663)) (node (lf 132504104607917) (lf 9372062981116543303732) (lf 132504104607917) (lf 132504104607917)) (node (lf 1558297154224209946) (lf 1053967664244621398) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3473717) (lf 7674521155976508391444) (lf 3473717) (lf 3473717))) (node (node (lf 1543675913) (lf 1117024658312331376) (lf 1543675913) (lf 1543675913)) (node (lf 1581121) (lf 126458870415456) (lf 1581121) (lf 1581121)) (node (lf 8634112179769926238370) (lf 122060287156318) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3506533) (lf 7010483406417541988374) (lf 3506533) (lf 3506533))) (node (node (lf 12819095703) (lf 9371954881531346681884) (lf 12819095703) (lf 12819095703)) (node (lf 57729259986953) (lf 9371927879724791709760) (lf 57729259986953) (lf 57729259986953)) (node (lf 1974385) (lf 972865489569316872) (lf 1974385) (lf 1974385)) (node (lf 1053928084040663068) (lf 7010528447911373914144) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 319495) (lf 102260219002891) (lf 118760544862278) (lf 319495)) (node (lf 8633913991695816810634) (lf 918833285667848244) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 114912858317001) (lf 9150621000632472748108) (lf 114912858317001) (lf 114912858317001)) (node (lf 3162383) (lf 6125012663782550487052) (lf 3162383) (lf 3162383))) (node (node (lf 5436088337) (lf 128652189450324) (lf 5436088337) (lf 5436088337)) (node (lf 169332575739954) (lf 126456722931776) (lf 169332575739954) (lf 169332575739954)) (node (lf 123159933714588) (lf 8634103167064992415834) (lf 123159933714588) (lf 123159933714588)) (node (lf 3522881) (lf 828750302298767380) (lf 3522881) (lf 3522881))) (node (node (lf 120409073885339) (lf 9150395794262824747036) (lf 120409073885339) (lf 120409073885339)) (node (lf 13624713411) (lf 136355548954736) (lf 13624713411) (lf 13624713411)) (node (lf 15503777959) (lf 5682263782215928414216) (lf 15503777959) (lf 15503777959)) (node (lf 3359091) (lf 972874286601994262) (lf 3359091) (lf 3359091))) (node (node (lf 1008894837821505680) (lf 8043591158634331406380) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 936859236700815496) (lf 8633995070778330677320) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 13651122103079349665842) (lf 7453250292487068925960) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 1053936880133685292) (lf 7305766425083811184672) (lf 1053936880133685292) (lf 1053936880133685292)))) (node (node (node (lf 614411) (lf 900825483422728203) (lf 999903577860980798) (lf 614411)) (node (lf 3288719399) (lf 1080962874132299828) (lf 3288719399) (lf 3288719399)) (node (lf 8855378520966094717072) (lf 1080983764853276756) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3326235) (lf 972865489837752332) (lf 3326235) (lf 3326235))) (node (node (lf 10134659219) (lf 1008926169741606923) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371814629418) (lf 119860458373196) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1144037465621381278) (lf 9372026976508780085344) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3490125) (lf 855785094202769428) (lf 3490125) (lf 3490125))) (node (node (lf 10477894764999764770828) (lf 8412580074508629049372) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 112713432342723) (lf 9150566947541339553850) (lf 112713432342723) (lf 112713432342723)) (node (lf 13282196226605860028488) (lf 6124994647185017716744) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3441021) (lf 972886381230080022) (lf 3441021) (lf 3441021))) (node (node (lf 15235080355) (lf 1053936877918912556) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478226456714) (lf 1117002666804428872) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8523800679) (lf 118759604944904) (lf 8523800679) (lf 8523800679)) (node (lf 98965375336500) (lf 8191120071929467584550) (lf 98965375336500) (lf 98965375336500)))))) (node (node (node (node (node (lf 286725) (lf 1026919677798285323) (lf 855785095410728998) (lf 286725)) (node (lf 1876131) (lf 1144008871808516140) (lf 1876131) (lf 1876131)) (node (lf 44535388921869) (lf 8634058121173113978952) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114783975) (lf 7453340364479616499720) (lf 17114783975) (lf 17114783975))) (node (node (lf 1155085) (lf 105558888153099) (lf 909834883848290372) (lf 1155085)) (node (lf 11879702699) (lf 1026919677798563892) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 1144037459110920276) (lf 5839167571) (lf 5839167571)) (node (lf 3522845) (lf 7305676342096147333132) (lf 3522845) (lf 3522845))) (node (node (lf 12013723795) (lf 1035947770391609434) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276699) (lf 136353133035596) (lf 105015911276699) (lf 105015911276699)) (node (lf 193520556818464) (lf 8855491123045232099428) (lf 193520556818464) (lf 193520556818464)) (node (lf 3342673) (lf 118759605043220) (lf 3342673) (lf 3342673))) (node (node (lf 88521223397525) (lf 9371810766343270563868) (lf 88521223397525) (lf 88521223397525)) (node (lf 1026932878649893058) (lf 9372026955618059157562) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1630361895557480490) (lf 7231799291609604079624) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3383707) (lf 6272613645666841002010) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597575) (lf 13691347020) (lf 7453277332776530870314) (lf 1597575)) (node (lf 1324114368627269638) (lf 12080300084) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 936861435992506508) (lf 9371999941716876279880) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 210015244697662) (lf 8191264170624869285896) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 647199) (lf 1008916277022687304) (lf 647199) (lf 647199)) (node (lf 11216124835161333678096) (lf 9371954894725486215220) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 136354476007624) (lf 1035947767908483158) (lf 136354476007624) (lf 136354476007624)) (node (lf 3440941) (lf 8191246158425383026700) (lf 3440941) (lf 3440941))) (node (node (lf 98966516703378) (lf 1053968763756265483) (lf 98966516703378) (lf 98966516703378)) (node (lf 140200686117051) (lf 16107044950) (lf 140200686117051) (lf 140200686117051)) (node (lf 6913040483) (lf 909811794976522266) (lf 6913040483) (lf 6913040483)) (node (lf 3318163) (lf 972891878654083092) (lf 3318163) (lf 3318163))) (node (node (lf 6375596059) (lf 1144000075715477532) (lf 6375596059) (lf 6375596059)) (node (lf 927851487757353094) (lf 1116998268757901376) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15772475567) (lf 8191047997842755108872) (lf 15772475567) (lf 15772475567)) (node (lf 918820095219302428) (lf 118757591416858) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 1122437) (lf 15436177510) (lf 118759067811888) (lf 1122437)) (node (lf 58827831861283) (lf 8412580087702768582708) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695943) (lf 8486484170782192386124) (lf 1695943) (lf 1695943)) (node (lf 3178761) (lf 7305577262904345001996) (lf 3178761) (lf 3178761))) (node (node (lf 1695919) (lf 1035940071326973963) (lf 1695919) (lf 1695919)) (node (lf 132504104607889) (lf 123157785346106) (lf 132504104607889) (lf 132504104607889)) (node (lf 14698504347) (lf 1117021358502264918) (lf 14698504347) (lf 14698504347)) (node (lf 3506491) (lf 6272586620770541846548) (lf 3506491) (lf 3506491))) (node (node (lf 1269787) (lf 9150359765465805717532) (lf 1269787) (lf 1269787)) (node (lf 106115691389089) (lf 126459138850916) (lf 106115691389089) (lf 106115691389089)) (node (lf 1603345245797105732) (lf 6124949611188743929864) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3309929) (lf 6272640665065582018582) (lf 3309929) (lf 3309929))) (node (node (lf 4362346525) (lf 9150620974244193681436) (lf 4362346525) (lf 4362346525)) (node (lf 114912455614661) (lf 9371972915721065496640) (lf 114912455614661) (lf 114912455614661)) (node (lf 16174948529) (lf 828753600028393480) (lf 16174948529) (lf 16174948529)) (node (lf 810742500255236140) (lf 972874287273082912) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 1630343) (lf 981886982677020730) (lf 999913478834339920) (lf 1630343)) (node (lf 164929965760554) (lf 8486421107193269551156) (lf 164929965760554) (lf 164929965760554)) (node (lf 123709085556937) (lf 9372062994310682837068) (lf 123709085556937) (lf 123709085556937)) (node (lf 3326223) (lf 7305604284502109274124) (lf 3326223) (lf 3326223))) (node (node (lf 14026940557) (lf 139646433132555) (lf 14026940557) (lf 14026940557)) (node (lf 12148170901) (lf 13422461000) (lf 12148170901) (lf 12148170901)) (node (lf 69825498701911) (lf 9150639022727563657306) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227975) (lf 7674566191972782178324) (lf 3227975) (lf 3227975))) (node (node (lf 6862900449933387776138) (lf 10469670940) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235342531) (lf 8043681238323460374586) (lf 15235342531) (lf 15235342531)) (node (lf 57731273498697) (lf 828743704423596040) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408249) (lf 936849887629803542) (lf 3408249) (lf 3408249))) (node (node (lf 1335331) (lf 112161729380396) (lf 1335331) (lf 1335331)) (node (lf 58829979623499) (lf 981894675970031688) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859763) (lf 7231916385199915925512) (lf 1859763) (lf 1859763)) (node (lf 12080021515) (lf 7674728328156437577760) (lf 12080021515) (lf 12080021515))))) (node (node (node (node (lf 286731) (lf 1080962875944468532) (lf 936849888703545382) (lf 286731)) (node (lf 1417349) (lf 9371954890327439704108) (lf 1417349) (lf 1417349)) (node (lf 1495239061920104460) (lf 8412724213885960978504) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1693419988264583272) (lf 7305793433487435923464) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 81000833945388945089052676) (lf 1008911876090232843) (lf 999917877686157380) (lf 81000833945388945089052676)) (node (lf 12819226795) (lf 1144013269855027252) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 1144039658134208596) (lf 14698569875) (lf 14698569875)) (node (lf 3162407) (lf 882806691430170636) (lf 3162407) (lf 3162407))) (node (node (lf 7748434236364146507923) (lf 1117012563684425818) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 104466155454618) (lf 15033172052) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101321433) (lf 9372026978707803340900) (lf 15101321433) (lf 15101321433)) (node (lf 3473749) (lf 7305793440084505690132) (lf 3473749) (lf 3473749))) (node (node (lf 88521223348365) (lf 8265042150715703230492) (lf 88521223348365) (lf 88521223348365)) (node (lf 1026932878448541828) (lf 8043681241621995257920) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 129207851638955) (lf 972859992011096072) (lf 129207851638955) (lf 129207851638955)) (node (lf 3506559) (lf 7231844337501482516506) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1335443) (lf 1106006) (lf 118759605223466) (lf 1335443)) (node (lf 1515687) (lf 126455917625396) (lf 1515687) (lf 1515687)) (node (lf 6376005711) (lf 981896874993287244) (lf 6376005711) (lf 6376005711)) (node (lf 17114783935) (lf 999917873659625480) (lf 17114783935) (lf 17114783935))) (node (node (lf 1187975) (lf 1035937874518523976) (lf 1187975) (lf 1187975)) (node (lf 12953460911) (lf 9371972909123995729972) (lf 12953460911) (lf 12953460911)) (node (lf 136354476007624) (lf 1144034160575987798) (lf 136354476007624) (lf 136354476007624)) (node (lf 3211569) (lf 909804097522712588) (lf 3211569) (lf 3211569))) (node (node (lf 5838725143) (lf 1117019159478976523) (lf 5838725143) (lf 5838725143)) (node (lf 140200551866527) (lf 125358956118106) (lf 140200551866527) (lf 140200551866527)) (node (lf 15504023779) (lf 118757994176544) (lf 15504023779) (lf 15504023779)) (node (lf 3490145) (lf 5903651740395191353366) (lf 3490145) (lf 3490145))) (node (node (lf 10805829787) (lf 8634058096983858167836) (lf 10805829787) (lf 10805829787)) (node (lf 1035941177349128326) (lf 1053947873035206720) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114652847) (lf 6493974564656153624584) (lf 17114652847) (lf 17114652847)) (node (lf 981870490002604060) (lf 7231871362397781671968) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 13221601413) (lf 16644104312) (lf 999903583229689918) (lf 13221601413)) (node (lf 102816082665643) (lf 8043681235024925491252) (lf 102816082665643) (lf 102816082665643)) (node (lf 62128917192783) (lf 9150593979034708475980) (lf 62128917192783) (lf 62128917192783)) (node (lf 3326217) (lf 8191020978444014092300) (lf 3326217) (lf 3326217))) (node (node (lf 2214731789) (lf 119852807913483) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 109964048269376) (lf 12550840499) (lf 12550840499)) (node (lf 999919527894007962) (lf 1144050653250650198) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3309887) (lf 7231817312605183361044) (lf 3309887) (lf 3309887))) (node (node (lf 85231410240267290920763402) (lf 810733700471226396) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115624206496) (lf 139653278580836) (lf 106115624206496) (lf 106115624206496)) (node (lf 1892455) (lf 7305541231908302716936) (lf 1892455) (lf 1892455)) (node (lf 3441003) (lf 972868789043773462) (lf 3441003) (lf 3441003))) (node (node (lf 87046201075363972919820304) (lf 9371999917527620468764) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 114912455614601) (lf 9371999937318829768768) (lf 114912455614601) (lf 114912455614601)) (node (lf 958515) (lf 7453232278088559411208) (lf 958515) (lf 958515)) (node (lf 864785695783780396) (lf 891813892027105312) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 9731907717) (lf 1035930175722176523) (lf 122058139566174) (lf 9731907717)) (node (lf 11879686315) (lf 9371864822732938641460) (lf 11879686315) (lf 11879686315)) (node (lf 132505178579089) (lf 128649974693972) (lf 132505178579089) (lf 132505178579089)) (node (lf 3424537) (lf 6272613637970259607564) (lf 3424537) (lf 3424537))) (node (node (lf 11879587985) (lf 126452897726550) (lf 11879587985) (lf 11879587985)) (node (lf 136902151184565) (lf 125357748158536) (lf 136902151184565) (lf 136902151184565)) (node (lf 140202833862863) (lf 9372063002007264231514) (lf 140202833862863) (lf 140202833862863)) (node (lf 3162443) (lf 972868788909555732) (lf 3162443) (lf 3162443))) (node (node (lf 8043618172539877081226) (lf 125354795368476) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1613893) (lf 9150485882748046737466) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 7453151213295266594824) (lf 66528037642341) (lf 66528037642341)) (node (lf 3506553) (lf 972881983183503382) (lf 3506553) (lf 3506553))) (node (node (lf 3422904355) (lf 9150449846254446313516) (lf 3422904355) (lf 3422904355)) (node (lf 99740291233317385855918090) (lf 1053952271081701448) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 958565) (lf 972874285662470152) (lf 958565) (lf 958565)) (node (lf 900818890580885556) (lf 7674737335355692335136) (lf 900818890580885556) (lf 900818890580885556))))) (node (node (node (node (lf 77978150488493595035746308) (lf 12483354682) (lf 972881984257245222) (lf 77978150488493595035746308)) (node (lf 1876101) (lf 9150638997438796218412) (lf 1876101) (lf 1876101)) (node (lf 14027432139) (lf 8486529204579442917448) (lf 14027432139) (lf 14027432139)) (node (lf 16712122584) (lf 8191237149027105013768) (lf 16712122584) (lf 16712122584))) (node (node (lf 112711552966797) (lf 1053947875249963072) (lf 8191291226307494019142) (lf 112711552966797)) (node (lf 1564847) (lf 8634058110177997701172) (lf 1564847) (lf 1564847)) (node (lf 12544308434414017740820) (lf 1080992560946430036) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3309863) (lf 118759604977676) (lf 3309863) (lf 3309863))) (node (node (lf 5704491029) (lf 1035951068658057312) (lf 5704491029) (lf 5704491029)) (node (lf 1564735) (lf 16107044948) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 9372026979807314968678) (lf 123710025179297) (lf 123710025179297)) (node (lf 3359067) (lf 882786897804951572) (lf 3359067) (lf 3359067))) (node (node (lf 720662262378037388) (lf 8412634117704157593628) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 56630687883331) (lf 918839882871832640) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175161551) (lf 6125012661583527231496) (lf 16175161551) (lf 16175161551)) (node (lf 810733704162213916) (lf 6494001596149522546714) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 1089541) (lf 14630469643) (lf 118758665158698) (lf 1089541)) (node (lf 1515697) (lf 139650057355316) (lf 1515697) (lf 1515697)) (node (lf 14027448523) (lf 1117004865827668044) (lf 14027448523) (lf 14027448523)) (node (lf 3195139) (lf 5682263784414951669772) (lf 3195139) (lf 3195139))) (node (node (lf 1302667) (lf 1117002667811340360) (lf 1302667) (lf 1302667)) (node (lf 11879686289) (lf 8855491096656953032756) (lf 11879686289) (lf 11879686289)) (node (lf 50033349713947) (lf 1117015860944044118) (lf 50033349713947) (lf 50033349713947)) (node (lf 3375413) (lf 6493929535256949604372) (lf 3375413) (lf 3375413))) (node (node (lf 10134634630) (lf 1144040758518464614) (lf 10134634630) (lf 10134634630)) (node (lf 9371810785588751483038) (lf 136354072559706) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15772475619) (lf 104465953628222) (lf 15772475619) (lf 15772475619)) (node (lf 3391845) (lf 6125039690877872898070) (lf 3391845) (lf 3391845))) (node (node (lf 10671579287) (lf 8634085118581622439964) (lf 10671579287) (lf 10671579287)) (node (lf 40136939708425) (lf 8634058116775067467840) (lf 40136939708425) (lf 40136939708425)) (node (lf 1144046262452601006) (lf 7305631303900850290696) (lf 1144046262452601006) (lf 1144046262452601006)) (node (lf 1035913685262712860) (lf 8191102054232423186464) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 1105927) (lf 17046790270) (lf 118760410644548) (lf 1105927)) (node (lf 129205167055019) (lf 8633977045384704884788) (lf 129205167055019) (lf 129205167055019)) (node (lf 101553901283135817486237712) (lf 9150611993433217990732) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3260685) (lf 7453160222693544607756) (lf 3260685) (lf 3260685))) (node (node (lf 3288473609) (lf 125353654517844) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 119859653066816) (lf 12550824083) (lf 12550824083)) (node (lf 1843405) (lf 8855446081551400173658) (lf 1843405) (lf 1843405)) (node (lf 3440961) (lf 6125039689778361270292) (lf 3440961) (lf 3440961))) (node (node (lf 102815008792731) (lf 8486313007608072929308) (lf 102815008792731) (lf 102815008792731)) (node (lf 5033730115) (lf 131957099724906) (lf 5033730115) (lf 5033730115)) (node (lf 127008828350631) (lf 8190984947447971807240) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408241) (lf 7453250300183650320406) (lf 3408241) (lf 3408241))) (node (node (lf 123708011454621) (lf 7527082324569524437036) (lf 123708011454621) (lf 123708011454621)) (node (lf 119310502109321) (lf 8043699260418551283784) (lf 119310502109321) (lf 119310502109321)) (node (lf 811091) (lf 6494019600652427411464) (lf 811091) (lf 811091)) (node (lf 981879286095626284) (lf 999900283084193824) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 106507) (lf 1116994971498381370) (lf 972888582937722942) (lf 106507)) (node (lf 96768634470540) (lf 1026919677798547508) (lf 96768634470540) (lf 96768634470540)) (node (lf 132506252353681) (lf 1026940568519524436) (lf 132506252353681) (lf 132506252353681)) (node (lf 3244315) (lf 7231844329804901122060) (lf 3244315) (lf 3244315))) (node (node (lf 1204243) (lf 136348770959446) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 139651399532616) (lf 1531963) (lf 1531963)) (node (lf 1008928926708908190) (lf 9371981940512506298464) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293515) (lf 972870987932844052) (lf 3293515) (lf 3293515))) (node (node (lf 15944730714125) (lf 864776895999770652) (lf 15944730714125) (lf 15944730714125)) (node (lf 55531042086981) (lf 1026922976333430842) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196226605860044900) (lf 666607518621007880) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3375485) (lf 8191237156723686408214) (lf 3375485) (lf 3375485))) (node (node (lf 1859747) (lf 94563772039212) (lf 1859747) (lf 1859747)) (node (lf 129207314768067) (lf 1008916274136924232) (lf 129207314768067) (lf 129207314768067)) (node (lf 8523817079) (lf 891813890416492552) (lf 8523817079) (lf 8523817079)) (node (lf 98965106884660) (lf 936836690403262496) (lf 98965106884660) (lf 98965106884660))))) (node (node (node (node (lf 1335429) (lf 12886040640) (lf 118758396723238) (lf 1335429)) (node (lf 1026919682631024772) (lf 105565196386356) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 13758980237) (lf 8855473093253559795784) (lf 13758980237) (lf 13758980237)) (node (lf 16711876792) (lf 972886380290555912) (lf 16711876792) (lf 16711876792))) (node (node (lf 7527046286980976582794) (lf 109960491597896) (lf 999907975907491910) (lf 7527046286980976582794)) (node (lf 11215908654132681342992) (lf 8412724202890844700724) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641372183) (lf 1144046255204073556) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244331) (lf 8191210129628363997196) (lf 3244331) (lf 3244331))) (node (node (lf 99516339626131) (lf 1117015862219309152) (lf 99516339626131) (lf 99516339626131)) (node (lf 11732696719620923834398) (lf 15033172054) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15101206689) (lf 9372063014101892137072) (lf 15101206689) (lf 15101206689)) (node (lf 3490139) (lf 891794097059708948) (lf 3490139) (lf 3490139))) (node (node (lf 4228128799) (lf 1026906483659014172) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768159698950) (lf 9150503900445091135552) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 17114734799) (lf 7010456377123196321800) (lf 17114734799) (lf 17114734799)) (node (lf 837755301926486044) (lf 118759605092378) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1409392645) (lf 15033524320) (lf 972885283463266352) (lf 1409392645)) (node (lf 101166882275464) (lf 864790090139303988) (lf 101166882275464) (lf 101166882275464)) (node (lf 13893198023) (lf 1053954470104973388) (lf 13893198023) (lf 13893198023)) (node (lf 3449251) (lf 6493920523659648335884) (lf 3449251) (lf 3449251))) (node (node (lf 1433735) (lf 112159514853452) (lf 1433735) (lf 1433735)) (node (lf 132503030833297) (lf 109963645616186) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558295504352788506) (lf 1144039658134208598) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3506485) (lf 972859992816402452) (lf 3506485) (lf 3506485))) (node (node (lf 2214780937) (lf 1144046256076603504) (lf 2214780937) (lf 2214780937)) (node (lf 35738356162593) (lf 128657893703776) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 5460866824533992112136) (lf 1876069) (lf 1876069)) (node (lf 3539301) (lf 7305631311597431685142) (lf 3539301) (lf 3539301))) (node (node (lf 14966579351) (lf 8486529180390187106332) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874309) (lf 8412724209487914467392) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129454063665) (lf 8191075019440519381000) (lf 62129454063665) (lf 62129454063665)) (node (lf 1080949681804935196) (lf 7231889376796291186720) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 581639) (lf 102263910203450) (lf 999907981276201030) (lf 581639)) (node (lf 8633913990596238000266) (lf 918833285802065972) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 132505178595533) (lf 9371981929517390020684) (lf 132505178595533) (lf 132505178595533)) (node (lf 3211535) (lf 6272586616372495335436) (lf 3211535) (lf 3211535))) (node (node (lf 5436219409) (lf 131948912214027) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461703188) (lf 128655746220096) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1826911) (lf 9150612001129799385178) (lf 1826911) (lf 1826911)) (node (lf 3547567) (lf 7010483405318030360596) (lf 3547567) (lf 3547567))) (node (node (lf 102815008776339) (lf 9371756723147742019612) (lf 102815008776339) (lf 102815008776339)) (node (lf 14161584323) (lf 139654620758136) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 5903624711100845686792) (lf 135805189808295) (lf 135805189808295)) (node (lf 3391859) (lf 8191147084731138834454) (lf 3391859) (lf 3391859))) (node (node (lf 1008911880453079196) (lf 8264952087519248678956) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 972888033719779464) (lf 8855355999663247949896) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023651) (lf 7674611221371986198536) (lf 2023651) (lf 2023651)) (node (lf 1116987274648551468) (lf 7674701306558673305632) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 1155211) (lf 918839882200645639) (lf 7674737355146901635140) (lf 1155211)) (node (lf 4228259887) (lf 1116991671688134708) (lf 4228259887) (lf 4228259887)) (node (lf 8855446076609906966672) (lf 1117012562409111636) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3375389) (lf 8191075021639542636556) (lf 3375389) (lf 3375389))) (node (node (lf 10403094675) (lf 1008926172627337306) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629402) (lf 123158993305676) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1144036915530023070) (lf 9372063005305799114848) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3178833) (lf 882806691967041556) (lf 3178833) (lf 3178833))) (node (node (lf 1279039888305635348) (lf 8486367050803601473564) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907571876035) (lf 9150593969139103825978) (lf 125907571876035) (lf 125907571876035)) (node (lf 1925227) (lf 6272568599774962565128) (lf 1925227) (lf 1925227)) (node (lf 3473789) (lf 891795196571336726) (lf 3473789) (lf 3473789))) (node (node (lf 12013887651) (lf 1116987273641623596) (lf 12013887651) (lf 12013887651)) (node (lf 8634058123378647646346) (lf 1144024264971305032) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8523800663) (lf 999900281473581064) (lf 8523800663) (lf 8523800663)) (node (lf 981883680853491723) (lf 828759099599880230) (lf 981883680853491723) (lf 981883680853491723)))))))
set_option maxRecDepth 524288 in
private def p28902 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dcc33951ef80620e3a099c1b1026547b60d880c8a2fb0ee48be469d8d3a093212ec08304b9432602490c88cc70a442dd44b7896e42fa111c05d044502ae33180aaa2d301748b451eb81e647a621d80c88d1f1a3c04851e7856203228f2c2890675478e37186468cbf02ac378865ea2d345a405551e18502454a8efc0f323b5477637286f18eea1bc28edc083050e03221fec08507f9197602c80ab0cba1dcc323806d000e455215fc2bf0191476607781dc8803021420051d3834a01e48e951d7867e25d28eac43b09fd474e07d8668a38f471c20051d1807202428e7c0d7086218e28e6c42b00b20d641dd839aa397035c21a85510c71472637f8456a38f009c06446678cce02aa8e2c0ab0cba1dcc323806ca387140c86851c18c961c0a31cc3bd00b218e28dfc65d015546f6161834ea2ab4554111475f8ef61d7c2ee50e980a243a28ddc64b0d6146e619f82a6a36f140c22c5169a2d2089a366c7550d99458600b80ab22c218da351c7270d4546d607e91b0a3670a2c2dd51b180c606fc09a51af83e609da8d6c0fd23191bb636886ec8d1f1a3c05551ab8cbe02aa8b1c2f90156458c0a750d181561164868865ca353192c32a424985f209228d3c48b09c212ea8d2c07b049146762f6919ca3470c641a051a18e0e1b4432d519f8d461c9c32c517f80fe039413a917e8c1f183c3bcc6210ece1dec3bc46118bda122430846438c861c428cec5f70c1d466e3c487198ef61c623b4c76b0ed1199633280aaa3331c54398878e8e171dec38550ff859a0b7a34dc69b21fe0a7a8cbc2cd05bb17cc16e51958bfe139c314519383720cea854d0a90c4146461a9916781c6459a8c7c43d019118ee070863aa29f02c405b914ea31b018c0de81328d3b02ac8b0869ca3171d8c349464b8ec6192a334c05b015619a409846c38f0e1b0a8c4c0f10a42078a8c3c0c506751abe34e86af0545194e3ba8652a2a3454415150bf8bba188485f875ca30b1e143145183a15e1cd28c0d0f10a8945fe0268098a2ef1a448b5c7750d3945a68b586928dcf01748bb4697833605d4055808f0d1f19743b986508c7701fc02180988c6b1a3c34b86350c76191c37591688cc3198405546398156197433086350c72191c3739169a2d201b28bec0ab073619848bdc7630dcd45e634b87270dd545de0f48222a2eb06f48b9c063027145c61ac849f073d45be046829f0ca61abe3ba86aea2db021421b80c88cd319a48b5c7630cc11ad631d86b4a2d300241cd516780fe063c8a746798eaa19e28afd15f0d1d45963b9868e8ceb1dd433a46e38ee61b8a8b1c67522c31dd432f416b810205aa34ac0fd026519ae33587550d29457e3b98646a2bb18ec34b515b8a5245662c086458c8a1d2a8abc7890e9b1dec3a651558d2e02ac31d866482df02040b7515383d208820b7c10502dd454605586ad0ee619728a7c04b01311e36059833a8eb31e342e186418c821d628a6c5fd225f1e143134335810205ba199c33501860cca0fed12f0d8507ee0fd81fd0bd5452e8a08504a293180c8a3c2f30c31184624a87110c22190e321876ea28b072428351438bf215b430650c5829205fa31ec63d0ef2431235cc77b0d711df63be90c4a26f17c424384948a13188428491370ef11e163c286458c8a1dde3bb8620a283449c395513f8a0e17c4243872d2242125236dc72f0c861b6c1a1470d839a0d0a31fc70d0c7e44f63be8620a277141489cc70b226f1dec395513583960d0a899c48b097544c63c2912f8f0e1ada877c2df0d77188487786baa25b072c895c34322531b54893c63d0ef21882892c5ed0c211d863b085dca2471a04890c76b0e191c5e38b87870cfd447e0788352a23b1c2488dc7870e2d4466187831105aa096a88bc681222b1dac35d42b3858e0acc0645113805e00c429e511184020a4412d510f851e0962886c28d04b5120e28287690ed61cb223cc479016a120a885c5f1090e124a884c01d00620e22883c30f0626020c0f9828f04b54336193830e98bb135c0ef81dd03660d2a62dc36321993156042843f06c61002629cc5318aa158c2b78c5c98ab31942b28c5a98a7315c62a856918a5441671583b91c3d440e003800104fa088c15191018d1e43fe3b986aca1fb02c405a84f6a1f702d406281dc874f019c1d350f980c203a403950f78dd243d63aa866aa1e702ec06080348a9317bc2a490f18c421ce4877c76b0ef907de0fa81f70bd543b6033843f074d43ae30184f4a1d30ba409150e780ce185c30283aea1cb172414590e388920322870c43b21bf06d427b461d8c0a187286ec0e900c20f5c03950db85d204b2390c7730e41079607e812483bf079405881dea1b3129430f50d78c06186a86ac51921a710ec24050d18ee61bfa867c28b0b714336042843f07f113e621c8067078e0d6c1d444f589f2031427a50cb836a146421d84faa193018407683d500e5431e31083410ef21dec36a420b843a082c01a50a98efa18fc35d87790c7a1d9c85450c58bda1882861c3e7097243063108717217f1e1c3bb425d8522097285ec1f904b142ee3b387378ef61cda85cc267216f1884354875b0efd42d61f384be88e7118423980c8a167189c858c765215f1e1c3c250ad8bda17ec30850ab821a05a2854c6110baa0b72853c1f9051a08aa852c4e1091612e2306c5ed0c19) (q (ReplayFast.packedGroup 6 0x1a0c48c4183823a060a341c07900fa1344482928b11b519fe18b834286030c04493807d00f64a9c2c2c7770e8e16122e7c6870c410c0e2f98777059a1b0c181430186021ee42e7886e86030c04449807900fa4a54341867f0d0e1bec88d88c7120a12fc2e68620918f134c46392a110df16544954301925e01e403e830110de0c9c31984df0b2a24ac955890509a6130c26088c71a4e436c95052ab80f201f425e92a98e3e1b26953875c8b9f01e403e84d509b6236c48288c725164a8437d871c860324bc03c807d00f61b241808303062e173c31986370eee137c2ca86fb223612f449589052542134c46346c98d921884953c5f111b54a961668302a54707cc12d52a180fa01dc94b529f8bde1d72497c603125e17b494ec5f525371de48925299856a0d2a94bc453081d4a5603c807703960602949d1a70e364a463b49124a51f10ec23b80c8a51b14a42c3528b891212fa944c05d0dd645ec8ae8661001e088a943c07f01c60322942c35b07920e9a7d1c04f01353dc626b83fc9e6b3cd40d18f709e6b3cd479881ab1f453cd60d481a5035a3cd27b8c1a7034a3dc2941c359077a4a061cd91e300d949fe0da80f123d143de02d849f0ec243dc098527d807a035c1e1806ca4f709fc19f86650d260c6a93cc043013549de14585c7087a16d2265c4cb215549d605a80b3244a14dc2db527382160b3c0b352718322076a937c349242549b6318926ca47716e48fed23b0b6d14ee29d91fca4db1454935c43b09f949a601881010206499e1d792658aa615642f5516784ea459a126c2810499498e1b383650bd51a7603d82830d3a199c00a86ed0731458e03d828322c51a7603d828305f21a72930d15f0445109621281930135497e1b08388a4bb10e41d4469f879a0eb2126c1e905f2093434f918b23c1496e2ef8618a2f345e4112525987a201ca92bc42f0ddd495603181bd0191494e28c81e2a4a314c42a651ed80c647b2927c0c303b5493617c81a5029d492e19280c8a3d70a240e091eaa1c7070487152498b7216dc923c5370b2149162cb80c8a487088c00a839aa473112491c5241888a0eba871c29721c548fe22283aca47b14c42c85179a2f20e7291dc5370ac148e63189224a46f0b3417e5235887248b2919d19703fa0bf2918c40b011d48be21c83a6a45b0d6c1d3522b86b60e22914c0090731489e24f8130a3931bbc8e45225852e16e2911c11f040a00d2910d18b03d2088290fc6bb05b948169028098a43b0d6c1d7521b85ee053a90cc06d22be478290bc64b00d94856223835b0751484e0f1921189b2076a3c1c5510f061b9a907c55106aa0e6a906c439075d482e23885c8a41313640f1520788d21722357c27b0d5e092a902c4db0139480e14b8338a3a743c42a351d1805e041c175821ea39f0a5c19851cb81ce108c04e51bf82e218ea8dcc0f103b946de36e834286c30d841af85eaa2e3069c377516f8e5e14128aac0f108f5436e37e875c98bb0ec42574787844e1e0e8bc839a8d3709ec34d478180ee45ba347c0770d1d1dfe02e91548d2f033c34b477b80fa473a3bac27d239518d602f863486430174190424980f609223b9c42f236d1dae13f91b88ec70a148e94761886645c23adc4db18b91d5603b91d08ea3014486d406d80b201b22a3c5ef0a8d053e03c814e84430174110409180ee0242125c07b0495054603c815082ab01e40aa439b80be0e6a046c07701190fb603e83ec8733017c1cc439f80be0e7a1cec05f0739054e03c8152844b0174112422780ba089a098c05b02610fae03e83ea87df01f41f7408f80ee023a049c07701251d2e229840c85bf17cc16f42e18be60b8224cc5f10931125e2f88496892b17c424a424d80f609321f8c07d07e1184e2f68612892717c424945438bde150a2a2c5ef0a891d163b587608cdf1dac33747398ed61ce2352c77b0d491cc63b187448ddf1dcc8df46df8ee61bba36ec6df0db91b2636f86c88d831b7c36046ab8dbe1aaa343c6df0d0d19c636f86708e5f1cc4397471f8e621c7a38ac7310e291c4639887108dfb1cc437e46858e621a123a4c75b0ea11bee3ad86fa8e771d6c39d45dd8f0e17723a3c7870e951b4636887488e0f1b4438346e18da21b82393c7270e8d1a2e3aa868a802f1dd400b46218f0618823aec7810c4118de3bf86208bbb1d742ee40178c6e005a900c2f9034a0a0c18d51e180ba478287fc5f321fd44460419110a21b020c886510f8106443a86ac0f121a90fe604283f8814301fc050409d80fe02721fdc08507f50ffe04283fe8457019411542618106098212cc08304b1096e041825aa17b020c85e425f8106097a1d4c067075101ce0308072813701fc04d409980fe026204fc07f013d04d60318134a15702048554169810205a20b3c08102cd05b6040816c8757019c1d543ad80ce0eb28ffc6050c2d43b61b190eca1bb012486e50a780ca429a34dc69b04951a560318694a3fb14e401a51fb81fa04de03181368d531d6c354413380c604ca772cee502ea05cc7244ee59cf605dc772429f84fe036c19f829e8273018c0d88138a1c3146487051f98a4212028fbc1b50a2e07728fac5df0b2147ce28b81de875f019c1d751f1889213da8a9c517036a13f2367d0fb09f91a4e39386ce86430a140d282f922a60c8434987630d951be636886f88ce7) (ReplayFast.packedGroup 6 0xbcc0f14f5189b60492778c0bd015e01940318061004a00646ea8f51027a04fc8098ef11f6e04a417781e2a7a34b5c39453cf80ce417a9e6c62922df45bc3c753cb90764f260e6881a914b229441453c78d720b7a452c5f126d620ea43dc8a5039a21ea75ec13f02823af29e2c13f1fdd4f0e26d81dca7830c9c1a753bfa6b243fa7b2cf651bee04fc7e753bd80ce01949ddc52f0ac14ee608d9136a76f09f43bf46358c6a088a9dac455242f485c38153b380860384039519f818a02d40f1467b86ba0fe2002c2f904ca19ec0a780050026467a33dc67b0cf21a8c32b8249000e02329d8c4b502a9467e13d919ea75f068c07d8130a75b016c0d58664a7570dac2f553a980a60e3a9d3c10902694e969d085eaa747448436b53a1888616241b583faa73f17ec593539d8e921c729cdd39b022a046c4cf539b92aa045c53b53998ece1cdc2a141818e2e06029c1c08b27054e5e3018616a72b17e4306520d87be48341f143918e1e1c4c39d86c107214e4e1ba93918a52150a9c7c5d30baa4d729c6c1b325e94b8627292e10bae174c2c091570c494b8627292e121b54e2e297854ca7131bf439e52c78a9a01549634413811618dc37d8412a1b7139425c474ba1b61d2a9c3c52b0b014e161bf838500694e0e0c29123092d47be00e91eea6ef013c0505247810a020c92345c386960a642e14ed98be63b62962d2c50e7d4d36106882ca4c3498403651f5a0623a6c132903a905b20b440c4d29810a020c8fa4843822e44da41fc6030c3120e6302861890670d648b0482da6ee4d24042808110a2210c41f8d29107220b42f8875d0e2220cc9a6913709be044426784d50bd21e74175811d0fd14d362f8875d0e2201fc040848726d6071424a8111032e1e740b9934ca6ff17cc9b5d1410a0d34a6694936b0f3918fe31f9136a6d720fc41984e1105a12242f884db104e186404280830bbe164486188489a53052441f84b3017602dc04084f71066469c270871f1a521d72421d36b09b21e740a487c9010a01fc016801b0106020441684d7104e022c72f8243109248f4421838f26fd4e061bb8542a6ff0ddc732537d8e22124a9bdc3e721494de616185c8a6ef17b48938767224a17ec4195375a24a4cdc3b353739dba3b2c0ba8e40a6e317b494d536f8e761af2476d0ad11d94d9603f8083057a09da9a4c81905e6214417685ed0fd24d949a4536d8bda18829b5c4d110713b6635d91968a8b14a42a24ec781063b1c9b5817502ee3b629b5cec700fe020c71e81731cdd24ae2f6875d227a1c44495536987ce12e29b3c48909294d9608d882ca6c74d8c08b81150ff54d8e3cb811b0f514d86294824307ce161a9afc48902364d7624a935b85be4d663608712a6af01fc014801b010204a40cb535580fe020c13b53538c6e1cec2a14ec780fe020c0408e5f1f0e05e4763535190ae0c6440f533f80724a0e21892828c8b19142c14edf8c6e19042e24e639cc64cfc76f81771ce9398e7318f8ca69f122486084baa69b01fc0408f8b1cc205e4765534b84720d4a9a4c2cd21dd4d1e27284baa68b00a405b81348f171d143c5534389124b329a0c63f09253b362f6860e9cc73b340bc8e62a67f05cc0ba8e42a67b05dc73e533b89ca219a99cc04f01394cde2f991268403090c3bb86c305f907fe0ff82010bd54cd627093338e321cac283533180f609ec332532f81e611fa996c0d101b63512995c0e504e20272994c1b90612059a993c5fd0c4d4c96077932383660322990c0ef263f06d4064531da0ae0f04832531b8a4212a298cc44707594c5e143826f262b07cc12c5313808e01ca988c5730ade307a987c5690ada159460d530d891212ea985c5290a8d4c2697a80c901020c4a983c407080a3912982c29d218d4c0e8cd84baa60303c40718e4aa5ff12d41f5519f84ca467a97ec0510251467e046919f23494bee2ae822aa5f319e432b808ea5ef068c07d814ea383470422b51a9a352023297ac083051e0322979c10b0669005e00b8648a5e3099415152ef80aa00d2976c1b725d7041409a52d1887e4b42974c1b906120a3c19852e78612443a972c58325c70c5c120830ca5c31c7c3c7871d0e9216042e88624a5bf039404e52dda22a1b5a96dc19106994b6638492d7a15e189296ac5270a89236e24388da926b139c8ca89198a0e2416397878e91b7465424a91210f151b2615a83528d070504705412d85e6187a093c12d003a049a15fc6c90e3e1a0c34282be8f730e0c2a642bf857e1ee403c80770392060215fc2bf09b2246215fc8db0be201f403c82bf126a135448290c125554b4e1478338a5a30d8c1d452cf8be24b3631f8494a59718fc24c439185be17642a34387870e00841c852c981ce0272963c35d07114b1636082dca58717c486052c18e3a1bec20852bfa1b6104231ec63d0ece4a5295ec2cf06254aee38587370a864ae62eb8492a56f121c3858492a56b18dc3a48586a56717942a6805506be0e22362c6c5222a43fa954d2a909294ac60eb834ca55f1cac28252ad85960b7a955c4e509794aa6388876f22494a9e03c807d25161224950c71b2242125294ac5f72249349e1618352925f1d9c892492b8ed212542e99124924f073428648c78ba2150a180c5350a6600d215fd2a906010ab615682be91271684064486f853a09a2180c3010d07))) (q (q (ReplayFast.packedGroup 6 0x11ea78cc52127f923a678c81ed11d204f403380631ef93c661d881ed11d23dec7bf813d00ce018c78c508f853a0d127bfc0c1017a02bc2908de79bce07727a8cf5107820f0c84c4f7b83da423c08893f711d13c667bd83c51efd1ec678c87b0a11f23a40a081eca0ff04ec6c44f198a064fb26fac179019e023a6f3c4db08f523a603080671c3e018403388e903da018c6c4813b0a3a36da474c06100ce07b46fb806100ce018c6c483b1017a02bc70f84af02764f4c6db41ed87620304057806700c207b46fa8f1911d241fc23d8de7280235b26f3c3b1018202bc240806500c6018421a93c51ad6372c6c38e19211e06ac24f8db527b2171c6f353d98aa209f406d9289073e004400a93b6a78b0ec406080af08f601841da94011aed245e0338061122d41fe6fa8f1900ce0184962907f1c1d4b1684f8e19076638b283fce1d077e388a48bc9171bed23a678c8df520fe23a27b9c27d1ee541fe01280190a361364092907ea503018c0308d870766363284fc3b9280d41fe03093d91ae13dce1408dd69e5b361c1da8d929e3323a47b9851b1ee60ec479683c31e32019ca028f1e9ee73cb41e183c11e32019c84c4f2d9e3237d40338f2d1ea33d4483f4f2d80ce37d478c8f0f07620304057940300ce37d478c88e900c63dcc29093f89e330ef41dd83b71bea42344748f2d0a420ef41db8df51e3204fc7f64f2d877a0edc6fa80631e2e3cb484dc13f1ef13cb68478fec9e33018c7bc4df5a502500478c8df51e5a0ef42108f289e5b01842108d709e3337d403083bb077235da6fac06700c2426c6fa8f191e5a35b26fac3b11be9426e474851b0762425e06080af27f9422e3898f1b8d820b82474c3b1004e009400c88e909ae13641c481251e353f9e321849291d323a41d880c1015e11ec2108fe71e37019c0308d731e360edc78a4fe787625014474c0671fce422c8478f7711d24b1484a508f817a02bc0c881dca117009400c84d902493f9e0338fe7210b3c6c1dd8f269fcf01846b94f7780ce01847f58f769c270edc1de909091d3019c0308e1e83db0ec447481ed1c263f9c1dd83b71c5e423c2889088a10707a43bf4feb877a0eec8504fe783da384c0338f1d11d207b42888fe68dcf0a04373489992760a7444c4fe780ce426a709c1ed1c26019c0308f77a20a38c2717c0270032135c1c44e1391d207b42888e2e98bb387c70a83b51c6124761988e0483db23a40f683b100ce01840138019123a384c28a8e211c660ed462e8e169c2724740f680611eee384c719850f11d1384e1d88061004e00641dc83b518ba384a7bbc91d03da0ec40338061004e006470e8f77077e31747074f77923a01840338e22923b23a448e83b707860f040338f770a2a427a7bbc06700c6425c7bd8517278924760f6891d11d13d461e290849beb009c00c8c5da8020e2248ec3b1004e009400c891d1ea20e2248ec06700c624741dd90831ee6145c9fc491d923a422c7ba8517027e3f9a48ec5150a423ddc09f8fea91d34fc447449179c020ed46fa48e998ba4fbc48e83bb077a23a49f98916923b4fbc452891d00c24fec48b856d1c614fee1d880c1017a02bc03380611c5e13f4718859b09024412474c39511d13e4684083c3213931769fd844b114a019c0308c5d1f214fee9f788a50762129c1d888a5123a019c84e93fb0ada245a940c3b1004e00641c44f919c3e3c7684a83c5213907b6033806103da35b478e8f191e5b0f1478f4f1d83da4fbc0338f1d0762030405e80af1e3e3c6c28a88a5123a12042b68f91122d07b61d880c1015e07b41dd83b7077a3cac7948f171e5a14549fe41ed80c235d41d881ed114a50220f6c061250235ca0f5c1ed03d61772940c515250235c29f7c3b100c214049f788a527fe50262538d72a7ff14049ff5407876a384a9ffd3ef07624ffca02c0c1015e500e23d9401804a00647a853ffa7da01849f88e2a8d2f01e434b53f38762030405790a121464fcc24053fb818202f40578067213642547c88480a7df4fb41d880c1015e019c9ff93fb07864fbc84093fd21294ffe1d888a5076e0ef49ff84af21214ffe1de93ed0762229406080af096242849fec42108f54fce06080bd1f23166c27e4e679cce3e440bb8e789ccf05e40b98e66a7db4fcc1e293ed27f70ec44528067095e42729fcc13f1fc94fde03380631e7e04f477153f58bee18929f9c06727da018470f93f187624fbe45284a6a7db229403083b90776317471853eb8bee4a6a309c7790c254fa61ac83eaa7cf4f9c6af8d3f02ea35729f3d3e71a8a05dc6ca53e782f205cc6a153e58276141a9e5c06700c237dc1dc8e00a503019c0308d77077235b2778c015000e4a02452c8a51de24f2a9f1c06700c601846c983b91b114f7e03380611b820ee46db53dd8a4e150a9ecc06727b20eec1e08f0ea7b3019c0308d6d076635aa9e7c06300c24f62778c2f30c3218149ee93cf1de24f7c42253e182361262962c06700c60eec7be813f1fe146ee96292d49f6b46ec1514f4f80ca018c0308dd31e9e04fc7da53dd818202f49ee4e2f80c238ba9efc55120dd4f7630184fca7b319ac9ec8d6700c601849edc13b1b054f66031866b00c236c2335c66b027e050475c466b9dba04f479d4131844619ac09847b789b61eda9ebcd8d027635c27b3c13d1ecd4f5609f8fd6a7a7) (ReplayFast.packedGroup 6 0x22ce0f688b2902317b42f988109397136c4e5545d83720cdaa2dc719255d5166017833488d711ac0645405804e5012a2bc5fb197d51260a3928aa88700c40108128a80b030420052378be650124e5c4d3139650ea0fec1fd246d50f6388873ca877110c148943aa7974f2c2e585cd0b0e4e7425f53cb8eee4ad488d93ca992f0dac64b543b84c200cc200543794e6510c53d542985965152898c569272933168988626939750dc2698cc51395509e1c1938aa84b0dbc2a6542389ca3e0438f878f27e91dc624491250ece1dc438587190dba12549458173068550860db810502d14fce35c870b27e550562ed8494a74703c42404cdd89c24daa662c4431de210042978c9786ba15324e5d43b286e134c12083e52746272ca1394190b09272e4e58c970be650a46629415287a3372a0ac5f30ade504ca114cdd99ba342c2449421284933162f99448992f506455d8ab9282a2aaa4e5cab7192e33944e58d1b0912508466254499a3a339c2448777223612e42748cc6a83f17cca0f5429993650a464c5443a8922a02a1cc56f0c25501612083e50b094e8ea0284430c5e10041b4836b287144d69d191250ece1dc438c86dd226a510aa2ac147061d514e08e89c4a8a3173c0c2544f8a4e158c9a9543b888650eaa26d0c11f01466e8cd944b8bfa1892a24d2e114e950ee269943b286e4fb2a23c4a90c3d272e4e5811d192d511688a82e0a88726bc85289aaa88313942738c68a877110c200836906d650ea7c0c48921b5128624984a10766141278ecf1d1f014476244911d251550fe8458496a23b44742494cb389d232caa11cce90912508aa1ec11d138150ee30194398bd60c143195437857250caa17c487285d4c7698e8dfca86b446c39447178e2e060aa19c4170b9150c606181e296f70c645bd5423939e0474a11542f823a5082a16c5f10c7d50ae08e892a88db11b42e45429a82a322aa13c5f30b0950962f98cc7197a5054662542399923474a10c5fb25514e8e5e689cd198e072c08e8343274644daa0fc11d0c424ad4360941d8bb20b7aa0dd11505bd1d163a2874ea83317b42f88a7ea82f06bc06454158ade504e893919d8ece46723f7c1ed0fdd504635d82e0a81f1d9c306540d823a502e8458498a81307b444e54078be64fba948c5fb2521501631986071de1500e3018632a80303fc09553ff890e4d029fec4a90c2d4fee15c85c8a7f329dc53d93f78bde4fba9f9c49527e3176c16f53ef8a524ad29f6c2910b6d4f8e2fd929aa76b072c7be51bb8ac646ea934c0d92769001613f8004a447084c9115163834a458a8e8c0fd23a11e0606887808d3701ec34d47b18aca1ec287bc1ab21ed427e22392689fd7112c7f54f91877a427a709ce131f214ec60d393b0a6231594988523181a648c2992c2892649092614182488ee703743b9476b81b61daa3b0c05f0ec13dd62158f74922f06ec48b4df5807e37d2996c0d726594b562b192d4a5f70a5497d442581c610923aac0cd0ea94446167830c899706ec26550bd8b164442146c28d21794f7e85b826aa7b3013410f53d38522096a9e5c5d7097d4a9603c807b25494f1622493998522032299ec52b25694cc62229284a61f178c18646438c8642b2962c377257d4a063029146a4f3179c2b0514181ae18d2886c2cf061d4416073809e9de3110c148858d0b6918d67788634a1a311240e0863109f542c61bb930a88270ddc2094e2f9c5e4cf47ca4d038ae215ac2ba8d029fd70eec7a84f1d9e3a44127f3c31304de441a7c0ce311e3b3fac78e4f7f8ac615c42b78c209ef730749878c169ef3038493c4f7586ae10141f54f2d86260cea6c1c1f92219245e22084cd09f516ce0f8822a8b6316c406385b291d33be411c8d668f6f09fc06f85bf21a11ec62fc8527273218320f6c06311d21edc0f687b1077a3e0a3d8c06300c2363a0f6c06300c21edc47483b103da1ec46bd8f7f1fcd1ec61d883bd00c6360c7bf8f4483db3dd43db88e903da0edc1dd83bd0f62018c48b84211ef1245e0318f808f630ec41de83bb00c60304057847b1f0107b67ba87b711d20ec406080af004e00640f6847b0712245a0f6c1ed0f6e018c0308f7b1a8205e47ba88e909b61ec46c684211e593dee03087b700c623a47f3806100c60ec47bd8f2c9eeb146c03180610f6e3dd47f3d3e31b193dd647487b71b07018c1dd83bd1f01245e0319281076e0eec7ba47b783da04f43db8d8303da23a409d83b100c24b142258f7f22820ed46da48d98912124a3dbcfe70762360c48b88e903da42c409e802700320e341c487b7277a185425647b780ca01848a087b70aa237447bf8daa8f6f236408b87b6a28301847168f7f1b81379e6f3876ea16304ec0f650978c4a42c48924fe783da04ec47483bb0762009c00c8389017a02bc26b84db03ba4f7a7bed1410a193dde26681689ecf469435193309ec712247f34e6b892217aa717c17902e639aa6c1c1ed027a360a6f3c72f0a19360e03088e903da0ec409d8dbd1b0638541d98e2b0a3e030405e80af1bcd360e47483b11eee38bc84b491783da018448b8d831e3304f46fe4d83922e018c7b4491783da04449e7806111d20ec403189171b060edc1dd8f631e323d9a48bc1ed027a245c03081ed027a04449e783b11efa3c6606080af1e313df69e58dfa9ef7030405784231c5e)) (q (ReplayFast.packedGroup 6 0xd741ff4d078eee17f427392d69847308c2b785751831308e6838573184551d6a3a929aa91f17ec9ba548d830e05a22e7c5f30b9d161621b8584a8cf1394a3350ef8be643baa45c04b01ca0262a26c4e909ca32daa0dc313061e0a3c12d533d8bda4cf2a02c5e3061d4f7e2fc85fb19854cf69ba913d0baa506a20fc5f70bf2317a129c41f162a094ca42933d083e4f7a99ec41f14ee17bca45515794e62a0453a8a7909ca1dc289ac339061943c68528c709f03051c7b8c31706212f262458c70935f42945384771a70e455ca25441f935e094ca028085083e500c2cf832d065e0ff487880c8883f523426b89af1f023dc42cd85f1083e2f3499e8bc8883f3e045ac8253135e3dc47c0948d083e28c426d859b07ca110c20080330b42096c9878317289a44d466a8771136d51362fc85fb19813dc6129948f1ee14e469be9390a8670dd49c9937da6fa1cf291bc48922b7121c6564f819f02094ca424f81935e166c1f28f80a1e30b14a194f818be2456c2f887770e8e16042958b469ee30c9c98784430b4248dc2004cf3a1e24e424d7c2531ee2094c6798f8107ca524ca4885f1136e51344d75493939e524626d948697bb0ddc1ba8bdca80f046c24a4cf399e6094ca43841718aa1724a0384430b761004302836b0c3208cc2b04cf399e6135ca46548980aa0e32679c253290a33caa31c14704820c4aa2bc371284712249a04cb189d232c2679c25307ca515ca1185f128c6456c6795423a92217c4a11944d1549508e24485f10bee508c54f8529256a1ddc85f824122360b2ca4454918be24fac54d545787ca28dc5af85f122b6515c9ba538f82364e3aa0ec4e1197d3e0612994852922507412985f11f020474a0852378066096a7c0c5f107ca2a5c55d923709ae1ddc550911b1f013dc62218f70a923094ca47c41f290d520e0a38310a83b520c08e85f107ca44f43bb91150e8e50742c04cf38be233cca268cdea91b094ca435483a90617c4a45c3e522b55226a248312a90f110c1fe54838be2094c1f287772236520ca42cc9708861002a41ca93155e122425c84e9150d4a36120928ca9034d6c24c47278e4e1baa4acc9590e7951fe273862484a7134c1295453846e1722a17c5d90b01172e2e48299068a1b543a691270b9616029d5c44b275550ae161834aa6df4dbc170541f8e621982a03c28b0b9146ce8d985c88e2b07347be44a18e5e1c5438885ff090e139c25053f98bce441a9a0c5f126814e262f893890eb94fde1619206a7570d1414c85c8a7131c449dc537f8e2619c40a251e785220c3261ac2c523cd27f620893890a8d265e30186ab894a185a129c4d5132e259c1298997275627f461a808b14f60f942f986210eba1aac37e826d26fe103a9d5d3a5132e4eaa9f8c04d01414eae1f293ab27bf17cc1f2915b16214eae53b89f38bde456a4cbc4d513e6265c4cc9395274a27029cac3770be24ae63ae913d0e221ce495c8546932f4e944cb533d8bf24a6a4cbc4d513e617c44cb8a1112dd265e1f2915b132d4ab62f19146942317c489e8739216127ce9d28253255a4cf408e85f107ca27cc582808b14221d743889137197928462f892c494070da49d549f38be227cc50883770eba1c4424b848714054cf61f293a5246d4ab69ca933d023a17c431086c1098e4ab41895395a72a4e9664b8aa8a72b0f942f8915b14594dfe14c87b0a67b094c22183fb00664f4a95fc08b27bd48de2f889e1155629a41bb808b257d4676026809a99e31cf439f86c119e1318e2b2939484a7134c26a825318c533c616f87110bb6125a631c2b9189b09dc2e4820f01ce026a4acc7110931131695d919c84a7134c262825308860fec013803106d625649634aa988860fea4acc085270a15341b5821b0069161664b83fa898b13145548585162a17cc12083e527dd131655484c50b0a17cc15e824109a60f94a03895916092ac62e7817e95532d2491b85849397178c8664585898a090426983e50b0926ae21b83fa8b0b0af49fc85f10b0a4fdc534895986ee1d7437e840d0f63112c2e445858be2161455544c58482134c26a83e512b213142cd89cb15524fdc58a93f713560ddc5ac859b27ee4e3c3d894529553166c4e58aa9285e322a554c5f3267a2d1a4e5d3f9139617c455493f714d22ac41bb87b0898b180ca018305098a4e92554caab267a2aa261fd3f1092d26ae630942b133125664ac824107ca26ac61f93f7162930fe2f98585191526ae4ac84d309aa0f9426885f3048233c49fb89ab023a30fc31f8bae935726aca408998987f4fdc08e8c3f06ee126438786fb081a112c9fd4c3f987e31349bf8c6299e3507c5e28cbd1a1633c44e0937f8396139c9bf541f8482507c4b7513f89ce44faa17cd09197a50bc4e0538f8be64e3c94d4959848213541f293f909a22562a3ec377221525662f8947f154225645248abb28fa2a22a3fc5f127de51fc5235481890e0ddc9a0547fa7de255454f8a87155e51f60e5947b89ce4daaa3cc363087e0fea4e5caad27ee2ae220fc9cb083d46de8db8790883f107ca3c530fa61e18caa3cc2b904ed51de29491808e2f1c5c94554758bf63322a39c4e9097151c60e58cdca8df1ce4985546d83923df2a35c1c912f951a60628338a8cf139c65254658ade15c461254638bee4dd2a30c5ed0bde2ab2a2fc1ed116d) (ReplayFast.packedGroup 6 0x22741f384e50ee22fb43028a56953b27e42e682cf220e051c52d85f1184e299e3bb911b29dd296e4fc8a550b9a0b3c52d8ba518f62f9c64081cd08a2143439587290e9a42bca4f950d18f1296e52a8a5b0be230345c781cd26d6139c5fa4a5b8be227e452a85cd06e211445288715176d295e95985eb0a66082a528c5f1059e53943bb93410e8e1214243821d03da14d42f58605194e4b9465745cd8b9a294453a94571521173652d840314ae29ec5268a8107ce53f422885cd21b5295e9578ce514ad296e54e8a73149e17c43ae84a1150529564fc84db19d229545288a6314ea2a441b88aa107ce44740a3950694ab29545378a6109ca2974a838c33028e299c8cd934694ab442c52a92af14f60f9c619915694ab296c52b84e507ce1dc46198a54a2172a745398a4f06e2114454194d72276442a674c2ef288d33961f385f109123dc4a7a8a5a93f313544fc4b05803e00bc09449f985b6534c4fc9149160932a61b88451166344ec46c4b05960a0b6ca6989f92a122cc4a8385f30eee446c0a38ca928b631ea654c1470be61ddc88d8ca9234e4d1c6644ca98be6449c3958ce9255a339465484532921309e3bb911b268e515c6134b31960a0b6ca6989f92a1217cc3bb913d215e446c3a391212a0e136c0a38b3128fe0f9c955950ea8ff320463484e7228e512c3028c789663051ca7793b9166232baa0ac5ff28fd4ab60c48c4785e6349a598d1470bc61814a4f8ca6960b0b6ca6989f92a12452426d8b0509b6541c040814702b22cc49c58c330c0a01541bf93bd294e00d2619c6052716542c30c4b318be61ddc3a38b3118964ab46234b318be61d7438f91270f1230cc58449f989aa542459894bf2a3e17cc89e9121224e1b544fc811b282a43baa81c317280527e61a28c7d053a27e2a5fd5190be644f489094fb16292cc6a8b94d316625424a8181572a32167c27b9403062e52fca8fcba52a3b4e245d554bf8be652faa8dc4a9272d5466a8181470be61ddc3a3875d0e3e44f489084db234e42d4a7d8c2ca16b0f9c85a85d70b01545ea8b8c7b271232a2a8bd5090be644f43ae950322421c7c0a391a72a2b53ec6374b3189aa2cc2a64c3712681531e9c2854c98673dc4272934707ce512c6194b31a9a6136c5988605277a4e2c30c80552a160dfca6494a7298d542e02a852f07120d6c11785609663136ca8595090be61d74a81871f028e2cc459c950fa34e310ca778c72966317cc3ae871f224e1e24a878b31163a544e273944aaa23178c30c550f9ee24d1c1f38af8aa17542ca84550d8c0a4ff2a85c5f30eba540c38f81472a1633a48d38cc8aa172c549a38b32a5a70c4c969830eaa13136c2f984d52a06051c59f8b0f295e12245965507a55a441aa82c033294d540e2f991070596487aa80d3891945536e05a84fca96b0c9ca5a54d389aa2ae246dcd1f11b6332a878c44107f52ae6878941915722a6c9f18a82957343c4a698a7f09b629b4552941909122ae4a6d90c2a9a7136c878941929a628c44d78a2329ff0f9ca7f871b0e3a44843a488d906de15342928580a9ff4a2c0a393f906de508a4d7ca5d07ce1d7438f89aea84b179ca12942295771d7438f8abaa9fb2974a548a80a9a74f8c5424803900620143ae871f29a6051ca7554fb82364d9aa75d10727f20b5416b9384a1e3136ca798b3721e253ac2f98489297553ae2f9913d222a1d7438f94fb29d543c62f9875d0e3e321464c8c3707ce43c2623d2e5188d53ee0a39499220d53e626f8632a5cb453429592e4a9c317cc3ae871f214a2c2aa2dd1a718dd0d160e68344a55f12241b8845129ea23641f3870b29c24aba86dc4e528b6436aa7bc48907ce53d61b884510926103437d870ea9e717cc85454f1877e1412241c48322492aee55d8147220d2aee9a3928b14de0f9c55d54eb989e53ac66c90b519f153be24490b4a9db007c0198388a68f12249a345358a6a14cca6354eb99b2122464254e9890e4d02a53c02f0922529aa73d4c506195396040802b28354f7e2fb93dea9c714cc2a654e19576139454b54938c0652c422484f7016e524aa6fd1a709c2516aa6ec5fb144d50d628294350979536e2708a8c8453158411485b6a9b3535c54e84e1151d535e27384e515054dee2708a5e94d72a2c5358a9926f62adaa6ac34d046e0d3aa69ca9114c642d455054d188fe0f72309c5ed0c25533e187831101065312a66c08101060c42a65c44921bd532605680b703c64d5aa63d4c5006a0564a0d54c585aa0b5c01a54b58622020ca5a49cb939652c2a61c3270699226644c87dea9831ddc88d91a7097e2e5c1f38baea97f449c36a870ca97b0c5c31954bb966e2ca45838b592973138486154b787ce5282a49c1bb292552d6193911905220c42a59c5fb163d42f618690bd0bd552c61938632a95f2cb457f94ad8eee446c85a54ab86ba0feaa54c3e71ee1529e16a85350bd54b861f392e0a94b1ddc88d90a507ce2c22a51c22f0c315286270945b2149527e29592e5264d1e163c28624a907174c18b858309760904a41549d89ce45bc9fa549b83aa0d3aa4cc2cb05b94fe69fc854ca92f1584a4ac447074d524e06181c122313dc63bb911b0c6e1d2427292ab21b6051c2eb85d30b0e46141208f70a8e7122ca3946d98d521b641a0549189ce1412894d129068945162739144a5af)))) (q (q (q (ReplayFast.packedGroup 6 0x180c26a85ef08d6278416582cf243e28aa3b8c085238d11ae1a0877114d613542358b4f145a31bc2f994670f091dc63b88a5b152a135448c85ef227a44845999515224e1e242728a49062e1ddc88d91a7179e051c0419119050e0d3c0e2936a923317bc2948abb09b62464a548f71096e2bea48cc5ef0c6e1cec48c8c69216230ea48cc5ff09ce246255dc5ef0c6e1cec8938789195e2aec655928125aa329a55dc4e7190d2a5623584d509b62ce45ad85ef294a2caa52dc77108d62aec52d84d529b2136c51885ef224e1e24580944b25022a52580c5ef0a5252a47b884b714bd2aee2358a5b146d2aae39c872c94d71dc42358341059e0bbc2e682eb028e05740c3834d062e2cbc5a7946718de18a43c48719261a469c636491985e6311c16181c506960c5c48c862894b72aec3b84a49a32a2c923b8c4d50682136c524846b165e1dc452d8b0114d617cc9708aaa94d752a45a44a5b98b2342c65f8aaf091613842f990c28ee30d0423584d509b6292427a8a6b165e0b3c5cb94671602296c5a483e70ee234ec1ff836906d617ac3028b4694b70d0423584d509b6292427a8a6b165e296c5cbcc591a1632fc1f38adf89c2073469a4a6b978a2f1c5cd8bb507ce519ca5494871a75292626d846b09aa2b7c5cc85ef149229aca548b250bde449c3c484e5190129ae2f7877722362d6c1f390a5165529265248a6b09ca17bc52b44b78eee446c89387890bfe46548d38bb7096d29ae2f78c26949317bc5358b970bde52a489386210eee29245d787890d82446c8ca91a7062e051ca4c830e972f13942f78b9d172e14a42ff848b230a530485f8bb7862e50a25ccc4db08d613545cc8b390bde33a25ccc5ef17322edc31b873b21622e9256fc4db08d62b7c69685ef14b631ca69ad333214931ce2f78c270bde073466e8cc9142231ca696cadf0bde11ac26a8b3919d3295c672c4e716392b7e56f8ce509b60b3c5688a6715a5339626a8ad6979f469c7c0919494d72e845d98bbd14d62f3a66ac4531ef932be2f791270eee1e2488d874709ca14a431594830c49329608d94108c370bc430d4c87963a32062ff862498f717fc9e8850698f313942738caa98df17fc5904c458bde449a61ec5290b052a4e1ba88d88e67449c9b586d5152519c6338873297571c3458ad2dd05bd2ade224940294c343048d3446b89b6298222ec45d08d52a8e9ce8580892300cc2484aa1a24e1b540e6936b1527137c33f9402881b0f9c2064a6787ce0ddc46c911d0e1e051c3a4928d0625298653094b502ba524a530ca6114ce13545864a6194ce29a41a084d50be229843ae8afd0e222a4c9c48ca495270ddc9f04a6195262a0c5308a9786ee53a2533ca690682299c58a8af907ce538453b8a710bde29ae24594b894cf17c45358a67152e508c3ae83770e224ee465e4a9794f62aaa533ca6b091217c4259860314ce051c4f082cb26be508c1bb94b9150d29ee1bb942294d712242f88a6b0eba1c4424a81cd02364dec9b54a6b972e4e2451e4a6985e220fa533c5f114cd2786a0d8313005e2782520c5c904720f724fcd263075d2786019849103fd277e2f7947693bb446c3a390b493b70ddc9c849d78c321fdc30b49af82364d6a3fbc54d07a6514a1a0c4d506811fce2f086188b9b0b3c88345cba16644921a0c4db068114d62438baa894317ec949434189420854a699493042a27e41a08aa11522298ca7f8a74868308544fc834114d229ec54b8a49284617342028c3886830854a6984a106824e5ca4289f90a6a29cc3fb8a3f0ff629741f389af039a34b42e580f103124624a758715818a11ea29ac5f10a6a290c89386d50e2a07349d54535a9fe1fd43f9942306de153410b85348b9b17c4a11877706de446ca2493f8868b0c9c9e99110868312844fc821529a60d145508a9114c629d455184890be2524c4ef8a45053a0d021a2d493068a29a44f08a7b156e292422985f10b990d16a43834514e628fc4ec8a5d14fa0a741f38453135e34e469a932f01e6031c16443458be20d1453089dd153230f452143458be229ac4ed8a3d068a275a4edc5f107ce114c52085cd2942276a520d4a1148129ae2f88777223629aa61ec4530b990d1614e91270daa0d121a0d12721861b5426f9503068130e62f8871494ab0bbc41f4803818a11fa250c4a113f2085451444a189b6295425089f9042a29d42f8848910052aee16782ef05d6062c8834a5589b627e410a8a55284a17c455d4ab988820ff2250c4a1042a2ae25f9c43707f92e562f69412953b17c4860934694ab29745398a7b07ce50da250c4db0941173614e8ede894317344fc84a114c630c46288c45059e17c42449107187a1ddc0a384e9223612ea250c5cd14aa128461c8c2f172a139427a84a9039a34f49b544a18b9a17c454e8c4b17ae1d742508c3a953b17344fc8a2314aa173454e85f1059e441c27a84a9028e2fcc5d08c27988630462708a5697e713949a390a30e361c64890872b29e2236254ec5f117162f8c52dc4e514af449c3958a51839a141a2e6c9f90b9a13d42548a5714a231ac6418c8718ea13a42458d3d2185294652d8c0119aa0dc45284a5b8be21224a648c11182a2fdc27490c294af27e42e682cf220e05640a394e514b62a7452b845117e6537c1f38c6e97e750d4a6f944118e5295e2018bef17e6) (ReplayFast.packedGroup 6 0x1aec9c590b118b2136426a81fc8ecb02dc27e41fd93ea1d949ef81fc8ab7156c2f54b7f8912125a35dc4d90d7527d67b18b7f215228da3b2c9f526e207f235dd0b1216613548848217071200cc64b82d91796497c2fa89f522120e2401982d924be17d41b78f630eca4a5435d8c7493eb4dc44fa50b385862d8c05980b103aa0cec1a750b189b20d0429882170a9a4b1c2c890b1009e4cac2e450b189b20d0429892c70b2e153410b84d9068216441c48027221212c46d890b116c6172405880f101da04d459f50b1846e0b1411c91db02ae065c0d88f199ed23c647834db180a604a269ac4490b7533160d98196988f00d40ac94ce843b087469a4aa5863233148cb4a3d8cd636c49ed8d6684030204041831283fb3d8c51e8c4703fa2a9418c8200a14b516412c5097a05e40e41328e96975302145d44f8183820c3a7bec28704b13d9ea1885ba96ff2dfc7b3471581621c527b8ca0d16c5311e6238b789edf01542a64f679942363ea118cee9a2701049184ca9859e0baa62cc531258e2f2a615c1b906692ea61ae803493eb32844fa8cfe967f2cfc7748d73027e3afa5bfcba918cd2cfe59f8d8f02823d0a59fc13b027a36f2505cfe91c2a050478a49f59a3a30ac63394f719dd08064fa84e518b246142ea85fd0402344a504c28f04c127d64fa8a0913fe282c65446bb8d763d9a552cc85189e2a946098cd916fe0dc459f919686d30da41fc4f67a32e2b32656d44d195a139c66c41fd953628245be81fd19cd32a665489f0978b17a42f38bc4957702c455d4f638be65062623d237188e4d0276fc2970b7534f67fc8e31027e3e0a68acd15143534ee18c8342979714c42c881f319f12e865d08bca9a7329ac8ad8c7e96c72d8c2e44c6f98de3c320fec24303f934d61058caf1a6931a66348ae29a6b047c1754d2d86322afa084c1090bd5345668e82431711342e1dc83c51bed33e62c88ce98b32096266ec11f006932be16882d3006932ae2f68a0fa7be4a6a027c04f2395283605980b50b75282e50684e51411281e5078a0b09c2281a5b1c43d08f52b1621d847a8b9717dc2e54a3b818616ea3b2c7670eca1ae438590af158a28ec569919711b22d8a643c5f7212d320e14a822a8927174c2494c81839a11442864c6ba88231aa562c627158a189263aca6d154a29fc54d8a5918ea32a251eca3d1781311e6238b78958b0c6456384e51589311e5b8837116dd2ea6615837119412e865c98ba106e22ea2561c319158528f66238a3c97972f445e58b9317522ef47b1914296e70c645b94c75953613a45464c6f98de3dba639d04d20720cfc7ea4c6b98d613a463a4c6f827a382a636c6090bd531a618c8acc98b32de45be8b7116fe32a45b74c47977613945e04b7396e613a45ba4c318202040c2f54b338bee2cca5c8c11b227d07f68cb831903f929161668ac6947f078c0cb4a3d973e2eec5d38ca9172128ee5228a3b148628f451f84e51951309e04a827698230c8c9254bcf888a0f825e4c4d906812f1e05980b106712f161b694c4976f119423b9308976b14a42c0477188861dc25d7d313047d2e762b38d14973711c41f04b9985da349a5cbc28906712d6e2fb85fb199914d62448534969317bca1c4a8986ee2a2259fd35911b1128e2ff84a30c492cce2ff8b28964b0bbc1a64b018c0a1aaa57fc5ff09d2122c9818624957702d427f4a95865e055c1874a8986ea2f82541c37706ea2f5a535c489179111ae19691e6868b17b4893876727d642b465f434188d60d041a28a5a94cf17b49f14a638bde4daa530c15d061d128e8cc84a2897b4c2c1f38735223612f225bc205042600d21a2c46b0c7a11ac1a28b1b0bda51d450884db161111ae2358341169a11ac25b8b4293c30ddc4ac90b0896f11ac1a284d50bde2d7c5ac8b370a523dc425b8b28868b27841a2834114b717b489e9291164127861a2834108d62d324eed1a108a924be38f929e894309ec7b34345868a2c7c1a289dd0bde4f8a1a2c4a113c2296c1a2892f291e2c942f794770aca15bc591859b164d24bea5a815d028e0c9c2f794dd14c22a245418529091224bc3a6875f05960c34120858294c34a4c5144a5b894252d40ae814708d62ca42f7875d0e3e469c59b49e1894217bc52d8a6113c1296e2508345864e44440f9834493c352d42358a5b18e1128625089e113bb11ac5a144a18bde298c85484a114c653744ee4a6394c6135423585ef166e122426d94ba94c712842358b1914c317bc8548a2494b7051c0ae8a6118fd173630690bb0a891286250846b0b9a136c4f08cf91422313a4f0d4b313bb17bc94d45cd89aa128416785ef190631ac63a848b09b6277461844a189aa11ac26d89e1059e17bc52d8a630b9a051c53584a1164a299c57d4a638bde298c0e68cdd1882299c6634a63995a2a5c6244a5b859e2a542e6814714c5278626a85ef08d62b4c55d89e1028e296a4f0c2cf253a278255dcc71182231fa54acbbb179a299c5cf4a6ba7c62c72531cad709422b5252dcb0d14c22c2a48cd43d216111ae48c846b06822cea48cc91908d62cfa4eec77707ce446c4ee491988d617bc26a84db12322d14596877722362bfc58f83e728e5277625f946327dd246626a846b1232051c26d8a690bde1ddc89e911513ba0b742ed94ae93bb2a444ee8a629493500c55b84f69233)) (q (ReplayFast.packedGroup 6 0x12047048d531b4636ec0d2800582ea001245cc05f015a021403a8083010236646ee8dd91bae10c41ac81a504fe19848bd839b07620ee46ef851521a51fa6428883f05e21fa2348c8e5010a37e40408d9d107e248c318859b127a15c445c86911bfe243a48ec08301024af2472c8e5064e4d2247bc0b700fe23dc6a5932d01be46246a948f781a2034c0678ded231236ba472c607045e15842f380b9016e020c040831306611a4605d80ad005a006c26884d308fe247a011c08501023684a1d86911246008c47b86312656243c269891d11c9381605d80b709fd21de17c8e04804702046d080831bb6008c016801b1c0a533c17c8876923b2334a26944091ef020c0428923017602e447b924909ae5124466944d11720dcc70746918c0a1864302928105e208bc2a780811b42020c6ed80b9016e006c0158dcd0ac207a437385e70d2245ac10f82630626092448e543b908e514ca1d807f0036020c01582f1046e09dc10f545380fe353c0428e1b1246159c2b188b9127a514c70783dd081211a4466545386de513447284d32846243aa26c02d00360e3aa24c02d003611c426b891f871e0f7247bc941017602dc48f84fd11ed51061bb8e0e91ef388427388f6a87720fc30c80bb017250de69485baa86b02ec05c939723fe16eaa18c03300620b62a14c03104aa0b5c91e8313088605941fc54258106021491e541984e218eaa09c44324494fd69fa8a7ea81f03a498953f9a6ca20b29fac37714d94fbe2ec82dc9f470ae4903442388463e8a9a9c52726a54fae0f98810a7b7101c9344c859376047464253d5934a046c4ae53d188ea172285fc2ed285542f60da81af13952ade1938ab7217e500a265c30b099642f285fd0bf298548ce1669232a79330c401a53c7864e0d2a95dd2bb281d42ee22490ba898b0dc42b984c49f0306ec7c053ab80b2016c02f8d88a597035c2df92caa723140c0e742e586260b9416b81289ee313949fa404380863dc29b4c04d25914d6e24593689cc34e449ad8e60a73b020c1489116a72305e47304e5d82f205cc72e4227850a089a9bfc27d0aa24a6a3c3c551050a1e1a9bdc0cd00d94dd61488260a6bf10e41d64f8f9a7618ca73bc3730a852ec62b78cf296f72ec45bd8ccc9ccb39940bb81731ced399673281791f1d3b467688e469d8b3b1471d4ec982ea3b2276ace4d1daa05d47744ed19dc605d47684ec59d8a05d476b4e619ce605cc730535b82ee3e2a9acc2e906a54d1e14b85b69ed337f409f8f689ebb37bc09f8f5ca67f03ec0a8533383fe09626ffc4b51bfd4cae71084b51c354c26220867a9e6704fc7604da59b4a04fc7994f31833e3cc2981c0f308f94b96177861ea5c3154431a5235878e48d2966c4372955359600e92cc93eb06fc8b941eb83d627d46b24eb39d6604fc6ae52dd80f601e472f52cd80620e2a965c27b054d26d6370865a92ff26d40e6897ea567011409452af81d2078a956d173026e02c400e8072a53f10fc1b183aea5374a241cd80118022489e00a877ea3d307340e48978937b26f45e181c9130d26f60e681c71379476e1ae90f0a38b046c9e35183982244448ed834aa283035c7da806c9f9310ac22b4f3f80aa087a79dc11709311e2e3c586289e6f4dfc24c4eb788820fe239bc0e903b9170e96a8ac50e6e0c5c3ab85c29af70c441a781af222d2b16993918325a9205e15e834e902301545d447e584fa450236bc257049e0d02369c059238919be77884430b1a0ab412d450981da01840e091e8893b10c41ac8398893706ac913439787b203b428a8ac483d7050409f8eb682873f247e2849f1e7104662298508802f005c4174113862e53e202bc0d700d9005e00b84df114a204445293e3109d005e94d927b002e52c43f28817135e20a200bc83b2792206c95680af017a078c0338061002e127c6db813d253e3b8a00bd2ad015e02f40f1806700c63cfc24d849d00c235ec79d883b0fca3cdc2f981ed00ae4abc38686d70da619bc0f581430232044c959806d0c8e45941108225014a0e5c00b52b380c601846bd80d7046e3ce2957d29b24f652f279bc06700ca018c79b849f1f614ab64528a67109d4a6e94d8a67253618f447c529f804a0064094529b909e4a4e41d919b114949ee93d9293114a213a949d27b10764a4c47a860323354a4e93d884f1076139c3018852a4f749ec3f2528d90a6181c422527b8bea4dd27b5cf6b27aa37fa92fc1ed1141492e2c683faa46305248d342ff859a0bfa846c3b72119472e0f688a109ce22ea8e3c06500c20b0c11f519b905e139c4295199827a04ec6e045dd859a177200bc01700d946562c6943aa30b17cca30469d834a1a728adc19f24f5455e2f892ca935f4ee416689aea287045c966513b80a644240925131852e500a88ec04500e5446e2a682072709445e078918ea1ff445c87f446b852211ac188810b02d1442e0ec8d3a8ef317b43bc91309127167c44950db8912045c24a9123218942fe1a590bb85164c8269dc32b0652032258acb151a7542ce05980b50b6d384e06180c50b6d07f610a84db03f931767098c5c947f020403f80ad016e28fa858c23d1e3942a62f085e3021d07f610881fc9ee3038404e4d3783ae349a63ac0d100093166066933e93eb050409d8d808d7734dc86341fda162316435d938b03fa13647b841fd8586) (ReplayFast.packedGroup 6 0x20c0408fc105f23e4a3fbc03923c64dea002c0050fee205240cc91d2699205642880b901760bc441f94370c311fde00287e990a21f261788838804700e42be937b0da2193a002c00500462142335cfcd027e3d82011c0230cd61f2405b8029026a02b400d80810246076c03487e9027a050479747e99d663b0a335c66b0f934d5c01187c88fb70b3458a47c9816e02b4904479d877a3d42335c023016e02b40ed866a804702e405b80830102451c01185e30c063cb2335d363003600a4091808500fe02043ce86a11dca19ac40f80b900fe00ac0e38e39019a00e4941854f0aa208ac76b466b816e00a417981350cd51c9676d8e7102ee3e22391c51b0b911bde21888328a97219c12189088943090c43383e710b50e2e86485c882a705dc7364005800a152c0a9838b046e128237ad42501761a4605c85ba8943054c11c80b9005608ac41f89311b8e15446fb4153800a02e405b80830102054c18b86910e46247425086f5064e3cb42f19147102a250449885f322991bd605c80b70672022442846a19cce3b42250c851000a08440a986910e461bd419386f705ee02e4015822b284a02dc04280750052020c0409397026a23dc35087db0e4a12846f48deb1bae366c6e28d8108620a040f481a30efd12869d58005284a14fc04280750106020414d8265053a12846cc8ddd1afe15dc0d18431283d1c96042807f00ea020c0408d491aa2353c6a18d4b1a8e35040f4843103464eda350c07f0e4a1a846a785511a8d1c966f485511b891a869d580bb0172021403a8083010212842a88dc31b9e365c6be826504f610c40d185b50b7a4542250d3ab010a020c0408e1b1bb636846e68d89050207a413281a301f61f748d284a10d420fa433c81548e47084427646f782a61bd4193881e8deb0e2c348c0050a9715ec428415390a2001434881530a9615eca0184df272e509405d80b9005608ac2da85c90896145437a86f72296348c2a88d208def020c040831110d11bd6a6688708a9700142bd838b81720014a1280bb0b75054e00286910a961bd42bd8005284a054c1c589288deb020c0408ddb10ee36821c5c551071515ee2978605294615822a5d403107e4e5c301857b284a02ec05c80b7015a021403f80290036020410a822f277616d42e492530a2a1bd42a586f70252065c9b188271ade34fc2048d6a8def00a400d80830102136c09493631ac6357417c8d688deb1fdc254469190a2022434886f510ae0c6437b942501062124121823b20551bde10887c88deb533440c4691903e15ee03f8083299a09dc416402391721a42002c00500462142276c0b9016e20b419842498bc649e2011c0bb0172008c1788a690c321814a1b40238046006c05680730176092441f86190c3e181469483d9236509260118029047a0bcc12492b3003602b403980b700fe02040cb920b255d092617982350046006c0568073076216f405b81db26c6006c01481230f3a01fc0408ec71d8a3b442a886e70af61b4434c40238046022611d883e8047008c3028d290b61008e30c80bb017208d491d4005800a008c1248089071702e4015822b017602dc04180811b86365c2dd82330bce3cb46e48315104509260448029016e02e4015822b049204d46be4249817200ac11580851b9e0d64218807f1a8e02046cb80831b86188c02f80bb016e01d407d81a3049237543188dc905060be46e9838b09ee12cc0aa867d0cf21be405583f101a2034c2bf8dc524ee37421c5c5150a2e37446d580d302ea458a124c0811b2e068c0428dcf06b210c4016801b093e12d427687250e4645ec378839907d60ec41da84030716372a119c085010616420a9c0b9017615fc2dd40898aa2211a002c005011202ec05c808501064922044c089000a02e405b801b0056480c19d9365123a087a044c0050a9e008c02f808500fe01d4016801b01060204428934511361fa479a82331af235046bf8d911b1612d4141843506b223946c6808907e20fac2bf8403081250d46c383d30715022614184b505f21bdc37a86f90d4619e433393b102a60224009824891cb017c069917c8fd3381405d80b70dcb134427e423390724d1444d854f00fe00a404180810466355c6d38de305f21fa4372867525ee05c40bb90e91ae91fa60428e2706b210c4016801b07360ec41da838d1c2d08ce0d486050a9e0214016801b010610d424f82331bba0a0c3f4839f073a0d541d8838d1c211fa6042807f1aa210d402f807522f6198406882371bd508ce2a7807f01021d8437286750fd208cc6a182f901f64ec23f4c7610dd243d424f808301024ebc6cc42338a9e1d848bd84350352017c05d80b900ea020414187e90cc203440698d9b1b4608cc2e3923a9137153c04280811c0e367c44d8d850fd2383244dc0851c0e01fc6a68605005a006c3b28b010c2e0e3428a8f911c06109c204889a8ecb02ec3b247e981f643da348d4cd253220b2002c0230d221fa400288509173020c04088b8800b020c040883f000a22e61889348800b500c41f93970b36020c040831105b608dc2a7808111ee22e40028de51b36208e17c8818800b153c47b88b9016e00a409a80ad00fe006c04088e510462c040f18129032e4d8c6ad8d5d1abe34fc6b481a300092396016801b07620ee44728515071a3e42472c0bb016e02b403f808103c6))) (q (q (ReplayFast.packedGroup 6 0x17b42a59425268623722a5c00508ce0b3403f85cf068624740408197022217b45cc91270eba1e24388854b26ce23722a5c0050b2a164c2ba85f70f76189a1a1c467059a01fc2e784db09b2247404081970fc6044400287a70f560d0c5cc854b1102221450888908a9717b43ae86370e221d242a587a90486021404183e726c23f040e689148a97230c9b388be86871e9c23382cd0b9e136c002854b068608344f3434380fe02040cb81110fc61ea403f8081032e1f8c48e84db0f560f9c03f84d90102065c2f691270eba1b5438887af11a6073440a83428f5f04449b3454b841a152a3d5c85f10ce216c53d886c8f4f119c166807f0b9e02040cb891d0fc6044400285ed0f4e217c9a188668f4f119c166807f0b9e086404081970fc6044400285ed0f4e1f5c9a187d28f4f119c166807f09b602040cb87e3022200142f687a90f4e4d0c45f47a9925623423d3c243059a021404183e700fe119c2e78081032e0ba481645cf859a4d5c23344a18fc6182c19e81c705ea3b72233c2cd08ce00142e784a08f27001416685cf8fc6182c03f808109a21eca250c0050bda4f8c3d54467859a173c23387a90f7e1284106891d000a17b431b87490a962e6444b888d110222449b088588a972e643e744a1859a173c23387a90f7e247400285ed010a020410687930942279c3ee87d70f8a1f2a250c54b01060204461885b094205240e38f868a9701fc040808b0a961e9c43981c70292396a2a5c07f0106152c0e38e6e8f4f022c042807f07ce071c73d47938f5e1e7c3da87a70f7a1e4c29483e704864ad23e2c149038e0f9c7c947bf923a00142f685950b2615d42fb8b99225e1eee00287bb0aca21b418c88908f7721c418c88948f53119c2e782db059a0014014801b024620243d185650b26202a250c85b04862322233d4250b9e0b6c1668029003604943d1891d0432119c3d787d70a963b1a233c2cd05b6173c00d8029024a1e8c48e80b7010a020c233879f0f4e1ef43c983e704863bd47e0813b026a3d5a233c91d059a01fc0408ec708ce128446e88c910e61f7408b808b029238da250c91d09421efa3d1c8010f2e1fd440683e708cd173e2e782db000a1fec9b1892a8b9f021403f85cf084e135c3d1801b0052049416680050c1602043d487b30f5d1ea6042807f084e0e0c00d8029024a0dbc26b82cd000a182c04087a90f6712ac40247a9800a1ecc3d487bb11b2166c38487c5215e3dc23d1c01b005204941b782cd000a182c03f8081096220143d794230f51173e00284d708d2173c22585ed101e51b43d1480f800a135c23485cf089617b42b9821528da1ed2402ce2f1da9173e00288a70ae6085448a4467810a01fc0408ee508ce3e4c0bc8e688aeb001449b85651249119e042807f01023b9476942db859a001416d801b005204a403f8081032e4d8c99e42cd90ae0b340028a6711e50b3642488570b9e1fc440280050ade15d42b482cd11ae4e3c00242cd859a22c4451852f0a9a0dbca11889e859b02dc05682cd08ce4f0a3f8c005101e15bc2ba856910121fc4a13880a8b9f215c4248805038a0014042807f0052006c41185cf101e20043fa856f10125094406821107ce1f1c41981d702461e5c04593631c9120ce3f6829d10ed173e41180b7015a173c908482d8e9250ba2e7c82303ae173c416884926c520b600d80291092208c0eb8123100a5094042808301021ff47658ef31e0620b41a483111dfa0be4433885b07ce21ca416c07f1c82021478180831de6509477c821104ca1f743eb87bf87ce279a2e7c01b0052212441181d70246215c402808500fe02042e7890b11961efc08a87fd1d963c0c7208149096a101c4198f091e0a533419390ca8b9f208c0eb8805038a00142b787b5120604542e790ef218a0b2c100886c9047071400285ed104620b42b7891519aa2312416c8571099208e1088857000a02dc05681dd03c617b441694cd06820c9c18b9425104617dc897482d816e02b441681e290af02dc056885703c607749b2882d04674d9410083410bce08ca43bc5ed22521fb243ac01b00561f5242bc85726ca20b4a66834910c7147c2e44857816e02b49084849816e02b440c9212908f4e7c9b84833800a21b42b788749047001449f856f12491eee00287bb0aca1ed2402c0b7015a135426881dc8ffb0d1c45c47e38052006c26a81248fb324744164005800a21423eac2b9043d154e1f38aa309710b36042807f0706109a002c005017600b41d78005017600b416683a685f70f141e18f12859b4a043e4855310461f6405b80ad03c6006c014812900fe02040cb93630faa1f8c16688050f2e072c76382fb1d851f8e3f588632712217a3ecc7ed111222144d788588fab02dc05681e300fe020400d80290252065c9b190ef0ffa50b43fd45538aa612cc48e8005104602ec05b80ad010a01fc014801b010247fc1e6928503c604a4213819709b9154e2a9891d104602dc056807f0052006c04081e30252065c9b187d5123a02ec05c80850106020492394cd062616dc18b86310bd20b2c2678801111a2eac47f47d5923a02dc05681e300fe020400d80290252065c9b1859b103e1f8c3e787d90faa1f4c0e6913e8aa7247400280bb003600ac131855323fe4a142a6821e9047001405d802d10a20e9c58083ae903f0ae49aa4815810a) (ReplayFast.packedGroup 6 0x38ec0cc88890cb9004e4488e4b01b20e743f68e3b0332004c0d781b31a7e38dc7218079050a197206cc0d901ba0e6a1cec54f001a391c1ce8d3f112e226e1e88e4c912f003472380c507590e762a7800d1c8e0664062889b112e0ea4968835b1c92391403e839c91371fb44448e3a912f153c726800d1c8e06641e48e45007a1b4c03e8896873b00f4369400d8fda38ec0068e35037a390c14288911c9606c471c80dd073a34fc405c3bb085a228c31a439d801a38d495688911c9610b40068e35036e38dc03c81990fda38ec02e81b11c7203740de8e43050a19848bd880b1c9900364488e4b085a1fb471d805d0332393444d8e3901ba003424f8e4f038206ec7218e37050a01e4330917b027e34fc1ce880b87620f5c728920f1c890e760589312801b2244725889b1c72037421687ed1c7601740cc800d1c8606e471b80791146202c330917b10460e72405c7ed1c7609f471f889b1c7204fc40548a38fda203c71d400d9122392c44d8e39085a03743f68e3b050a203c006489b9122392c21687ed1c76004c0d781b5036634fc71b8e4f1c86036424f87629017202c69f4891912216bc69f48919ca21fb471d889b1122035471c81b11c6a06d472781b31c861e1c72380d71c7e03140588e4d079a148444fc5c709011e1e2a883bd093e1e1c00a91789123226c3f68e3b033222447238551077a4a6c444c2851112390a448c7ed1c76226c0cc88911c9201f444f88891146390a453c031026d228e14291690a9e4c6244fc3cd1c9907fe0ff82609137221472784351c8e10cc724889191223932442c1bf036a221244bd29f1c91225606d80d7073738e41cd8d3e91230f3487643979c7204fc1cb8d3e911b04fc71c4889836606f4442c8671c71220672692851c8921de06c86d290e3111c1d746e981de47b224dc42b06ae0fb21cdc013072f08d47204013802621c472340139c9a0e5c72790dd1c8a38ec728800501d201842a883b506aa10d41cd86eb22f6457438186e71c7a0a440098e35036247b488b84431c9639244058e3f01be08962df87b2802738ec72885511c9a437472283b506aa0e5c727843507361bac8ae86e921ea0894009849a90e744048f048719c9a04c61e890f900425252006c1a900b6003433086692316004c111400d801a003c098486d8aba391a433c13f1c69042609a81070211217e09f87f090b7127c3f84859885e470a372c1c10c621b9427f48578afe0982426c06101d60322424c19f04fe1bba419c07b05061982051c0a3014e10b4215842f1c8e39247278085253e42ec1138e3e8f0709f41408e3f23be38f21b0c36125dd0e5e03080e921ba06d428b91f71c8a4abc41983971c8e392c1aa842d076639440028449019209e414882951c7a1e0c71d439789b60e5a419c3d1247e4a0425748238772394240ac39b101f154472846c58356069c3628e348a1310d42848e4e901b036403647278e4e0e6a405c23d1c81116606f85bf08b120262a882228e4f1c9c2bc480180f6420a3fdce3d25d238da3bfc41525991426218842d1c92392c04285088b5f08ec72044459c96153c13e80030cba10b42178e471c9e089c71c813f1c6a06fc3fd40038006003c93042278a9e06d422280670aba38ec728827d000a16bc93f80c91c9603a469f83c50efe392411390ec8eff01f4215865c844f39440748d3f0aba38ec2a7877f1c861254722822722be49f23bfc0e9088a18c48a9849507c516be728855d1c7609f42a782910b5e169c2ce8e3d00f607a4373877f0d321c1c40090d51c9610ac8768e48900306d422283b109fa140428c8e4b0b7e10ac22d8e49080651e23fdc135274e041c93247f1826a38d23f6c22f1c811fae2168e4b21c618c49d0846f24e91f760cc91728d8b4bb471b42ff8d8a0bfa3ebc7d71c2a0eec84447d787660edc71547d39cc24dca3e7cadb06322b223e5cadd06322b2a3e3cc6916bd1f163e289450236250a3e2c115022e27623dfd3071e251ef63de8f210812392a3dec40b080a39223ddc0d9242e1eca095c04b02551ed6029812a8f6710147e447af82c644323d5c31303720c323d4c9a10236255a2dbc59505b614442db93fc8f4f046c08b895e8f47122495084b88f3f0c6456347938216059a3c8c0ed223916de21d90eb09fa134c38a42db8f2604b42e487930c2e17d42f185b70b2e0a6426f85950f22134426c84ff1f021e7c16d8af68f3f2e4c5c68b6112ea2e3c0a48afe8f231e4c30b85df0bc6165c2e4859521d613f42608f81262e164216dc625157e0b6c3c84797809201ca2dbc593247e17242db87938a1e12a22e7c3bb076638622dbd0b10c3d15d61df909489434b1c1c34495883613049844343914a472c41d42db8dba468a166c4530a19001603f8081059a0b6c24a94250b9e00142ba8801101a1f8c0cb87971d8e084412187c6800b173c002891d10ce13543c9879e800b173c24a942506860b6c1668005017602e440087eb09aa4d8c3cb84a10fda533419385b68b9f12cc2e78575059a01fc0408197092a50941a182db0fe21e8a2e7c029003604a42bac2150929152e0b88124892b0d0c00284950ade213224ac0050bda449c3b388ec88cf122408b849486870b34002807f0102119c0cb87e30686152c48494250b26240c2b289068a97001423382cd00fe0d0c04081970222)) (q (ReplayFast.packedGroup 6 0x55472583cd0aaa089c98c41558b5e34fc05381f91c8e08d406c8e3b08560f047248155253d07e6008800d03f2029c09a82be83f316bc69f8235112a036471d827d101e07e4728412f8022003409787f0857f08d406c8e3b04fa16bc69f88951c6a0afc2a78e5103f21dec21a8e491c9e15541f78e4b0982438215fce3507de392c11a80d91c7609f42d78d3f05320034728843d0aa20ef415f877b0eea392472785550a320fc471e86e722ca191c93e8e4d1c8a0f4c20a847a87e34e74778858d004e22bc90390f087df08d406c8e3b04fa16bc69f889510150e7e02c86610da6462c44b40d9852a036472580651ca20034002918e81b3019411a800d1ca20014064839f088e391c06c822a873f3944436854f085216bc69f83c5046a16fc44a800d0892110c2d28e4f1c924734375917b0d6a1c0c22c87730a0238e40f1833d25960aa471e82631b050e7601e83c10f7508d611a8e3e872f0eec406431f90be38e211ac2371c8107e61de863482b709f421683b90aa21164381917b2316490a06cc4431c921124727882306b201f402f80d90852004400681f91c7a09ec362866122f6216c1cc41558896225422240a983521f7471a401381e6004a008c0311122391c0aa8e37021604340088429086a10c42168e4f1c92392c26684010b1217ac31689170a2a3932008c0111c9e02a444a831f051638fa054c7831c6a39340088e4f015206740d48e39073a390a054c8911c8e056c71d8397046a203c054815b22d238ea1cbc39700f60a4471e439782b638ec3c18e3500b602a4330918b0522478471e415b8f0638d41cb839f018e02cc0088e4f02aa38dc0068e4d23ee145c0ad84f6873f055471b810d021600bc1f7439d889218c48a9431f804a00a400680cb01b2032421d8e4a8023004418dc7ed1c7500460088e3f0f0638d40d588911c8e127c05480f70516215c334823582aa38dc018802f00f601f471e82351c910be62c69374802322543c18e3503562244723849f0152203c0084235888616341308165080100469448011073d05564488e470f0638d402d80a900f2068c11a8e3b073a38fc18f88950a9e0554727849f086a199c376881482ab0c6c7218029073a009418f82350f06051c85488911c8e05542188e490fd615820aac31b1c8618c4014839d1c7e0be4012800d112a0fc406487831c6a068c03c805b015203dc8d5867506760bdc0aa84b315750c6e1ce831b1c7d0e763c18e35004a00a4006828b10ae0e741f8c7831c6a068c03c88911c8e016c05484290886112421e86671c92393c72586ed06b2127c4118398863f38fc17c88911c8e1e0c71a80250052003418d8e43063e10a42168509110a032218fce3f0636390c44a87831c6a068c03c88911c8e02a407b800d0cd2127c7278e4d247249b42e4431b85f2225411a8e3b0f0638d40d180791122391c02d80a9004a00a4017800d0c7246ac332876311460c6c33a86f10d26127c71e82f71c9e39343728261019215fc2c68e4906b20fc42598abb09ee188c28b831f067e38e231cc8911c8e1e0c71a80250052003431c4885a602155217cc895046a38ec3c18e350346224472380a901ee00c400680c7052e0a447218e3d05f222144518155086a10c42598e4f1c9210042d584fe846b08d40178c82916318c455d4235846a394218dc8911c8e1e0c71a8079034603dc05486691c9a127c727805b0cca1a4c8d5867522b60c6c0a78e39067a05c48f948a39122391c3c18e3500f2068c07b80a90cd2393424f8e4f00b6199434991ab0cea493417c920102e2456c19e91f31c7108d64488e470f0638d40128029001a0a5411a8639885210b42ad80c8846b0a5442b854f0f0638d40d180791122391c0548e41046a18e469f4891888e00c444883a69137015c44bc007044122463c18e35006222440d18e3702160434933489187621e0c71a80a9006200941d7854f113634fc726813f079a38e472580a301b222442ae8e3a9123000c8b44889878a3942442d2210ced2206724854f253d1b9621480f7005e111c22484431c8e393c72484b527620d6437248678802134c1fd4857804a00a400680cb01b2032421e8e4a902b489c1cf4783801a45ca2abc5570abe17aa372c3f105ee215a2adce4b260203b42aace39027e34fa054c7ed01510fbe11582bb8aaa156a054c031003a00940148e3b050a09f41408e431c7e38f415d94c506123f9c71d82851c86205405486e51c9d02a671d82811c7a1634724857f050a390c15d83091c6e0bdc40a80250f06392c05480f7096a4ec433e86f907e20fbc1ac93071c8e4a1472642bb9c7609f471f800d005209e440a82851c86009406482811c7a00bc88782bb0661205671d82851c8609e400688670676110c72484471c8e0d642248e4f004a1e0c72582811c7a0a1472180a901ee0bdc1848e37276219dc8bd88231029219e1408e3d04fa38fc13c802f0b5209bc12d4783801a10f43c148598c5e162c2f5465d834221621cec84d019234fc1cdc0ef1119004e145918e801b0e6c00988911c96003472380c507822202009c8911c96004c2178e4f073a221469f439d9122392c009842b1c9200347238e4d07a243b2009c013073734fc0068e47018a02c472683d1074e00840394013802638e41cd80791c6e06dc433439b9122392c06c839d0fda) (ReplayFast.packedGroup 6 0x824a63495392a625824bac00d20d925ce101820f0069254e4a989628f6b44243da495ba77e4d9a4abd3d5022e045453f4955863228724a9c31912e5251608a88d10bb643ba4a1d0af264d250677591991e8924fe54f89550396291a0bfd0ff02fd24f614282831ff521ee0f6887a926f25d40e6898e8f9f1f3c5a749318bc617a40ff492b820e46322fbc5f7165524a65998b5e924b32b46774923a99a4462465c0f11195173e1dc85ce923f069463a491788624fa244fc0f3113d1bde03086f6806f03cc01b423389b208ca0c7c03926f5012e0c7804a8cf30f643c8446b830e19e20dbc07725b905be0db816e8847039c211432d865a11aa34ec05f0d39245600e91d092172fd460684e7180124262d9823e920f09f440447d785221634951431b8fae0c6c84046e586ee4aea25cc4890eba508c38f86e50971240e293947d0ac650f49c048ff858207541a948f7858e4f42479c5f926e123b627293cc91cb181411793ba91bb0f8c90e83e08d9f06d436748d78c0a14bca51949691a7121c468c5f12285232e21e80a8882b17bc20a4643822e190c89b48c9852a08fa462c377090e045c9c148c38bde44aa18dc31b212922fe43690a7061905fe08e817e85b70b6c8d948b989ae0e1a335c66b1be5227e21e889e84db022c85b826c914717bc2f88bea9137041c16c4897895611c425648958b220a442dc4891a1761722446c05307192226a189262910b014c884812891033eac7a5813f1b8d21b6149822a90bf06e419c47f18fe218ca42dc3270fe252c242bc42d08ad208e020837b136a023a40ac5f31949203e1eb838690170b041a94801827e35523fdc4d509b243423f8c34d21760d2a3f6d263074d1fae00f802f02491f76059924e8f77294c3d4ca4b06ee29323c1c4d9024d1dee3d48117022a29e23b1c0e3013d124e24991248df3134c20084268def03a49c646ed8c0e18ca375d1cf0c651b96202914a8d8b10cc97f469980fa1bda0f0c0ad016e0782349c6631dbe0c3233ec0ff02d119e607f81af02d1012e071804b013519a6a8882ea8ccf0b4c09b46658ae6184a31cc61905c617aa31ac48f091a082a2d7c9bd03be3f522c4ccaf0bd515b65618ad48ac332b467f400d801a340c2b085730ada34022b0cd031a1a14fc6818b9c8ab700cc14882588aab0104067817525f205421b5c36b07fd146602a92508a2b446c10b83008a130af42e444458b32491220ac1c722550fc608b811b12a50fbe1f781170236256a1f7c9a3022a29f21cdc08508824c7a1cbc4e119990d1e65384e719a50c7e66b8c7919d90c6e3eb83c11c3d0afe6929450846b01dc13d826522a108867b48fd483f306bc8528ca901fe52320aac5f1269d04be656862481b310bc0d686ee81530a5c99140a7808a4962004c42f01a6101c25a81510cfa19e437c865707d6002404740a38372331201bc28b0b8e0b22008c0dd24ad00367bd93111efe30a2003c5b10b72110c2c840038f0638d42d78d3f111a000c0778e3f000e09f418d4007800602bc003800d01464c02006c7831c6a16bc2aa400786361e0c71a8003015e16bc69f8011027e38e4980800d0c8e089c72280070d32462c8ae86ed006e01ec03e8e3d27d6392201bc5af1a7e000c3c18e35027e38e498082271c8a393406580590cc24eb40978e4f2662391c1dd9229072d001e00187831c6a16bc69f813f1c724c040068647044e391402a82210b5e34fc1138e45000602bc056801103ce001c01a839706b6391a006c00d0b5e34fc3c18e351c8204fc71c83470006032c02c801122ca00dc37781a323c238dc71e8189265100de03d80790ff500363c18e35000616bc69f800d073638fa006c003019616bc69f80590f0638d472181a902aa19848c586ef0c8e02d406c8e45001a38ec8b4889b014e153c0358397243a391a006c7831c6a390c0d485af1a7e016400180cb02aa1bbc32380d91c8a003401b81f1000602cc05780ad0b5e34fc008822b0a9e00d45d4835b1c92391c3bd8e50801b1e0c71a8e43035216bc69f80590006032c0aa86ef0c8e0044006885f1c7202a49804155800602bc008807b00fa003c71e8e4903e6204472280d90c8e4594110831a81b3000c2d78d3f002200341139301063d02a62d78d3f0006032c444806c814f1e0c71a855b000707e472380030f0638d40d48e43034638dc04080670356438c72740038152392c05381f91c8e08d406c8e3b04fa16bc69f889502aa391401e83c10da6000c03e888082ab0fbc71e8083014e07e47238067046a036471d827d0b5e34fc44a8059001a0d6c0aa866100fa392421f939882ab07e472382bf074e0afc0fc8e47087e392403e83ab0a9e05521f7c0a91c96029c0fc8e47046a036471d827d0b5e34fc44a805900f62004330854f0c96089c722835b07560afe2d78d3f0152392c32582271c8a07e472383c91c99089e01e83c1101902a605381f91c8e019c11a80d91c7609f42d78d3f112a016400684391ca2001406482911c7a01ec05486611002192c2a7927d09f23912054c1f91c8e019c21c800d1ca2001406482970152390a0aac0a7046a036471d827d112a45a2053ce4d0f0638d421481f91c8e019c2d78d3f001a029c727842f0866392c72483cd22da4b4409f859d23f238e2053c7831c6a029c0fc8e47046a22542d793311c8a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bec32081490296053426f93871322305c03084d90b02091c1228c0f0a5a1d2c27192971a060de4068916082d72dac5b482fd16cd0546572812302a22f9c5f782fd17d5054609188a302a205ac2e088a3024605440b5837703da302c5d88c0683db228c091815102d607b461182fd87ce27ca0f6c37719e6309431b873b0b9505ae60c8c1b18060f9c24494ad0c6e44f43ae814702921bec890872f132213646079367059a4a5c08881c5010e065a0a8cb6b16d22d9c5b68b6f091215bc4ed41238b4614ec57385a302460ddc1a18a7b024707b42d1800d024600340a8800d02d60bf42e145cba702174476645c386ee302460f93dd0e7a1c4446c45c194f6302217ec37714f60bf2248c02f092114ee4518bd917b62f7c31b873b25a907b60f68c028687302417ecd4d180907b645184890eba1c44534940714a5048e5f0812317b505ae60e8c1b0ef2305a0a8cbf117da048e2fc8ecc8243424c84384b51f4902fe5f88a89183902be16b82cf0245019e00b853a80c71b6c28640618dda0c5c17e85d90b05009e184816a804b005c0908cdc802f009c03082f3004a005c92f4025802e01840128d5d00c629a447c4063804e018441c88ef238e085447888eb0033158c2e1401780c2009c00b80191aba04b200cc017003220ec03088a509ce01845348852804b01840968026803301842528062802f009c03080250032005c03381ed113a121c0578b25279e0c5c092883f107222ec4578d37042a22d456288aa815f227401381d711a21e82033c0610952435c1a1806080c7187c030c84f1a924dc200bd40903da228401380af00ce018c0308025003204a43f78017279e3c6408d81d723ee357a032c2cf1801009e05f84d9004d015e8b2864700ad009e032860b0956009a060c0fb09660542032c84f1aaa009c0328d56817f1e644148d55004e02fc41d84a50be2045c060863f11e90306321882e817f009c6ab8501002e0bc425540bd813a065a032c2f11ab9009e013873f03da019c03080bd00ca168c30393bd017e03041f088b5114222cc45585fb0ade1732060c44b017a1cfc01380650c0e02fc4258d49277a44943b686410b8215bc42040bf817a1cfc0138065272e213a032cd53109e02fc0338065018248ec9468c87233620bc41d84e909a220d205ec73f1089009e39f81ed1036019c03080270b364e5c457892d07c22e6c225883b039a14343968769215a23ba013c73f1aae07b403380610fbe009c45d893307be0f845cd85930b8e1dfc3f24027804e2e6c6aa4027817a02bc033806300c2078c013945f10f63d3c7fc8f431b7a3fc464385cb086a1e1a013c83b0e7e03040338061004e0f8422584691042164c1fd85c70fcb02f405781e310761cfc0f6881b039a019c0308f4f1b7a3fc47fa8fc708621f92410c81b125a07346f392948fbf07b48ff88af17360bc400b473f8e7e1f7c6ab81ed1b022e6c41047df8e7e4e5c05f854f018216e239fc8e111e607b440d80bf015e018c03088b70fbe1cfc0e6883b17360b2444c8f5c8fbf355c10682f48e7f248429389210fbe018403381ed116e0f8422583df06de206c2a3873d0e7e1cbc36e908f12762e6c286883a91c323cc03380611aaa0f7c6bc88f511c217c41b793fe9af335546bf8061015e019c1f083df0706030423f80251aae0bc46d880631af22cfa6bfcd55173602f405781e31076206c0338d7e9b03185c178927a9aff07347a78ff10aa23fe25cdc06700c22e6a6bcc06700c2147c1f04d5f9d723c0424f8f0894c30b3c5304d57804a00646af93cf024a018c03082211aae358e26c84aa9abf02f405792129abb129400b4d57907e355486c92929aab07b44104d53818202fc03380650c0a47f26a7c4af044135362f7944e9a9717ac185933290b70c9ca66885a9a9317ec41749319a761fc22e7c5cf1c5a423484c428f851e24c22e7cfeb0b9e388a6a3c9f522ea500a6a1c4070ea9346e7ec8f6d027e3802611cc231a12519468d4a658102505a3ddc7bb14ee0dc45324c75a9b231d45484d4186b60f2c05a83a68aeb0ed42ba4d3fa12242741d990a09a4b01dc03e8e6886d3132422083689a473f5c74c81751f410cde05b891d066d34862f785f1191917de2fd85f6812310ac203845523420242245c48b1749123e2f5848d891e123401a4d1981de0d241644d0388a617120d2c1e90502092a0d1c1a5034606740d48f8c834b340c0cd81a51e79340e7988f2e9a0301b40c7803b000533fe12a827699df110c925416582ca123c087422581be0efc1124cd381064f12666c07922e133160dc83070f2532c613e80d722064502653c0d71f6a49f2652c0b1018a120263acaa709d22a12606ccb119e92ffe27284e117fd3006193830c80bb016c02e8f5297eb018402293c89757000c77b82651df52ea66548332973b284c50c8a1b158a28525c9cd191a3e158c6884b8f942a28642b18a12971b42ec3194b61832e13546154b15886a4dfa57fc07b04f61982564c07b00ee3a1a551c0d5019a39e254fc91723ba127210dc21b04124e12523d1b7264d287605a80c503b5279e221867a93b3159c2938e76936b17f427286288e1b046c4ad46d5a24e044e39586d5039a1c34089850693470a5c19b421b843615323d3c7a7134e0454540498f85ea3b2a0bfc11d02fd086e10d830092c3) (ReplayFast.packedGroup 6 0x54e7628e5d02a63e1237cc46907061ee4903917f0a661be24c4c989158b4dc42fdc5f90bf50d1e1a384e519650b462f382d105a6172c2a64abf8586482a0b2c2d702c92ade1618ab5847e0a5614a85b29507084c1028a7b804a18fc175485f859e29ec42f910694f70b3c951830c94cf008404c47f1869617243f883528e7f1c5439f45fb8bf62c8a4c8c08b1321299608e948094a71db476f4a4f81c609da51ccb5b26e11e763ce8f911c1e0efc70e49db9a1637ec1de905a9347507467048f9800a23e24c8c11700052636709833a9017049c001474b8fde20d43a5880a9313166c39a497384ee13648ce4965816a0b2247cc8f901912586145823e927730c409249338a5e4eec1ad94969263077c59f492da2aa1722490c2c527a123e63ef889c91eb081c10b80348bab4dc431e85d491e74cbc88f847e91e321c41ee4891a5da2242180c0050b960c042a645d5a6da17542fc86c105ba2ad2477c5970cf523ae0e3897e91c306e44d148d9a33a09da468c00506020d842a648cb9bfa3c1c0a08fd487030e042a648c98886109a237c4e119ed117e237845f019122ee8898c30916f4ddc02180a107ba008443848b5a87a151a459c48d099d22be21e85c708ea20ec1a748ad981a3342455c4d5024d22a605894da914b118c23a80c891474adc3c448a1a3de0f7244ec4770b91226615c920a82db03fc0b64893848640ba06cc27f01b1224607e880490f7121c08e935c90b707644054853859e0bb4427c2131097441c654884581fe04921a1c34315e9210685f8b990f1b06cc3c681dc9023242c27284e917ed048e0308af715de048c5ca47e58b4a169c06446eb8dd62b3a39ac5f726e11bae6968af689ef4bb488642bf81160afa25fc4f70dd507e627187e48303060425f417f83f205fa15bc7350e8e30f2155c2ab056e03223d7d37504ed005e0ea81d121be005c0ae831089db12d454f440589da1ebc20384051d1d1ebe829840b1d2513b674a906308124152123c27b1ff507b6276876c82d7532c31941558be643020a8c28b11910186030816b064e53340a882f310210546573806102d605441938155217a46f20aac06102d605440f68155064e0b0c1a781dd01e217220f6c06102d6054419394cd05860d3c0ec81d30e5905561618327299a0d3ca4d81d10e5905460aa84db02a22ff4469899282a32bbc0f6815509b6091c09384b102a23cac08b8964848f07b4030816b02aa136c0bfc32705da05fc9e394c30f5e0b040ee415583da12c41238aef02a2055457241f989a205fe193910d00ca0bb49e394c3041a0abc0fc409f81ca027a0b5cae7159e05aca8d817e802f005c669483b802e299241ac0171261123e00b848e891b005c246482f802e216a414c0171719208600b89728437005c10d481b802e2582408c017156d1fc600b88ca8fdf005c3f847e5802e22423efc017186918d600b86348737005c1cd4589802e1622222c01708890d8600b83608f43005c4084013802e004a054c01701510c0600b83008f33005c7c74787802e4e723bcc01729cd1db600b8d3a8e97005c885473f802e445a39ec01723051cb600b88928dcb005c85d466f802e19ba28ac0170a291b6e00b8d7a8d87005c6234643802e2f1210ec0170439190600b8c108c7f005c65745d3802e2eda22ec01708b912de00b84b68ba3005ca6245cd802e533a2e5c0172709170e00b938c8b83005c9904581802e4bd22a1c01726490ab600b82ac8a77005c943452d802e4a3a271c01724fd124e00b922288e7005c8f542b3802e0aca1bcc01721c9082e00b820a8193005c0644245802e11ca01ac017006905fe451824502fe134c0b584db11460d0c609899328e2302a1a1c8a3068509161a18bfc82d7135c0b58aef15ca0ddc08b915682d705ac26c824482d729a40b54343a27a4a44574416b89ae13640b588a30eba44f43888769068602fc4c98117092e12242688c0a8687124c9b883770ba623444c442fda1164ee2122c98d2712252a0f6c8a302d607b426b816b11464f8c1228c29017e35342d18c20848f11e41c3814d98522f8405f814d1825091645193e309a2302c5f082fd184907b65fe943917f5018603084d12a360184269817f17e2299c5f2417f914605ac0f6913d268244842e9937102fd07b605f837714ce2f520bfcbe128fa2ff20b5cc1d14ce2fe20aac3770dca17442e9937d0a850536229908880c30184301914715ce07b40b5814d157e2bac567896502922bb451081cb02fd0536534806180c2228c0a68be716ca135c5f4875d0e3e136c4c5923117c9053657588a302aa2afc0f6816b029a2bbc89e876918c6166c57841ed89b601820b5c4d700c10556573814b114620fc0aa8a691db228820aacb6709121d7438882f1280e28e20a6c993182605240aa84e117f9052e451814b024605320a8c56f15e5053657a814d273e3b320a6c8a32872052e60e91270ece42b45fc412395e615bc57a406195ca01840918be717d6165417e8bee82470184451812314f62baa091c59b1806305c2ca8c190a560f9c8ac406182a201845eb8bd30912228c89e9121107e0bc4a038a4a80c30544030812317ce2a0c41f82f122ae046c527412380c20bf4030812317de2f74a114061824605ac4518beb1832300c1f38489183622b445487770c6e52b486186c30e8e)) (q (ReplayFast.packedGroup 6 0x1d5c2e24b8187e611fa492cb8120d915866568561124a13846674b81a0ca41ac81c85bf063d093680f90371f4e093483d47578eae31145a64b25832232a21c6c38d17b129565f790fb16490e3652a838c95eb062c1874a5b9e56296c71849419aee38b46ac8da927ce38a4004c0f900110eee7fb83bb1fe520064a081411e651efe78e922b17b11ef64e18cdf1702436c646414d88f205321c0c6a127ce0edc7328003070205d4767414d870e0532209c7bd0f7e3c421c0cee1076e3b8a10ccfed2136386200cc2ed0826006426c84a925ca006426d821900322e6426c821317ca2bd210ece59100239f210ccbdb00322e6417684d904321f6410e803107022f6457ac61315e92f6e00c84db003213645cc8479029b2f64091c12308f205325eccbe717b20efc1e08e3097b338ac1e190a09733006426c84db17320b0c0ea8b6297af46646c94b6ba62a16424acc1d306a511f6213847c912725647b5481197d2371a39ec25b04be02cc06180c70e791b4e8bf919088fb10145834441a1f60d4a00cc01905da104e11c940f06a500662208019173242fc0d98b570b910066209844105da224c10a8213040a083444f8b6b00c211f436980a106960064a0984048033018400c46d397ae0854106889305da084c102889f16d6018426b84d309ea204223ec44105da1b4c23c885b087a11f2369c4d70da5227e1c6835d006214e42c88291113d2dae209931916d60c6c5ebc20508820bb45f584ac96d72dac22082ed06a61484209935f16ed2dae209935f13e312a462e4413a502224c10a82ed0426081410689f10826048c5fc49f18a6e0e341ae85910062169c44fc259024a32a2209c41304264a0425688930a6e110417682d3063608fc2af893b1e31104e1068215250217b425682ed0896227c26b885b070e11f421c8b77024630744c98bf113e2104c5f0489f88820bb4369cb6b06a519be43b86d3019a3a52220c2c305da085422084ad12ea110440c821505820bb4449866f113e074c3f2489f895a227c87d83431e3a0e9c1ad931c8cdf110425682ed05a60882220c2ed0c3e511c28e928104260bb430c85e305d6049401883ab01fe0854a2384d7070e20fc40c917f040a0b0416182d3164a2ff41928641062613445eb85cf0cde1104202801997c62f7c5ed801917b119be2e78f6b17aa19bc2024bd785da2c9440c82c105864a0441f8bfd087a19025eacbe317ae13a45ea4bfd97de48925f5d2810f392fa680583bb201d13de8ba84f69023204483542ef85de0d4a5f3d09121120f1470a4bdd80a624ea4e7c62f0c11224e44989cf0476503c69349cf85da273c1068bdd25ca224c85f82c3042a214c11f829317ce2fa478e834297d3157498c4be7836603c40ee846503da0cea5eec893095a0bbc41c8ab696af147c8dc49cf9732224e44982ed139e12b45ab49cf91260bb441c883f042a273a5abcbdd20d9273e5ab8be9139e2f9c4698bea9127224c30584ad108e0bb48364be5871211e452ac35b1e39276e01880210249120605980c303b90e0623c8481070126361d3831a92170a5c4c648119022242c5ff8c1490db00ec01c80028f3b08fc436834a8b9f1e742e7478d86a61e341a54959999633ac2748d1e872f276c1cb4481815a02ec24043979c0241a41dd9060863f0e5c18f489394aa2fe44498a55042a25642b88b4c92b32c644b8895916992e168ba89f50c652dde5f290569127295425682ed193a274408b8f070fd608344298a19170a097c4494a5594aa4a042d84959822e25624fdcb77048627ea4acc37512b24e4a5fccbf917f92fee421913922892fe64c988d317e12fde12189fe863f32d467e84e9063d0e5e63c8397063d2fbe063918683cb0bac02881e497db0a2c2da4beb997a00646644be99922322c00c8c9a97cf234c6604be59bfa0edc82e4bdd842a308a5e2c053111a2efe018812496d743ec9d14a6793b62daa338c6710289273e4e089cf0032271243ac08300fe21d413b453594ce109a245c53509150e061c0820a976f4f7c76649b5961e2c4c58d89b516192ec608b811b12952e8e45285c8817b45cc97691fb016206c405e48b7a20a22da4dcc97d1fa9260e4c181cd137125f64be81c728d62efa337c2910cdd1de601487788247182c09145dd8be617720f6c32703d926ce06e89b2804f06e40134b9b851234621c0c53307012e3603c8d248bdb17b4690428f860a0a3a5b7c191024d132e18484ca8db7533436d469980be1a6211ac0d104691cf648e873c865b030c196466f810619ba5b6c3bd25c1212606d8848802306840084009834e00224d9c1a1272125f64be81cd13652dae82c9061076641a2169d1fb026e0b4c1754b698f5644d25a8c5ad10690aee0ee80e9057608fa52dc13d1f050cde05c83368917122c5d146138c26211e42385ed224e1d9c89294f329b9211e10a88470ade296a2b2cd0f0aca345a13ac27525bd1d2e176874a969745cc8ba81b106991d2e30385ad0e951bb619386ec90e72d2c2b28b5085433bec7778ef710e60a821a2c56f068926260e4850c908f26244234b6787b208fa5b2c27d22812d6e1998af783be070a577c5650f712bb6a3388ac95cb443488881570dae0322459c1bf037a18ca3e5c3e107c60e8c1c7416382c622ca3bcc031003a1de42e6824f02be03223dcc7cb16a9) (ReplayFast.packedGroup 6 0x47bc1ff82930a46071423e8244852714741a98239052510e600982ed1032019442d874b042a084c1be84b70c7e0bac20d862f087111f6766861110e5110691b92ce887316a423e441b906a24ec2d4911286fb004c0bf82ed00322064032885b08ba1d2c5348033006200840928215041a0bac04c85e90bc6179c26887ef106a1714194832b221e10f41d0877106da0df420d823907ae0d4c0e2906d108e0c8c42387bd212e158c50a441b970a0f8428e8a3c85a71db45f6834a80cb106c40c8013003229a417682050426019430382d3087229ec2558441156e1e745f690fb04411176a15859f0ed910e60098a6900ca0bb42b284ab05a6178c175819106a608e4110406580260bb420d82050426085440c801914d21fbc194832b00ca00d453d863f09561104175893b0206444c21c845d07c20e942ab876d058208fa21cd1ef0f960f7c452843911e5019600982ed10321fbc106841b040a1cf4032801914d200c42b288ff095620d41d0843d07b60df41b0933905ce2d841a48b510b3e0bb400988ff041a006453484ab07b64ce420d82050e7a08548368847212e2e3a2b2c2ed042600c409282d30032004c53484ab1032110478c441b9032004c176841b11fe17142f1858f05d5106e1098215040a2064009801914d20bb40bf85650bc6177c30382eb0956049401884410f3a483498b838f08361642220c071047211043b6834a8acb004c0bf8213042a083410282ed0032206421f8a690fde159488784ab0bee24ec17585a9057623cc3e588dc8bef1fbc194853712120b042e2c5a91069163e31792da86470c8c50c42bb8bce0aec31f456580e208e4220883488e72ccc897443f85861fc219dc5650ad215bc682431f98ce4afc4ea426d915a0c7a114ca17139a34246638c99118a3182009c22900320b0c905801284530bb400c822905d632a440c82130c7e09b42d883a30492242c116834a84db0bb4114820d0026216c1098ca905d6136404c80190bc6186410a820510320b4c31f84d70676134421f826d08e60c5c8878b9d1e3208e484b4473869611f411c83a108c20f8221fc51d269628f2136c5f704da0714766843f0ade11ca136c5ed06a60a64136447d90b60d2ca6a82af03a6032219dc85b074609243f2822d12b10c8e6328c9d13a234344628cca848b10145b8899b186e436c6244229802613640098819042608541768019024a08a411c834b06a606cc19d832309ae091428e91ef0ead10fe31e8b8713a633b486d8c9e8677004c176822904720d2c1a9885b10320cea12bcccf18ce344465088c513a908a61098013040a206409280ff041a0bb436982e703ca085442d80190452214c18783131142135c12b8641048a47bc86c83dd087e0e943ce83490527346c2028c528453084c102812501fe083417682e704520d2c1a9910f03663cb4149823e8453084c0098819024a0bb417381e5042a00641578229006208840e9824507c6135c1c7426d84da2eda114c2130026049410682ed0da60b9c0f2858f17de0d248f281c109a2004c00c82ed21b20a6401882150452135c1fc91ef08f908a686c844b0451163e28e94d488fb184c23e42298e6a1712009c2ed041a004c65487d90452349ca15884103aa0cee5f780a884530064176801305d608343ec82130c7e32a4102858f221e2fbc9128bef0bce178c1d182290492169c15d823106762dac058835d29a1163e176801305a6163c1a582391e31163e176801305d60fce2f1861909550bbe68e8c671942278468842bb87e61642009c2ed0026349c0c882ed002650ac69381b305860b9c1098019057617842f2893a8577077424082bb00e22422009c2ed05de004c0c883528abf0f5c11f43458bc20e8c2af836d07b601c45c042ef802620641738205042a084c1768125020603fc1a282ef0c121bdc247878d22260c4c2c784cf0d9e4d6237bc4f5068a0b9c0098213024a03fc17784ab05da2b1451c42ef840a0bb4177834b0f1a1e7487d86f706250d16109812501fe004c40c82e7042a08341768019107212ac1a2878d1142441c29b84d3186247bc4d1434585da20e425584f5068a28e62b0906a9347268c2afc23f0abe0f7a4d1c0710fc91d5e84f83da868b08541768839095641b41a28a38892713847b543f586ee3272009c819003208e415782c107ea047c249875714aa04d406483a11346004c1f049a38472085417684ab1072186426a90eb173206444d14b9984720bb40c88d1a8c2315bc2b48c890c22336a52ac15711411d5e1fa823905da0b4c3ab819104411d5e1fa84d505da0fd4169875714aa0bb4255861921d6085441c823903a2268a3abc2ed07ea0b4c11c875714ab479496d475785da074468d43f587ea20643ab909f096d09b66298a55173211cc509826d13852e662b1856f138e09b450a4a55995627441368a1891430c9488644738ad22d1a1fac757042a084c11c801907ea0f7c1f08421071d0fd640c8757096e08e410a801907ea1b3c27a94d508e6134c45043f585da20643ab84ab096e03fc081820d042a2454160823914aa214c88683490c822e641fa84ce973320e468d89a397323dac456c8ad177e158ca3389a2977f0d1c67184e1198522b65df856311592efe1a38cf697330c7c7b54a5585da12ac41c8a55219d224e1a38b548eaf084c5df45c59126))) (q (q (ReplayFast.packedGroup 6 0x13d41fe8599088a164c115819900ba0794826405da146017484e8eb1208e40dc21a82348c2311fc03883de8c1b01bc0428a8306ba0f6a230c06f010a2a0c1f9835d0886004c230857308f603b462e425f8b1a097a230c33308c1181e1338a06825f2c6424c8709215e04bc6c745c58f7e4c0c11f45af96162c3c58d949d163115ce2b98d3e8aeb164c2ce885e8ae715d484483b92101048e1c3812287430d8c1d088948143129c27a80a084431f3c3e3855b0ae60dd424c870f0e221cec3b788c70c19040e08182211919163e89e946f0675107e20f8b068ab72c6c56983191581155e91b8496895f17c469989fb19150ebe07888dc86fb184c5a9433b9932318454b8cc6863f158427a90351a2a2ccc314422186e20dd462b410386e60dd461b406f80de040c11082cf1952084c422830f062608341208317042a1cd426b90d90bda11cc18f8a1a844301bc08190d9042a004c0b1c6130f8e17b40b1416d84720f8a0b1c473199e328446989d482b70cec5c94103842608340ad8103059e212a081c15b0b1e0884334820d040a097c0098333042608540ef8111024a276c8fd8845020616c430c8a0d0bea02640b6866b02c608e489789bd1f8639d47de826513d905b60b6837d0b92112451d926a86fb0ac469a416d82da0aee267844310cd05b64a981df1a46254c15d8557259e234c561848a82c7077c2ad415b8b1e01bc1098215041a0814009815b123a0b3c65484af02fe04444ed8845018a3e041878313075e0c5c120837d02da16340b1416d83be1374234920714820a6411c836f1ed605b45768c8f284633820b6c347140e099c353873902da151a1a3cc6b068e126429388b486fb0314912416d8bde175c89392cf0f1226d20adc2210cd2163c110806f042608341028013024a2114014815b0c32177c67c85990b2e05b4452831b8fbe17220b6d1fb16b613040b6415b84262114009821502b6187a0d1c5270ac60df20adc33323f6077c0d183b106364144335823904620f641e8904b0c3217d42d7897d02b516be19981df0bde449c3c48627137a056e7e18fdd02b63eb406f8b148637254c3e787b90a4e0df42b1831a8b1f1f24110c5af059e084c65488450b1e08348838313002605fc48e82050b2612ac0ef822113b618242c58bf48b5f08340098333042a077c25582ed044208e46398ad312c6234c56a458f8b1e0b3c1098ca9024a004c257815f061e0c5c106914f0222085425585ed03be41b42d785c51faa17dc4c29305128d17de0e481c71781171664e88db19f516be0ef85af0ade26e22d7c1df1faa3a5c7cf81751305163e2c7823900260ccc10a81df095631cc5708ae316922b6a2c7c013042a08340ef84ab05da08822b2c7d312a5156e2f7897d1a55155e59588d316350c6e5bd88d3162d05b68fd816d09ea2d6a0f2c7cf15de1f1a033c0670b2631b2050c56120f101be00980a103ca4c4c058806f178e03b42ab8215117212bc30f834306361f3c33287c68aaf079498980b5016603ac05084ad0f921c8c2dc44af859e32a442292d28637412c82883bf2091079618d861f01420c6c3e481e5059e32a40bf8213042a0834009812513b6223407f83ab220e4b4c18783131f02453c0d984d709a2146c2c68f6b080a299c5ea431b83ca0b3c654817f0426004c256812501fe4b4c18781b30441079618d82eb03ca199c78c431b842a276c0f2888d0c3e0d0c4ed81e5063611769178c5c866f41c470583c320f50c6e1a18bd903cb079428e80a083cb079417585e90bc6179c31c84ac83cb08545e281e485772c6c5b98ad283cb12b405087c923f6004c1998213024a00c41d581e50a36299a050c01303be0284056891d066e4c4c15d87e3268a02ec05b81df09f619ac7b5935110d24cec43c42bba68a28f2050c20d01420aec167884e857712a400986130c3e0ccc8268c690b5d09b6828826d209d0936293837c83cb1bac33540a1841a12a430f824d0952084c05082bb05d6049407f81e5042a081444f801303be12bc25481250062077c22e8342849b084c05082bb05d6049407f81e50026077c254824d095e187410981250062004c0ef83ab06361e4411044afa5a602c423ed31304410936009821301420aec17581e5024a03fc2bf81df049a353a15dc2cf0c7e156c15d40a1a88e028218dc2150426081444f801306660c6c230c6eb20990c6e30e831b262610e605980b50b71056e7e18d2b1fbe3f747d6936b02b50df62f791808143084c0508215040a227c00981df096210e4176837d0c7e00d417580ff08c23a5c7ea8f9f02ea24da230c4b103be117496980b1018a1c54989898c88bb0ccc2c983ab08ba1e445bb437d83be00c4092837c88bb0e3411c83ab18e634fc56d856715b910e625882150426081444f81230026077c10a8213014211e4176841b024a03fc17384b10afe0e34126c215040a004c9898239046202cc0588bc7049a4b4c12c441b89620df65d482eb0bc617a46548a3d262608e40598c732666425c4f242ed922a04da169cc73159d0a4e4758adc849b12bc639824d15c62b842b78ada848b05a4969417fa5da46b4187406595c22d0459a8adf164d004e03284d900ca135c032801305da20643a5885b0032117421c82d309de118410a820d02fe084c1be84b70c7e0bac20d85f509a2044453489150132) (ReplayFast.packedGroup 6 0x4c16780570b3a2da416492a285d74ae4a118cde85a7030c12d87aa85a308ec59f42c98b26015a031c1cd00c509366128be107ce302a0adc0130c2600dc1788ae280af08540ad803705e2015c5a681bd006e0bc40ad8b4d00ae09345a9415b80ae4f7c01b82f10bda0b240ad860e8593015c5ca82c90ade21ca164cb470ad221ca12fc213040a0b3c48e8013096e1b0c0ac8bc725a602740514257969a06f65ae81638ac62d4a091d2ed25a606f418740b986ee0192037c1c712e1015e106801300de184c091803705e202e419987c702c60bc41d8854f05d208ec11b822f04ba358c02b40b9806e0b8c0378013017208869518b6883cb045c4ff41a38c262d32037c20d006e068c1788d63006e08ec10281e50246088412b83df23de1e8403742578442048c0d181e507460e9426a83f900dd088626d81a283cb00dc17881a31ac6052c10981a3002600dc09184db059e13dc11d87cb26d2169c5b481e5061e055c3c38b3e83cb028c19c41a3841a058e00981a3006e0bc40b14057a02e3c3481e8e0b206600ec02b86e68347052c01b82f1002608ec27b824503ca146c009803705e2052c11d82cf123a13dc11082450246068c12f83dd06de134439a82571631097e1d19265021a12da12bd2372681068e2f6830f062e1cd40d141e5802600dc178814b0476084c27b8221048a048c0f287ca848b077c11ac4ab167d088601b82f1044200dc0a584f70476004c26b8930834711cc0d1422189ae12aa0d1c9d514362f440e38256829b0ddc58c414b85d200da091c0370476053426c8221024610841c341238026068c199803705e2048c0a541a3844200dc0d182f1029a12b427b81e4844300dc1788213029612b41c641a3806e0bc40a589db178a068c256845c834700dc5e282f10346052a0f2c51f167d048e09184ad066d068e2568bd8829b00dc11d814c82ff20045eb8d76829b00dc1788013096205340bf84db09620d0c19981df02460cdc7058fe1178a0504786417f806e0bc4258814d00260b3c109817f08420e340a5417f8962053426d84d3029631745ec8ca5245e00c4122416da62608e444e412392a6156c08b822080df14dc2d38b6a806f01bc26c8036823f498c87989f88173031c9a391e6814342cc0a840678e6a1f1a01bc06f006e247454182cf041a0d0429c8ca902fe04441098215040a004c0508067017215d42cc84db0c3e186445f84d503462bd459292050bc243ac0c58317062609043eb812302da203c2af811f05323dac36c860682db0db41e883cd1ed610146218c5109c2312a091c12306de203c7b5834715d9048e1b683d1079a3dac4498c6b080a048c9b391371875048e4a18708817301bc01b82cf1952004c09180b915e9048e3e48066823f13d45d98bbd09262f0a033c037059e08340378341123a048c0508ca9002615d42cc81a3088a055c18987d71506047c0888213095605b41af806682db166429c816d0896171c48483cf06da12140f292cf163107969ef92a90b5d05b60b685c8834701c41628908824701bc01b8ca9059e004c57a80b9002608345e3815109b60d042d284ab09aa13d423f89248143511c05040b9a44a0a5ca3440a180de136c01b806f059e08341a08013123a2a0c10a8ca902fe12c405085970aea02e45e380a908f902e601b82cf00de12c40098ca9042a2474530830f15ca061c1628c7305a62e845698ae315a2131456d40a189b60e1c09184790ae60d94932897480bb32645fb8b78806f01bc26d806f006e068c02e8a830056006c01480a10c261fa40f240a1810602e422392490b2621c202ec06f006e068c223803306ce4bec11a825f00ba187c30c85e30c0a0bac50685bb014e258202ec03326ea0834009861306b60ccc3e380a10746085430484d50ac217b45a6926309ea0c7c83e805d059641cc3c48541246e0ddc20f875e8143184c3e383330141097e1068cf8846b00dc01992fb046a111c12f83a3219e08fc1e8861e84bf111c1d684a90c3908d6037803700260ccc11a86130b621f1c1d180a189aa028211ac215041a00dc1b3823507460e8211ac03700664bec1b280210026111c1a184b10b8a010c453940f12ea106c1739264834702141b18a8280bb449c3c48b1b18d618aa01bc03709b601ba01bc013066601bc01b81a3042a017430f86190bc2178c2ef8605041a0bac17682050426044408f8cf9095228340f2836d06de0f5c11a866b233e3d9a11ac7cf0ab61ee413684870a4e22d424b41e5950643cc348405d8346004c01b806f03ca08d410687c900ba0f5c30f4235aa220bac08f925b0fe6084c102836d0bd62a0c8798605017234a42da41e5a88e068e00984ab0666184c3e3904c82a30a2c1644065a2ae2c6202ec1510b7225944844037841a01bc0428a8306ba110c9d0801300ba0bac10a81111406019430f85f50c1208d40f280370b260d1423c40658bea00cc12f835d07ca0ccc25484ab0c0a01940d182d105de0b4489783f3285a2c6a1f9ccc913e632fa177c5ef095d0b462ad942d04db15b459541a38b322904115803716cd019622183e5066616e42d880c307ee13f413687cf0f72068c032423587b615cc1a141e58bda184c17787c7225d01760378085150600cc12f835d0042110c00983330bc60fcc05e84610c360b4430692c9006e18442de847509aa)) (q (ReplayFast.packedGroup 6 0x53e3a18675029e36947ca4025817a097492881f30106009412f83ae804b097405e8595010607cc92885cb06fe0dbc12092e70b2e13542e490d1053208e40a48543032e044401280fd046e0e2c7b583a1140e17cc85c438ba2ae31ac7b540bd89b2097405e838b0b2a07f21c5c25d09b6003405e81f309ee3cfc01080470b2616541c584a717b2497462e438b801a46142ea8bf1017e4ae460e425d8682097205ec4fd0a0a2f2492880bd04720e2a05ec00d09fa14145e484db24a214642cb910909b236c4254861f017a08dc4968b3e89fb136427e450583e60eba27ec4fd09ee0144023801d09b61c5409a9447046e2d8c07884a9167d118623083b5078636da27ec5c9046e1364a2344f783e6003410f44a389ce121ca0a84a30f121e3c385872f27ca44da262c5f3282112de0068a34895f034457f449781ae09f45b644938766215a06fc0df22a24724131840300850c1e18392f288ff12440fb447d836606d4a014479a4c621c2239cef71bc204f47ac44619fca0ef46da445d94060fe221cc0b301620cc452442d385a605a4a0d441f9dce36ec09e8f408837159c4bf44158aa23162202c44707b50fde017801d043d0fd6805843520250fce52788d8879f17cc1e743e5a28a2414a8943df9d92000a04cc04d01310f3e2958644875f33a412e43a589ce0e8e282890528950e8626a8c74871b17c42f98a76870b4cd48d3436584fa1e021afc37514b90d1e48c832283d717fc0f54345890e50ca1a1c8a328290cee63383771941054621c81508673014410f4337818603142dd432386ee125a18fc08b07ce3aba00bc449002d0bc6058897285db037432e42eb857a2362174c19b0aa90b8e18285d285930af490542bfa862280a048c0d301210ade29888ef0b2109d624385dc84bf0e141bf86c284af06ec0644245986e022c4ff42438162200a11ac5cf07ba01820fdc49103f508a65b883e716f90856a1281e4834b47848bb81a4841b0adc2a24205973e2f341f38bba83cb16ac2d480c8829b090c3224149809a09d2037c3e713f9015e594860116a5004e502808b1881003600687c90026136c309800d00ae2c6410a8b4d0b4608141bb8b0680cb00140bf40138c26015c00680130b360854106806e801b0034178883f00ad00de8918842801b003426d8057006e12ac0a48215001a184c0098065240e11a42cf823911b9052610680130c260854037406583be2d34255806115c62c64032897106ea045c7f48bc51dd101be2f68ae300de052201bc4d7001b00340a6803683032f3c46e414d8302085430981e5169a17bc0a641e5801a00dc2ca82150c2629a45a68b0716320ddc0f241038bfe17f465d40bf820602fa109c5ef23a507ae27487848303003441f414d8b1e053458341638b2216ac98a414983d62d7202ec9ff186e022c4d2400d82921354178800d0c260b22006c20d0292015c17886130026060410a821304760b8c05e805d06822a542ca800d09562cfc8cf83af03c501760a48213017a184c17882150476060402b8b4d0bde058c2ca82050eee0cec3a38c3d160e0ddc02e42058bde163a0b1c4ab169a079452d8c5302c60fd20f2cb4d04ae15220c0c4d90291056e75e93d6829308340a4400d895a00340308387020642420a4c2e9042a056c00982f100ae052416784f7040a08ec11b859505a606040b284d103be08d20c0d10702d242ac88985eb048a060459f920b095906063ee92a3139e0c320a4c61305e208540ad93f10026015c0a484d10956077c15f8b0712e2019473e8ee9011607920a4c59502920bac4d24149857e071c12f822918fe27fc61b8b7914d60f9c0a4808b03010bae4b8825f822e000c4f5808b160d08860018d45027a394a0adc25f27e2184c178811100260b2426884ab03be056c0328d2f04410b2608884411631097e009861305e24fc415f821504be27440e3832284bf4fc410a80130c260bc412f82bf93de26145cf8991174d08861108b5c82b7077c0ad425f969a17bc03781ea82c7058c5a6414ba362052a11ac1370469056e0ad89ee844301940f5c6210dba423c4f5415b930a2e7c17682be82974634319412f83d63b6c6d7813d1e71048e09e800280cf0a0c140901680af085402b4065839a071c4dd4057802600dc02b806505e2019a032c06509b2056c01b82f10c262d3420a897080cb00dc17886131686056c009803705e2015c30987c700c9047e5a2879f15b101960328b4c81730734a3d4065839a230a02bc20d042a015c26d811f004200cc01b82f10bda136426a82c9059e0c7c05c8b19047601941b782ea823f015c0a5825e81730c7c01b82f100ae136c2f68b19169a2a2495c406580621824255811f07bd015e164801300ca085402b4065859e1a4c063822080af02e402b8065006e08dc905823b00260b3c09182f1048902e602b8065059200dc4ed80b909ae482c238823d275223c205cc03702220bc418f8b19017200dc178831f0026044402b8065059e16645b4858b0b1a11a42e4948b09a6109c1b78bdd0bea04ba18fc03705e217b41648a0e80cb00dc00982cf00ae048c18f8065047608dc3918863167d019618f84d7006e0bc40888065059232aa18fc013059e00dc09182f103be12c40a582d080cb2c645a68a8900c902e65a680b9160d0bbe2f7935285db17dc4c242c9841a) (ReplayFast.packedGroup 6 0x1236079900f085e12347ff80ef1f5611640a08eec891b0fe403687030913192c0c7448382ea3e6222cc069016212221ddc0f3201e10bc05884590e061c0432586f10ca6120c7ff80e501de03ac7408fab080e37d41dd44898d2a2202241c3f901e6403c13f827b200e3fec2418e81091240240c78d411b8d12267ba8d13096612d40b880271f31120e07080e31b8e3eac0a08881235a3bb2239c227201111661fc80f3201e032c22a84071d0203940488ffe886f03cc8079013085e0fe40058e8101c203940718fff0122371c02c80f3201e10bc06586ff199a22041f6d2ed1f3101b61fc80f30122403a005c0f3201e404c21783f9019602d403b800b1e96016c0d586ef086d002e079900f202610bc1fc80cb016a02cc056800b1f5603a43748dc71ffe00e4036864f0e0e024622c901480e3371c01c80f3201e10bc1fc93da801701dc079900f202610bc1fc80b308e61b7c00880590002002c6e380eb1ffe01c4806840701220fb413182650afe4a8c7fd407180b2371c03890ec88e70fe4079900f019602d421bc6ff08aa102c804928520210fe61fc9010880b016c7a543e19dda0f8480643f981e6403c05a83f9202a0efc942900887f303cc807900b077240521f1cf9925da3d2a1f0c17102ea3e6407f8f7681e703b4079823e87b722040a091b51dd90eee1dd888087ab37d477643cb9f56371c1e3c88102820eee34a8eec875f18142564391a10a35ca1c6c127095a3c621c5c779019205a41278310813311a41c186f9013223221a3c61312ad0d0e2fe8b5e85c300340c242a188864e841fc854d006600843ea41858c260a840c242bb8576252c08b8a4c85772ec408a898a854317240edc2370c3d06160ed84d109b2135c0c2853f017e0aec170899b18920a8461b42e18576135c0ed81850a7e02fc26c895707220b8419185d719e2151a170cbf126de4c2c4ec8c990b26324a15dc18503b6134426b8a9b14da29fc52c82bb09120c8c1a3870f14621cec2c989d9156506160ed84d109b2135c29181c5030a2ab44ae8a9b14da29fc52c848906e20aec9c1821113c50aee26c8956830b076c26884d909ae0aec4ab84d909ae148c0e2818509ae13440ed82e106863c6c3899366868731fc624837118150b8626884d905c231fc4d8811d1e361c4c2ab42e189b2135c291895709b2071478d871316fe06164d282e10d7e1a140c282eb8422091215dc0bf1386337c64682a189120474a1f41db89b2135c30984d10a46049c0ed84052416226416282b105860f6c1f187631076316c11e90d912ae263c2098f0305423c220edc4d90a46076c55f8a1c854312d462441db89b2049c309920b03b60f8411e90d912ae3c1a0edc52309b2482c16282c303b606c4093835b0796439c17a8f1884bb139c8b79414849311d4396420b899a3ada0fbc5e50bce043a0f5c5ef0719070e09b8b3e82cb00345164083810605941de83b91b7505967f783c51b6d058625984f482b3130c27a41038382160207ec1cd1721019e08d93f3022501560428c9700aa0ffc1fc80b5018a111202ac0670b92131c02a40838776370202ac055192e179429890f1057501560339379192e110c26a80830982153402a85cd06de052414c8103010a23d43ef823715ee06c407e85651cc61aec4bc8977130e0d0c4bd414f8ba20c52041c44327421534268867a80cf1614298925100ce11c42504067810a10dc2c2853124a219ec1ae805501060564033925100aa14c40a741598c6a16220a7c1590ba2053a0acc207091d053e0fa889a80cf07dc2c2925107a6020c30b814f086e19ec23a838b0a6201541ae836f020602140b0820b040e1e8424684d5091e059412e858903d60b2c2cc88a50386071467780670ab609b44a9811f068621ec51b4067a4a20f1c124847507a60f5419e82cb24a20dbc22585bd05d6171c2398067075e0564150811512ae045c3d3949d14e90a865d582a082b305644b6850d09ce1cac4d391c512bd0ebe4b48a27281a04545d589f684170d7429880851862082c97e41618b0a494421b867b03ee11d40b0838b89aa46720b0c58524a207dc0a784370cf6020c298805506ba0214103848d04ba07ac6778f3524a20f4c1ea83c7036e171c80b8e0b20ea41e483d87752079020e0fb858524a2040c29f82070b2611d41e983d5076210dc33d80850f4213542118161280a16641c591ed0c12182c2e380fd0b7a0d3c041889112a5020e0418fe31b66008c73a438ba15218243a8861e82c305842cc88a484bb07c42c98c8283ef16149288531094107ae2f581f702161e820acc96d02b225744ea89c70be617f43c24159a7be120a0a7c49524a1040e2ca93a4817b02f42a685330a6226ac1ee40bda4a251e2051c05f00fa10c433040838d063c32026c4db004b009427b804700aa008405e81f3009a11c49e9859311e1013601284f700a2013428284d5017a097436b80210b2a011c02a80830b2623c422588a502ae028c0cb910d061e071416581030bde053c286872b0d720b7463a914a829f487c5488a8503d62a9a081c38d224e1cac3c4850d19ea040c576862481ef003417a402589b202f429f83b102e207cc041825d24a214c42e580f7004a4da423a846307a60f5428282f70dae097c0ac88a524aa170c0cc80a3186216f42ca85930c12182c0a7857d1a79)))) (q (q (q (ReplayFast.packedGroup 6 0x12480980511f5603cc8078503085e0fe4065807700da115438086ff0e0a194c345800b1366023c00080390022371c11c8fff0536024a005c03f1dda01447d5800b016205c40ba8090807f03cc8078049202601447d58503085e0fe4065803f02f202bc804805313ba023a029c00b01e6403c05a8403080e19ec806405180a23bb40748dc700e204f40728f4a80a3002c024901308d63e640d3807103ea02c405980b50a763a0403b80e91b8e00e40778fff01e6403c0249013085e0fe40c7866f0c9209fc13d8653200e3fec147830504b216341318d432019002e259800b00a63e640468e8102ee3bb402880710966002c0298f99011a3a040bb8eed0202152a046c0710966014c7cc800b02e2038c7d581731dda0404173812a80a702c40298e8101c2038c1e5405380e2002c0b8810b0162059c1858ffb00f63314803893d0092404c0d680531b8e03a47d58179015a3bb2029c0f3201e0124809842f07f200e443b400b81e6403c024901300e20fe406580531d0201dc0058fab01d203bc6e38fff00b200e406080e51e9603d499f8f99020a03ac046900701b2194207ac4890ced03ae0748dc700e233140c3813d1dd9039608381328183012480981a707c5002e0298e8101e6403c0249013085e01c41fc80cb0a06002c803892b1e9602bc07a9008815f102c4ee8d128017012480980f3201e07140298e8100e202c400589b3067e3ffc0758881020e04d2005c04920260684079900f0a0601dc21783f901961a2434687210e0e13ac3b984550c4616f420390b3201a163449e800b0dde017c805405381e6403c0249013085e01c406580e101ca038c6e38fff1f560164029892b200e0cfc13f89b30d1233341f6405381c60384440404983aa014c0928fab00e202c40708e81009205d40bc8f991dda1e4c056c045015d0126024900901e6403c0708e8100a601c40928fab059e344c3288673015a24ac66288b11e9603047cc40ad81d63ffc02981251f56401c1a8833f12c5014e0249009024a3eac1fc80f3201e014c7cc81d501d603847ff8e810082102c26d87fb200e0d4419f827f10fe2e2c34b842d20220f44805405383aa05c4024900900e204947d582cf0bce178c079900f019602c407580e11ffe3a04020840b1a26041432b86590d161ad43fd9007067e09fc0e782a5089e0424202868e809301c40928fab07f203cc80780cb0496371c07580e100923ffc740901126620f5c805805f085a0bb402980ad1dda065c01f8105011a19440d587fb200d014e0928fab0496371c02480e11d02404417683d701d601c41fc83311256014c7a543319ffe3eac803835123ad0bb603880b102e205d40bc8f991dda49cca0042cf833e0674803892b1e95092e03481d588e6049605a901122a6145c41f84aa820b01c42f385e30bd202cc13182651a963fea029c07100a603a407a8faa80a701c405880b31b8e041409e8eed0202014c092812903aa0b3c19840f582763bb4056c00d020236c2036c06d01e6403c203900d08161254804407180e24042048c67d1f3101c603680f3201e032c07a900b00be10b41258e8100e203ac0748fff1f560244804840b008202b480390150b7e124c38086f10ca60bb425988b0815b03a47d580eb1ffe01dc1fc80f3201e032c13f819f086e4722048c07107ae03ac7ff83f901e6403c80a85bf0b922bca038c24b1d0203cc80780f5201610b403680b5016602b46e383591f5617047ff80710496371c74083f90912100c036824b1d0203cc8078407201a102c80491db015a02d405983591f5617047ff83f90e06024422991530b2a157c579409181e6403c07a900b085a0fe40484359838a0412176c0cb016237d4047891707c1092e03680e101c604120d5c317067e21241a8887c820b3eac1ed8dc681eb03d420e8e8081eb02d4036933120120fe4079900f0196102c07a8fff01de03ac6e381ab020a4a7c4fc900d0c5a1ecc2de90ce820b4024079900f0816021c80a806d07f2032c9328105201a109c21584550a0222a441f8847160d06ae7d587010ca611641ea410589920da426b90fc81eb01b4998900901e6403c04380b5202a0a642df810507a2371c07a851721be0e74806929f09924992082d23f0ab21fb2038c3f901e6403c0659015031e16fc8e0406d80da03cc80790130a063eac07480ef047d01b680983bb20161074740806d1f5603a40828071201904160748dc7007203cc807842f07f249a40778fff01d2371c03b805f01e6403c21783f9019602d40588403081612348048ffb06ba09ec1fd857f020a45ac35191ab275a069c7a592eb1f310416132827b00be092c0f387a1091212bc0d381ab1f3204147a5406d80ee017c079900f07f201b417683c71b8e03ac21b8ffe80db03cc807842f07f20f1c6e380eb1ffe09fc13d90071ff601b4381870122f61bc43298483201a0d64203849d0d8a0fac24f8f9909663d2c184816e890703cc80780cb0166163424681f325460be413183090906024a246c403081633bc1ae9008878f01a40e280b1078d11ce05883ca87c706ac1f144378b7e405220ec0e501c208fa1ddc0f3201e404c2178437077640341b1848d1d0203840728dc71ffe09ec0368ffb0e0633bc325841d08e512368098437077640341b1848d1b8e03ac7ff827b1ff633bc2c684d318a9) (ReplayFast.packedGroup 6 0x50848ba8205100a205c88240d389ae00942c28613001a00e44ab8127095a3c8a05dc9cd13620f9c4cd409f82da00e603980b508e20b8425284d9076214fc2de800d157e049c04082f51e123c147858edd0ee6211c01c4081801a0d1a039c0b5004a081c039920b157e2264224828b27a602042dd938b1602085c11c823706fe02ec05b81bb038206fc0a786130f8e19aa040c07324160a641458449124202d400684d7004a2ae42cd84f10e5a23e4040801b005200b403f81292482065c116823726c6030480a407389ae009455c850f01a613bc278939709b2084406c87df013e01ca06cc4d7004a2ae428780d309b208442d0939709e21724296910500e5034e28780250176034c0fe91ff066d034e05d80d901b902ee06980bb09fd0376012833681b32aec26b80d90a1e003405a938b23fe03dc3da931311950366288937881a72aec8ea8378816b1474289851f05c101ce30980050fc21f0c49c88cd063e243a012c4d70a3200942e485310a9a482c26c851b0a3e01cc11d9109001a1ed40e14073804a172423b851b0a62482c2a684d90a3e01cc89d88ca804b14c4012854d09a2279a012d4250b2e1f7c2c985970a62153490e859104de009411c8149045a171c2ca82410532003411b80b521b2049c00080c112ae1f143d392950ece1a9413340c180063c2c4748f03082a3c0205ac5970a62153490e8397004a02d430f8185037e0e3205ac0250a62153429f85bd095a182c3da82bb00063c2c01188e8815f0c941a740ad83e64f4a01fc07d086200fa054c2832001029e0068a328127139c63d4091a4a20d02047c2cd22724ee2046c5f10be62892042c957101501c676085511d69017e1df8d6a80b34c6478f4053822e045451240518a5e153494288e48097172411c854d14820d9c47840498066008410f40458bf20d0a01ac0b7037607dc01a40418612282201fc76b10921ab201cc7030e6215f2008c4490191002e26a84f4800340440208e81008a371c008900f00163eac0008521007e07748fb81b120263d2c02483b1079a0f4c80583f52012127c01c4049808a371c0058fab000200448078521007e07740d88f4b027a3bb40ef801916dd00fe0058fab0322002c7d58045007e371a022c011201e002c7d5901107b24c6a020c00b1f56064c008900f00163eac000804103ba148480840418082371c02c8011201e108c804800b1f5606640d781b5036606c47cc9013200e3d2c03c813d1dda459c0258fff0806106406b827f201a0d5c219865f0d890106008900f27660f64808401180163eac0008011008201146e38f790c76135c3ad82b503bd0116020800b1f56000402281dd0a3a4042022c0410022002c7d581b3036201147a581df027a0d2c8b38eec808b01040088049276643640068347008901260058fab03623d2c0088dc7027a3bb426b804a8083004400581931f5500fe776813d02723d2a008c011201200fc0629011250a3a040058fab007e06bc7cc81b52026402c020844b1022017c7a5849f009240346e3813d1dda06cc02880b700a603140698191200e3e6409387eb13b6443443382f90afe1a747fd404180163eac00880412011012620384ec807f4044008900900be3d2c0058fab000201246e3813d1dda49c4000800b1f560044804805100be3d2c0248dc7027a3bb49378071256200fa038c05100163eac02f8f4b0002004480480491b8e04f4776926f25b60772036d4030955017e00581391f550146008900900163eac11f8041a1ba4042008c011077e4052008ce81081601041b7844b00a2017c008806d010a4034213835706f60034014801b0fea04a408d8eec80db0a646e3805908160104069800b1f5634c4029822724d21924327864b0a02194c3838d130eaa115c0b882630b7a47645cd8199200e20cc85c401180a2371c74086e10021017e0288dc71ffe3a04244840b0caa1bcc3aa826304ca3fec0f987d70522096c806857f09350146023823900a1014e21786e52025014680a800d1d02102c069844b1ffe16fc0288f9900a6115c38086531a2605c4a0085c907de3bb2029c00b1f560004216842b085e402c806901306c61d6c10540518b7e001420580d300163eac0008051044a116c22b900d0a0210a421780a92026401c1cd8481052205c448f8ffa80a31c043298d1302e205dc022c1271dd9002e000800b1b8e01447a5813b20223bb40538049008a19e48059009201e0d541d9842d001a037480a805f1f3203ec0368e8102ea102c0578d1300a60ba404785030cb61e8c7ff8707044901b60288f4b02763bb40058dc7008a00048088049201219e480780a720160ecc00680dd00be3e6407d8079085a067402d808d011e01b403891be811f002c11c8dc6811b0004201809d047201c680a8fff0b7e037c139824680db01e480a8fff0b7e037c22b827f04f61c048038ffb0cea07cc139921b221d017e07f812880a7102c4114051a5da002c6e391fb202227d40008137003a01cc1e8900b00be0f64807842d01ba40541d88031005200bc02490091f323bb407c81730336404c28180af1d0201448ba900680a301e418b87b722c63ffc7fd828704e25064361825880930f5c11c8bae807f0034093403986aa1fdc1cc40118c9e063a005c069038a050477691fb11010006058805100023a0407083ca8003)) (q (ReplayFast.packedGroup 6 0x135400680950c06003c47e87ff00ce233a007c00d001e01e403e81a10ff1003e007802f09b601f403b807b0be6066c3e888bd0c6e1aa437d826910de103c14c87b111bd025626a883700f2215441e8a9d105501d608d8b0e805f00bc26a888a805f003c3e6807900fa01dc03d888325161c74354826a801f01f403b807b012a135403a80d902b23a245c6800f280644c461580f3005e043442c8260801f025403b807d02b201d45c688e11d3a031c26a816f1cae03647568263012e127c7528eab250a3a840078b8d00ee01f498c83d10316048c6a8400f80ee01f403d8e89001e02942a7855d1d063abc111918b22ca4c5c35886471d1a49f414f8d51026239ea063c4d500ea02540ac8b8d01b201f403b807b1d12031c0628335005e09842d4807700fa031c5c6816f1cae3ab4a2e8e9d088e05f475241598886036403a84d5012a05640db81830c06136ca0180f308b9060e0db807700f6238474284db00f601dc0db816f1caa3a2c62d8ac902fb127c04b415980ea13548ca40d980ea135404a807900ee01ec06c81bb171a465472f40d989aa47c203ac4db012a13540be809500ee135403e807b1d122e34184825502ae292403a919f1cf603640ac8eac81b301e403e807700f610f4754850311fa4f2c48d4075812a01dc03e8b8d00f63a241848e9d02ae095426a807509f6060c75682ad01b206247468e7b067e222c272888e830701dc03e807b27da3a220bec44300ea0ff467f8255036e055c1554097910e23ec18c8860812b135404a800d012e01e403d817d0306219418187fe830701e403e892f251505f603c807b0322217204bc095001a01e403e821110d6240440392a50d8e1c7c94588d4812b05f40c68095012e01d403c807d00f6060c26a94870339060e12a8311065e07920bec09709aa03641088825030605f20cec2731f35060e03c807d00ee060c47e8b0f25160ddc96041838bde01f403b8183258a233a0c1c07900fa01dc955871d0df610441bb882a82fb01e44898901153a235206cc07900fa24440d088e6806f05f426c817d033a04b42528019105600dc3ca811709a24a9c3ff4037825a129426b803709a201e403b811b254e03643d687130d0e060a01bc07900ee1e944608037030506760ce818e83434b0c945419d833a1f040be807900fa01dc268890d0e2e238a0cec4d902fb05f4006883710561f9c0cdc07d00f24a2c38d912129f505f641584d5107a1e6c03c80770392045c0be8681224244dc418419186061fe20c7c00d1025061e078851f16ae20ec45081de830b049c1684181858606040c285c928560c9469380f103ba08cc21f41859a4e147c9bc418185864fe43f8417999022aac4ec417793362e7c0e58c4e80131f4c76e8fd31fae39cc7c580091fa1056e0ad841e816702cc0588ba282eb0b74515417383a20d3a008c1b5002105b6320830e82cf06d439b414f8c0611e2029c05312ce046c4a4413d9392047464a413b8a8620a209ac0b5059904ce23e918882571cac49341298c0612fa092c03d16c904262f7862104261b049f741078236502a082c4d309e90406905847121b22c04252823d01ff060417040f9a7360dcc1ba8995022a297207bc595068103d699b81128177118405d40578bf6015a079c1b9060d005e0eb801681df17c439940eb803a10f415e88170ef210943d740e581da4c4a028c5a500a1038679483c11e2d037e1d4921529c5034e302861923fe4e2c47283c906b6235a025c383284e11a40254013802626b2066c0cd2352340205dcff31fda0edc6e0407195362a340388a6c816b4cdc395409f894a04b2039c605271624cc117883880e34d6c518402589a2009201cd077207a382c83a90170862125a012c039017603bc05d80d30072135c14a80df004a4b5c07a80eb01ca182c04f8073016a14fc2de800d0f0601c42bb87410dc62bc41de8d6f1aea1d846ad40718aa201c476b813f1ac1037e01c80bb01de0a5401c80bb01a602d404f84d701ea03cc07780eb01ca2ba41de94ed01be1544070813b1b5503ce07280f3072a037e01c80bb01de003406f40f38072003426c82ba81d7135c069809f007202d407580f281eb442409b40f3a21204dc0bf40ef89ae30ca072c0bb09ae00e461980d3013e00e426b80b501d644240e18039263203ac07280ef046e1c8a077c09f016a3f3c0a08df681d700343c140e5813e00e498c84d701a602d46b68ee3221204dc09f8eba81c3320c6be40df89b21dea06ecaa301aa033473f849f1ca5034e05d854d0bbe185c28d80d281b344dc9f0837115d1034e01c854d001a009426b836b27164c6404f85c909b2173c0a4812705762ba42098a4b05fa2f4a05dc09f0072135c012861301a6036412680bb271615342e78533075502ee01284d70c26136406c80bb001a255c01c836f221253b407080dd14da312461b895b14ca037c11440e192ae28c46738c9912b629945c180df8596084416940dd87ce455c63f40d9804a135c00680d30b92038426c861312ae049c01c809f01be302c4c98be114b203741b780d91849038696b82a081bf3c9479083c51add03761508149082503664ab8f6309ae036406e82df0d7a1bec175841081bb17648ac40d988ce1c3c4168a6481a7136401284d70c26034c05d800d013e00e405a812712ae12b47748b3f038e) (ReplayFast.packedGroup 6 0x3dc3c34023801a0afc2004015929a045c52e4009801a00248a4816e8013002401280150eca22a49358378802b005400481bf037602dc10380250a2a13d400e803109aa049c01a90a913ad005600480c501a60094082800905b616dc0128a0d08f5002601c8015009605241d8800903b6182c29f85bd046e08e430c85df0a9a0f246fb906100463a42004c03903b6002406982c30422009411b8619107e177c2a6801500960f4c0ef919f009a135415b91b2802b00e402781da8013002402780d300720b0c108917502ea012c01c82c3172e0ccc05b81b90a2a003401c8211046e18642ef90a90a9a049c02684d5056e2f22004c039046e081c01c80250c32187c2ef8f6f0472002425481370602346a004c0290c32177c2a6803904723dbc30f82070562034c11582c50586003414c8211004a00fc1d8804b07a6027402a801504be049c1c98a3d25da000400480c10526050404b85511281005601c82392806081c15880d30456084429f85bd1efa2f2c19b85bb22e610a43358d1b000224f400a403f809e187a01cc5c9007200fc1ec80e4807f00e401f85c9079a10f491a938b01bd00fe01c803f009e172490383d3017900fe2bd8ab505e600342e4844b087a084430580250a7e16f4051854d24a2149409983b1240e4da401f8bc909aa02b476f80cf014a03bc0ce811b074103be136811f0946046c51b40cf8ab603ba052c00d004a033c0878a2b014a2b1c0c186b7031e062a087c5f1001a131463a8a56819f122c96740ad842205d201fc13300724f442e4857b040e2ad417980a324a2033c2a685e70bca003410b8615024e00fc6a3817f000a234439680eb021d00fe0068039026615ec55a81270422028c2e4920726d20ec41799251019e02b421e860b004a14fc2de8edf066e16ec8b98279025e057c5698b0f039a05fc01f822082bf15ec55a80a324a2172401c82f3019e04cc1d88211240e4da421e8edf066e45cc2dd8279001a049c0978025015a112c305853f0b7a05fc01f8003044206441f8412f801a049c01282f30b92112c305853f0b7a03bc097817f265a15f439886d10d62193c1538d0100c635a408d8a2a8267013c01c40ef95a6018c58740cfa31204cc19b40a3807217241e9804f804a12a201fc57d0e621ac4011803f1b5a36bc99692f0807f1ac40cf876b019e37ac0518de8807317248ff86170bbe153427c861f04764e5c077833722e64eac0128a0d025a078c3bf843d1dbe0844027822f0c1614fc2de821d007234f40af83b1004637bc6de8e25007e387a0afd1ff272e03bc0128a0d0b92185c2ef854d08422d8a077c15f0c2e177c2cc854d272e47fc37a861f0476172401280ef08421c5439f9173167d03be0af86170bbe153410b800d25fa00c4077838882bf16649cb91ff0dea085c30f812d001a08449038ba30a2a066c0af81a1024e013417241a18c2e178c2f0810f22ea50120cece9f1c1a008c83e419b84220ccc02a8bca832347a412e89bc807300e483d418f8c0209d20c5cbad031632e20c6c9af161d01ee03d81bb06f1031e09380c6831717f4552418591b2080c9ba418396462b2c4d78b1282fb14c4a148255247a206c963417b85e606020bac16302df0094006808d02de28ac5508a1e82df2054006808d161e2a84569416ba1de176c96741638b2a184c00680251ec62d4c58c8a3516b214ac3bb80571652121ca1685dd12ae0d04566415b83760c52041c15b02fe020c1e283b920fe35b20acc5df228d04c62ef854c801f003c1cf40ab801e02aa091c00f22a100562a885790e4e1d0400a91651011044e5159233158d04463d4837306bd03be26d812681d706e40dd9402813307fc248826080fb167c23d4067967201841d8951a80c32ce403e861300c233ac57989970c06451c66b8603001a2a645dc806718f9018659c86130132018407580ee81ef42f49e040ef98fe003440a8a9a81d7180c8a386030d562b5c00681eb154204445154099813203ac2ef86030a9a34e41b7934118fd03ae0758bbb004a33640068a9b00ce31fa075c025001a03ac5218a2b14e6073407740eb8be600940758b0f15422e92075c02501b2547408995008133048c04c859501d5026604c93f90b3e23dc0f680f70e5a0b0c0b940f791ee167c07b87990e5a06fc07b859f11ee07b4012816b001a451c9bc82c3112e06141a840f78c062cda04cc8f7004a165407b809909b9048e8a48c0a81d7167c47b93650a1208243b680eb043501f659c807d021b184c59b40918a6249440b1838313cd01f65758603228e2b5c30186ab00fa00340f58091021a0446a808b0e821b180c03e800d03d602440338113188a31da048c6030d5600345508a2a80fb003451486030d56003403e8091161a180c03389af19450246563806716e901f635591470b7a5414086811100a6136c0488a3f04be0c5c08d807c821b2c34a168b1c80fb2c3c03e80628123084404840d982364fca063c4ab1e0d02965158a4502e9025e837855120bd025626a88d880fb2c3c617845318f901ee21d825680f353341c5407788a60972017c48109c5003e418802f215a003a01bc4c104a500be3b4877d001f003c01b881c801f00343f3800f038e01e403b811502f65114340400f8f36003c0c7800f0be601e403e84d5121a1d7438f928b11c5003e01b84d9005e))) (q (q (ReplayFast.packedGroup 6 0x164c8a6837c808f006418b8027012200340398211008a135403580f3008d01ae014806f062501160d18f63008a2844035406f809e01cc0068211034614a40138f63012200a418b82cb057209dc043806f009e038406f81050f15011e0278073001a08440d185290122009c0148313028e038406f8047097605540384047809e0384063804701ad01be29480a501de01ba048c00d09b63e8c01c8027062e0242035c06b161d0276197872c8123134c02780190422068c8c2913d222a44840488a2b161e04341ba8c3e812346140d18a9300d72b4c8968082808b03e489580c08053003412a80730422068c29491850482191403940278572009c26c829709ae313417185c8804f0ae4268804f004a068c26b82f10482095403985c9089611c405f8c3d0ea61bf420680ce80330064268804f09b200a401c821103464d9415e850908da31342328477017e0e1c14880c903a60d3c0578027020606148ca859306fa159c090401980520844258801902e2136c05f8387008a064c0ca93b31415011615e903f030200e419e82631d4608ec1178e15203201ac1b24019805200640c084b1007208441a38127008a3c541c3948906b6108411d8390808b00e40d18375015500a6006821103464fdc0148347098a032c9ca80ac805300a4039859306fa1654022850908964d9415e809d04a22e8c55f8255048213540b9804f062e0244089409d816600a4039859306fa0af413b80bd001a481c46c84d909aa064c0b9804f0b2a02bc18b8509008a112c01a809191da0244051870d013900d65158035158d02f6059802900e64d9422240b3a6ca0af40594029857a481c05e857f0a124d9415e846308ea294c40b80d107e6061412780290cc503460b981930f0e09da05ec211034614a49b282bd0b360b24284920711ee112c231859d0192034426a8173062e013c070810501c6154c05e88ed0149034647b859d26ca142423180c908960af490382c90b3608440d185290afe31340c282410c8202bc2c188af038a07e40c3875302da094c38f872f0bd2133c070804f0a1603449ad80bc80e3013c03980710122032c38e871f0bfe0f9c3a4878f0c524b8c2c3410d8c263212017c613005d0416309892881f3184c0bb40718c2601c2042c613010903de309824481df184c19d40e98c264fd2072c613045102fe30980be81c7184c69c40e18c26158206fc61314d50366309885081af184c63840d38c262ca2068c613196d033e3098b068197184c53640c78c263102060c613173d02f63098c4e816b184c51a40ad8c2629fa055c613163102963098c668147184c5c4409d8c26328204bc613159902463098abc8113184c4f540838c26269203cc567007101ce3098b5880bf0dc401c404184ee01040cb405d823a0bfa010c02100be4e5c02e84a5007202242e780732631017e010883f272e351c02e84a50072003426b851d1866221498c823b010500869cb84a511724e5c00684a50042017c024949480bf20fc02e823b0469017628d939680434e5c044851b094a017498c85ad245a4e2c252805d263216b46a3800d074e510c916803927f6135c01084a50072003426c939b01f20fbc28e8571043101762528039042222e42e7402180420bec02f8d70804303846bb401d803e0074010805d05b239aa033c4d5009d0186268804e80bb007c010853c809f013c02e810d025a12a402e83b100c22cb458e84a31619013e56b800d009e28a202ac56b0071013e02e8b2d00ce013c58e81cd09ce298c597404f80ba14fc02a84db00ce17cc086804f165a2bf40e68ce5023101b626c84a880cf015426c80670219017626c805480b70dd401c405592d62c744698b0c809f2cbc0048b34809b005c417404b816a4512023c3770979010e0a280d90cd900fe26c805280730034510881515cd00c615c8c270e59005e00b800d0c063d8c94e4017802e180c40a8b18805f149c2958d08802f180c25b401383f6320a008c327299a005c26881d703b2004ca58832d0021004e00b81d72292184c2688013064e076485e800d0bc6433433e8169003a00c404d83ff12ae02140178079042210f41c78413160d00be309844100b9005e00b89cb031242f41938017261e1e1c14886ed002643ec9bc85b4802f452419380170272184c2558327299a42f417b800d0c460cf48ec816703ba00bc09389570196038c6378ebf1df635cc793805b035209fc436831d0d961b3432586b30156203422682a68027168c01f80130ffa00e40e981e48073004c1798613038a00342ca8039146900fe00982f30c26003451a80130b2a07641798613038a00e62f98b07168633545ae40138c26003441f8013042200e411c940f278e024426884d512ae031a01cc00d0026081c6419251284a165411f82c1069204e42d482150dca07440e9824300da3c6446e87b48027004c15a935525320ca4195890901d20792009c613107e2d4c2ca857f001a0cf401c8013278e40ec01f823f0086011c74d821f09ee03440f3903123ea1a6a01fd03b046207c41468e0127b240c406b91f50d36278c5098a1903de46ea009c039001a01240a48e9b002600ac00d821e80270abc1608871107e184c83085a90dca0794374906f03a23db424f80128073165441f81a3107e184c0de40238886008a01ac70d161d00a619386db2782) (ReplayFast.packedGroup 6 0xb426c802f05e64a04010800d0f4e1dec2fe8d2706a60d341f78299062e189c02a8758805f1364040402d801a136404f8346805712b41d78618804f0ee401c4025878a00e2011c3bd0071007e1df8038803b0ed401c401b878600e200cc3950071004e2b8803880230574027400f931244e479d400586e600e2001c003001e00149fd400f802e00142ca85a1001e0b549e9859f0b92004411e861901b2004c4264011804a00142ca83410b3e172400c801103c204ea008c00d004a00142ca8341024e003c16b814b0b920b1416a93d3002218c4a6680130e5900460328010803300142e485a10b2a0c9ca5a94b1058e533403d400f800a165400793d30b3e172410082c50fbe0044197815a801f00142e482c5005600440128595068202740074011813a18ca007c033003e0c3426585cc800b166c012800d000a02dc05880c5065e00442ca82110ef2003c00c84db152a13540ab87150bd20b2c2f185e703d60c44120801d003601ca00ec6170d3e0f4c1b6882080370df40d1802f00ae038c3a28c3c803300340128005065e00442ca800f018a02dc2cd80170c66171c2798f8109ba481c21083ad041e190a009c32f0186248c0dd930e802300142ca832f0186248c0dd930f01864a8a002c5a10b36009400d88a508be00e40088595002608440138b6301e2039c07682770482001400c837d00e6068c2b3820c803300e42cd80250c061864a01923f00320e1c011802d0986007200cc02509aa2922002c02516c6039c13b8241235e03b407882110072166c317801925d20c1430c9319005a00d4011804111760012011c031004500d66b283608063003405d8031127e0f3c4df403188360832016c03902e20e1c1c088bb21d1009e2cd9276802300449e0843d0565004e00d88a5008e004a011c999136e27044e28179130100760b490ab021600b2009c01b114a00e42cd837d00e6004c0d1856713bd006e40f801b0056003410f800901b1004e2cd800902c5003e01b841717e5000e2cd8025001a188c2de80270012180c001804f0062165421c8013003a16842cf80230252066423e80eb1166026430b804504c60124225869f0b8e01bc1d883d908d20f4c9d580350076137c0e0805d001e00f46e28dcd1b86373c06d827b00c500f69d58f73007a375c6ed8ddd01b6018e2188122807b4eac01e8d9b0642379201ec1e901b6048c15186af0d620fa48c58e29120e386a007c00f00c601c403e9141007a04fc7a6407d827e3d22038c27b0151018e09f8f46801f003c142828104fa408a007c0d500c601c481290270862003a038cb65027e00f47aa406381aa478490c918b007a1ac40e6813f05523d6a02ec6230a161cac38c874d00ba01f403181a500e242d4899930d185901f67dc8faf1f523eb413f8ca680e3018c19082811fc63f6c6538fc280c73eec0928fbe80bb36ac6d68d95064236ca01dc03b00ba36e46ca84b51b7d01760318e211be237547138e3301b610c49bf403b8c0618cc18b93ab04c6166c01285bd0076017406a807d00e201fc81490411ebe41147ce828103d200f407d869880ff0034031803480fb01f48028f97096a400a03ec0d500fa406c7fe902104f6329a03ec00d086a018c091827b0225017602e80711f6e3e1425a8fb280e32d94658803d0aa2048202ecfcb02863ea42a88b228077098c012800d0b7a017413b8195007601c47d88b651f8900ee01e803b1e1d01c6006803500c640745b2904280c713840e68ad480bb049c04d886d0d4203340388ea71cf213848f44049a7f601160138603001a166c00480030b2a11fc02483f705b214f47354031a292009a016d1130bd5000e26a8002800b003497e4003804e16542698045001200340938031003600b403f800526c60e3c79288270006102478b403180de00c412480310b3e0c6a018c0270c0600942cf800d016e02c427987990c66135418b807d089600c4038806312c500c603780270c06185c03e83d9016e171c2258025001211f42ca84f30b3e02c43cc803109a6003402280eb09aa166c26785e9029e22ac45b8633062e030c6a381eb076212cc3508083276a28ac5638b0f023601740c680031dca28040458a9e81074f9c2cd85bd15aa0374680864d0d6a020c153827d0b66054a041c72502820f7a03ec0270c0601bc004859509e6167c05b80b10f32134c006804501d6166c26785e9029e1214319831703d620fc2e48299047a0f741b790c726822b4a038ca2b158e06344d4406f804e011e3018617004a12a2022c603001a0afc554403189a6009c301859b001a4fec018804511124972018c2b927f611d40188094808b4fec0128027001200e403e838701da27c2018c59503e64dd2013c0270b2a01ca014c00d0169009e04b80270b360df4295800d1ec605340444027801a08448c281a30b360df429582b9004e00e490385c908ea15fc0c284d50c4227cc10986c101ca465c07440278b3608440d1837d0ace034c1a280aa804b008401284d7019d00962ca802109a2013c03983e701c6100c01281a3001a166c5da837d0e9e1ce489089d9007213641a383230106226445b80f70109006600680910052009c18b8019008e0cbc2ca80730422011443a803080d7114401c4047801a024418b804700d650940be406b8b260df40d1852700d603bc109406b9ec6)) (q (ReplayFast.packedGroup 6 0x160028043002b016c00a400592de00144a2800880330144009c815001100060048001003a000c0138b4f009a2c4408d8b2101fa2cec019802e80030074001800900022c6c2fe8003163601442f98b0b00de1e140198b0e8003153c031801300020dbc00a4001803a481c162800108d23e8c26d83dd11e24a7c29a40138012004c1bb8015820e0022009d38915f500260148019003a000c00a8a2b0036289400484db14de01ac61c4009802a007400480128037006400a8a2b039a00a4011804f024e014c77580210036007c01e4021839a126479b870b0049005600e80090052136401184d7008a00c408b801500422542018d157004500a6013801d0006003c51b8013944e006451581cd09ce004c283400f801e0072013c009003900862438026803b003401480210236014c58b84d90236014400e803a8053005c0148a2b146e006451381cd012500a601f8021801a0084513942d14490086010816b00522c3c26c80428053205458b801d839a17cc66a88150081005e00e8029002e00860b58050802f008400b800a80530074010800d145600645138a25039a44dc389870b0dba1cac52884df0cfe017a00ec0290042003401d808d003900a608d80510042003401d8017802e03d200ec029003100460e68034800308f40004007801a00ac02e8b0e80030044018801d0096177c2a68009042200e400382950002157a00ec031003a12a2008c065003a004402a804909460142008c04b0bc6019400e800d00e228ac5128a27039a2fec49a8949062e00dc1878011028e0e12038c065001a07ac00e806f0017002c587406f817220545854065801a001c51b80071656001c9c48b1a805700ec006816b14550076015800d00621364093805d00a60072015c03100ba00aa031c07900b60bba014caa100510086010802880130024014400180020542030cb010051017ea01802880bb129401440598c2e00a202bc605005101560008ad480a30004569404f8002077a026c00115b5012e30c80288093000456c4047a3fe00a2020c04100850016002899e808700144b3404189b62be201ec6710a1900de0008955143d00ce2748060804700144a740198002287a009c72b188a28b2002cb0b000a0064009804b161d0066014800115a600145878b1b001a180c04686d4800b00a40108b1b001a28940148001000a2c0456985f3038e04543ed8b131582291c18b80290d56178ca2a8ab0801f04040144005801e004c01480091622135c0028af880270034512400f801a28940008b1716162b4c0e38115001e003409380131626006402a8058802700a400681270042181430b851d005200045698eeb00262c44108805113d20a740508eda801f000400681271dba3c1c09c8a1d0a2e3ae4784849f1e0200ac1d6400180520bcc007881500462c3c02480070002003c2f98033134e2684683899c8067003400080070046010c58781270092003c08a81c91dba43ec24085b8800f20fc014400180524524019800109b607140078007006e00f4584808f163500f60198037000e000426d81c5001e04d46214037800e00040eb8b44800f00040eb8007161e003c005d389163d001e0148839006600040eb84db000e013c0e285070e5242bca25800b20ce114c581403380862c5c40a800e800f136c021800103ae10f44794001808e136c1a98149000e065c364806716960d4c1a68029051220e4020822b0002027c41f8161228e177c006812d006600b411c8d1b067215442a683c91ec900ce11c8f6a800f00a41a680330612013441c83530512010c0148159000d00ce1a68353051200a441f9192801f003400780331445003e01491490052003c0068047013e28ac0218037150229f422983a5250229e201bc029007a011c04f800d008600dc0078a2b00ae49441b7806709c22cc42298a3280af00a40068043014e015c9408a2e80af00a40068047013e28ac229800f074a240c557403d8052003c0068047013e28ac512803d1291010e0bd8028806f00a402180370012059201bc02900ae0034518800f008e027c5158037014e114c03b94b7007a019c4af40578052010c006800f008e027c5158a77001229f403b91491501010e0068a25152e003e014817b00520034538803314be003c1b7837700862a1a007c029001a2a2c9408b2300520034023809f145629c40198a5f08a6003c4a882f3107e2a3c1d1804f89ca019a022c1110f7500ce26d8033008e05941c1804480934a040144047805204b401184a8808b00a4021c131228d00ce014804327ee00ca01ecbfb146d00ce0068a33008a011c01e8029001a027c515803312a220fc251895e806700a441c800d024e027c51581c9022e3b7441f8f0b0d9e158c0198f08808f00a4022800d129e0bcc014800d14e2027c515883914f200dc1f28a80808b00a4021c12d09ae12a2020c00d160900f61798028807701d45154039907200a201bd14900510096012812a806b046c021403396462cf42738b548063187c0144005800a0422017c5ff25b244da014c029102a02aa016cb2309d211ba013c05f26810046008830e8047008c006802d016a05ac055402389b2027c94082f3001a00b4093801d9e16007477f92151e02008c0138d671e0a03b43cb401d803e0074782935f1e0100b626c800d005a0d1c28e812c805b) (ReplayFast.packedGroup 3 0xa000c000804700c2001a000c001001a0014007801b00070034005801900120044001400b80d2004c0058003801a006400180170bde02e4585400b800a0034004801500c2002a001c01d00062c6c009c00d0025005e0068027001220545884015802e005400e40178002005c5918b130946003400dc02b1625005600a8004802f00040068009002e325400d813d02d5006e00e8027000a005c0f5801b19ee005602e80148037005c2808c9509b6019c62f802d09710056002804708e203fa000c00d000100160068027002a015c002806d00b1005600a8001162500560008015168d))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28902 : (runProg 6 (evenMask 217) (s28902,get4 s28902 0) p28902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1.H2 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h27 h28 h30 h44 h46 h54 h61 h64 h76 h82 h84 h91 h106 h107 h110 h116 h119 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u55 := (R u119 Z2825 119)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have good : Claims4 f s28902 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4284,Z7579,(R u1 Z3 1)⟩,⟨(R u65 Z856 65),(R Z5278 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1923,Z5680,Z1923,Z1923⟩,⟨(R u57 Z3032 57),(R (R Z6846 u28 28) u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4428,(R Z7799 u44 44),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5381 u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2081,(R Z5767 u106 106),Z2081,Z2081⟩,⟨Z3454,(R Z6961 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u65 Z421 65),Z4627,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5458 u27 27) u91 91),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2454,Z5854,Z2454,Z2454⟩,⟨Z3690,(R Z7130 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4987,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1744,Z5575,Z1744,Z1744⟩,⟨(R (R (R Z2740 u54 54) u55 55) u61 61),Z6753,(R (R (R Z2740 u54 54) u55 55) u61 61),(R (R (R Z2740 u54 54) u55 55) u61 61)⟩,⟨Z3878,(R Z7285 u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4322 u27 27) u91 91),(R Z7630 u116 116),(R u65 Z23 65)⟩,⟨(R (R Z938 u20 20) u27 27),(R (R Z5315 u27 27) u91 91),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨(R u110 Z1961 110),Z5700,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z6866,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨Z298,(R Z4478 u107 107),(R (R Z7844 u44 44) u116 116),Z298⟩,⟨(R Z1204 u20 20),Z5399,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R Z2210 u44 44),(R Z5788 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3522,Z7010,Z3522,Z3522⟩⟩,⟨⟨Z483,Z4686,Z483,Z483⟩,⟨(R Z1579 u27 27),(R (R (R Z5475 u27 27) u91 91) u107 107),(R Z1579 u27 27),(R Z1579 u27 27)⟩,⟨Z2498,Z5977,Z2498,Z2498⟩,⟨Z3750,Z7158,Z3750,Z3750⟩⟩,⟨⟨(R u7 Z714 7),(R Z5016 u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1792,Z5607,Z1792,Z1792⟩,⟨(R u119 Z2860 119),Z6772,(R u119 Z2860 119),(R u119 Z2860 119)⟩,⟨Z4074,(R Z7359 u28 28),Z4074,Z4074⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4346 u27 27) u91 91),Z7709,(R u1 Z42 1)⟩,⟨Z1023,(R Z5343 u107 107),Z1023,Z1023⟩,⟨(R u71 Z2018 71),(R Z5723 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3335,(R Z6891 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u71 Z329 71),(R Z4519 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u84 Z1225 84),(R (R (R Z5421 u27 27) u91 91) u106 106),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u110 Z2323 110),(R Z5807 u107 107),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3570,(R Z7051 u116 116),Z3570,Z3570⟩⟩,⟨⟨(R u12 Z557 12),Z4732,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5491 u27 27) u91 91),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2563,Z6714,Z2563,Z2563⟩,⟨Z3793,Z7197,Z3793,Z3793⟩⟩,⟨⟨(R u71 Z751 71),Z5043,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1831,Z5636,Z1831,Z1831⟩,⟨(R (R (R Z2899 u54 54) u55 55) u64 64),(R Z6791 u116 116),(R (R (R Z2899 u54 54) u55 55) u64 64),(R (R (R Z2899 u54 54) u55 55) u64 64)⟩,⟨Z4115,Z7428,Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4387 u107 107),(R (R Z7752 u28 28) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1075,Z5365,Z1075,Z1075⟩,⟨Z2061,Z5748,Z2061,Z2061⟩,⟨Z3385,(R Z6922 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z361 71),(R Z4582 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R Z5440 u27 27) u91 91),(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R (R Z1314 u18 18) u28 28) u30 30)⟩,⟨Z2402,Z5827,Z2402,Z2402⟩,⟨Z3641,Z7074,Z3641,Z3641⟩⟩,⟨⟨Z638,(R (R Z4952 u27 27) u91 91),Z638,Z638⟩,⟨(R u65 Z1695 65),Z5509,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2663 u116 116),Z6735,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3837,(R Z7248 u28 28),Z3837,Z3837⟩⟩,⟨⟨Z808,Z5204,Z808,Z808⟩,⟨(R Z1869 u116 116),Z5661,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2956 121),(R Z6825 u44 44),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4248,(R Z7457 u44 44),Z4248,Z4248⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4292,(R Z7589 u28 28),(R u1 Z7 1)⟩,⟨(R u82 Z897 82),Z5290,(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1931,Z5684,Z1931,Z1931⟩,⟨(R (R Z3069 u91 91) u107 107),Z6851,(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨Z261,(R Z4436 u107 107),(R Z7808 u44 44),Z261⟩,⟨(R u71 Z1163 71),(R Z5386 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),(R Z5774 u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3469,Z6976,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z428 65),Z4636,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1487,(R (R Z5463 u27 27) u91 91),Z1487,Z1487⟩,⟨(R (R Z2478 u46 46) u64 64),Z5858,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3707,(R Z7134 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u110 Z682 110),Z4991,(R u110 Z682 110),(R u110 Z682 110)⟩,⟨(R Z1760 u106 106),Z5586,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u119 Z2757 119),Z6757,(R u119 Z2757 119),(R u119 Z2757 119)⟩,⟨Z3882,Z7296,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4330 u27 27) u91 91) u106 106),Z7640,(R u65 Z28 65)⟩,⟨(R u84 Z950 84),(R (R Z5319 u27 27) u91 91),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1977,Z5705,Z1977,Z1977⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6872 u116 116),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4489,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1208 u20 20),Z5403,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),(R Z5792 u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨Z3531,Z7022,Z3531,Z3531⟩⟩,⟨⟨(R (R Z490 u76 76) u106 106),Z4696,(R (R Z490 u76 76) u106 106),(R (R Z490 u76 76) u106 106)⟩,⟨Z1588,(R (R (R Z5479 u27 27) u91 91) u107 107),Z1588,Z1588⟩,⟨(R u57 Z2512 57),Z6281,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3758,(R Z7165 u116 116),Z3758,Z3758⟩⟩,⟨⟨(R u7 Z722 7),(R Z5022 u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1814,(R Z5616 u106 106),Z1814,Z1814⟩,⟨(R u119 Z2865 119),(R Z6777 u116 116),(R u119 Z2865 119),(R u119 Z2865 119)⟩,⟨(R Z4084 u106 106),Z7412,(R Z4084 u106 106),(R Z4084 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4356 u27 27) u91 91),(R Z7733 u28 28),(R u65 Z65 65)⟩,⟨Z1044,Z5348,Z1044,Z1044⟩,⟨(R u119 (R u71 Z2023 71) 119),Z5730,(R u119 (R u71 Z2023 71) 119),(R u119 (R u71 Z2023 71) 119)⟩,⟨Z3352,Z6895,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z333 71),Z4540,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1232,(R (R Z5425 u27 27) u91 91),Z1232,Z1232⟩,⟨Z2332,(R Z5813 u107 107),Z2332,Z2332⟩,⟨Z3596,Z7057,Z3596,Z3596⟩⟩,⟨⟨Z609,(R (R Z4937 u27 27) u91 91),Z609,Z609⟩,⟨Z1640,(R (R Z5495 u27 27) u91 91),Z1640,Z1640⟩,⟨(R (R Z2586 u18 18) u54 54),Z6719,(R (R Z2586 u18 18) u54 54),(R (R Z2586 u18 18) u54 54)⟩,⟨Z3800,Z7216,Z3800,Z3800⟩⟩,⟨⟨(R u12 Z771 12),Z5050,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1846,Z5643,Z1846,Z1846⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),Z6809,(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩,⟨(R (R Z4196 u27 27) u91 91),Z7441,(R (R Z4196 u27 27) u91 91),(R (R Z4196 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨Z141,Z4396,(R (R Z7761 u28 28) u116 116),Z141⟩,⟨(R (R Z1100 u30 30) u54 54),Z5369,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2068,(R (R Z5753 u106 106) u107 107),Z2068,Z2068⟩,⟨Z3425,Z6926,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z365 71),(R Z4594 u107 107),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u82 Z1328 82),(R (R (R Z5445 u27 27) u91 91) u107 107),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2413,Z5834,Z2413,Z2413⟩,⟨Z3647,(R Z7078 u44 44),Z3647,Z3647⟩⟩,⟨⟨Z647,(R (R (R Z4957 u27 27) u91 91) u107 107),Z647,Z647⟩,⟨(R u65 Z1703 65),Z5526,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2671,Z6739,Z2671,Z2671⟩,⟨Z3860,(R (R Z7253 u28 28) u44 44),Z3860,Z3860⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5212 u27 27) u91 91) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1885,(R Z5665 u106 106),Z1885,Z1885⟩,⟨(R u121 Z2963 121),Z6832,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4256 u27 27) u91 91),(R Z7464 u44 44),(R (R Z4256 u27 27) u91 91),(R (R Z4256 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4306,(R (R Z7593 u28 28) u44 44),(R u1 Z14 1)⟩,⟨(R u84 (R u82 Z903 82) 84),Z5299,(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5689,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z6857,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z270,Z4448,(R (R Z7813 u44 44) u116 116),Z270⟩,⟨(R u119 (R u71 Z1171 71) 119),Z5390,(R u119 (R u71 Z1171 71) 119),(R u119 (R u71 Z1171 71) 119)⟩,⟨(R (R Z2131 u106 106) u107 107),(R Z5779 u106 106),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3500,(R Z6994 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z440,Z4647,Z440,Z440⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R (R Z5467 u27 27) u91 91) u106 106),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u110 Z2482 110),Z5862,(R u110 Z2482 110),(R u110 Z2482 110)⟩,⟨Z3713,Z7146,Z3713,Z3713⟩⟩,⟨⟨(R u110 Z691 110),Z4996,(R u110 Z691 110),(R u110 Z691 110)⟩,⟨(R Z1764 u106 106),Z5596,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6761,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3886,Z7300,Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4335 u27 27) u91 91) u107 107),(R (R Z7650 u28 28) u116 116),(R u65 Z32 65)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z5323 u27 27) u91 91),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨(R u7 Z1990 7),(R Z5710 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u119 Z3257 119),(R (R Z6879 u44 44) u116 116),(R u119 Z3257 119),(R u119 Z3257 119)⟩⟩,⟨⟨(R u71 Z320 71),Z4496,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1215 84),Z5408,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2294 u76 76) u106 106),(R Z5796 u107 107),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨Z3547,(R (R Z7032 u44 44) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R Z519 u27 27),Z4704,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R Z1600 u91 91),(R (R Z5483 u27 27) u91 91),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u121 Z2538 121),(R Z6409 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3763,Z7179,Z3763,Z3763⟩⟩,⟨⟨(R u71 Z736 71),Z5034,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1818,(R Z5622 u107 107),Z1818,Z1818⟩,⟨(R u119 Z2872 119),(R Z6783 u28 28),(R u119 Z2872 119),(R u119 Z2872 119)⟩,⟨Z4094,Z7416,Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R (R Z4364 u27 27) u91 91),(R (R Z7739 u28 28) u116 116),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1053,Z5356,Z1053,Z1053⟩,⟨Z2041,Z5737,Z2041,Z2041⟩,⟨Z3372,(R Z6899 u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u7 Z337 7),(R Z4560 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1270 121),(R (R Z5432 u27 27) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z5817,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,⟨Z3613,Z7061,Z3613,Z3613⟩⟩,⟨⟨Z621,(R Z4943 u107 107),Z621,Z621⟩,⟨(R Z1657 u128 128),(R (R Z5500 u27 27) u91 91),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2623,Z6725,Z2623,Z2623⟩,⟨Z3806,Z7224,Z3806,Z3806⟩⟩,⟨⟨Z787,Z5054,Z787,Z787⟩,⟨Z1853,Z5652,Z1853,Z1853⟩,⟨(R u57 Z2939 57),Z6813,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4215 u106 106),(R Z7447 u28 28),(R Z4215 u106 106),(R Z4215 u106 106)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4404,(R Z7772 u44 44),(R u84 Z186 84)⟩,⟨Z1105,(R (R Z5373 u106 106) u107 107),Z1105,Z1105⟩,⟨Z2073,(R (R Z5759 u106 106) u107 107),Z2073,Z2073⟩,⟨Z3439,Z6935,Z3439,Z3439⟩⟩,⟨⟨(R u71 Z369 71),(R Z4610 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1435 84),(R (R Z5449 u27 27) u91 91),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2437,Z5839,Z2437,Z2437⟩,⟨Z3663,Z7104,Z3663,Z3663⟩⟩,⟨⟨Z652,(R (R Z4964 u27 27) u91 91),Z652,Z652⟩,⟨Z1723,Z5540,Z1723,Z1723⟩,⟨Z2678,Z6743,Z2678,Z2678⟩,⟨Z3864,Z7262,Z3864,Z3864⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),Z5256,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1897,(R Z5670 u106 106),Z1897,Z1897⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6836,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z4268,(R Z7470 u44 44),Z4268,Z4268⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4316 u27 27) u91 91),(R Z7608 u44 44),(R u65 Z19 65)⟩,⟨(R u82 Z908 82),Z5310,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1954,Z5694,Z1954,Z1954⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z6861 u116 116),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z294,Z4462,(R Z7825 u116 116),Z294⟩,⟨Z1182,Z5394,Z1182,Z1182⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5784 u106 106),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3506,(R Z6998 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u12 Z454 12),Z4655,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1557,(R (R (R Z5471 u27 27) u91 91) u106 106),Z1557,Z1557⟩,⟨Z2489,Z5868,Z2489,Z2489⟩,⟨Z3735,Z7153,Z3735,Z3735⟩⟩,⟨⟨Z705,Z5008,Z705,Z705⟩,⟨Z1787,Z5600,Z1787,Z1787⟩,⟨(R u119 Z2855 119),Z6767,(R u119 Z2855 119),(R u119 Z2855 119)⟩,⟨(R (R Z4062 u27 27) u91 91),(R Z7322 u28 28),(R (R Z4062 u27 27) u91 91),(R (R Z4062 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4340 u27 27) u91 91),(R (R Z7693 u28 28) u44 44),(R u1 Z36 1)⟩,⟨(R u84 (R u82 Z1008 82) 84),Z5328,(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨(R u71 Z2010 71),(R Z5716 u106 106),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3322,Z6886,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z325 71),Z4508,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1221 84),Z5413,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5801 u107 107),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3564,(R Z7043 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z4716,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1604 u91 91),(R (R Z5487 u27 27) u91 91),(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u121 Z2550 121),Z6653,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3778,Z7191,Z3778,Z3778⟩⟩,⟨⟨(R u71 Z745 71),Z5039,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1824,Z5629,Z1824,Z1824⟩,⟨(R u119 Z2876 119),Z6787,(R u119 Z2876 119),(R u119 Z2876 119)⟩,⟨Z4103,(R Z7421 u116 116),Z4103,Z4103⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4372,(R (R Z7746 u28 28) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,Z5361,Z1070,Z1070⟩,⟨Z2055,Z5742,Z2055,Z2055⟩,⟨Z3378,(R Z6913 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z341 7),(R Z4570 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1282 u91 91),(R (R Z5436 u27 27) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z5821,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,⟨Z3617,Z7070,Z3617,Z3617⟩⟩,⟨⟨Z631,Z4948,Z631,Z631⟩,⟨(R u1 Z1672 1),(R (R Z5504 u27 27) u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u119 Z2656 119),(R Z6729 u116 116),(R u119 Z2656 119),(R u119 Z2656 119)⟩,⟨Z3829,(R Z7234 u44 44),Z3829,Z3829⟩⟩,⟨⟨Z804,(R Z5198 u106 106),Z804,Z804⟩,⟨Z1862,Z5657,Z1862,Z1862⟩,⟨(R u57 Z2946 57),Z6820,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4228,(R (R Z7451 u28 28) u116 116),Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4420,(R Z7791 u44 44),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R Z5377 u106 106),Z1129,Z1129⟩,⟨Z2077,(R Z5763 u106 106),Z2077,Z2077⟩,⟨Z3446,Z6939,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z392 1),(R Z4618 u107 107),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1461,(R (R (R Z5454 u27 27) u91 91) u106 106),Z1461,Z1461⟩,⟨(R Z2450 u107 107),Z5848,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3670,(R Z7118 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z663,(R Z4982 u107 107),Z663,Z663⟩,⟨Z1730,(R Z5549 u106 106),Z1730,Z1730⟩,⟨(R Z2689 u20 20),Z6748,(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z3874,(R Z7270 u116 116),Z3874,Z3874⟩⟩,⟨⟨(R u65 Z849 65),(R Z5269 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1919,(R Z5674 u107 107),Z1919,Z1919⟩,⟨(R u57 Z3020 57),(R Z6842 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4275 u106 106),(R (R Z7484 u44 44) u116 116),(R Z4275 u106 106),(R Z4275 u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4286,Z7582,(R u1 Z4 1)⟩,⟨(R u84 (R u82 Z891 82) 84),(R Z5281 u107 107),(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,⟨Z1924,Z5681,Z1924,Z1924⟩,⟨(R u121 Z3045 121),Z6848,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4431 u106 106),Z7800,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5382 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2082,(R Z5770 u106 106),Z2082,Z2082⟩,⟨Z3455,Z6965,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z422 65),Z4628,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5459 u27 27) u91 91),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2463,Z5855,Z2463,Z2463⟩,⟨Z3691,(R Z7131 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4988,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1750,Z5582,Z1750,Z1750⟩,⟨(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z6754 u28 28),(R (R (R Z2741 u54 54) u55 55) u61 61),(R (R (R Z2741 u54 54) u55 55) u61 61)⟩,⟨Z3879,(R (R Z7288 u44 44) u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4324 u27 27) u91 91),Z7634,(R u65 Z24 65)⟩,⟨(R Z940 u20 20),(R (R Z5316 u27 27) u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1963,Z5702,Z1963,Z1963⟩,⟨Z3211,(R Z6867 u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u7 Z306 7),Z4484,(R (R Z7849 u44 44) u116 116),(R u7 Z306 7)⟩,⟨(R Z1205 u20 20),Z5400,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2212 u44 44),(R Z5789 u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3524,(R Z7012 u44 44),Z3524,Z3524⟩⟩,⟨⟨(R Z487 u76 76),Z4688,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1581,(R (R (R Z5476 u27 27) u91 91) u107 107),Z1581,Z1581⟩,⟨(R Z2505 u128 128),Z6001,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3752,(R Z7159 u44 44),Z3752,Z3752⟩⟩,⟨⟨(R u7 Z716 7),(R Z5018 u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1794,(R (R Z5608 u106 106) u107 107),Z1794,Z1794⟩,⟨(R u119 Z2862 119),Z6774,(R u119 Z2862 119),(R u119 Z2862 119)⟩,⟨Z4076,Z7367,Z4076,Z4076⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4348 u27 27) u91 91),Z7715,(R u65 Z62 65)⟩,⟨Z1032,Z5344,Z1032,Z1032⟩,⟨(R u119 (R u71 Z2019 71) 119),(R Z5724 u107 107),(R u119 (R u71 Z2019 71) 119),(R u119 (R u71 Z2019 71) 119)⟩,⟨Z3337,Z6892,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z330 71),Z4524,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1226 84),(R (R (R Z5422 u27 27) u91 91) u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u110 Z2325 110),(R Z5810 u107 107),(R u110 Z2325 110),(R u110 Z2325 110)⟩,⟨Z3589,Z7053,Z3589,Z3589⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u44 44),Z4921,(R (R (R u12 Z569 12) u28 28) u44 44),(R (R (R u12 Z569 12) u28 28) u44 44)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5492 u27 27) u91 91),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2581 u54 54),Z6715,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3794,(R Z7198 u44 44),Z3794,Z3794⟩⟩,⟨⟨Z754,Z5045,Z754,Z754⟩,⟨Z1834,Z5637,Z1834,Z1834⟩,⟨(R (R (R Z2900 u54 54) u55 55) u64 64),Z6806,(R (R (R Z2900 u54 54) u55 55) u64 64),(R (R (R Z2900 u54 54) u55 55) u64 64)⟩,⟨Z4116,Z7435,Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4388 u107 107),(R Z7754 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,Z5366,Z1076,Z1076⟩,⟨Z2062,Z5749,Z2062,Z2062⟩,⟨Z3386,Z6923,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z362 71),(R Z4583 u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u82 Z1316 82),(R (R Z5441 u27 27) u91 91),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2403,Z5831,Z2403,Z2403⟩,⟨Z3642,Z7075,Z3642,Z3642⟩⟩,⟨⟨Z641,(R (R Z4953 u27 27) u91 91),Z641,Z641⟩,⟨(R u65 Z1698 65),Z5513,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2667,Z6736,Z2667,Z2667⟩,⟨Z3854,(R Z7249 u28 28),Z3854,Z3854⟩⟩,⟨⟨(R Z809 u76 76),Z5206,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1870 u116 116),Z5662,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u121 Z2957 121),Z6826,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4252,(R Z7459 u116 116),Z4252,Z4252⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4296,(R Z7590 u28 28),(R u1 Z11 1)⟩,⟨(R u82 Z899 82),Z5291,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1937,Z5685,Z1937,Z1937⟩,⟨Z3071,(R Z6852 u44 44),Z3071,Z3071⟩⟩,⟨⟨Z267,Z4439,Z7809,Z267⟩,⟨(R u119 (R u71 Z1165 71) 119),(R Z5387 u107 107),(R u119 (R u71 Z1165 71) 119),(R u119 (R u71 Z1165 71) 119)⟩,⟨(R u57 Z2095 57),(R Z5775 u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3472,Z6979,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z430 65),Z4640,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1490,(R (R (R (R Z5464 u27 27) u91 91) u106 106) u107 107),Z1490,Z1490⟩,⟨(R (R Z2479 u44 44) u64 64),Z5859,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3708,(R (R Z7135 u28 28) u116 116),Z3708,Z3708⟩⟩,⟨⟨(R u110 Z685 110),(R Z4992 u106 106),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1761,Z5587,Z1761,Z1761⟩,⟨(R u119 Z2758 119),Z6758,(R u119 Z2758 119),(R u119 Z2758 119)⟩,⟨Z3883,(R Z7297 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4331 u27 27) u91 91) u106 106),(R Z7643 u28 28),(R u65 Z29 65)⟩,⟨(R Z969 u91 91),(R (R Z5320 u27 27) u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1981 7),Z5707,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z3235 u55 55) u61 61) u64 64),(R Z6874 u44 44),(R (R (R Z3235 u55 55) u61 61) u64 64),(R (R (R Z3235 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),Z4490,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1209 84),Z5404,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),(R Z5793 u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨Z3534,(R Z7023 u44 44),Z3534,Z3534⟩⟩,⟨⟨(R Z491 u106 106),Z4699,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1589,(R (R (R Z5480 u27 27) u91 91) u107 107),Z1589,Z1589⟩,⟨(R u57 Z2518 57),Z6313,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3759,(R (R Z7168 u44 44) u116 116),Z3759,Z3759⟩⟩,⟨⟨(R u7 Z723 7),(R Z5025 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1815 u107 107),(R Z5617 u107 107),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u119 Z2866 119),Z6780,(R u119 Z2866 119),(R u119 Z2866 119)⟩,⟨(R Z4088 u107 107),(R Z7413 u28 28),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4358 u27 27) u91 91),(R Z7736 u28 28),(R u65 Z66 65)⟩,⟨Z1046,Z5352,Z1046,Z1046⟩,⟨Z2030,Z5731,Z2030,Z2030⟩,⟨Z3353,Z6896,Z3353,Z3353⟩⟩,⟨⟨Z334,Z4544,Z334,Z334⟩,⟨Z1235,(R (R Z5426 u27 27) u91 91),Z1235,Z1235⟩,⟨Z2334,(R Z5814 u107 107),Z2334,Z2334⟩,⟨Z3609,(R Z7058 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z615,Z4940,Z615,Z615⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5496 u27 27) u91 91),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u82 Z2596 82),Z6720,(R u82 Z2596 82),(R u82 Z2596 82)⟩,⟨Z3801,(R Z7217 u28 28),Z3801,Z3801⟩⟩,⟨⟨Z774,Z5051,Z774,Z774⟩,⟨Z1848,Z5646,Z1848,Z1848⟩,⟨(R u57 Z2935 57),Z6810,(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z4200,(R Z7442 u116 116),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u12 Z156 12),Z4399,(R (R Z7763 u28 28) u44 44),(R u12 Z156 12)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),Z5370,(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨Z2069,(R (R Z5754 u106 106) u107 107),Z2069,Z2069⟩,⟨Z3427,(R Z6928 u44 44),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z366 71),(R Z4598 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1337 u94 94) u122 122),(R (R Z5446 u27 27) u91 91),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2425,Z5835,Z2425,Z2425⟩,⟨Z3649,(R Z7080 u116 116),Z3649,Z3649⟩⟩,⟨⟨Z649,(R (R Z4958 u27 27) u91 91),Z649,Z649⟩,⟨(R u65 Z1704 65),Z5528,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2672,Z6740,Z2672,Z2672⟩,⟨Z3861,(R Z7254 u28 28),Z3861,Z3861⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z5220 u27 27) u91 91),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1893,(R Z5666 u106 106),Z1893,Z1893⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z6833,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨Z4260,Z7465,Z4260,Z4260⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4307,(R Z7594 u28 28),(R u1 Z15 1)⟩,⟨(R u84 (R u82 Z904 82) 84),Z5301,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5691,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),Z6858,(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z271,Z4451,(R Z7815 u116 116),Z271⟩,⟨(R u71 Z1172 71),Z5391,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5781 u106 106),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3501,(R Z6995 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u12 Z443 12),Z4651,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R (R Z5468 u27 27) u91 91) u106 106),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u110 Z2484 110),Z5864,(R u110 Z2484 110),(R u110 Z2484 110)⟩,⟨Z3715,Z7147,Z3715,Z3715⟩⟩,⟨⟨(R u110 Z693 110),Z5000,(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1765,Z5597,Z1765,Z1765⟩,⟨(R u119 Z2852 119),(R Z6762 u116 116),(R u119 Z2852 119),(R u119 Z2852 119)⟩,⟨Z4056,Z7301,Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4336 u27 27) u91 91) u107 107),(R Z7656 u44 44),(R u65 Z33 65)⟩,⟨(R u84 Z1001 84),(R (R Z5324 u27 27) u91 91),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1992 7),(R Z5712 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z6881 u116 116),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),Z4498,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1217,Z5410,Z1217,Z1217⟩,⟨Z2295,(R Z5797 u107 107),Z2295,Z2295⟩,⟨Z3548,Z7037,Z3548,Z3548⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4706,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1601 u91 91),(R (R Z5484 u27 27) u91 91),(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u121 Z2541 121),Z6457,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3764,(R Z7184 u44 44),Z3764,Z3764⟩⟩,⟨⟨(R u71 Z739 71),Z5036,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1819,(R Z5624 u107 107),Z1819,Z1819⟩,⟨(R u119 Z2873 119),Z6784,(R u119 Z2873 119),(R u119 Z2873 119)⟩,⟨Z4096,Z7417,Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4366 u27 27) u91 91),(R Z7742 u28 28),(R u65 Z70 65)⟩,⟨Z1054,Z5357,Z1054,Z1054⟩,⟨Z2044,Z5738,Z2044,Z2044⟩,⟨Z3373,Z6902,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z338 7),(R Z4564 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1271 121),(R (R (R Z5433 u27 27) u91 91) u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z5818,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,⟨Z3614,Z7062,Z3614,Z3614⟩⟩,⟨⟨Z623,Z4945,Z623,Z623⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5501 u27 27) u91 91),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u119 Z2651 119),Z6726,(R u119 Z2651 119),(R u119 Z2651 119)⟩,⟨Z3808,(R Z7225 u116 116),Z3808,Z3808⟩⟩,⟨⟨Z794,Z5055,Z794,Z794⟩,⟨Z1855,(R Z5653 u106 106),Z1855,Z1855⟩,⟨(R u57 Z2940 57),(R Z6814 u44 44),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4216 u106 106),(R Z7448 u28 28),(R Z4216 u106 106),(R Z4216 u106 106)⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4408,Z7773,(R Z189 u76 76)⟩,⟨(R u82 Z1108 82),(R Z5374 u106 106),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2074,(R (R Z5760 u106 106) u107 107),Z2074,Z2074⟩,⟨Z3441,(R Z6936 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z370 71),(R Z4612 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1438 84),(R (R Z5451 u27 27) u91 91),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2443,Z5841,Z2443,Z2443⟩,⟨Z3665,(R Z7108 u28 28),Z3665,Z3665⟩⟩,⟨⟨Z653,(R (R Z4965 u27 27) u91 91),Z653,Z653⟩,⟨Z1724,(R (R Z5542 u106 106) u107 107),Z1724,Z1724⟩,⟨Z2680,(R Z6744 u44 44),Z2680,Z2680⟩,⟨Z3866,Z7265,Z3866,Z3866⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),Z5264,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1903,(R Z5671 u106 106),Z1903,Z1903⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z6839 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨Z4270,(R Z7472 u116 116),Z4270,Z4270⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4318 u27 27) u91 91),Z7609,(R u65 Z20 65)⟩,⟨(R u82 Z909 82),Z5312,(R u82 Z909 82),(R u82 Z909 82)⟩,⟨(R u110 Z1955 110),Z5695,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R (R Z3120 u122 122) u128 128),Z6863,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z295,Z4472,(R Z7827 u44 44),Z295⟩,⟨Z1184,Z5395,Z1184,Z1184⟩,⟨Z2200,(R Z5785 u106 106),Z2200,Z2200⟩,⟨Z3517,(R (R Z6999 u28 28) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u12 Z456 12),Z4659,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1574 u27 27),(R (R (R Z5472 u27 27) u91 91) u106 106),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u110 Z2491 110),Z5869,(R u110 Z2491 110),(R u110 Z2491 110)⟩,⟨Z3737,(R Z7154 u44 44),Z3737,Z3737⟩⟩,⟨⟨(R u7 Z707 7),Z5010,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,Z5602,Z1788,Z1788⟩,⟨(R u119 Z2856 119),Z6768,(R u119 Z2856 119),(R u119 Z2856 119)⟩,⟨(R (R Z4063 u27 27) u91 91),Z7337,(R (R Z4063 u27 27) u91 91),(R (R Z4063 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4342 u27 27) u91 91),(R (R Z7695 u28 28) u116 116),(R u1 Z37 1)⟩,⟨(R u84 (R u82 Z1010 82) 84),Z5340,(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R u71 Z2012 71),(R Z5717 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3326,Z6888,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z326 71),Z4510,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1222,Z5414,Z1222,Z1222⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5802 u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3566,Z7046,Z3566,Z3566⟩⟩,⟨⟨(R u12 Z547 12),Z4722,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R Z1605 u91 91),(R (R Z5488 u27 27) u91 91),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u121 Z2551 121),Z6661,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3780,(R Z7192 u28 28),Z3780,Z3780⟩⟩,⟨⟨(R u71 Z746 71),Z5040,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,Z5630,Z1825,Z1825⟩,⟨(R u119 Z2877 119),Z6788,(R u119 Z2877 119),(R u119 Z2877 119)⟩,⟨Z4104,Z7423,Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4380,(R Z7749 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1072,Z5362,Z1072,Z1072⟩,⟨Z2056,Z5744,Z2056,Z2056⟩,⟨Z3380,Z6917,Z3380,Z3380⟩⟩,⟨⟨(R u7 Z342 7),(R Z4571 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1288,(R (R Z5437 u27 27) u91 91),Z1288,Z1288⟩,⟨(R u126 (R u110 Z2394 110) 126),Z5823,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,⟨Z3618,Z7071,Z3618,Z3618⟩⟩,⟨⟨Z632,Z4949,Z632,Z632⟩,⟨(R u65 Z1689 65),(R (R Z5505 u27 27) u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u119 Z2657 119),Z6731,(R u119 Z2657 119),(R u119 Z2657 119)⟩,⟨Z3830,Z7240,Z3830,Z3830⟩⟩,⟨⟨(R Z805 u76 76),(R Z5199 u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1865 u116 116),Z5658,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u57 Z2947 57),Z6822,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4236,Z7453,Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4422,(R (R Z7792 u44 44) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5378 u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2078,(R Z5764 u106 106),Z2078,Z2078⟩,⟨Z3447,Z6940,Z3447,Z3447⟩⟩,⟨⟨(R u1 Z398 1),(R Z4619 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1464,(R (R (R Z5455 u27 27) u91 91) u107 107),Z1464,Z1464⟩,⟨Z2451,Z5850,Z2451,Z2451⟩,⟨Z3675,(R Z7124 u44 44),Z3675,Z3675⟩⟩,⟨⟨(R Z673 u30 30),Z4984,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1734,(R Z5556 u107 107),Z1734,Z1734⟩,⟨(R Z2691 u20 20),Z6749,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z3875,Z7273,Z3875,Z3875⟩⟩,⟨⟨(R u65 Z851 65),(R Z5271 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1920,(R Z5677 u107 107),Z1920,Z1920⟩,⟨(R u57 Z3021 57),(R Z6843 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4276 u106 106),(R Z7568 u28 28),(R Z4276 u106 106),(R Z4276 u106 106)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4288,Z7585,(R u1 Z5 1)⟩,⟨(R u84 (R u82 Z892 82) 84),(R Z5283 u107 107),(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨Z1925,Z5682,Z1925,Z1925⟩,⟨(R u121 Z3046 121),Z6849,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4432 u106 106),(R Z7801 u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5383 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z5772 u106 106),Z2083,Z2083⟩,⟨Z3456,Z6973,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z424 65),Z4631,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1484,(R (R Z5460 u27 27) u91 91),Z1484,Z1484⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5856,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3692,(R Z7132 u28 28),Z3692,Z3692⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4989,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1754,Z5584,Z1754,Z1754⟩,⟨(R (R (R Z2743 u54 54) u55 55) u61 61),Z6755,(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R (R Z2743 u54 54) u55 55) u61 61)⟩,⟨Z3880,Z7294,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4327 u27 27) u91 91),Z7636,(R u65 Z25 65)⟩,⟨(R (R Z941 u20 20) u27 27),(R (R (R Z5317 u27 27) u91 91) u106 106),(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨(R u110 Z1965 110),Z5703,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R (R (R Z3232 u55 55) u61 61) u64 64),(R Z6870 u44 44),(R (R (R Z3232 u55 55) u61 61) u64 64),(R (R (R Z3232 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),Z4486,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1206,Z5401,Z1206,Z1206⟩,⟨Z2285,(R Z5790 u107 107),Z2285,Z2285⟩,⟨Z3528,Z7016,Z3528,Z3528⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),Z4692,(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1582,(R (R (R Z5477 u27 27) u91 91) u107 107),Z1582,Z1582⟩,⟨Z2507,Z6041,Z2507,Z2507⟩,⟨Z3753,(R Z7161 u116 116),Z3753,Z3753⟩⟩,⟨⟨(R u7 Z719 7),(R Z5019 u106 106),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1797,(R Z5609 u106 106),Z1797,Z1797⟩,⟨(R u119 Z2863 119),(R Z6775 u44 44),(R u119 Z2863 119),(R u119 Z2863 119)⟩,⟨Z4079,(R Z7375 u116 116),Z4079,Z4079⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4350 u27 27) u91 91),Z7720,(R u65 Z63 65)⟩,⟨Z1038,Z5345,Z1038,Z1038⟩,⟨(R u71 Z2021 71),Z5725,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3341,Z6893,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z331 71),Z4532,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1227 84),(R (R Z5423 u27 27) u91 91),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u110 Z2326 110),(R Z5811 u107 107),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3593,Z7055,Z3593,Z3593⟩⟩,⟨⟨(R (R (R u12 Z572 12) u28 28) u44 44),(R Z4927 u106 106),(R (R (R u12 Z572 12) u28 28) u44 44),(R (R (R u12 Z572 12) u28 28) u44 44)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5493 u27 27) u91 91),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2582 u18 18) u54 54),Z6716,(R (R Z2582 u18 18) u54 54),(R (R Z2582 u18 18) u54 54)⟩,⟨Z3795,(R Z7200 u116 116),Z3795,Z3795⟩⟩,⟨⟨Z758,Z5047,Z758,Z758⟩,⟨Z1837,Z5639,Z1837,Z1837⟩,⟨(R (R (R Z2902 u54 54) u55 55) u64 64),Z6807,(R (R (R Z2902 u54 54) u55 55) u64 64),(R (R (R Z2902 u54 54) u55 55) u64 64)⟩,⟨Z4120,Z7437,Z4120,Z4120⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4391,(R (R Z7759 u28 28) u44 44),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,Z5367,Z1079,Z1079⟩,⟨Z2064,Z5750,Z2064,Z2064⟩,⟨Z3388,Z6924,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z363 71),(R Z4584 u106 106),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1317,(R (R Z5443 u27 27) u91 91),Z1317,Z1317⟩,⟨Z2404,Z5832,Z2404,Z2404⟩,⟨Z3644,Z7076,Z3644,Z3644⟩⟩,⟨⟨Z644,(R (R Z4954 u27 27) u91 91),Z644,Z644⟩,⟨(R u65 Z1700 65),(R Z5522 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2668,Z6737,Z2668,Z2668⟩,⟨Z3858,(R Z7250 u28 28),Z3858,Z3858⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z5209 u27 27) u91 91),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1871,(R (R Z5663 u106 106) u107 107),Z1871,Z1871⟩,⟨(R u121 Z2961 121),Z6830,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4254 u27 27) u91 91),Z7461,(R (R Z4254 u27 27) u91 91),(R (R Z4254 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4300,(R Z7591 u28 28),(R u1 Z12 1)⟩,⟨(R u84 (R u82 Z901 82) 84),Z5296,(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5686,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R Z3092 u44 44) u64 64),Z6853,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z268,Z4440,(R Z7810 u116 116),Z268⟩,⟨(R u71 Z1167 71),(R Z5388 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),(R Z5777 u106 106),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3475,Z6986,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z431 65),Z4643,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R (R Z5465 u27 27) u91 91) u106 106),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5860,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3710,(R Z7141 u44 44),Z3710,Z3710⟩⟩,⟨⟨(R u110 Z687 110),(R Z4993 u107 107),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨(R Z1762 u106 106),(R Z5589 u107 107),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u119 Z2761 119),Z6759,(R u119 Z2761 119),(R u119 Z2761 119)⟩,⟨Z3884,Z7298,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4332 u27 27) u91 91) u106 106),(R Z7646 u28 28),(R u65 Z30 65)⟩,⟨(R u84 (R u82 Z997 82) 84),(R (R Z5321 u27 27) u91 91),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨(R u7 Z1984 7),(R (R Z5708 u106 106) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u119 Z3254 119),(R Z6876 u116 116),(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R u71 Z318 71),Z4491,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1212,Z5406,Z1212,Z1212⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),(R Z5794 u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨Z3545,Z7024,Z3545,Z3545⟩⟩,⟨⟨(R (R Z492 u76 76) u106 106),Z4702,(R (R Z492 u76 76) u106 106),(R (R Z492 u76 76) u106 106)⟩,⟨Z1594,(R (R Z5481 u27 27) u91 91),Z1594,Z1594⟩,⟨(R u57 Z2524 57),Z6325,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3760,(R Z7170 u116 116),Z3760,Z3760⟩⟩,⟨⟨(R u7 Z725 7),(R Z5027 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1816 u107 107),(R Z5618 u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u119 Z2868 119),Z6781,(R u119 Z2868 119),(R u119 Z2868 119)⟩,⟨Z4091,Z7414,Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R (R Z4360 u27 27) u91 91),(R (R Z7737 u28 28) u44 44),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1049,(R Z5353 u106 106),Z1049,Z1049⟩,⟨Z2036,Z5734,Z2036,Z2036⟩,⟨Z3357,(R Z6897 u44 44),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z335 7),Z4548,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u57 Z1242 57),(R (R Z5429 u27 27) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2336,(R Z5815 u107 107),Z2336,Z2336⟩,⟨Z3610,Z7059,Z3610,Z3610⟩⟩,⟨⟨Z618,Z4941,Z618,Z618⟩,⟨(R (R Z1655 u94 94) u128 128),(R (R Z5497 u27 27) u91 91),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6722,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,⟨Z3803,Z7219,Z3803,Z3803⟩⟩,⟨⟨(R u12 Z777 12),Z5052,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1849,Z5648,Z1849,Z1849⟩,⟨(R u57 Z2936 57),Z6811,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z4203,(R Z7444 u28 28),Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4400,(R (R (R Z7764 u28 28) u44 44) u116 116),(R Z164 u20 20)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),Z5371,(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨Z2070,(R (R Z5755 u106 106) u107 107),Z2070,Z2070⟩,⟨Z3433,Z6933,Z3433,Z3433⟩⟩,⟨⟨(R u71 Z367 71),(R Z4600 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u84 Z1431 84),(R (R Z5447 u27 27) u91 91),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2427,Z5836,Z2427,Z2427⟩,⟨Z3651,(R Z7097 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z650,(R (R Z4959 u27 27) u91 91),Z650,Z650⟩,⟨Z1706,Z5529,Z1706,Z1706⟩,⟨Z2674,Z6741,Z2674,Z2674⟩,⟨Z3862,(R (R Z7255 u28 28) u116 116),Z3862,Z3862⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5221 u27 27) u91 91),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1894,(R Z5667 u106 106),Z1894,Z1894⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6834,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4264,(R Z7466 u116 116),Z4264,Z4264⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4308,(R (R Z7595 u28 28) u116 116),(R u1 Z17 1)⟩,⟨(R u84 (R u82 Z905 82) 84),Z5305,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨Z1951,Z5692,Z1951,Z1951⟩,⟨Z3107,(R Z6859 u44 44),Z3107,Z3107⟩⟩,⟨⟨Z287,Z4452,(R Z7823 u44 44),Z287⟩,⟨(R u119 (R u71 Z1174 71) 119),Z5392,(R u119 (R u71 Z1174 71) 119),(R u119 (R u71 Z1174 71) 119)⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z5782 u106 106),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3503,(R Z6996 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u12 Z452 12),Z4652,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1499 u125 125),(R (R (R Z5469 u27 27) u91 91) u106 106),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2485,Z5866,Z2485,Z2485⟩,⟨Z3722,(R Z7148 u44 44),Z3722,Z3722⟩⟩,⟨⟨(R u110 Z696 110),(R Z5002 u106 106),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1773,(R Z5598 u106 106),Z1773,Z1773⟩,⟨(R u119 Z2853 119),Z6764,(R u119 Z2853 119),(R u119 Z2853 119)⟩,⟨Z4059,(R Z7303 u44 44),Z4059,Z4059⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4338 u27 27) u91 91),Z7657,(R u65 Z34 65)⟩,⟨(R u84 Z1004 84),(R (R Z5325 u27 27) u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1995 7),(R Z5713 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3318,Z6884,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z322 71),Z4502,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1219 84),Z5411,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2310,(R Z5799 u107 107),Z2310,Z2310⟩,⟨Z3550,Z7040,Z3550,Z3550⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4707,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1602 u91 91),(R (R Z5485 u27 27) u91 91),(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u121 Z2542 121),Z6509,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3775,Z7185,Z3775,Z3775⟩⟩,⟨⟨(R u71 Z740 71),Z5037,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1821,Z5626,Z1821,Z1821⟩,⟨(R u119 Z2874 119),Z6785,(R u119 Z2874 119),(R u119 Z2874 119)⟩,⟨Z4100,(R Z7419 u44 44),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4367 u27 27) u91 91),(R Z7743 u28 28),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1058,Z5358,Z1058,Z1058⟩,⟨Z2052,Z5740,Z2052,Z2052⟩,⟨Z3375,Z6905,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z339 7),(R Z4567 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5434 u27 27) u91 91) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z5819,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,⟨Z3615,(R Z7064 u44 44),Z3615,Z3615⟩⟩,⟨⟨Z625,Z4946,Z625,Z625⟩,⟨(R u1 Z1663 1),(R (R Z5502 u27 27) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u119 Z2652 119),(R Z6727 u44 44),(R u119 Z2652 119),(R u119 Z2652 119)⟩,⟨Z3823,Z7230,Z3823,Z3823⟩⟩,⟨⟨Z798,Z5056,Z798,Z798⟩,⟨Z1857,(R Z5654 u107 107),Z1857,Z1857⟩,⟨(R u57 Z2941 57),Z6815,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z4220 u107 107),(R (R Z7449 u28 28) u44 44),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩⟩,⟨⟨⟨Z194,Z4412,(R Z7778 u44 44),Z194⟩,⟨(R u82 Z1114 82),(R Z5375 u106 106),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z2075,(R Z5761 u106 106),Z2075,Z2075⟩,⟨Z3443,Z6937,Z3443,Z3443⟩⟩,⟨⟨Z386,(R Z4614 u107 107),Z386,Z386⟩,⟨(R (R Z1443 u76 76) u91 91),(R (R Z5452 u27 27) u91 91),(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R Z2448 u107 107),Z5842,(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3666,Z7112,Z3666,Z3666⟩⟩,⟨⟨Z654,Z4979,Z654,Z654⟩,⟨Z1726,(R Z5543 u106 106),Z1726,Z1726⟩,⟨Z2683,Z6745,Z2683,Z2683⟩,⟨Z3868,Z7267,Z3868,Z3868⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z5266,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1911,(R Z5672 u107 107),Z1911,Z1911⟩,⟨Z3018,(R Z6840 u28 28),Z3018,Z3018⟩,⟨Z4272,(R Z7475 u44 44),Z4272,Z4272⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4319 u27 27) u91 91),Z7615,(R u65 Z21 65)⟩,⟨(R u82 Z910 82),(R (R Z5313 u27 27) u91 91),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1957,Z5696,Z1957,Z1957⟩,⟨(R (R Z3121 u116 116) u122 122),Z6864,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z296,(R Z4474 u106 106),(R (R Z7828 u44 44) u116 116),Z296⟩,⟨Z1197,Z5396,Z1197,Z1197⟩,⟨Z2206,(R Z5786 u106 106),Z2206,Z2206⟩,⟨Z3519,Z7003,Z3519,Z3519⟩⟩,⟨⟨Z459,Z4666,Z459,Z459⟩,⟨Z1577,(R (R (R Z5473 u27 27) u91 91) u107 107),Z1577,Z1577⟩,⟨(R u110 Z2493 110),Z5871,(R u110 Z2493 110),(R u110 Z2493 110)⟩,⟨Z3738,Z7155,Z3738,Z3738⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5012 u106 106) u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1790,Z5604,Z1790,Z1790⟩,⟨(R u119 Z2858 119),(R Z6769 u28 28),(R u119 Z2858 119),(R u119 Z2858 119)⟩,⟨(R (R Z4064 u27 27) u91 91),Z7350,(R (R Z4064 u27 27) u91 91),(R (R Z4064 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4343 u27 27) u91 91),(R Z7701 u44 44),(R u1 Z39 1)⟩,⟨(R u84 Z1013 84),Z5341,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u119 (R u71 Z2013 71) 119),(R Z5718 u107 107),(R u119 (R u71 Z2013 71) 119),(R u119 (R u71 Z2013 71) 119)⟩,⟨Z3331,Z6889,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z327 71),(R Z4515 u106 106),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1223,Z5417,Z1223,Z1223⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5803 u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3568,Z7048,Z3568,Z3568⟩⟩,⟨⟨(R u12 Z548 12),Z4724,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1606,(R (R Z5489 u27 27) u91 91),Z1606,Z1606⟩,⟨Z2556,(R Z6689 u44 44),Z2556,Z2556⟩,⟨Z3782,Z7193,Z3782,Z3782⟩⟩,⟨⟨(R u71 Z748 71),Z5041,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1828,Z5631,Z1828,Z1828⟩,⟨Z2878,(R Z6789 u44 44),Z2878,Z2878⟩,⟨Z4108,Z7425,Z4108,Z4108⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4383 u106 106),(R (R Z7750 u28 28) u44 44),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1073,(R Z5363 u106 106),Z1073,Z1073⟩,⟨Z2057,Z5745,Z2057,Z2057⟩,⟨Z3382,Z6919,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z343 7),(R Z4576 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R Z5438 u27 27) u91 91),(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z1310 u18 18) u28 28) u30 30)⟩,⟨(R u110 (R Z2396 u106 106) 110),Z5824,(R u110 (R Z2396 u106 106) 110),(R u110 (R Z2396 u106 106) 110)⟩,⟨Z3619,(R Z7072 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z635,Z4950,Z635,Z635⟩,⟨(R u65 Z1692 65),(R (R Z5506 u27 27) u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u119 Z2658 119),Z6732,(R u119 Z2658 119),(R u119 Z2658 119)⟩,⟨Z3833,(R Z7244 u44 44),Z3833,Z3833⟩⟩,⟨⟨(R Z806 u76 76),Z5200,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1867 u116 116),Z5659,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R u57 Z2948 57) u61 61),Z6823,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨Z4240,Z7454,Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4423,(R Z7794 u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5379 u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2079,(R Z5765 u106 106),Z2079,Z2079⟩,⟨Z3449,(R Z6942 u44 44),Z3449,Z3449⟩⟩,⟨⟨(R u65 Z415 65),Z4623,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5456 u27 27) u91 91),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2452 u107 107),Z5851,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3677,(R Z7128 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R Z674 u46 46),Z4985,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1739,Z5564,Z1739,Z1739⟩,⟨(R Z2692 u20 20),Z6751,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨Z3876,(R Z7274 u44 44),Z3876,Z3876⟩⟩,⟨⟨(R u65 Z853 65),(R Z5273 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1921,(R Z5678 u107 107),Z1921,Z1921⟩,⟨(R u57 Z3029 57),(R (R Z6844 u28 28) u44 44),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4280 u107 107),Z7575,(R Z4280 u107 107),(R Z4280 u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4291,(R Z7588 u28 28),(R u1 Z6 1)⟩,⟨(R u84 (R u82 Z894 82) 84),(R Z5284 u107 107),(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨Z1928,Z5683,Z1928,Z1928⟩,⟨(R u121 Z3055 121),Z6850,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z247,(R Z4435 u107 107),(R Z7806 u116 116),Z247⟩,⟨(R u71 Z1158 71),(R Z5384 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),(R Z5773 u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3458,Z6975,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z427 65),Z4632,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1485,(R (R Z5462 u27 27) u91 91),Z1485,Z1485⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z5857,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3696,(R (R Z7133 u28 28) u44 44),Z3696,Z3696⟩⟩,⟨⟨Z679,Z4990,Z679,Z679⟩,⟨(R Z1759 u106 106),Z5585,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6756,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3881,Z7295,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4328 u27 27) u91 91),Z7637,(R u65 Z27 65)⟩,⟨(R (R Z942 u20 20) u27 27),(R (R (R Z5318 u27 27) u91 91) u107 107),(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨(R Z1973 u118 118),Z5704,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R Z3233 u55 55) u61 61) u64 64),Z6871,(R (R (R Z3233 u55 55) u61 61) u64 64),(R (R (R Z3233 u55 55) u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),Z4488,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1207 u20 20),Z5402,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2289 u106 106) u107 107),(R Z5791 u107 107),(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨Z3530,Z7019,Z3530,Z3530⟩⟩,⟨⟨(R (R Z489 u76 76) u106 106),Z4695,(R (R Z489 u76 76) u106 106),(R (R Z489 u76 76) u106 106)⟩,⟨Z1583,(R (R (R Z5478 u27 27) u91 91) u107 107),Z1583,Z1583⟩,⟨(R u57 Z2509 57),Z6269,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3756,(R Z7163 u44 44),Z3756,Z3756⟩⟩,⟨⟨(R u7 Z720 7),(R Z5020 u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1813 u107 107),(R Z5615 u106 106),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u119 Z2864 119),Z6776,(R u119 Z2864 119),(R u119 Z2864 119)⟩,⟨Z4080,(R (R Z7393 u44 44) u116 116),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),(R (R Z4352 u27 27) u91 91),(R (R Z7728 u44 44) u116 116),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1041,Z5346,Z1041,Z1041⟩,⟨(R u119 (R u71 Z2022 71) 119),Z5727,(R u119 (R u71 Z2022 71) 119),(R u119 (R u71 Z2022 71) 119)⟩,⟨Z3351,Z6894,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z332 71),Z4535,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1228,(R (R Z5424 u27 27) u91 91),Z1228,Z1228⟩,⟨(R u110 Z2330 110),(R Z5812 u107 107),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3595,Z7056,Z3595,Z3595⟩⟩,⟨⟨Z599,Z4935,Z599,Z599⟩,⟨Z1638,(R (R Z5494 u27 27) u91 91),Z1638,Z1638⟩,⟨(R (R Z2585 u18 18) u54 54),Z6718,(R (R Z2585 u18 18) u54 54),(R (R Z2585 u18 18) u54 54)⟩,⟨Z3799,Z7215,Z3799,Z3799⟩⟩,⟨⟨(R u12 Z770 12),Z5049,(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1845,Z5642,Z1845,Z1845⟩,⟨(R u119 Z2914 119),(R Z6808 u28 28),(R u119 Z2914 119),(R u119 Z2914 119)⟩,⟨Z4192,(R Z7440 u44 44),Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4392,(R Z7760 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),Z5368,(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨Z2067,Z5752,Z2067,Z2067⟩,⟨Z3390,Z6925,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z364 71),(R Z4587 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u82 Z1322 82),(R (R (R Z5444 u27 27) u91 91) u106 106),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2407,Z5833,Z2407,Z2407⟩,⟨Z3645,Z7077,Z3645,Z3645⟩⟩,⟨⟨Z646,(R (R (R Z4956 u27 27) u91 91) u106 106),Z646,Z646⟩,⟨(R u65 Z1701 65),Z5524,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2669,(R Z6738 u28 28),Z2669,Z2669⟩,⟨Z3859,(R Z7252 u28 28),Z3859,Z3859⟩⟩,⟨⟨Z811,(R (R Z5211 u27 27) u91 91),Z811,Z811⟩,⟨Z1879,(R Z5664 u106 106),Z1879,Z1879⟩,⟨(R u121 Z2962 121),Z6831,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4255 u27 27) u91 91),Z7463,(R (R Z4255 u27 27) u91 91),(R (R Z4255 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4304,(R Z7592 u28 28),(R u1 Z13 1)⟩,⟨(R u84 (R u82 Z902 82) 84),Z5297,(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5687,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6856,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z269,Z4443,(R Z7812 u44 44),Z269⟩,⟨(R u71 Z1169 71),(R Z5389 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),(R Z5778 u106 106),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3498,(R Z6993 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z436,Z4644,Z436,Z436⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R (R Z5466 u27 27) u91 91) u106 106),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u110 Z2481 110),Z5861,(R u110 Z2481 110),(R u110 Z2481 110)⟩,⟨Z3712,Z7145,Z3712,Z3712⟩⟩,⟨⟨Z689,Z4995,Z689,Z689⟩,⟨(R Z1763 u106 106),Z5590,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2764,(R Z6760 u44 44),Z2764,Z2764⟩,⟨Z3885,Z7299,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4334 u27 27) u91 91) u107 107),(R (R Z7648 u28 28) u44 44),(R u65 Z31 65)⟩,⟨(R u84 (R u82 Z998 82) 84),(R (R Z5322 u27 27) u91 91),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R u7 Z1986 7),(R Z5709 u106 106),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u119 Z3255 119),(R Z6878 u44 44),(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R u71 Z319 71),Z4494,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1213 84),Z5407,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5795 u107 107),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3546,(R Z7025 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u12 Z500 12),Z4703,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1595,(R (R Z5482 u27 27) u91 91),Z1595,Z1595⟩,⟨(R u121 Z2535 121),(R Z6333 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3762,Z7173,Z3762,Z3762⟩⟩,⟨⟨(R u71 Z733 71),Z5032,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1817 u107 107),(R Z5621 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u119 Z2869 119),Z6782,(R u119 Z2869 119),(R u119 Z2869 119)⟩,⟨Z4092,Z7415,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4362 u27 27) u91 91),(R Z7738 u28 28),(R u65 Z68 65)⟩,⟨Z1051,Z5355,Z1051,Z1051⟩,⟨Z2038,Z5736,Z2038,Z2038⟩,⟨Z3359,Z6898,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z336 7),(R Z4559 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1268 121),(R (R Z5431 u27 27) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2347 u125 125),(R Z5816 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3611,Z7060,Z3611,Z3611⟩⟩,⟨⟨Z620,(R Z4942 u106 106),Z620,Z620⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5498 u27 27) u91 91),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2613,Z6724,Z2613,Z2613⟩,⟨Z3805,(R Z7223 u44 44),Z3805,Z3805⟩⟩,⟨⟨Z782,Z5053,Z782,Z782⟩,⟨Z1851,Z5649,Z1851,Z1851⟩,⟨(R u57 Z2937 57),Z6812,(R u57 Z2937 57),(R u57 Z2937 57)⟩,⟨Z4204,(R Z7446 u28 28),Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4403,(R (R Z7766 u28 28) u116 116),(R u84 Z179 84)⟩,⟨(R u82 Z1103 82),Z5372,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z2072,(R (R Z5757 u106 106) u107 107),Z2072,Z2072⟩,⟨Z3434,Z6934,Z3434,Z3434⟩⟩,⟨⟨(R u71 Z368 71),(R Z4602 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1433,(R (R Z5448 u27 27) u91 91),Z1433,Z1433⟩,⟨Z2435,Z5837,Z2435,Z2435⟩,⟨Z3661,(R Z7103 u44 44),Z3661,Z3661⟩⟩,⟨⟨Z651,(R (R Z4960 u27 27) u91 91),Z651,Z651⟩,⟨Z1712,Z5530,Z1712,Z1712⟩,⟨Z2677,Z6742,Z2677,Z2677⟩,⟨Z3863,(R Z7261 u44 44),Z3863,Z3863⟩⟩,⟨⟨(R u1 Z828 1),Z5245,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1895,(R Z5668 u106 106),Z1895,Z1895⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6835 u44 44),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨Z4266,Z7469,Z4266,Z4266⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4314 u27 27) u91 91),(R Z7601 u44 44),(R u1 Z18 1)⟩,⟨(R u84 (R u82 Z906 82) 84),Z5308,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R u110 Z1952 110),Z5693,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z6860,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z293,Z4456,Z7824,Z293⟩,⟨(R u119 (R u71 Z1175 71) 119),Z5393,(R u119 (R u71 Z1175 71) 119),(R u119 (R u71 Z1175 71) 119)⟩,⟨(R Z2161 u46 46),(R Z5783 u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3505,(R (R Z6997 u28 28) u44 44),Z3505,Z3505⟩⟩,⟨⟨(R u12 Z453 12),Z4654,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1553,(R (R (R Z5470 u27 27) u91 91) u106 106),Z1553,Z1553⟩,⟨Z2487,Z5867,Z2487,Z2487⟩,⟨Z3733,(R Z7150 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R Z699 u94 94),Z5006,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1779,(R Z5599 u107 107),Z1779,Z1779⟩,⟨(R u119 Z2854 119),Z6766,(R u119 Z2854 119),(R u119 Z2854 119)⟩,⟨Z4060,Z7321,Z4060,Z4060⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4339 u27 27) u91 91),(R (R Z7683 u44 44) u116 116),Z35⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z5326 u27 27) u91 91),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨(R u71 Z2007 71),(R Z5715 u106 106),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3319,Z6885,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z324 71),Z4506,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1220 84),Z5412,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2313,(R Z5800 u107 107),Z2313,Z2313⟩,⟨Z3563,Z7042,Z3563,Z3563⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z4708,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1603,(R (R Z5486 u27 27) u91 91),Z1603,Z1603⟩,⟨(R u121 Z2544 121),(R Z6533 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3776,Z7189,Z3776,Z3776⟩⟩,⟨⟨(R u71 Z742 71),Z5038,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1822,Z5628,Z1822,Z1822⟩,⟨(R u119 Z2875 119),Z6786,(R u119 Z2875 119),(R u119 Z2875 119)⟩,⟨Z4102,Z7420,Z4102,Z4102⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4368 u27 27) u91 91),(R (R Z7744 u28 28) u44 44),Z88⟩,⟨Z1064,Z5359,Z1064,Z1064⟩,⟨Z2053,Z5741,Z2053,Z2053⟩,⟨Z3376,Z6911,Z3376,Z3376⟩⟩,⟨⟨(R u7 Z340 7),(R Z4568 u106 106),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R (R Z5435 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 (R u110 Z2388 110) 126),Z5820,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,⟨Z3616,Z7069,Z3616,Z3616⟩⟩,⟨⟨Z628,Z4947,Z628,Z628⟩,⟨(R u1 Z1666 1),(R (R Z5503 u27 27) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2655,Z6728,Z2655,Z2655⟩,⟨Z3827,Z7232,Z3827,Z3827⟩⟩,⟨⟨Z800,Z5197,Z800,Z800⟩,⟨Z1859,Z5655,Z1859,Z1859⟩,⟨(R u57 Z2945 57),Z6818,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4224,(R Z7450 u28 28),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4416,(R Z7783 u44 44),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z5376 u106 106),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2076,(R Z5762 u106 106),Z2076,Z2076⟩,⟨Z3445,Z6938,Z3445,Z3445⟩⟩,⟨⟨Z387,(R Z4616 u107 107),Z387,Z387⟩,⟨Z1447,(R (R Z5453 u27 27) u91 91),Z1447,Z1447⟩,⟨(R Z2449 u107 107),Z5846,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3668,(R Z7114 u44 44),Z3668,Z3668⟩⟩,⟨⟨Z657,(R Z4981 u106 106),Z657,Z657⟩,⟨Z1729,(R Z5545 u106 106),Z1729,Z1729⟩,⟨(R Z2688 u20 20),(R Z6746 u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩,⟨Z3873,Z7269,Z3873,Z3873⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R Z5268 u106 106) u107 107),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1914,(R Z5673 u107 107),Z1914,Z1914⟩,⟨(R u57 Z3019 57),(R Z6841 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨(R Z4274 u106 106),(R Z7481 u116 116),(R Z4274 u106 106),(R Z4274 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4320 u27 27) u91 91),(R (R Z7628 u44 44) u116 116),(R u65 Z22 65)⟩,⟨(R u82 Z915 82),(R (R Z5314 u27 27) u91 91),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨(R u110 Z1959 110),Z5699,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z6865 u44 44),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z297,(R Z4476 u106 106),(R Z7830 u116 116),Z297⟩,⟨(R Z1203 u20 20),Z5397,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2207,(R Z5787 u106 106),Z2207,Z2207⟩,⟨Z3521,Z7006,Z3521,Z3521⟩⟩,⟨⟨Z472,Z4668,Z472,Z472⟩,⟨(R Z1578 u27 27),(R (R (R Z5474 u27 27) u91 91) u107 107),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u110 Z2495 110),Z5872,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨Z3739,(R Z7156 u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z713 7),(R Z5015 u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1791,Z5606,Z1791,Z1791⟩,⟨(R u119 Z2859 119),Z6770,(R u119 Z2859 119),(R u119 Z2859 119)⟩,⟨Z4068,(R (R Z7358 u28 28) u44 44),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4344 u27 27) u91 91),(R Z7708 u44 44),(R u1 Z40 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5342 u106 106),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u71 Z2016 71),(R Z5721 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3333,Z6890,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z328 71),(R Z4516 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1224,(R (R Z5419 u27 27) u91 91),Z1224,Z1224⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5806 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3569,(R Z7049 u44 44),Z3569,Z3569⟩⟩,⟨⟨(R u12 Z551 12),Z4728,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1614,(R (R Z5490 u27 27) u91 91),Z1614,Z1614⟩,⟨Z2560,Z6713,Z2560,Z2560⟩,⟨Z3783,Z7195,Z3783,Z3783⟩⟩,⟨⟨(R u71 Z749 71),Z5042,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1830,Z5632,Z1830,Z1830⟩,⟨Z2897,Z6790,Z2897,Z2897⟩,⟨Z4112,Z7426,Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4384 u106 106),(R Z7751 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1074,(R Z5364 u107 107),Z1074,Z1074⟩,⟨Z2059,Z5746,Z2059,Z2059⟩,⟨Z3384,Z6920,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z344 7),(R Z4579 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5439 u27 27) u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2401,Z5826,Z2401,Z2401⟩,⟨Z3620,Z7073,Z3620,Z3620⟩⟩,⟨⟨Z637,Z4951,Z637,Z637⟩,⟨(R u65 Z1694 65),(R (R Z5508 u27 27) u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,Z6733,Z2659,Z2659⟩,⟨Z3835,Z7245,Z3835,Z3835⟩⟩,⟨⟨(R Z807 u76 76),Z5201,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1868 u116 116),Z5660,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2955 121),Z6824,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4246,Z7456,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4425,Z7798,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5380 u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2080,(R Z5766 u106 106),Z2080,Z2080⟩,⟨Z3451,Z6943,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z418 65),Z4624,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R Z5457 u27 27) u91 91),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2453 u107 107),Z5852,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3689,(R Z7129 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4986,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1741,Z5570,Z1741,Z1741⟩,⟨Z2719,Z6752,Z2719,Z2719⟩,⟨Z3877,(R Z7276 u116 116),Z3877,Z3877⟩⟩,⟨⟨(R u65 Z854 65),(R Z5275 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1922,(R Z5679 u107 107),Z1922,Z1922⟩,⟨(R u57 Z3030 57),(R Z6845 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨Z4283,(R Z7578 u28 28),Z4283,Z4283⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28902 ok28902)
