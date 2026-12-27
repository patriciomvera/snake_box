import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1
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
private def s32001 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98965375500340) (lf 90117) (lf 90117)) (node (lf 1335331) (lf 1080962874132316212) (lf 1335331) (lf 1335331)) (node (lf 106115691421881) (lf 134702523875376) (lf 106115691421881) (lf 106115691421881)) (node (lf 55531914428452) (lf 828750302701420570) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 352267) (lf 1117002668079775816) (lf 352267) (lf 352267)) (node (lf 58827831877675) (lf 1116998268757917760) (lf 58827831877675) (lf 58827831877675)) (node (lf 98531217821735768159698950) (lf 6051225685288554807304) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584202856) (lf 855785095410728998) (lf 7584202856) (lf 7584202856))) (node (node (lf 12013707411) (lf 126453166194790) (lf 12013707411) (lf 12013707411)) (node (lf 62125695672337) (lf 8855473095452583051340) (lf 62125695672337) (lf 62125695672337)) (node (lf 1695943) (lf 972886380290555912) (lf 1695943) (lf 1695943)) (lf 3162383)) (node (node (lf 15944730714125) (lf 9150449846254446313516) (lf 15944730714125) (lf 15944730714125)) (node (lf 104465551376534) (lf 1103475376321282056) (lf 104465551376534) (lf 104465551376534)) (node (lf 136903762026697) (lf 675621314945531924) (lf 136903762026697) (lf 136903762026697)) (lf 774704907143184412))) (node (node (node (lf 1335431) (lf 1026922978950807610) (lf 1335431) (lf 1335431)) (node (lf 55528894275619) (lf 864793388808405050) (lf 55528894275619) (lf 55528894275619)) (node (lf 5033746499) (lf 1103512763743715396) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 828753601639006240) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 112711552966797) (lf 1026937272601968724) (lf 112711552966797) (lf 112711552966797)) (node (lf 24741897609229) (lf 918844282260521032) (lf 24741897609229) (lf 24741897609229)) (node (lf 14564270279) (lf 972865489569316872) (lf 14564270279) (lf 14564270279)) (node (lf 2007267) (lf 891813892698193962) (lf 2007267) (lf 2007267))) (node (node (lf 46732801187861) (lf 8043591149838238384156) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833297) (lf 9150666041026793046100) (lf 132503030833297) (lf 132503030833297)) (node (lf 16174915785) (lf 6272559594774731063308) (lf 16174915785) (lf 16174915785)) (lf 3309861)) (node (node (lf 846764701413228692) (lf 8855355984270085161004) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 32438948806682) (lf 134704671064076) (lf 32438948806682) (lf 32438948806682)) (node (lf 122610245001371) (lf 972867689397911572) (lf 122610245001371) (lf 122610245001371)) (lf 1035913685262712860))) (node (node (node (lf 4630618117) (lf 105562176667712) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565637) (lf 1026922976333447226) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042054213) (lf 7231754255613330292744) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642313) (lf 8191237162221244547104) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1433739) (lf 131950724382806) (lf 1433739) (lf 1433739)) (node (lf 6936768500368374268044) (lf 1080973869248593992) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 99740291233317385855918090) (lf 747672311913824264) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121139304) (lf 8781560002974881234992) (lf 8121139304) (lf 8121139304))) (node (node (lf 10671546515) (lf 8486403079600620503068) (lf 10671546515) (lf 10671546515)) (node (lf 12550824083) (lf 131948912394326) (lf 12550824083) (lf 12550824083)) (node (lf 5839167571) (lf 7305604284502109274124) (lf 5839167571) (lf 5839167571)) (lf 3309873)) (node (node (lf 10805829783) (lf 9150666019036560490540) (lf 10805829783) (lf 10805829783)) (node (lf 12953559213) (lf 1103475377260806166) (lf 12953559213) (lf 12953559213)) (node (lf 15101321423) (lf 891794097059708948) (lf 15101321423) (lf 15101321423)) (lf 918828891312324652))) (node (node (node (lf 73735) (lf 918844284475113544) (lf 73735) (lf 73735)) (node (lf 12416589991) (lf 8265042170506912530496) (lf 12416589991) (lf 12416589991)) (node (lf 125908377247941) (lf 666607518621007880) (lf 125908377247941) (lf 125908377247941)) (node (lf 1080994217999302828) (lf 7453277329477995986980) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 9731940489) (lf 1035951066443415563) (lf 9731940489) (lf 9731940489)) (node (lf 7449600047) (lf 9150611991234194735176) (lf 7449600047) (lf 7449600047)) (node (lf 15906480331) (lf 8781442887394336833544) (lf 15906480331) (lf 15906480331)) (node (lf 3187075) (lf 972886384317087812) (lf 3187075) (lf 3187075))) (node (node (lf 120407194837147) (lf 8412724189696705167388) (lf 120407194837147) (lf 120407194837147)) (node (lf 9002839869819446395028) (lf 9150666047623862812768) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 119311307530437) (lf 7453250294686092181516) (lf 119311307530437) (lf 119311307530437)) (lf 3277151)) (node (node (lf 53330676293661) (lf 8486403092794760036404) (lf 53330676293661) (lf 53330676293661)) (node (lf 1581247) (lf 1103478676735262756) (lf 1581247) (lf 1581247)) (node (lf 1859683) (lf 972874286601994262) (lf 1859683) (lf 1859683)) (lf 837768496066019380)))) (node (node (node (node (lf 286731) (lf 1116991671687872523) (lf 286731) (lf 286731)) (node (lf 11208532131) (lf 9150566944242804670516) (lf 11208532131) (lf 11208532131)) (node (lf 106115557171377) (lf 134703463465030) (lf 106115557171377) (lf 106115557171377)) (node (lf 1099008066820260036) (lf 720660609754202138) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1400971) (lf 981896878281670732) (lf 1400971) (lf 1400971)) (node (lf 90068884478223274941366282) (lf 9150566950839874437184) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486430125394151096454) (lf 828747002958528520) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175194349) (lf 118759605190694) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161207443) (lf 131950724382826) (lf 14161207443) (lf 14161207443)) (node (lf 11216124835161333678096) (lf 1008922871206690900) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14966972619) (lf 972888579313844232) (lf 14966972619) (lf 14966972619)) (lf 3293455)) (node (node (lf 17594132365324) (lf 8043681230626878980140) (lf 17594132365324) (lf 17594132365324)) (node (lf 16711688377) (lf 1103489669972656136) (lf 16711688377) (lf 16711688377)) (node (lf 136354476007636) (lf 7305604288900155785236) (lf 136354476007636) (lf 136354476007636)) (lf 864776899422322716))) (node (node (node (lf 1597579) (lf 1080966174479351866) (lf 1597579) (lf 1597579)) (node (lf 10773348923200854310916) (lf 900822185827434554) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15235326147) (lf 134704671572042) (lf 15235326147) (lf 15235326147)) (node (lf 127008761233574) (lf 7305676353091263610912) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 7527046286980976582794) (lf 1117009264881107028) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 24741830492172) (lf 8043735289215570313288) (lf 24741830492172) (lf 24741830492172)) (node (lf 13490495625) (lf 6493992579054663139336) (lf 13490495625) (lf 13490495625)) (node (lf 1859763) (lf 855777394668585002) (lf 1859763) (lf 1859763))) (node (node (lf 99516339626117) (lf 7379535384781250838556) (lf 99516339626117) (lf 99516339626117)) (node (lf 132504104607889) (lf 119853881704534) (lf 132504104607889) (lf 132504104607889)) (node (lf 16174915729) (lf 7231790286609372577804) (lf 16174915729) (lf 16174915729)) (lf 3260711)) (node (node (lf 1302559) (lf 8855392013067104190508) (lf 1302559) (lf 1302559)) (node (lf 105015911211163) (lf 1103472078591655956) (lf 105015911211163) (lf 105015911211163)) (node (lf 120410617757850) (lf 972870987932844052) (lf 120410617757850) (lf 120410617757850)) (lf 1080949681536499740))) (node (node (node (lf 9463472261) (lf 1026926274868150283) (lf 9463472261) (lf 9463472261)) (node (lf 1324114368157466630) (lf 9150566947541339553850) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 55531042021381) (lf 8190984947447971807240) (lf 55531042021381) (lf 55531042021381)) (node (lf 13282196226605860028488) (lf 972888580924456992) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 1695879) (lf 1026940570868416602) (lf 1695879) (lf 1695879)) (node (lf 8707709974640019669132) (lf 8486484168583169130568) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8043708269824413548682) (lf 7231889363602151653384) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712106168) (lf 909834889216999492) (lf 16712106168) (lf 16712106168))) (node (node (lf 2214780937) (lf 9150503880653881835548) (lf 2214780937) (lf 2214780937)) (node (lf 3557179428) (lf 8855446081551400173658) (lf 3557179428) (lf 3557179428)) (node (lf 14295916739) (lf 828750301761896460) (lf 14295916739) (lf 14295916739)) (lf 3309887)) (node (node (lf 12819095707) (lf 9150422829054728552500) (lf 12819095707) (lf 12819095707)) (node (lf 12684992669) (lf 134704671146006) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926708908190) (lf 999880488116797460) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 1008900883859898412))) (node (node (node (lf 1122439) (lf 981894679258415176) (lf 1122439) (lf 1122439)) (node (lf 11879620745) (lf 9150485886046581620800) (lf 11879620745) (lf 11879620745)) (node (lf 8412670172896167502018) (lf 6124994647185017716744) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 62129856929839) (lf 101166076461092) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10805715081) (lf 1117015860944044043) (lf 10805715081) (lf 10805715081)) (node (lf 16040468655) (lf 1080973869248757832) (lf 16040468655) (lf 16040468655)) (node (lf 13758931085) (lf 118759604944904) (lf 13758931085) (lf 13758931085)) (node (lf 3318163) (lf 909835983359918150) (lf 3318163) (lf 3318163))) (node (node (lf 102815008776339) (lf 9150611967044938924060) (lf 102815008776339) (lf 102815008776339)) (node (lf 12416606375) (lf 1117018059967381604) (lf 12416606375) (lf 12416606375)) (node (lf 1098997070630109380) (lf 792710507210866700) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3342697)) (node (node (lf 106113677910173) (lf 8486421107193269551156) (lf 106113677910173) (lf 106113677910173)) (node (lf 1564859) (lf 134702523793446) (lf 1564859) (lf 1564859)) (node (lf 7181459523) (lf 101165136936982) (lf 7181459523) (lf 7181459523)) (lf 900818890849321012)))) (node (node (node (node (lf 77978150488493595035746308) (lf 900822189115768890) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 8855464075059188760628) (lf 11476983971) (lf 11476983971)) (node (lf 869299194305118384) (lf 134706147819630) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1099008066820014244) (lf 792718203792261146) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 80999653353768227677749252) (lf 112157300195339) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 9150620994035402981440) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1646665) (lf 972862191034384392) (lf 1646665) (lf 1646665)) (node (lf 132507124990128) (lf 972886382303821862) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1220629) (lf 1117024658043895920) (lf 1220629) (lf 1220629)) (node (lf 12953460911) (lf 9150566961834990714964) (lf 12953460911) (lf 12953460911)) (node (lf 16040845519) (lf 1071975467697684488) (lf 16040845519) (lf 16040845519)) (lf 3326231)) (node (node (lf 86322065875085) (lf 8855337969871575646252) (lf 86322065875085) (lf 86322065875085)) (node (lf 16711688377) (lf 1103463281961631756) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 6272613642368306118676) (lf 1794139) (lf 1794139)) (lf 918820095219302428))) (node (node (node (lf 7158066364012550996100) (lf 1116994971498381370) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 8486403096093294919738) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161633475) (lf 134706147213416) (lf 14161633475) (lf 14161633475)) (node (lf 66527500755045) (lf 972874287273082912) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647199) (lf 123154362794070) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 954873079279550536) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663051) (lf 738665112659066888) (lf 1663051) (lf 1663051)) (node (lf 2007269) (lf 891806191687614506) (lf 2007269) (lf 2007269))) (node (node (lf 810733704834072708) (lf 8486367050803601473564) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557187603) (lf 1035951066443415638) (lf 3557187603) (lf 3557187603)) (node (lf 16175079569) (lf 8191020978444014092300) (lf 16175079569) (lf 16175079569)) (lf 3195179)) (node (node (lf 6375612447) (lf 1116987273641639980) (lf 6375612447) (lf 6375612447)) (node (lf 855787295844155546) (lf 1103486372243030036) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 53332690034767) (lf 891813891221798932) (lf 53332690034767) (lf 53332690034767)) (lf 1116978478823964700))) (node (node (node (lf 10000375941) (lf 105562176831552) (lf 10000375941) (lf 10000375941)) (node (lf 15503515811) (lf 9150611983537613340730) (lf 15503515811) (lf 15503515811)) (node (lf 117111747289283) (lf 5682263782215928414216) (lf 117111747289283) (lf 117111747289283)) (node (lf 60480320782378) (lf 999887085186564128) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 7600842271574581133446) (lf 119856096428122) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 8412724213885960978504) (lf 3288719399) (lf 3288719399)) (node (lf 981897982089117834) (lf 8191120055436793167880) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941693) (lf 108864000032838) (lf 1941693) (lf 1941693))) (node (node (lf 50031738724379) (lf 9150539909450900865052) (lf 50031738724379) (lf 50031738724379)) (node (lf 103915996995733) (lf 1117012562409242714) (lf 103915996995733) (lf 103915996995733)) (node (lf 981901281160872082) (lf 972865489837752332) (lf 981901281160872082) (lf 981901281160872082)) (lf 3211591)) (node (node (lf 14966841503) (lf 8486367063997741006900) (lf 14966841503) (lf 14966841503)) (node (lf 35738356244511) (lf 134700510019610) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510329888) (lf 972865490508840982) (lf 6510329888) (lf 6510329888)) (lf 1035922481624170540))) (node (node (node (lf 1122313) (lf 1026930672914726923) (lf 1122313) (lf 1122313)) (node (lf 101166882275492) (lf 8043735284817523802176) (lf 101166882275492) (lf 101166882275492)) (node (lf 8412670172895966150788) (lf 7231799291609604079624) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507192058031) (lf 1071975469576732708) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1319057) (lf 1035953267949748324) (lf 1319057) (lf 1319057)) (node (lf 12819226791) (lf 9150539935839179931724) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 7305766411889671651336) (lf 1695823) (lf 1695823)) (node (lf 3227913) (lf 1071965570348154950) (lf 3227913) (lf 3227913))) (node (node (lf 6862900449933387776138) (lf 810742496698466348) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12416508055) (lf 1117024657037197418) (lf 12416508055) (lf 12416508055)) (node (lf 1098997070629994644) (lf 855760901994168332) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3342703)) (node (node (lf 123708011454621) (lf 8486457135990288580660) (lf 123708011454621) (lf 123708011454621)) (node (lf 1564831) (lf 134701315325990) (lf 1564831) (lf 1564831)) (node (lf 15504007363) (lf 882787997316579350) (lf 15504007363) (lf 15504007363)) (lf 954862086377865268)))) (node (node (node (node (lf 1335429) (lf 954865384912748602) (lf 1335429) (lf 1335429)) (node (lf 15235113123) (lf 9150620987438333214772) (lf 15235113123) (lf 15235113123)) (node (lf 869298094524989600) (lf 1103490773510832196) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 57731273252903) (lf 855768598575562778) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 95118293082253) (lf 1117004865827602439) (lf 95118293082253) (lf 95118293082253)) (node (lf 837765199679471754) (lf 918844280918343752) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 57729259970569) (lf 828750301493461000) (lf 57729259970569) (lf 57729259970569)) (node (lf 811091) (lf 7453277332776530870314) (lf 811091) (lf 811091))) (node (node (lf 3557007381) (lf 8043555121041219354652) (lf 3557007381) (lf 3557007381)) (node (lf 11879686289) (lf 9150611997831264501844) (lf 11879686289) (lf 11879686289)) (node (lf 15101190345) (lf 5682263784414951669772) (lf 15101190345) (lf 15101190345)) (lf 3277083)) (node (node (lf 103914654638229) (lf 8043699245025388494892) (lf 103914654638229) (lf 103914654638229)) (node (lf 32439015923739) (lf 1103478675124649996) (lf 32439015923739) (lf 32439015923739)) (node (lf 51683154083866) (lf 7453205263087864905748) (lf 51683154083866) (lf 51683154083866)) (lf 85771235803164))) (node (node (node (lf 2483101701) (lf 918839882200645643) (lf 2483101701) (lf 2483101701)) (node (lf 12148056197) (lf 9150503897146556252218) (lf 12148056197) (lf 12148056197)) (node (lf 42336097181763) (lf 5903588682303826657288) (lf 42336097181763) (lf 42336097181763)) (node (lf 66527500755017) (lf 101165808025632) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1302673) (lf 126452897726550) (lf 1302673) (lf 1302673)) (node (lf 103915728511117) (lf 1008916274136924232) (lf 103915728511117) (lf 103915728511117)) (node (lf 58829040083011) (lf 7231871349203642138632) (lf 58829040083011) (lf 58829040083011)) (node (lf 8121147479) (lf 101166881767472) (lf 8121147479) (lf 8121147479))) (node (node (lf 7822230220957683957892) (lf 900805693153017884) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1532083) (lf 1080989262411497558) (lf 1532083) (lf 1532083)) (node (lf 1080987069697327248) (lf 972859992279531532) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3178801)) (node (node (lf 4228112407) (lf 9150593961442522431532) (lf 4228112407) (lf 4228112407)) (node (lf 12685107381) (lf 134700107366420) (lf 12685107381) (lf 12685107381)) (node (lf 12913153249393488019486) (lf 101165002719252) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 864785695783780396))) (node (node (node (lf 13221666949) (lf 1116998269764829248) (lf 13221666949) (lf 13221666949)) (node (lf 15503515811) (lf 7527172407557188288576) (lf 15503515811) (lf 15503515811)) (node (lf 125907840344261) (lf 7305577260705321746440) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175177901) (lf 7305676355290286866468) (lf 16175177901) (lf 16175177901))) (node (node (lf 3288473613) (lf 1117012563684425818) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 9150593976835685220424) (lf 4228243499) (lf 4228243499)) (node (lf 5167988748) (lf 7305703361494888349704) (lf 5167988748) (lf 5167988748)) (node (lf 1949886) (lf 14497022056) (lf 1949886) (lf 1949886))) (node (node (lf 85232590831888008332066826) (lf 1116978477548617756) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101716973625493) (lf 8855464099248444571744) (lf 101716973625493) (lf 101716973625493)) (node (lf 5704925204) (lf 738667311682322444) (lf 5704925204) (lf 5704925204)) (lf 3342663)) (node (node (lf 4362346525) (lf 900818887292551220) (lf 4362346525) (lf 4362346525)) (node (lf 12953575611) (lf 1103490771094913056) (lf 12953575611) (lf 12953575611)) (node (lf 123710025179297) (lf 828753600967917590) (lf 123710025179297) (lf 123710025179297)) (lf 1116987273641295879))) (node (node (node (lf 900799099506311300) (lf 109960491778120) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101166882259080) (lf 1026926274868330560) (lf 101166882259080) (lf 101166882259080)) (node (lf 56630687899719) (lf 8191029983444245594120) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040911023) (lf 7453250308979743342630) (lf 16040911023) (lf 16040911023))) (node (node (lf 1812111379) (lf 1117018060974129252) (lf 1812111379) (lf 1812111379)) (node (lf 35737416622125) (lf 9150593979034708475980) (lf 35737416622125) (lf 35737416622125)) (node (lf 6375989319) (lf 8191237149027105013768) (lf 6375989319) (lf 6375989319)) (lf 3195149)) (node (node (lf 8043618172539877081226) (lf 9150422824656682041388) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 104465954128038) (lf 1103466580228128776) (lf 104465954128038) (lf 104465954128038)) (node (lf 531476438915366982) (lf 6124994653782087483412) (lf 531476438915366982) (lf 531476438915366982)) (lf 94567060045835)) (node (node (lf 1008911880453079196) (lf 1008905279020646452) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 4362584112) (lf 1103489672254357546) (lf 4362584112) (lf 4362584112)) (node (lf 57731139264581) (lf 972888580253368342) (lf 57731139264581) (lf 57731139264581)) (lf 1026919680415924276))))) (node (node (node (node (node (lf 155653) (lf 1080962875944468532) (lf 155653) (lf 155653)) (node (lf 2617548835) (lf 1116991671688151092) (lf 2617548835) (lf 2617548835)) (node (lf 106115691421857) (lf 134704671359024) (lf 106115691421857) (lf 106115691421857)) (node (lf 130307497681093) (lf 7305631313796454940698) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 614411) (lf 954875280248963148) (lf 614411) (lf 614411)) (node (lf 58827831894059) (lf 8412697187890150195264) (lf 58827831894059) (lf 58827831894059)) (node (lf 127007083520195) (lf 6125012661583527231496) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129789796400) (lf 882806693175001126) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 14161191059) (lf 1080990363735162982) (lf 14161191059) (lf 14161191059)) (node (lf 62126769446929) (lf 9150621000632472748108) (lf 62126769446929) (lf 62126769446929)) (node (lf 1827023) (lf 8191246156226359771144) (lf 1827023) (lf 1827023)) (lf 3211535)) (node (node (lf 18143888187405) (lf 7527172396562072010796) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953526453) (lf 1103478674856214536) (lf 12953526453) (lf 12953526453)) (node (lf 136904298930377) (lf 5903651739295679725588) (lf 136904298930377) (lf 136904298930377)) (lf 810733703893778460))) (node (node (node (lf 1597575) (lf 1035930175722176523) (lf 1597575) (lf 1597575)) (node (lf 29140078338053) (lf 9150449853951027707962) (lf 29140078338053) (lf 29140078338053)) (node (lf 13356277955) (lf 134704671539270) (lf 13356277955) (lf 13356277955)) (node (lf 131407143297191) (lf 972868789714862112) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 6346382602072256233604) (lf 1035944471588290644) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 26941055082509) (lf 8855355999663247949896) (lf 26941055082509) (lf 26941055082509)) (node (lf 13490512009) (lf 8191075019440519381000) (lf 13490512009) (lf 13490512009)) (node (lf 2007251) (lf 909828291207708714) (lf 2007251) (lf 2007251))) (node (node (lf 99516339626131) (lf 8486313007608072929308) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460881) (lf 1008926169741606998) (lf 12953460881) (lf 12953460881)) (node (lf 13758963857) (lf 6493920523659648335884) (lf 13758963857) (lf 13758963857)) (lf 3162407)) (node (node (lf 846764701413228684) (lf 9150503889449974857772) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 105016045559979) (lf 134699570495500) (lf 105016045559979) (lf 105016045559979)) (node (lf 122060489244874) (lf 828753600833699860) (lf 122060489244874) (lf 122060489244874)) (lf 1035913683047514123))) (node (node (node (lf 2483200005) (lf 981890280943468608) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 1035930175722405946) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 7305541231908302716936) (lf 55531042086981) (lf 55531042086981)) (node (lf 13282196226605860044900) (lf 882793494874718240) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1695883) (lf 136348502523990) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486564) (lf 1117002666804428872) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 99740291233317385788735498) (lf 6494019600652427411464) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 991350) (lf 118759067811888) (lf 991350) (lf 991350))) (node (node (lf 86871553228934) (lf 900805694495195164) (lf 86871553228934) (lf 86871553228934)) (node (lf 1482805) (lf 136347495776342) (lf 1482805) (lf 1482805)) (node (lf 6107603027) (lf 7453178237092054122508) (lf 6107603027) (lf 6107603027)) (lf 3211583)) (node (node (lf 12819112095) (lf 7379535397975390371892) (lf 12819112095) (lf 12819112095)) (node (lf 12953559197) (lf 134702523662358) (lf 12953559197) (lf 12953559197)) (node (lf 15101321375) (lf 972888580119150612) (lf 15101321375) (lf 15101321375)) (lf 954857688331354156))) (node (node (node (lf 188423) (lf 954873081494143048) (lf 188423) (lf 188423)) (node (lf 11879637129) (lf 8412616123096857378880) (lf 11879637129) (lf 11879637129)) (node (lf 117111747289221) (lf 5682272789415183171592) (lf 117111747289221) (lf 117111747289221)) (node (lf 1957999) (lf 972874287541518372) (lf 1957999) (lf 1957999))) (node (node (lf 10805715085) (lf 1035951068926492768) (lf 10805715085) (lf 10805715085)) (node (lf 11879702699) (lf 1035937872572366920) (lf 11879702699) (lf 11879702699)) (node (lf 13758980237) (lf 882806691161735176) (lf 13758980237) (lf 13758980237)) (node (lf 3195139) (lf 909834883848290372) (lf 3195139) (lf 3195139))) (node (node (lf 102814874558611) (lf 8486511165991677591580) (lf 102814874558611) (lf 102814874558611)) (node (lf 9002857884217955877012) (lf 8855473108646722584676) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311307530389) (lf 972870987395973132) (lf 119311307530389) (lf 119311307530389)) (lf 3318163)) (node (node (lf 6509830161) (lf 8855337974269622157364) (lf 6509830161) (lf 6509830161)) (node (lf 12953575599) (lf 1103489671851704356) (lf 12953575599) (lf 12953575599)) (node (lf 6913040483) (lf 8781442895090918227990) (lf 6913040483) (lf 6913040483)) (lf 864790093561856052)))) (node (node (node (node (lf 548875) (lf 1116991672963498036) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 8412724202890844700724) (lf 11476967587) (lf 11476967587)) (node (lf 106115557171361) (lf 134703731900490) (lf 106115557171361) (lf 106115557171361)) (node (lf 1099008066820260004) (lf 828753601236353050) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 1663115) (lf 1026932874287022156) (lf 1663115) (lf 1663115)) (node (lf 90068884532267569981440010) (lf 8412724209487914467392) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1035937878814244998) (lf 7231817306008113594376) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 132507192107185) (lf 999900283486847014) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12013756563) (lf 136347495776267) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 1026937269984608340) (lf 11879702701) (lf 11879702701)) (node (lf 16040714443) (lf 909801898499457032) (lf 16040714443) (lf 16040714443)) (lf 3326223)) (node (node (lf 88521223397525) (lf 8265042159511796252716) (lf 88521223397525) (lf 88521223397525)) (node (lf 2039993) (lf 1103490769484300296) (lf 2039993) (lf 2039993)) (node (lf 136354006204616) (lf 7453178241490100633620) (lf 136354006204616) (lf 136354006204616)) (lf 864776899690758172))) (node (node (node (lf 1335443) (lf 1116994970222804999) (lf 1335443) (lf 1335443)) (node (lf 11611185315) (lf 8043681238323460374586) (lf 11611185315) (lf 11611185315)) (node (lf 13624729795) (lf 134703731245130) (lf 13624729795) (lf 13624729795)) (node (lf 130857387475110) (lf 7453250305681208459296) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 7527046286980775231620) (lf 1117009265149542484) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26391299260428) (lf 8265096218100487585864) (lf 26391299260428) (lf 26391299260428)) (node (lf 119310502109321) (lf 7305649318299359805448) (lf 119310502109321) (lf 119310502109321)) (node (lf 1728691) (lf 7305793452179133595690) (lf 1728691) (lf 1728691))) (node (node (lf 117108525670533) (lf 9150422815860589019164) (lf 117108525670533) (lf 117108525670533)) (node (lf 8855301943827497320592) (lf 1080983764853276758) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16175079625) (lf 7305577262904345001996) (lf 16175079625) (lf 16175079625)) (lf 3309863)) (node (node (lf 2214846491) (lf 9150539918246993887276) (lf 2214846491) (lf 2214846491)) (node (lf 102816351084699) (lf 1103473178103300116) (lf 102816351084699) (lf 102816351084699)) (node (lf 999919527894007962) (lf 765693307493105684) (lf 999919527894007962) (lf 999919527894007962)) (lf 1080949681804935196))) (node (node (node (lf 10000343173) (lf 1026926277485690944) (lf 10000343173) (lf 10000343173)) (node (lf 1324114368627269638) (lf 8412724206189379584058) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 97926681079912863791333380) (lf 630578721601978376) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030076604459) (lf 909815092638990368) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433759) (lf 1026940571136852058) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488437388) (lf 981894677043822664) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 927853687049044106) (lf 7305676339897124077576) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 136905573990584) (lf 107764488405060) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 2214764553) (lf 8043735265026314502172) (lf 2214764553) (lf 2214764553)) (node (lf 3557179412) (lf 9150593986731289870426) (lf 3557179412) (lf 3557179412)) (node (lf 14295916691) (lf 7231844329804901122060) (lf 14295916691) (lf 14295916691)) (lf 3350935)) (node (node (lf 14966579355) (lf 7379562419573154644020) (lf 14966579355) (lf 14966579355)) (node (lf 7084401006900703232156) (lf 134700241584150) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1843297) (lf 828750302432985110) (lf 1843297) (lf 1843297)) (lf 1026915279751708683))) (node (node (node (lf 1237127) (lf 1008916277022687304) (lf 1237127) (lf 1237127)) (node (lf 12416491657) (lf 8043699256020504772672) (lf 12416491657) (lf 12416491657)) (node (lf 7822338331541218279556) (lf 6272568599774962565128) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 110620845065368920025317422) (lf 972886382169604132) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11879456905) (lf 1117015862219309152) (lf 11879456905) (lf 11879456905)) (node (lf 11745452199) (lf 1117002666804592712) (lf 11745452199) (lf 11745452199)) (node (lf 15906480269) (lf 999900281473581064) (lf 15906480269) (lf 15906480269)) (node (lf 3350935) (lf 999917877820375110) (lf 3350935) (lf 3350935))) (node (node (lf 120407194820755) (lf 9150620974244193681436) (lf 120407194820755) (lf 120407194820755)) (node (lf 12416606359) (lf 9150666049822886068324) (lf 12416606359) (lf 12416606359)) (node (lf 1098997070630109332) (lf 8781442889593360089100) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3244399)) (node (node (lf 123705863954589) (lf 8855355988668131672116) (lf 123705863954589) (lf 123705863954589)) (node (lf 12819325103) (lf 1103489671985922086) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 972881983183503382) (lf 15504023779) (lf 15504023779)) (lf 918833285130780683)))) (node (node (node (node (lf 1106053) (lf 900822189384204346) (lf 1106053) (lf 1106053)) (node (lf 12013854883) (lf 9150611980239078457396) (lf 12013854883) (lf 12013854883)) (node (lf 869299194305118368) (lf 1103492972131467326) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1892455) (lf 8781442897289941483546) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 112159515033676) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 783720904639398026) (lf 1116998268758081600) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 57729259987013) (lf 693629116385280008) (lf 57729259987013) (lf 57729259987013)) (node (lf 974947) (lf 118758396723238) (lf 974947) (lf 974947))) (node (node (lf 3556941843) (lf 1117024658312331376) (lf 3556941843) (lf 3556941843)) (node (lf 16174686383) (lf 9150593983432754987092) (lf 16174686383) (lf 16174686383)) (node (lf 13893214409) (lf 999873891047030792) (lf 13893214409) (lf 13893214409)) (lf 3162395)) (node (node (lf 103914386186389) (lf 9150485875051465343020) (lf 103914386186389) (lf 103914386186389)) (node (lf 1531963) (lf 1103464381473275916) (lf 1531963) (lf 1531963)) (node (lf 52232909840411) (lf 828750302298767380) (lf 52232909840411) (lf 52232909840411)) (lf 954848891969896476))) (node (node (node (lf 1089541) (lf 900825487650652224) (lf 1089541) (lf 1089541)) (node (lf 12148121765) (lf 900822187169611834) (lf 12148121765) (lf 12148121765)) (node (lf 15235375299) (lf 5460866824533992112136) (lf 15235375299) (lf 15235375299)) (node (lf 57731273498697) (lf 8781442900588476366880) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81605370723245044590002182) (lf 123154631229526) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460059277) (lf 8855392028460266979400) (lf 103915460059277) (lf 103915460059277)) (node (lf 50033081294923) (lf 8781388844198808289288) (lf 50033081294923) (lf 50033081294923)) (node (lf 2007253) (lf 8781541985277836836906) (lf 2007253) (lf 2007253))) (node (node (lf 954848892909928580) (lf 9150449837458353291292) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1482931) (lf 1080987063388209238) (lf 1482931) (lf 1482931)) (node (lf 1080987069697327304) (lf 666609717644263436) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 3244331)) (node (node (lf 2080595991) (lf 8486484153190006341676) (lf 2080595991) (lf 2080595991)) (node (lf 846779546229620890) (lf 1103489670777962516) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 53332690001999) (lf 909828289731313684) (lf 53332690001999) (lf 53332690001999)) (lf 810742500255236140))) (node (node (node (lf 11074117765) (lf 105562445267008) (lf 11074117765) (lf 11074117765)) (node (lf 1433767) (lf 9150620990736868098106) (lf 1433767) (lf 1433767)) (node (lf 125907840311491) (lf 6124985639985762959368) (lf 125907840311491) (lf 125907840311491)) (node (lf 58830449360938) (lf 828753601907441700) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1187857) (lf 1080983766665396314) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 8486511190180933402696) (lf 4228259887) (lf 4228259887)) (node (lf 1679437) (lf 765686710423339016) (lf 1679437) (lf 1679437)) (node (lf 16376496316) (lf 1071965575314260038) (lf 16376496316) (lf 16376496316))) (node (node (lf 50031738740763) (lf 1026906483659030556) (lf 50031738740763) (lf 50031738740763)) (node (lf 99517816152213) (lf 9150666044325327929434) (lf 99517816152213) (lf 99517816152213)) (node (lf 1744981) (lf 720652913172807692) (lf 1744981) (lf 1744981)) (lf 3227975)) (node (node (lf 1318945) (lf 9150449850652492824628) (lf 1318945) (lf 1318945)) (node (lf 11732417495893935505438) (lf 1103473178908606496) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510329888) (lf 8191075027137100775446) (lf 6510329888) (lf 6510329888)) (lf 94565113888779))) (node (node (node (lf 9740205138888510980100) (lf 1026930675532202056) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 96768164659336) (lf 8486457142587358347328) (lf 96768164659336) (lf 96768164659336)) (node (lf 8412670172896167501956) (lf 7305586267904576503816) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16175194319) (lf 828755801064947750) (lf 16175194319) (lf 16175194319))) (node (node (lf 1450129) (lf 125351439925259) (lf 1450129) (lf 1450129)) (node (lf 16040452263) (lf 1080976068271849548) (lf 16040452263) (lf 16040452263)) (node (lf 5302214727) (lf 972881982243979272) (lf 5302214727) (lf 5302214727)) (node (lf 3293449) (lf 118760812642378) (lf 3293449) (lf 3293449))) (node (node (lf 8043492070650799079562) (lf 8486313016404165951532) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819259559) (lf 1103458883646619656) (lf 12819259559) (lf 12819259559)) (node (lf 52232641470487) (lf 972886380558991372) (lf 52232641470487) (lf 52232641470487)) (lf 3252619)) (node (node (lf 123708011454609) (lf 8855392017465150701620) (lf 123708011454609) (lf 123708011454609)) (node (lf 1581121) (lf 1103512761730449446) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 7453376400973216923670) (lf 15504007331) (lf 15504007331)) (lf 98965106901044)))) (node (node (node (node (lf 1597573) (lf 102263641784378) (lf 1597573) (lf 1597573)) (node (lf 8338730055520019054755) (lf 1116991671688314932) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1597507) (lf 1103492972534120516) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 891797395594592282) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 112711552868493) (lf 1117004867103031372) (lf 112711552868493) (lf 112711552868493)) (node (lf 1417261) (lf 8043699260418551283784) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 7231844327605877866504) (lf 13490512069) (lf 13490512069)) (node (lf 811059) (lf 972874287944171562) (lf 811059) (lf 811059))) (node (node (lf 5704491029) (lf 8264916049926136627228) (lf 5704491029) (lf 5704491029)) (node (lf 16174686381) (lf 8855473099850629562452) (lf 16174686381) (lf 16174686381)) (node (lf 16174932169) (lf 5903624713299868942348) (lf 16174932169) (lf 16174932169)) (lf 3293467)) (node (node (lf 103914654638221) (lf 8412634126500250615852) (lf 103914654638221) (lf 103914654638221)) (node (lf 34088820293674) (lf 134702523580428) (lf 34088820293674) (lf 34088820293674)) (node (lf 51683154018330) (lf 972865490374623252) (lf 51683154018330) (lf 51683154018330)) (lf 981870490002604060))) (node (node (node (lf 4630585349) (lf 918839886428602432) (lf 4630585349) (lf 4630585349)) (node (lf 15369412773) (lf 9150539925943575281722) (lf 15369412773) (lf 15369412773)) (node (lf 55530505150531) (lf 6051162634893771505672) (lf 55530505150531) (lf 55530505150531)) (node (lf 66528037642341) (lf 972881983854592032) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1433745) (lf 126450683002891) (lf 1433745) (lf 1433745)) (node (lf 130304007577741) (lf 1026930672914841672) (lf 130304007577741) (lf 130304007577741)) (node (lf 58829979623499) (lf 7305658325498614562824) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986798679) (lf 855780693203468336) (lf 7986798679) (lf 7986798679))) (node (node (lf 954862087519248516) (lf 8043681221830785957916) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 1466531) (lf 1117018059967332438) (lf 1466531) (lf 1466531)) (node (lf 1080987069697294480) (lf 5903651734897633214476) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 3211569)) (node (node (lf 6375596055) (lf 9150611975841031946284) (lf 6375596055) (lf 6375596055)) (node (lf 12685107373) (lf 1103466581167652886) (lf 12685107373) (lf 12685107373)) (node (lf 12913148743045081579550) (lf 7305793440084505690132) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 900814492802809900))) (node (node (node (lf 13221798021) (lf 1116998268757737483) (lf 13221798021) (lf 13221798021)) (node (lf 11879637157) (lf 7822320312737077985344) (lf 11879637157) (lf 11879637157)) (node (lf 125908377215173) (lf 7453151213295266594824) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676941) (lf 7453250307880231714852) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214731785) (lf 1026943869403299936) (lf 2214731785) (lf 2214731785)) (node (lf 7449468971) (lf 8486529204579442917448) (lf 7449468971) (lf 7449468971)) (node (lf 42336164282380) (lf 972874285662470152) (lf 42336164282380) (lf 42336164282380)) (node (lf 1818814) (lf 130854232637544) (lf 1818814) (lf 1818814))) (node (node (lf 85232590957989897477251082) (lf 8265123215508996046876) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 103915996881045) (lf 9150612004428334268512) (lf 103915996881045) (lf 103915996881045)) (node (lf 46734747664404) (lf 6272640659568023879692) (lf 46734747664404) (lf 46734747664404)) (lf 3162443)) (node (node (lf 6509830173) (lf 8043681235024925491252) (lf 6509830173) (lf 6509830173)) (node (lf 12953575611) (lf 134704671227936) (lf 12953575611) (lf 12953575611)) (node (lf 15101321377) (lf 7453232285785140805654) (lf 15101321377) (lf 15101321377)) (lf 1116987274648551468))) (node (node (node (lf 1138699) (lf 1080973871060746312) (lf 1138699) (lf 1138699)) (node (lf 1400875) (lf 1035933474257289280) (lf 1400875) (lf 1400875)) (node (lf 98530627489893313900199942) (lf 675614717875765256) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1080995317645164718) (lf 8781415882289246978086) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1812127763) (lf 1117018059967332363) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446959) (lf 8486529206778466173004) (lf 62126769446959) (lf 62126769446959)) (node (lf 7449731143) (lf 882780300735184904) (lf 7449731143) (lf 7449731143)) (lf 3244301)) (node (node (lf 1286173) (lf 7379562415175108132908) (lf 1286173) (lf 1286173)) (node (lf 104465954128022) (lf 1103469878763061256) (lf 104465954128022) (lf 104465954128022)) (node (lf 531476438915366934) (lf 828744804740546580) (lf 531476438915366934) (lf 531476438915366934)) (lf 109960491499527)) (node (node (lf 8265006124671624773776) (lf 1026919677798563892) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 4362584096) (lf 1103492970789290026) (lf 4362584096) (lf 4362584096)) (node (lf 57731139018789) (lf 999917874599149590) (lf 57731139018789) (lf 57731139018789)) (lf 1035926879402246196))))) (node (node (node (node (node (lf 286725) (lf 1116991671687872519) (lf 286725) (lf 286725)) (node (lf 2885984291) (lf 8486484157588052852788) (lf 2885984291) (lf 2885984291)) (node (lf 106115691389089) (lf 134701986414640) (lf 106115691389089) (lf 106115691389089)) (node (lf 125909316706469) (lf 7453205266386399789082) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1155211) (lf 112159246434380) (lf 1155211) (lf 1155211)) (node (lf 58827831861283) (lf 8486484164185122619456) (lf 58827831861283) (lf 58827831861283)) (node (lf 127007486189767) (lf 6272586614173472079880) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584202800) (lf 891813892429758502) (lf 7584202800) (lf 7584202800))) (node (node (lf 10403111059) (lf 1117019160485757030) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 1117004865827848268) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1958095) (lf 891787499989942280) (lf 1958095) (lf 1958095)) (lf 3244303)) (node (node (lf 17594132414484) (lf 7822320301741961707564) (lf 17594132414484) (lf 17594132414484)) (node (lf 1515701) (lf 134702523547656) (lf 1515701) (lf 1515701)) (node (lf 1117015867454554312) (lf 6272586620770541846548) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 810733704162213916))) (node (node (node (lf 1204363) (lf 1035930178205564986) (lf 1204363) (lf 1204363)) (node (lf 55528894341157) (lf 7527172404258653405242) (lf 55528894341157) (lf 55528894341157)) (node (lf 13624713411) (lf 134703462809670) (lf 13624713411) (lf 13624713411)) (node (lf 130857387704518) (lf 6494019613846566944800) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 7526974222789667537028) (lf 116557561544788) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 26391299309604) (lf 9150503904843137646664) (lf 26391299309604) (lf 26391299309604)) (node (lf 119310502125705) (lf 720650714149552136) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007219) (lf 118759605223466) (lf 2007219) (lf 2007219))) (node (node (lf 117108525670547) (lf 8855247889082935050268) (lf 117108525670547) (lf 117108525670547)) (node (lf 16174817457) (lf 1026940568519524438) (lf 16174817457) (lf 16174817457)) (node (lf 16175079629) (lf 828743704692031500) (lf 16175079629) (lf 16175079629)) (lf 3211559)) (node (node (lf 846763051944411276) (lf 954857684774584364) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 103916399583387) (lf 1103464382010146836) (lf 103916399583387) (lf 103916399583387)) (node (lf 122060489244826) (lf 747678908983590932) (lf 122060489244826) (lf 122060489244826)) (lf 1035913685531148316))) (node (node (node (lf 4630683653) (lf 981890281211904064) (lf 4630683653) (lf 4630683653)) (node (lf 1324083581831888902) (lf 1080966172667199546) (lf 1324083581831888902) (lf 1324083581831888902)) (node (lf 46734412128261) (lf 7453115184498247565320) (lf 46734412128261) (lf 46734412128261)) (node (lf 13282160193960349040712) (lf 972886381901168672) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1302663) (lf 136347495612427) (lf 1302663) (lf 1302663)) (node (lf 8707655931444491223180) (lf 8265123239698251857992) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 120410416455883) (lf 828755799051681800) (lf 120410416455883) (lf 120410416455883)) (node (lf 991336) (lf 118760007991358) (lf 991336) (lf 991336))) (node (node (lf 2214780949) (lf 8855337961075482624028) (lf 2214780949) (lf 2214780949)) (node (lf 29140480991253) (lf 1117024657037197398) (lf 29140480991253) (lf 29140480991253)) (node (lf 6107619411) (lf 972862191302819852) (lf 6107619411) (lf 6107619411)) (lf 3244351)) (node (node (lf 14966595743) (lf 837768492509249588) (lf 14966595743) (lf 14966595743)) (node (lf 12685058221) (lf 1103489670912180246) (lf 12685058221) (lf 12685058221)) (node (lf 14967070927) (lf 909808495569223700) (lf 14967070927) (lf 14967070927)) (lf 94567060389932))) (node (node (node (lf 319495) (lf 109960223178824) (lf 319495) (lf 319495)) (node (lf 12416508041) (lf 8486403099391829803072) (lf 12416508041) (lf 12416508041)) (node (lf 125907840311429) (lf 5903633718300100444168) (lf 125907840311429) (lf 125907840311429)) (node (lf 62129856929895) (lf 792723701350400036) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 11879456909) (lf 1117015860944044039) (lf 11879456909) (lf 11879456909)) (node (lf 11879702695) (lf 8855473093253559795784) (lf 11879702695) (lf 11879702695)) (node (lf 130305886871749) (lf 891813890416492552) (lf 130305886871749) (lf 130305886871749)) (node (lf 3252619) (lf 118760409989188) (lf 3252619) (lf 3252619))) (node (node (lf 120407060603027) (lf 9150593952646429409308) (lf 120407060603027) (lf 120407060603027)) (node (lf 9002857885867424645268) (lf 9150621013826612281444) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 117112149942421) (lf 765688909446594572) (lf 117112149942421) (lf 117112149942421)) (lf 3342687)) (node (node (lf 6510092321) (lf 9150485879449511854132) (lf 6510092321) (lf 6510092321)) (node (lf 12953575583) (lf 134704671260708) (lf 12953575583) (lf 12953575583)) (node (lf 7181475939) (lf 882806692101259286) (lf 7181475939) (lf 7181475939)) (lf 864790093830291508)))) (node (node (node (node (lf 286739) (lf 864793392096739386) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 9150593965840568942644) (lf 12013838499) (lf 12013838499)) (node (lf 106115557105825) (lf 16443441336) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099004218327990436) (lf 7453250302382673575962) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1155085) (lf 1026932871938015243) (lf 1155085) (lf 1155085)) (node (lf 102816082665643) (lf 9150593972437638709312) (lf 102816082665643) (lf 102816082665643)) (node (lf 1035941177416278150) (lf 7305604282303086018568) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16175194289) (lf 101166210678822) (lf 16175194289) (lf 16175194289))) (node (node (lf 14161240211) (lf 136348770959466) (lf 14161240211) (lf 14161240211)) (node (lf 106114751783085) (lf 1035944469373567060) (lf 106114751783085) (lf 106114751783085)) (node (lf 14966972615) (lf 999917873659625480) (lf 14966972615) (lf 14966972615)) (lf 3227927)) (node (node (lf 88521223397517) (lf 8412616112101741101100) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953526453) (lf 134704671031304) (lf 12953526453) (lf 12953526453)) (node (lf 136354476007624) (lf 972862191839690772) (lf 136354476007624) (lf 136354476007624)) (lf 900805696441352220))) (node (node (node (lf 1597587) (lf 1116994971229945914) (lf 1597587) (lf 1597587)) (node (lf 12148056227) (lf 8265042167208377647162) (lf 12148056227) (lf 12148056227)) (node (lf 14161600707) (lf 16443441256) (lf 14161600707) (lf 14161600707)) (node (lf 1071983720075411622) (lf 972870988738150432) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 253969) (lf 119855827861590) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 8412670170690432434248) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564270217) (lf 972867688592605192) (lf 14564270217) (lf 14564270217)) (node (lf 134155586912434) (lf 972885283060613162) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 117110136348821) (lf 7379562406379015110684) (lf 117110136348821) (lf 117110136348821)) (node (lf 1466419) (lf 1117012562409111638) (lf 1466419) (lf 1466419)) (node (lf 15101141137) (lf 7453151215494289850380) (lf 15101141137) (lf 15101141137)) (lf 3326247)) (node (node (lf 2214846487) (lf 981879282807259180) (lf 2214846487) (lf 2214846487)) (node (lf 855787295844221098) (lf 1103478675661520916) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1826911) (lf 828759098391920660) (lf 1826911) (lf 1826911)) (lf 1116978478555529244))) (node (node (node (lf 11074084997) (lf 1035933476472012864) (lf 11074084997) (lf 11074084997)) (node (lf 10847144907794593103878) (lf 9150593969139103825978) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111478853827) (lf 8781280757807751200776) (lf 117111478853827) (lf 117111478853827)) (node (lf 60480320979018) (lf 999917875270238240) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1695903) (lf 1035947767908483083) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 8855419050058031251528) (lf 1433647) (lf 1433647)) (node (lf 981897982156300426) (lf 7453250292487068925960) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2007277) (lf 909835988728627270) (lf 2007277) (lf 2007277))) (node (node (lf 1269787) (lf 8486457122796149047324) (lf 1269787) (lf 1269787)) (node (lf 29140413874196) (lf 9150612001129799385178) (lf 29140413874196) (lf 29140413874196)) (node (lf 14698569923) (lf 7305631306099873546252) (lf 14698569923) (lf 14698569923)) (lf 3195205)) (node (node (lf 12819095703) (lf 8043645206227906461748) (lf 12819095703) (lf 12819095703)) (node (lf 1564735) (lf 134702523695130) (lf 1564735) (lf 1564735)) (node (lf 794718) (lf 7231844335302459260950) (lf 794718) (lf 794718)) (lf 1026915282369413164))) (node (node (node (lf 1368199) (lf 1026930672914726919) (lf 1368199) (lf 1368199)) (node (lf 12416589961) (lf 8486421113790339317824) (lf 12416589961) (lf 12416589961)) (node (lf 8412634141899923931268) (lf 6493929528659879837704) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13503521126143398363182) (lf 972888581192892452) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1187977) (lf 1035953267681312868) (lf 1187977) (lf 1187977)) (node (lf 12819226795) (lf 9150666034429723279432) (lf 12819226795) (lf 12819226795)) (node (lf 130305886822541) (lf 101164197412872) (lf 130305886822541) (lf 130305886822541)) (node (lf 3178761) (lf 118760544206918) (lf 3178761) (lf 3178761))) (node (node (lf 120409073901723) (lf 1116978477548781596) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819308711) (lf 1117019159479009382) (lf 12819308711) (lf 12819308711)) (node (lf 9002984002601856041108) (lf 118759604977676) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3285391)) (node (node (lf 123708011454623) (lf 9150503893848021368884) (lf 123708011454623) (lf 123708011454623)) (node (lf 12819325087) (lf 1103490771497566246) (lf 12819325087) (lf 12819325087)) (node (lf 15369789635) (lf 7305793441184017317910) (lf 15369789635) (lf 15369789635)) (lf 918833289358835764)))) (node (node (node (node (lf 1138821) (lf 918836583665713163) (lf 1138821) (lf 1138821)) (node (lf 15235080355) (lf 1035926877456089140) (lf 15235080355) (lf 15235080355)) (node (lf 869299194305052832) (lf 134704671473726) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 61029942616135) (lf 101165405372442) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 81000834017446539126980612) (lf 1080976068271767563) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 837765199746654346) (lf 9150666030031676768320) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 40136939708425) (lf 6125039683181291503624) (lf 40136939708425) (lf 40136939708425)) (node (lf 974931) (lf 828759099868315690) (lf 974931) (lf 974931))) (node (node (lf 29139004465171) (lf 7084324429206577840156) (lf 29139004465171) (lf 29139004465171)) (node (lf 132504104607919) (lf 8486529211176512684116) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101190349) (lf 1071931485487693832) (lf 15101190349) (lf 15101190349)) (lf 3195163)) (node (node (lf 103914386186381) (lf 7822338316140471222316) (lf 103914386186381) (lf 103914386186381)) (node (lf 34638576115739) (lf 1103472078054785036) (lf 34638576115739) (lf 34638576115739)) (node (lf 50033349713947) (lf 7231844334202947633172) (lf 50033349713947) (lf 50033349713947)) (lf 954848892238331932))) (node (node (node (lf 872488965) (lf 900825487919087680) (lf 872488965) (lf 872488965)) (node (lf 11611185285) (lf 8855337977568157040698) (lf 11611185285) (lf 11611185285)) (node (lf 8338874188302428700867) (lf 5534653800828964536328) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642343) (lf 882806692772347936) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187979) (lf 125353386082390) (lf 1187979) (lf 1187979)) (node (lf 130303739125901) (lf 9150539933640156676168) (lf 130303739125901) (lf 130303739125901)) (node (lf 58829174317131) (lf 6272640657369000624136) (lf 58829174317131) (lf 58829174317131)) (node (lf 2007221) (lf 118758665158698) (lf 2007221) (lf 2007221))) (node (node (lf 954862087519248530) (lf 7527172387765978988572) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 12550840499) (lf 1117015860944044118) (lf 12550840499) (lf 12550840499)) (node (lf 1008919579920498832) (lf 8781316788803793485836) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 3260715)) (node (node (lf 4228112411) (lf 9150566939844758159404) (lf 4228112411) (lf 4228112411)) (node (lf 855786745484361882) (lf 1103490770289606676) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909938767) (lf 118759605043220) (lf 52232909938767) (lf 52232909938767)) (lf 837764098019508268))) (node (node (node (lf 13221601413) (lf 1080969472745799744) (lf 13221601413) (lf 13221601413)) (node (lf 15503581351) (lf 1116994970223198266) (lf 15503581351) (lf 15503581351)) (node (lf 125908377182403) (lf 828743704423596040) (lf 125908377182403) (lf 125908377182403)) (node (lf 16175177957) (lf 6494019616045590200356) (lf 16175177957) (lf 16175177957))) (node (node (lf 1140957193) (lf 1117012562409111559) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 1008916274808094792) (lf 7449485359) (lf 7449485359)) (node (lf 42336231399437) (lf 8781415865796572561416) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040845503) (lf 111063023288394) (lf 16040845503) (lf 16040845503))) (node (node (lf 50031738707987) (lf 1035913683047989276) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916265447589) (lf 8486529217773582450784) (lf 103916265447589) (lf 103916265447589)) (node (lf 46734814781461) (lf 7453223273088327909388) (lf 46734814781461) (lf 46734814781461)) (lf 3260743)) (node (node (lf 35736342749213) (lf 7527172400960118521908) (lf 35736342749213) (lf 35736342749213)) (node (lf 1432179870104141854) (lf 134702523744288) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 794656) (lf 720658410730946582) (lf 794656) (lf 794656)) (lf 94567328989228))) (node (node (node (lf 13490004101) (lf 1035937874518523976) (lf 13490004101) (lf 13490004101)) (node (lf 101166211170440) (lf 9150539929242110165056) (lf 101166211170440) (lf 101166211170440)) (node (lf 1630279) (lf 7453160220494521352200) (lf 1630279) (lf 1630279)) (node (lf 16175194287) (lf 7231889380094826070054) (lf 16175194287) (lf 16175194287))) (node (node (lf 1204243) (lf 1080989262411497483) (lf 1204243) (lf 1204243)) (node (lf 16040583343) (lf 1117004865827684428) (lf 16040583343) (lf 16040583343)) (node (lf 6375989323) (lf 7305793433487435923464) (lf 6375989323) (lf 6375989323)) (node (lf 3326217) (lf 130856380121192) (lf 3326217) (lf 3326217))) (node (node (lf 8043618172539944263818) (lf 9150395803058917769260) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12819259543) (lf 1103463281693196296) (lf 12819259543) (lf 12819259543)) (node (lf 52232641372183) (lf 909804097522712588) (lf 52232641372183) (lf 52232641372183)) (lf 3187075)) (node (node (lf 864779649745649808) (lf 9150539922645040398388) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 35738356162593) (lf 1103478677137915946) (lf 35738356162593) (lf 35738356162593)) (node (lf 1035953273856082082) (lf 972886381230080022) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 981883684142137396)))) (node (node (node (node (lf 1138823) (lf 981886982677020730) (lf 1138823) (lf 1138823)) (node (lf 1351717) (lf 9150666023434607001652) (lf 1351717) (lf 1351717)) (node (lf 4765294659) (lf 134704671522884) (lf 4765294659) (lf 4765294659)) (node (lf 4353927054535982596166) (lf 118757591416858) (lf 4353927054535982596166) (lf 4353927054535982596166))) (node (node (lf 95118293049477) (lf 116557292945492) (lf 95118293049477) (lf 95118293049477)) (node (lf 26941055131685) (lf 8412634141893413404744) (lf 26941055131685) (lf 26941055131685)) (node (lf 119310502125765) (lf 7305631303900850290696) (lf 119310502125765) (lf 119310502125765)) (node (lf 679987) (lf 792726999885283370) (lf 679987) (lf 679987))) (node (node (lf 3556941829) (lf 9150359765465805717532) (lf 3556941829) (lf 3556941829)) (node (lf 106114751766673) (lf 9150621005030519259220) (lf 106114751766673) (lf 106114751766673)) (node (lf 16175079631) (lf 6051198665889813790732) (lf 16175079631) (lf 16175079631)) (lf 3195173)) (node (node (lf 103914386137229) (lf 8486421102795223040044) (lf 103914386137229) (lf 103914386137229)) (node (lf 34088820293658) (lf 1103489670241091596) (lf 34088820293658) (lf 34088820293658)) (node (lf 50033282596890) (lf 8191075026037589147668) (lf 50033282596890) (lf 50033282596890)) (lf 1008892087766876188))) (node (node (node (lf 1409392645) (lf 954868683179196480) (lf 1409392645) (lf 1409392645)) (node (lf 15369281669) (lf 981886979388653626) (lf 15369281669) (lf 15369281669)) (node (lf 46734412161093) (lf 6272523563778688778248) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129454227529) (lf 7305793446681575456800) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 1695889) (lf 126453166162006) (lf 1695889) (lf 1695889)) (node (lf 103915460010125) (lf 1035937872303800392) (lf 103915460010125) (lf 103915460010125)) (node (lf 58829979639883) (lf 972868788104249352) (lf 58829979639883) (lf 58829979639883)) (node (lf 2039929) (lf 972886382974910512) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 8265042150715703230492) (lf 1237015) (lf 1237015)) (node (lf 1466515) (lf 1080990361923141718) (lf 1466515) (lf 1466515)) (node (lf 1080987069563076752) (lf 6272586616372495335436) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 3244337)) (node (node (lf 6375858207) (lf 9150620983040286703660) (lf 6375858207) (lf 6375858207)) (node (lf 12685107357) (lf 1103472078725873686) (lf 12685107357) (lf 12685107357)) (node (lf 123710025195727) (lf 972886381095862292) (lf 123710025195727) (lf 123710025195727)) (lf 918828891043889196))) (node (node (node (lf 7231862348606289805445) (lf 1116998270033264704) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416508069) (lf 900825484362317888) (lf 12416508069) (lf 12416508069)) (node (lf 117111478853765) (lf 972858892499451912) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676909) (lf 972870989006585892) (lf 15906676909) (lf 15906676909))) (node (node (lf 3288473609) (lf 1026943869671735392) (lf 3288473609) (lf 3288473609)) (node (lf 4228243495) (lf 1026930673317609544) (lf 4228243495) (lf 4228243495)) (node (lf 5167939596) (lf 8191147077034557440008) (lf 5167939596) (lf 5167939596)) (node (lf 15973728446) (lf 891817186803892286) (lf 15973728446) (lf 15973728446))) (node (node (lf 85232590957989897410068490) (lf 8412697168098940895260) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 9002857885867424759972) (lf 9150621011627589025888) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 46734747664404) (lf 828753600296828940) (lf 46734747664404) (lf 46734747664404)) (lf 3195211)) (node (node (lf 35736342732817) (lf 8265042163909842763828) (lf 35736342732817) (lf 35736342732817)) (node (lf 12953575599) (lf 134700912672800) (lf 12953575599) (lf 12953575599)) (node (lf 15101272225) (lf 972868789043773462) (lf 15101272225) (lf 15101272225)) (lf 1116987273641295883))) (node (node (node (lf 106507) (lf 1117002666804314119) (lf 106507) (lf 106507)) (node (lf 58827026571307) (lf 105560230510656) (lf 58827026571307) (lf 58827026571307)) (node (lf 98531217785703672605851654) (lf 8781325793804024987656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1974385) (lf 828759099599880230) (lf 1974385) (lf 1974385))) (node (node (lf 10134659219) (lf 1117018061242564708) (lf 10134659219) (lf 10134659219)) (node (lf 35737416605713) (lf 8855464088253328293964) (lf 35737416605713) (lf 35737416605713)) (node (lf 7449862223) (lf 8781532959386884407304) (lf 7449862223) (lf 7449862223)) (lf 3260685)) (node (node (lf 18143888236565) (lf 864785692227010604) (lf 18143888236565) (lf 18143888236565)) (node (lf 101167016493206) (lf 1103472077786349576) (lf 101167016493206) (lf 101167016493206)) (node (lf 123709622493385) (lf 7305586274501646270484) (lf 123709622493385) (lf 123709622493385)) (lf 126452897726475)) (node (node (lf 1008911880453079184) (lf 1035926877187522612) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 35738289045536) (lf 134704671309866) (lf 35738289045536) (lf 35738289045536)) (node (lf 57181383442500) (lf 118757322981398) (lf 57181383442500) (lf 57181383442500)) (lf 1035926879670681652))))) (node (node (node (node (node (lf 548869) (lf 1116991672695062580) (lf 548869) (lf 548869)) (node (lf 2886000675) (lf 8855419039062914973748) (lf 2886000675) (lf 2886000675)) (node (lf 106115691323553) (lf 134703329247300) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307497435301) (lf 972865490777276442) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1269899) (lf 112159514869836) (lf 1269899) (lf 1269899)) (node (lf 90067113590792198824411146) (lf 8855419045659984740416) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 927851487757353094) (lf 6493947543058389352456) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7584153648) (lf 909828290939273254) (lf 7584153648) (lf 7584153648))) (node (node (lf 12013723795) (lf 1117019160754192486) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 9150666036628746534988) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 13893198023) (lf 8781541966586139164680) (lf 13893198023) (lf 13893198023)) (lf 3260687)) (node (node (lf 17594132414476) (lf 900814489246040108) (lf 17594132414476) (lf 17594132414476)) (node (lf 1581241) (lf 1103486371437723656) (lf 1581241) (lf 1581241)) (node (lf 123159866671304) (lf 828747003763834900) (lf 123159866671304) (lf 123159866671304)) (lf 837755301926486044))) (node (node (node (lf 1335435) (lf 102263910383674) (lf 1335435) (lf 1335435)) (node (lf 55528894275589) (lf 7822320309438543102010) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161584323) (lf 1103512763877933126) (lf 14161584323) (lf 14161584323)) (node (lf 130857387704486) (lf 828755800662294560) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 7527046280383705464964) (lf 1080980468130512980) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 26391299309580) (lf 954873077937373256) (lf 26391299309580) (lf 26391299309580)) (node (lf 14564270277) (lf 6272631650169745866760) (lf 14564270277) (lf 14564270277)) (node (lf 1859795) (lf 101166479114282) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283283) (lf 9150395794262824747036) (lf 117110136283283) (lf 117110136283283)) (node (lf 16174686353) (lf 1035947767908483158) (lf 16174686353) (lf 16174686353)) (node (lf 15101173905) (lf 7010429357724455305228) (lf 15101173905) (lf 15101173905)) (lf 3227943)) (node (node (lf 846764701413179532) (lf 8486457131592242069548) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 105015911276715) (lf 1103469879568367636) (lf 105015911276715) (lf 105015911276715)) (node (lf 122060489179290) (lf 828755799856988180) (lf 122060489179290) (lf 122060489179290)) (lf 85771235967004))) (node (node (node (lf 4630814725) (lf 1026926277217255488) (lf 4630814725) (lf 4630814725)) (node (lf 10847144907794593103878) (lf 1116994970223034426) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 55530505150469) (lf 972854494452875272) (lf 55530505150469) (lf 55530505150469)) (node (lf 13282196222757368004680) (lf 891800694129475616) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 1433735) (lf 136348770959446) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486540) (lf 8412697192288196706376) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 120410282221763) (lf 7010528434717234380808) (lf 120410282221763) (lf 120410282221763)) (node (lf 16712106200) (lf 104465953521726) (lf 16712106200) (lf 16712106200))) (node (node (lf 1543675913) (lf 9150485866255372320796) (lf 1543675913) (lf 1543675913)) (node (lf 29140413874196) (lf 8412724223781565628506) (lf 29140413874196) (lf 29140413874196)) (node (lf 14698586323) (lf 6272613637970259607564) (lf 14698586323) (lf 14698586323)) (lf 3277119)) (node (node (lf 10671579287) (lf 8486340042399976734772) (lf 10671579287) (lf 10671579287)) (node (lf 12685058205) (lf 1103492969447112726) (lf 12685058205) (lf 12685058205)) (node (lf 14967070879) (lf 118757188763668) (lf 14967070879) (lf 14967070879)) (lf 981879286095626284))) (node (node (node (lf 581639) (lf 109960491614280) (lf 581639) (lf 581639)) (node (lf 12416589989) (lf 8855337980866691924032) (lf 12416589989) (lf 12416589989)) (node (lf 125908377182341) (lf 6051207670890045292552) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129856929871) (lf 118759605174308) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1187981) (lf 1117015861950873696) (lf 1187981) (lf 1187981)) (node (lf 12819243183) (lf 9150620998433449492552) (lf 12819243183) (lf 12819243183)) (node (lf 15906480325) (lf 909828288926007304) (lf 15906480325) (lf 15906480325)) (node (lf 3293443) (lf 972888583474593862) (lf 3293443) (lf 3293443))) (node (node (lf 120409073885339) (lf 8855464061865049227292) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819308723) (lf 1080989262411546724) (lf 12819308723) (lf 12819308723)) (node (lf 119311307415701) (lf 972874285930905612) (lf 119311307415701) (lf 119311307415701)) (lf 3309929)) (node (node (lf 53330676293649) (lf 8043699249423435006004) (lf 53330676293649) (lf 53330676293649)) (node (lf 12819325087) (lf 134701181108260) (lf 12819325087) (lf 12819325087)) (node (lf 7181492323) (lf 118759605059606) (lf 7181492323) (lf 7181492323)) (lf 900818890580885556)))) (node (node (node (node (lf 548899) (lf 864793392365174842) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 8486529193584326639668) (lf 15235063971) (lf 15235063971)) (node (lf 106115288670369) (lf 16443179112) (lf 106115288670369) (lf 106115288670369)) (node (lf 9003074083391570215076) (lf 765696606027989018) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 42334217805837) (lf 1035940071326973963) (lf 42334217805837) (lf 42334217805837)) (node (lf 102815948431523) (lf 9150611986836148224064) (lf 102815948431523) (lf 102815948431523)) (node (lf 1035941177349128326) (lf 7453178234893030866952) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175177905) (lf 1071957877524906022) (lf 16175177905) (lf 16175177905))) (node (node (lf 7748434236364146507923) (lf 1117024657037197319) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 1117009263874195540) (lf 132503030849709) (lf 132503030849709)) (node (lf 16040714439) (lf 118756383457288) (lf 16040714439) (lf 16040714439)) (lf 3277079)) (node (node (lf 103914654638235) (lf 8486403088396713525292) (lf 103914654638235) (lf 103914654638235)) (node (lf 16711622837) (lf 134699302060040) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867454554312) (lf 8781343814799604269076) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 900805696709787676))) (node (node (node (lf 1597603) (lf 1116994970222805003) (lf 1597603) (lf 1597603)) (node (lf 15369281699) (lf 8412616119798322495546) (lf 15369281699) (lf 15369281699)) (node (lf 15235342531) (lf 134706148081774) (lf 15235342531) (lf 15235342531)) (node (lf 62129454243941) (lf 7453277327278972731424) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 647185) (lf 119856096297046) (lf 647185) (lf 647185)) (node (lf 103915460059301) (lf 8486457146985404858440) (lf 103915460059301) (lf 103915460059301)) (node (lf 972888033719779464) (lf 8191093033839028895752) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2040053) (lf 7453376411968333201450) (lf 2040053) (lf 2040053))) (node (node (lf 117110136283269) (lf 8043645193033766928412) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959857203) (lf 1026943867054456918) (lf 3959857203) (lf 3959857203)) (node (lf 16174882961) (lf 972858892767887372) (lf 16174882961) (lf 16174882961)) (lf 3162411)) (node (node (lf 4228128799) (lf 1035922479141011500) (lf 4228128799) (lf 4228128799)) (node (lf 855787295844221082) (lf 134702523645972) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 53332690034775) (lf 855785094202769428) (lf 53332690034775) (lf 53332690034775)) (lf 1116978477548142603))) (node (node (node (lf 13221568645) (lf 1035933474257109003) (lf 13221568645) (lf 13221568645)) (node (lf 1368227) (lf 8855464078357723643962) (lf 1368227) (lf 1368227)) (node (lf 125907571876035) (lf 5534689829625983565832) (lf 125907571876035) (lf 125907571876035)) (node (lf 60480320978986) (lf 118757994070048) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1695919) (lf 1035947770391609434) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 9150566955237920948296) (lf 3288719403) (lf 3288719403)) (node (lf 981896882577490058) (lf 972870987127537672) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007229) (lf 118760544862278) (lf 2007229) (lf 2007229))) (node (node (lf 50029859676187) (lf 8855392004271011168284) (lf 50029859676187) (lf 50029859676187)) (node (lf 3557064724) (lf 9150621008329054142554) (lf 3557064724) (lf 3557064724)) (node (lf 14698569875) (lf 7453205258689818394636) (lf 14698569875) (lf 14698569875)) (lf 3162439)) (node (node (lf 14966579351) (lf 8412580087702768582708) (lf 14966579351) (lf 14966579351)) (node (lf 35738356244527) (lf 1103489671180615706) (lf 35738356244527) (lf 35738356244527)) (node (lf 6510329888) (lf 7305631311597431685142) (lf 6510329888) (lf 6510329888)) (lf 1035922481355735084))) (node (node (node (lf 1630343) (lf 1026930675263766600) (lf 1630343) (lf 1630343)) (node (lf 828759099600830600) (lf 9150503900445091135552) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 8412670170696942895236) (lf 828744803935240200) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16175194343) (lf 118758262505508) (lf 16175194343) (lf 16175194343))) (node (node (lf 11879587985) (lf 1035953265466703883) (lf 11879587985) (lf 11879587985)) (node (lf 16040452267) (lf 8855392030659290234956) (lf 16040452267) (lf 16040452267)) (node (lf 1062962225558880396) (lf 1071957875511640072) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3211529) (lf 999907975907491910) (lf 3211529) (lf 3211529))) (node (node (lf 120409073868947) (lf 9150666010240467468316) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819308695) (lf 9150666050922397696102) (lf 12819308695) (lf 12819308695)) (node (lf 1098995421161226388) (lf 101164465848332) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3309935)) (node (node (lf 123705863938193) (lf 8043735278220454035508) (lf 123705863938193) (lf 123705863938193)) (node (lf 1564847) (lf 134704671277094) (lf 1564847) (lf 1564847)) (node (lf 15369789603) (lf 8191237156723686408214) (lf 15369789603) (lf 15369789603)) (lf 954862086109429812)))) (node (node (node (node (lf 1204357) (lf 918836587893719098) (lf 1204357) (lf 1204357)) (node (lf 12013887651) (lf 8855473082258443518004) (lf 12013887651) (lf 12013887651)) (node (lf 869299194036617376) (lf 134702925938750) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61029942616103) (lf 7453340374375221149722) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 86321394720901) (lf 1080976070084001868) (lf 86321394720901) (lf 86321394720901)) (node (lf 837764100167843978) (lf 7822338331533634011208) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 57729259986953) (lf 6493974564656153624584) (lf 57729259986953) (lf 57729259986953)) (node (lf 974899) (lf 7010555475006696325162) (lf 974899) (lf 974899))) (node (node (lf 46732801122323) (lf 7379472334386467536924) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953460909) (lf 8855464092651374805076) (lf 12953460909) (lf 12953460909)) (node (lf 16174932173) (lf 5534689831825006821388) (lf 16174932173) (lf 16174932173)) (lf 3244315)) (node (node (lf 88521223348365) (lf 918828887755554860) (lf 88521223348365) (lf 88521223348365)) (node (lf 34638576050203) (lf 1103475376589717516) (lf 34638576050203) (lf 34638576050203)) (node (lf 51683154083914) (lf 7305631310497920057364) (lf 51683154083914) (lf 51683154083914)) (lf 85770967367708))) (node (node (node (lf 1409359877) (lf 918839886160166976) (lf 1409359877) (lf 1409359877)) (node (lf 15369347237) (lf 9150485882748046737466) (lf 15369347237) (lf 15369347237)) (node (lf 1613893) (lf 5682227753418909384712) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 118759605141536) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1187975) (lf 125353654517846) (lf 1187975) (lf 1187975)) (node (lf 97318390243469) (lf 981894675970048072) (lf 97318390243469) (lf 97318390243469)) (node (lf 50032947060803) (lf 828753600028393480) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121147495) (lf 118759605272624) (lf 8121147495) (lf 8121147495))) (node (node (lf 954862087049461892) (lf 7822320292945868685340) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 12148170915) (lf 1035953265466703958) (lf 12148170915) (lf 12148170915)) (node (lf 1080977173958426768) (lf 828744804203675660) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 3309867)) (node (node (lf 6375596059) (lf 8412724198492798189612) (lf 6375596059) (lf 6375596059)) (node (lf 12953559227) (lf 134704671129620) (lf 12953559227) (lf 12953559227)) (node (lf 12913153249393756454942) (lf 999900282278887444) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 864785695515344940))) (node (node (node (lf 11074183301) (lf 1080969473014235200) (lf 11074183301) (lf 11074183301)) (node (lf 1892519) (lf 9150666026733141884986) (lf 1892519) (lf 1892519)) (node (lf 117111747322053) (lf 7231790284410349322248) (lf 117111747322053) (lf 117111747322053)) (node (lf 16175177933) (lf 828755800930730020) (lf 16175177933) (lf 16175177933))) (node (node (lf 2214731789) (lf 1117012562409111563) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 8855446071655795523656) (lf 3154468903) (lf 3154468903)) (node (lf 5167988804) (lf 7231916385199915925512) (lf 5167988804) (lf 5167988804)) (node (lf 1949918) (lf 122060287705182) (lf 1949918) (lf 1949918))) (node (node (lf 85231410240267290920763402) (lf 1080949679992782876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 103916265447573) (lf 1026943867457142880) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704925252) (lf 972867688861040652) (lf 5704925252) (lf 5704925252)) (lf 3293511)) (node (node (lf 53328528793629) (lf 7822320306140008218676) (lf 53328528793629) (lf 53328528793629)) (node (lf 1432179320012783646) (lf 1103489671583268896) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 15101321433) (lf 972867689532129302) (lf 15101321433) (lf 15101321433)) (lf 1080958477897957420))) (node (node (node (lf 13490069641) (lf 1035937874786959432) (lf 13490069641) (lf 13490069641)) (node (lf 101166882275464) (lf 981890277923536960) (lf 101166882275464) (lf 101166882275464)) (node (lf 47834058006599) (lf 972859992011096072) (lf 47834058006599) (lf 47834058006599)) (node (lf 16040911055) (lf 7305676356389798494246) (lf 16040911055) (lf 16040911055))) (node (node (lf 1543675923) (lf 1080989264223535204) (lf 1543675923) (lf 1543675923)) (node (lf 1450033) (lf 9150566957436944203852) (lf 1450033) (lf 1450033)) (node (lf 7449731147) (lf 972885280778911752) (lf 7449731147) (lf 7449731147)) (lf 3178765)) (node (node (lf 8043618171440365453450) (lf 7379535393577343860780) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819161239) (lf 1103464381204840456) (lf 12819161239) (lf 12819161239)) (node (lf 65427317907479) (lf 118756651892748) (lf 65427317907479) (lf 65427317907479)) (lf 3219847)) (node (node (lf 1008894837821505680) (lf 981883680853770292) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 35738289045536) (lf 134702523826218) (lf 35738289045536) (lf 35738289045536)) (node (lf 1876069) (lf 891795196571336726) (lf 1876069) (lf 1876069)) (lf 1026919677798285323)))) (node (node (node (node (lf 1204359) (lf 1026922976333217803) (lf 1204359) (lf 1204359)) (node (lf 29140078338083) (lf 7379562422871689527354) (lf 29140078338083) (lf 29140078338083)) (node (lf 5033730115) (lf 134703328591940) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526599) (lf 972867690203217952) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 112711552835717) (lf 1026937272333533268) (lf 112711552835717) (lf 112711552835717)) (node (lf 26941055131661) (lf 8486421118188385828936) (lf 26941055131661) (lf 26941055131661)) (node (lf 110514274869385) (lf 7453205256490795139080) (lf 110514274869385) (lf 110514274869385)) (node (lf 64877763379250) (lf 8781442906086034505770) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 5704687637) (lf 7379508363183486566428) (lf 5704687637) (lf 5704687637)) (node (lf 132504104607917) (lf 1117009263874359380) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101173961) (lf 6124985642184786214924) (lf 15101173961) (lf 15101173961)) (lf 3227941)) (node (node (lf 720662262378037388) (lf 918828889097732140) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 34088820228122) (lf 1103490769752735756) (lf 34088820228122) (lf 34088820228122)) (node (lf 122610245066907) (lf 720657311219318804) (lf 122610245066907) (lf 122610245066907)) (lf 1026906486276390940))) (node (node (node (lf 2483134469) (lf 954868683447631936) (lf 2483134469) (lf 2483134469)) (node (lf 125906229502117) (lf 1008908577555529786) (lf 125906229502117) (lf 125906229502117)) (node (lf 55530505183301) (lf 6493884492663606050824) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500738633) (lf 972885282389524512) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1302667) (lf 131950455947350) (lf 1302667) (lf 1302667)) (node (lf 130303739076749) (lf 109958277021768) (lf 130303739076749) (lf 130303739076749)) (node (lf 99739700883462732043010058) (lf 8191102041038283653128) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121139304) (lf 8781541988576371720240) (lf 8121139304) (lf 8121139304))) (node (node (lf 10256777031044682629126) (lf 8412616103305648078876) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824099) (lf 1117019159478976598) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 828747003226963980) (lf 1728595) (lf 1728595)) (lf 3260721)) (node (node (lf 10805829787) (lf 1116987273641803820) (lf 10805829787) (lf 10805829787)) (node (lf 12953559221) (lf 1103473178237517846) (lf 12953559221) (lf 12953559221)) (node (lf 15101321435) (lf 8191246162823429537812) (lf 15101321435) (lf 15101321435)) (lf 918828887084204043))) (node (node (node (lf 1105927) (lf 918844284206678088) (lf 1105927) (lf 1105927)) (node (lf 11208532105) (lf 8043681241621995257920) (lf 11208532105) (lf 11208532105)) (node (lf 125907571875973) (lf 8191020976244990836744) (lf 125907571875973) (lf 125907571875973)) (node (lf 15906480301) (lf 765702103586127908) (lf 15906480301) (lf 15906480301))) (node (node (lf 3288604689) (lf 1035951068658057312) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 8855464086054305038408) (lf 7449468967) (lf 7449468967)) (node (lf 13758980293) (lf 792708308187611144) (lf 13758980293) (lf 13758980293)) (node (lf 15973728446) (lf 118760007335998) (lf 15973728446) (lf 15973728446))) (node (node (lf 102815008792731) (lf 9150566931048665137180) (lf 102815008792731) (lf 102815008792731)) (node (lf 9002857885867424759956) (lf 1117015860944126048) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 5704810516) (lf 828755799320117260) (lf 5704810516) (lf 5704810516)) (lf 3260747)) (node (node (lf 53328528777233) (lf 8412616116499787612212) (lf 53328528777233) (lf 53328528777233)) (node (lf 12953575583) (lf 1103475378200330276) (lf 12953575583) (lf 12953575583)) (node (lf 123709958062240) (lf 765694407004733462) (lf 123709958062240) (lf 123709958062240)) (lf 1116987274916986924))) (node (node (node (lf 221195) (lf 1117002667811340360) (lf 221195) (lf 221195)) (node (lf 58826892337187) (lf 1080969471202082880) (lf 58826892337187) (lf 58826892337187)) (node (lf 98531217821735768226848774) (lf 5903651732698609958920) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129856913457) (lf 8781442903887011250214) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403094675) (lf 126450951569419) (lf 10403094675) (lf 10403094675)) (node (lf 62126769446957) (lf 9150611993433217990732) (lf 62126769446957) (lf 62126769446957)) (node (lf 1695947) (lf 7453376393276635529224) (lf 1695947) (lf 1695947)) (lf 3293453)) (node (node (lf 18143888236557) (lf 8265006130714777223212) (lf 18143888236557) (lf 18143888236557)) (node (lf 104465954029718) (lf 1103473177297993736) (lf 104465954029718) (lf 104465954029718)) (node (lf 136904298930389) (lf 972859992816402452) (lf 136904298930389) (lf 136904298930389)) (lf 131950724382727)) (node (node (lf 1008911880453062800) (lf 98963160743988) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 4362469408) (lf 134701583761450) (lf 4362469408) (lf 4362469408)) (node (lf 57181383442468) (lf 6272613645666841002010) (lf 57181383442468) (lf 57181383442468)) (lf 98963160465419))))))
set_option maxRecDepth 524288 in
private def p32001 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c763bb874c8dcf1ddc38e40118dce0042371c6e30021404e1cb81b505b20f4a7f8c0651fe13d6e0448f5a8a7b022429e4f5981123d62580c05716010abe04482ae9e2b01bc78a4f2381e23c8a264c08b099102ae04280aa814f0214053460b8d62182a1b0c6b506c10d8e35a83628997022c26544cf8116133a14cc08905310a46044829085270224149429581120a52785c0891e150a5e04482968ad71acc2b5448980de122203cc06900f1029604280a48147021405140a9810a02a20a1c06b0285182635886088c231ac4308460d8d621832307c6b10c1d15c635985708adb1acc2b645698d6615a22b7c6b30add0d7e35a835e86cb1ad41b2435d8d6a0d72781c0871e0505ce043817282e3021c0b84177810e05da245c06f09151236037848c9e6f1ad479b4f3588563cd2793c04f1e4d1cbe3978288a023196c369500f857a1b4a6cccd9902fe05f46964d999a9e06046cc473b85a6037c1fa83048e631cec3984df38c3237ca806c5dd03f11d1e2da8746a017177429d4fd3838a17640fb4f798bb207e2247c06f091d1d26250853a8e8b1d8c3a4472b9fa61caa393c2dd036a0e5c7bc83d70e4e1dcc3a247138eea1c4a7a6cf7905023d32804c1c101a13c360448f0c9e33013c78c424780ca091a383c1cf070102ce38380b2a00f0c6c29b46e580ca1b92802c0f30a020342801c5451e1d40060798fff8a0603427fecfa901293fee18880d09ff30c4c0684ff781ce069a7fac74f0dd91c0e059875d0e05130e21084c29fe703cc0684ff185ae3de27f7c0f31fd91d763bb875c9fdb022417180d0899b022c266470180c202cc38087750dda01cc0028f7c86430c8406844d1811613427f5c06d05ca03427f4c03501293f9e06e84f30ea53f9606e84f90c321d4a385c70b01653f8e05987010eea1bb403944c38c96130a3a9c49700c21d4a3a3c0b30e0e1db43a383d69fc30e6434f4fdf8e0202ca7eec39707ad3df67be82469fb70fd41844fd98eda1d1a7c4c01101663e2437147378ec61cda7ebc0fd1fab01ac0e781428eb31d2c3ac4fd38ec61c6a7d4cfa901653f4638180b29f170e5c0598f8b02ad3f3e37886fa850f0e5c1434fcd8a8a16bc2cc4fcb81020a1a37fc7370ec61bfa7e4c289096e1cdc00887630dcd3f1e2a185588e131c240594f4b865e0d2a397c72f1e960c127e2c32f07413f0e1c384109f83096c1bc4fbf83e210527dec25d07013dce0718f729f77141406846eb81c21baa7dcc32f06910936103861b04993ede3b987268de31dcc378470d80c602cc386813e9f6b03c42ee81fc9f671cc439d83069eeb012c79e46f98eee1be2382cf75060d1b9605987050dca1c9c1254f9f810201941038f9f05121c947d8c7770e613ebe0f884189f5b01947cf4fab835605fc05980931f531c043ba86f68e47036415183068dd7021402480a28dd3012402581a48dc31d6405986eb0e15001e391872b0dc21ba43768757000d3e9e38280b28ea702cc38087050dc21b943768753000f001c0394fa5816611f43828fa38ee61d4a7d0c72b0ec61d5a7cfc207048d3e760cb81f49f3710842ba84809f33034401281429f2f02447cac3051f271be439dc7770e753e4604584ff01a11c3638687730e091d063748740800f001c23e4f73810a065c7b947198eda1c627a6cf4d06093e0e7c180b29f1f10140fa4f859f0a1c8a7c6c7750e451c563bb87148e9f1dd43a74f8b8e2a3e263bb87029f0f1c643b6875e9f073e0c3844175810e05d2387c70f0eda1ca27c2c7750dd93dee0448f7a9e67022c7994f83848a3e06374872a9eff17943264f7d8e5602cc37487089ef70bb414a4f79840e09127bbc3051eeb02cc39c87750e013dce02880a282f3021c0bc4f718cde1b6210ac6b308ae15a2109c213042a1ab2363c6af0b021b1a1a3c21d068d3dbe0ed85ce9edb05440c246c98d6a3db21c4c6af07121b227b6c33306bd3dae35786c89ed307942e74f67841a00c27b2c1e507f53d8e2a285988d9707841fd43918d5e0e443654f618d5e1b1a7afc3af07620cfc14943299eba1ab218ac329062a03427aec02b005a17d27adc21905de0a4a7acc2ed052114f617582928a6714cc05e853c9eaf1ac42b44f558a82155a7a9c017005a11aa157c20b055e0a427a8c3db075d2c061a9810102612bf604585070856134257dcafb15fa18bc31d8b0295fb2c1c3188b0095f72bfc57e863515f53d3e1838f4d8e463d2e3ba87389e930eec1d94f47817202f42e44f458a1a3d0e0e785c89e830f043694f3f817a03340fb448780de121a79ec06901d201e279dc7551e731db43874f3787720cd41ae420f81860324018420d841a083c3564f3580de141c2434f338a121342798c35902613cbe03480f1095a01e2796c51101a13cae08185509e5307142e44f2781d201a4255807883ff03f409941f983fe02e40fc4f258d5e1b2a791c5db1e43140c29d4f1f8d6a08ec3084f178116109478b4f1d8a0201bc24d842309113c6e03485010946122278cc06901da12a403c4f1789be13fc2644f158a02128c2434f1387921b4a788c3c30da53c3e25d85969e1b0bbc14a4f0b84220a42784c4bb0ca13c1e25d859c8a5b146429680d09e0b1ae43614f03821a05ca780c5490a9600c277fc6c30d2e0d2277ec2ff0d0d3bee2d78ef98a8a165a77bc2ff0549) (ReplayFast.packedGroup 6 0x169a6c2c0891b0a44fc0bf81811b2144fe6c28085011234840be8d46a27b07c40d1512f897619323f8c08b010e44ba3cac795023604643f847958f0a047c3ca513b850212ec72d51398bca0a0489bc4bb0ca544d62a19133823e1562898c085010e068a897c5470b5144b62a28f06a25716b42cc5129878a4482893c659058d449614083a09b0b021404480871a7a37fc0c18d84a24700d4844c4f32111448611982c8a23f02140438e011a7e060c6c350b58d6a42d288ec32f0739446e2308242a23306046a846e18dc211ea88bc055014d4456140839aa227085c10c86aca22343041e480a4a21f03cc29c510d810613d43b4510b85ba06f47d3510981b2037c61c510781de44160e180d0a207169478b510181de071406850ff8ace17742c350fd8a1e123287dc20b052143e6026807895cb18fc31d8ae4a1ef18d431c863115bd43d631c8ef51d26186c776488b8a861662437c5e50c01217e437885f0882222a437c443087a21ba879c2ff07f143c62c984be9f970a7c7e54d5b859e0b446ad50ef80ae04da7e5c0910dfe3f2a399c2d70c961cca7e7cfcf012143b604482ed01a103de07b80fb1a3143ae27580a70cb214e2874c05b0061439e2f886ac8e630b3c18287311f95439627d861508f9438e7c98306a18b141c86250e186660f1c1af50df87523d6286ec08f09b9436e15d80e5014d43661ec83390759435e05081a6a1ab178c2ff50d38a821562868c5e30d3d433e119835c827703fc0b841358276005c09a50cd8d4e1822865c547042943262a38568a18f039c29c50c588561222861c38f1e4911ce03e8081044a0aa2234c469003611ca860c0e7014d42fe2a3856aa17b0cd41d950bb8a8e15ba85cc3250d2142de22d8570884f1a9c305860900b6109c23550b5877e1b4a859c33306c142c6230860ea15f16b42d250ad82ce1692855c32d069542a61928418a14f156434a86c2a12f07942ea48ff825615ba477c5ef0bda00c2190c5470b450c3e187832091c319d43399096919b19d406848bb83de07ac068488f825a0d8a427c2ff054d1e8e42788cd0f4623842df86d711fe020c04086630ca1213e03f80830b3a151445d4823879a0fea3d1c8ff111e01fc04180810ca2194c84f86630d3623bc36c83a10d62429c41186d30f46213a853c07f01020f341cf83db1045429617790a384160a4a447d0a1111e196c47f909f11dd4286041807d09b1427e04180812129427618b84108f4701fc03e83bd0f46426e0f08186a133140c84bc53101a142562f28652a127142c33d509180ca1d5c7d18f811f4e0024123508f810a038c068508d88461274243508b80aa0292822c0f1208942262108497210f11f4842cff500e5420e0e280f11ffd3cee03185750ee63cec09f50818306024283fc03b01ba1264039507d85a60fd4384874507a541ee02480a4a0f30ba434690778a0a19ea83ac0870b8216fc068801f02e541ce0e3810502e141c632f84eea0df167c781506d81fe06fc0c58170a0bf05c40ba810d0b453ece14e82051f653e76077905f1f3940ee7b9819700a20aec15c82b7207641ae35986d2a0d33cb436b50678a1e10d21b5c4a106d640b2832c1cd0285418e01c8072a0c316442e4461f8c3e1ab282fc40d081e3dcc0cb805105760adc81d86b320b1370e6e181471bf10dae1b5842f885e10b43564f8b81020b647c5505d878e0d7282dcf85048d416620686d28337066c36950578ce61b5a23fc47f04914156199835ca0a701ac0e680d0a0a31024369504385d2410a804c06b2011413e06581f4a09b1a34195504b819e14d2824c0ef0a6e411e34786d2a08b176c0fd50438656410632b86d2a07f0e5c0da8156a07b0f2432c82c89e5b0b9c0e890008e3f07447964289840a0a2438f8228a07704cc09d810106b940e6214846ea06f0b4430b867f0cd53cb617a8f2c9f431434246447f9f4211fa81ac1cd1fc940ce211850d090d1cce1508732a0630cbc1cd502f8a0240aa816c501090d40ae2118486a05300bc23650278d5e1b4a7a7c2d10c2e19fc7a78246a04b15d409f50238056090a810c123045a00c2807c17b02610afe15f900e841b0834121501f80e640767c28ff0a0371404247501985ea0b1628780d085830b1436882c09f670b3c7d98288a02f00ac083835f0485405607384e9014d4016211846e9ffb01447f4c0e701451cce01f820501221bfc144472f81020a74102872e885310a421386ac8e3f1c7c3994f9785a2036401f82a31f2d3f9e07885349fcb03f40a14fdf892216327edc24b1f4211f27a6c0651e991cbe167872e9f2f01f47cb4fab80fa3ff27bec0651ef93e7e06b8faa9f37020c7f3477785a23f92003c067000d1c9e0328726850f0204143477585a63f6a261c08309850936033824c8ee713d47cd477180de40123b7c07d1fd11db616b8f9e80e70184039415780fe055a122c0650489025603e809485130204144415980fe05620aec07f02b911f6033847c812301f4048447b80ce11ea240c067090111fe033847e82b701fc0ad424980ca0922125c065049504fe031813e897f020c25f44c181061302049c07d01250a2e040828a8e3f1dcc38f47698eea3f7a3adc7750eb51d2e3a587708ecf1d2c3b447658e961d923b1c7630edd1d863b187668e431d8c390474d8eda1d82371c7770dc5)) (q (ReplayFast.packedGroup 6 0x161424891b311ce01bc77691e30c72237a46dc5d318be46cc4738dbf00de159c23088db0c7e3bb26e0c697069536fe24880c9016e14d262fcc5f0ba601bc6df8491019202dc6e08dbd0bae46cc473853b0c7246ac46f4c5f8ba6124406480b718be125424b91dd1b8e37242eb853b236e46ac46f8d799af21b4a62fc06918be12448f491b30b1a31728f4c0690bae31722e9c4910192031405b80690b9636ec8d985d318be317429d85350b0a17242a3856f08c201a40368c5300de316463091ab0c3223b448245d38b9646cc6dd849100de01a42e9858d1a01473e00f80130da642d487ac3c302613456331806f00da185431581e5217221322e9cdbb0ba643d424891b30b1a473a67ecd15092633f28e7c491019202dc034801f002600845c68cad1a1e14d48db835921de124c0988cf70da6446e1e4911aa1eb46cc6dd849100d2163467445d38ba608746dd8491019202dc03680690a7643d43468272a39717ac30550f5892246dc06480b70a6a14ec10e806d00d247cc13a806d00de18ac269821d092246cc034805f003e004c87a91cf0c22163c35986d306ae04c418d8193033a472c4768cc11a2a324c62584fb05be01fc01f8f9e91db18e431f88eca1eb01a487a8b8d0da543d6036806f0c5601ac034840923d243d46888c77197a1df442684fb05be06b410181e71ef947ce036821d00d209ca8f8c01f002604dc09991ef8d6a469a7c1c2d100be3e0a8f6c07f1f3d47ae3ae8724a3d3241423c88c2a3cb12448f1c0c9016e46ac29d4dbb9b76124403791df23c612648f291e91846479c72251e9a36601bc8e78c191c7a479e8db91e0a3cb126424891b300de01ac8f291cf029237b28f2c06f00d605246fa51e3892201bc8db8c2500d637dc8f081491c8d477e24891b3092a125c8ef858d1dc9477e24b8dbb092246cc8e78c2d236e477c72791e1a3721b4a8efd1b3092236ec24b806b092a05246fe91cf1be136ee24880c9016e36ec24a849723ba14ec8db91ab23661b4c8ef8d799af246e46cf51df8d8a24126ddc4912366032405b806f1b8214ec29a84991b7a36ec8f091ab23bd478624886330c7223e4230858ea3bf241431f88ed08c2429c45151dd8046004c35986b108de2eca71ac06f1d9d37966f281491c693b3e76784971db1476e24c84951da1380e0ce80a29a9b411c13b4d419a82380c0c08d4c9a83060c0be8d409b9f01bc0358dcf028e365a8ebc49123ad47662a385c8a3af46cc2c651d5840646528e9c491236616128e8c0230026195c32a846ca39f159c2c751c78192008c8e351cd884212fa8e5c7db100e089447c4c7fa39630e40c08c7ea397060c0be8c36a393031405b81fd237d471e32b84caa10f003c0029086a3630ef48d8471d8caa1822225c44b0e3a1bba20cc3c1063e10628dfc06b00d246fa8e2c65d0da5470e03780691a22186c68051bf9b9646fc62a806b00d247060a28c6ea37f01ac6e58069193146f600f801302660f1c09b4dcb9b9605240a58d7a9b97364c0a38dca8f431fec8d387a0a37746dc36951b9818a02dc0fe83c303ed46de06480b70a76195c29a4ca380d601a463c8ca3028a317a8dac68d04ed46ce1c58f6aa1af0f2486b51b182ce06828d7c2f704e535e6037806d00d605240a58d791afa18646c051ad9162079442051ab80de01b48d4c66f0c55469e1e386d2a34b0f6c1db8414a34701b403583e906720e028d0c06d00d60ccc1be519f80de01b48cec5eb0c51466e35d90d0a33301b403583e106fd465e1689090a32b0b447be4007800e091a8c9c6a70d56086a8c8c2990526463e19c918d87760eba8c5c1c702854626101918785be091a8c2c04901c201e27e5c50f09111cde06680bd03f91c6e07c818102b11bf62cf817880070e5c14f86fd02ae000c0068fca8dfb1c6c38c87370dfa0a1c0028090a3070ef43694fcb859e3f2a09fc1b301f604fa8c0c06303761c225a0c4330d591db617282ad04220a4a180c0830c96081c7be82470eda1cb4180874b0cd52cae1e481a3034e03fc0bc4af38a1610cc26547ef8d721fbc59585bf0db61b5c1e683e90cc629145a086970d260e74326814d0962169a3f7c6b70d722cf434a918107de0fc43f785ad0b82230445f8af28fdf230445f86d70cc619dc0688b410fde1a4c89751818d721a5435b8b3d118222fc36d86d90b5a170c2e0867915e72bcc06850d982fa0ffa579cb411e1e1fbe2938af28f270edc86c47838fde1e0c08f87928fdf046c08c87ee9f3301ac7cc517f811e06228bec3b70da545ee33786d6a2f31adc35f501ba03612ba8bbc44122eb17942fe51738d2a15628b8c3e10db545be31d916d8bfe45ae34986c09f7f1b447df5169838643b22aac6990aaa18028b3c6d10346068402880a6a2cb17ac30451638c6645862f185fca2bf19942f3864c88bf0f2432f80a1058d113e227845f0061457665b8e83092a3a1211fc0850112197411f82c8a0b7416c039515b8b5a17428accea71ade0a7c75c51578236434a8aac3cd0db1357e1518d5ea2a7022c04385a6a2a3110c2fe514f8caa1b4a8a6c2251f71452e11d860aa293022c043853f0a8616a43e351478afa15a245bcf05116d451611b82c0a2870f040428089063e449a89ec3c3010a021c89e44b7896612dc7c451418bca17fa89fc2811b09364604580870b7e) (ReplayFast.packedGroup 6 0x31823e2c5750da201a46308cb10c220d5c62f87c50fe6089445a4cc9989e16e4037806d00d232ec65c84931981313e6648499189e11dc6dd85dd1bed35e600f80130261025615180949ae717748db4cc980de16e4627806b1bda30642488cc9236e05248f08e3c999301bc2dc8c4f08ee01ac6f685dd029238f262dc65522c9313e23b91df0bba125c24a85b9189e05247214c53829237c23b2c7650e21313e0358df08b7311dc2048491019202dc0358023002635cc2dc846b0ace313c24b8d8118b614d2627c0690922008c009846b0ace11b4036806b189e314c63085750c32467c45c45b988ee124466485b898a301ac03481b1037631922dcc4091ae611dc6288d790b72125c62dc5dd0292367a2dcc5750376172c27c806d00d2017c6298c6109be186462d87730eaa1d342dc4d7980d201ac6bc4c5180d235cc204806b18a215d46bccc4f092e3602628c4091ae6124462884971af135f6006870c9af3314426984f91c8201ac6c084e709be13a40dd8dc51a6610846be8d79090135f606a808300da3694063805f00421d447d186f91f4e1dbc16b829b052636aa628c06909a613e472080c500da01ac02f801f189e314c27384df09d2316c2108c610c321dcc3a8875d097e16442c98c511c6a05cc8f081a69ae711dc2488dbd199201bc03485dd00d631646b98d7c9c6b031400f8179077a05ca6dec4770922332472084e700de01ac6be806918b21b4c8dc8d738292365a67cc5a70b2622b23bcc1e10ba911de24884090ef233e471a8d731b7a125424b91d10b5a3b946e384e708ee1b4a6dec4090ef233e471a8d730b5a12440378dbd184611dc36984e71b9135ce24880c9016e14d4269806d00d601a402f801f002635cc24b8dbf1b8e3b0c7498dfd09be13a406e82d103763bcc6bb910d006a09cc37b809306b2403a6b9c491019202dc29a84d30a7619f4037806d00d6017c00f80131b7a3af46fa8e911b9203740dd82d109be13a47738d73010613d488680350e0a1bdc04982a302f63cc47354e359c6a33e60348ce90ef2102467c8491019202dc29a806f00da01ac034805f19b6340463b8cbd09f206ec68784930c3233dc26f84e91a12311c3b980d9232d33e6204806f00d234045c685ad209211dc2488d0f092633e467b447788ee177a824c06918b93b3e369840b0bbd1de6034877918ba1de476784971b8d3b3e0378dbc8ef310243bc806f20923b3c2d68491019202dc037806d00d611dc2ef853b0d1a18ac87a84971d2637f477a85750c3622e287ac06f00d646ba824c5ad0922032405b806f00d2412423b85df0a761a34680806d00de18ac035806918ee32f48e18575117141260348ce88ef301a43bc8e3519d133e627386d28ef31024248806f19f239043bc8ed7984636fe24a84971dc933e62d684910da633e42ef91b699f31b4c06480c7016e103c82490470cbe0caa62fc01f00260f1487a45d3840e3df2204cc5f0ba633e42048dbf237a3b5c24b806b1c9e474e0a48dfc9daf176c23b8ed6a37b124424a91bd23a3390460e51bd892e125424886d309ce3b926dfc5d319f210246df806f00d6176c8d7cdf5029239127d6c2d71f5937de0378df71c8d139e06480b709ce474429b4df780d601bc0a48df69dd7244417f88589b7f01bc7754477803e004c1ab81990261102667c806919d2174c62f8cf91b7e102423b4f95877605c2667c19302611fee669829f0f891f3e151870488ef01a405b8491019214dc5c691a7188e343c8d78357003e004c87a806d00d232f40378d010c32176c65080d700fa01ac63b81ad08ee3e54346862b1a22099c3e787fb05be13ec656821f1ef911de0368069197a01bc68080d700fa01ac63b81ad018e00841688477053e0a4c66744778cfa017c23b8704a35f01a45c6806f1a0212443698d0f23a2124c67b51a7816e004c88890c122371964369440999f201bc03484092213340467b84931a1d380e05b80131c051de60348b8c8813317c24884e71c821b4c1ab8409003e004c01091f1223604c2204cc5f0ba633e46df84d309be13a427384911c82102436983570a4a031c05b801f00261de47ca832b21eb0f240984f9580d2336a3bcc06d00d246ba204c5db22fa10243bc8359003e004c87a86d2881301a4369840919b51de61f982f70ef2356e1e082ca8ef3469c0349109018e008414887791ab646f4656803f1f2a02528dec06d00d20b441678cb49ab701a4884806f00da01ac02f8c431872311461a8d5b035a13cc7bb51a7818e01a4010829b0522469c61d829d1879469e14f82a3194d390601180130d661ac42374dbf80d2343267cc5d318be124403780690046004c6df85d71a06344c2498e4119f133262b38cc89ddf159c2c54cc9a3e2159c770489f818e01a400f801300420d5c8de81310ace0f241de8291199111de23b87c49107059c19c83ae90bf217c441843f113d36fe2e98dbf092a126403785d71ddd36fe2e98dbf18bd3b86011801308de196c2354e418ace11bc235865b23e136fe2488023003e004c6df856708de11ac09b81330d6237be32d91a69b7f01ac2eb85dd1bde052472048db99da124c67145d391b6174c6df91e511bd36fe23c88b091b701bc03488db1b7e474c6808dc99dc212647764dbfa3ae236c06480c500de3bac8ec856891b7174c8d9849111b6))) (q (q (ReplayFast.packedGroup 6 0x139e24b85dd00d60e960a58dd48147175c2ee806b00d2063c180804109222ddc6328c7918a20e9436980a30f2e139c61a40a389f201ac03480b700260d5c88880a318e2134c2718c63083a31d407c817d0b2612fc7c3815889cf01ac034818f16ee0c041d286d30bba175c63c8c5118ca0104062801f007a035c63d849318e2139c14d83c907760f14840878302e21bdc2b08c630e26440c38d859318e9139e034818f00d601b463483010c3213e45bb85b5018e02dc2738c67040647547be8c6d05be4144195868d18f9139e034818f00d601b463483010c3213e42da826718da0b4437243a58922139c3e242b9818e01ac0348021010201f403f8c6b186a318c15983a50521063e02081470572063c0208301028a1c2c3b947a1831a02923b9cfdf092201a435786e311b6124c64d468f8a86155a15cc4911c82063c2da83010082044406480b700da01a444f814711b61e848d982b90d1e325430c890511da118429a85d7117215d4651468f8922390437142b98922139c248802300260ae48cf846c8573184c2488e41028e46cc088806d00d2017c2c686e3192a0d5c26f85d70a4a30e464f8ca3057213cc3b981bb192e1d6434748a38b4a13423d0ce410046004c2378ee1233e01b403488db0f4218643718c948f43228c08f811b0f41236e03486e31949227e0a28040910b1c9412343a38bae4182157c3a3055d217e35987a98d5e16123cbc07f00fa020406380c500d2007c0108797186e30f41d28291079205c23cbc07f010602dc0348013014644442718c8e8573031c06280b700d2007c82886d306560f2415c83bb02e231fc3d687970f5215d43208d1286af39041ab477d830605f46a2418f831e051c020418f80d22e342da83010082044424880c5016e0514650818f19ee1df40fe81f50bb615c46868575113a10f408f8441110a1fcc6f788b48efb044420591bb0ae21df20c7c3010922010408885b500d205146508069171a031405b885f09ce342444f85db0da63434767857503ea063c67c8c90913f139c8f045b5808201a42da889f028e33a244fc5b500d6379a2dac041022246fc248806b0b6a2f0c37145b580d201040a38b85022246fc24886e286af139c05b801309d2227a180c357008216d4180489fa2221b4a2dac1470b69217e011801309be3c5c85f846a8b6b01bc0358df486af12442da8e410dc60d5a2dac357060201bc24885b50dc637223fdc2ff07fd1df60f8838d0f051b8e6b985dd23c116e6133860a8b6b12440378e41184a11de24c8c1886af01041ab81111b9e0c020cac6b90af1028e06280b7003e004c0ca8f9501450d5e180814b00810c060378069008201ac6398357060110260c184088873020410386e28813035c049435780de01a45c5849123ce01a403785dd1a010c060a28c9c857b1a9c2b741e388c243342b740418922032406380b700de01b4035806900be007c0098021081216e462782bd0a6a46dc2698301113e078c67a8c73197631640dd91e1193a11dc36983570872317c0988c4302f60ef40c9807d01ae01040498291191a1bdc66580fb0e260b5c0ac85b51f3d11de034806f23c232748e791ac83c7227c24891b7019202dc29d806f00da01ac03484f903c632e46388cfb23c206ec2ba8619193611dc66b868d0c5633f468a88de88ef186416880df21221204005800f2329078e24884f9113e032405b853509a646dc29d806d00d601a402f801f002610742498c6118f615d48f081bb194a33040f1868d19be0b443698357087204c4625819300fa01047cf8c9283c701bc03680690c5633f402f82df0c36237c3be84811f46078c7d34301989e16e4037806906010af662785b908ee01bc03482bd0e16177464e470b80d21c2c2ee8c9a8e1701a424985dd19491a3e03e82d101b21c2a15ecc4f0b7201bc03482bd0603236c67242bd9992313c2dc840900de01a444f82bd19ea3164682806f00d212441808c4318821b4c21ccc5f1c050c06034806f00d631cc0d88491018e017c010807d01ae010418086d306ae317c6bc817b077a064c1488c8d199603ec16b8207048a1c9437c86e30872024a180c0c700de01a401087fb0d1e196434491c719b20a4c6838cff05a2332c27e861706011fee06480c7016e01bc034805f004214dc269865f09c20a4c67f8ccb09ea0b5c7d5829f054233641338caa857b11dc2dc8c4f08123324037806d057a217c2bf87fb0f8a18642ba88b9118618ac3208689117d1fee2488c4f113e0af43fd8c41819202dc27591a70a6d1fee62780690ff6312a42fc5b9189e0af40348c4118ae124c42f84eb0ff630ca620c4770922007c0098137071e162a42fc491019202dc29b865510bd0af620484770b72313c66482bd113e1b4a42fc49110bd227e034801f00261ad4359813716e91fee2dc8c4f00d233ec06b807d081211dc2dc8c4f199206c43e2857509f201a43fd826719be0b446be8f828ff7010406b82bd09f206c424880c9018e02dc036806900be00845c782731962411c369853709a6197c1498cd305ae0a847d547c580d601a46388355892631ea15ec4f9036201ac0348355057a31ea1aac0690c32124c62b83571af2227c0ce808105ae310406b86e4857b15d4063806900421f141aa82bd18c2312c6bc826718be0ef466f82910ff50af603482bd1c06) (ReplayFast.packedGroup 6 0x48ec0af8142867f0cfc1a080309ebf021c04281a49dd70ec40448f5e8fb73bac3ed52478342069407181fca48b0f3436d524389763bea79dcf3b09dd490611e860c9ebf0f6c7af83b1247f0bbc36c523d886a00c291dc33907d247ec1c05239819e172291bc3ad1eb61ab28a7c6b1229d48d621284caa4671904362523184ae17ac31352258a7e1a74912522f8976135a916c111197548ae12c92298c52189c913c50f090d37b632d8deca44b381c2b75223829a1672910c08d054d487e32d846122c9458e17f9162a43b059c90b521b811a069290cc14d242f0ce41f483aea42b3bdc909c27b24230ce41f483aca41f1ac432d9182a41b0bfc8f8520b85fe1a12904c5eb0c19481e151834e96cf10942674ae995d218ec3208adc95d32d9c31f8ae8a2df08948b7520588c2480e32d8608a40319646b951ff884a1f4a8fec58d0ad147ee0c783aca3eb1a9c8fa51f980f209e28fbc3b3075e0bb414951f584b218b28f9c1111b8147c60f083fea3d310dc8ba51e78bde08bc3054dc19b821b0a8f2c5ef0462182a8f1c257070147862a3805b23bf015c2b751dd8caa337a8ecc3390769475e17b9106a3a3151458751cf8a86471e2a08b2ca387110c2208aa0a37b1adc36151bb84ae236a8dcc2251dfd46de08f90a6a35f08948a051ad8d4218928d3c6b122f9465e3548624a32b142c36b518b8ec21d5a8c3c3ed0db5458e1ff82ab03060d3a8aac3250821446e2f09119843a182a843c5eb210d44461128cb0a21b05341da510ba366286a883c1d307fd3fe61938ff8a207160c7b050ff80a602aa41cc3bd10712d062188b40a1ef08748e550f5844a0d3a875ccdf0fa5439e22184d6a143023c26c4f51876e0ce47a84c97992e0a4a846c0530149421e12b8628a1030484822507b81ce029283ac4330be941862a7816f0b49412604682caa08f0fa436d504598e61572810c541202f110c2ab500f8672439a7efc42b0a0e132a7eec23705853e8e26f84ff0ad215242a384d09f3f01e41394f958a4216327c5c6b31ae53e1e31d863f13c53e0e31d863f12893cee27f84d09e63076c2ea4f178b1a15aa785c63b0c7a2baa773c38706fd3b8683685de9d9f008443f4833804220ca761c2b1055a09ba75ec1111e953a460a68fc49cd70f3436e4e4183a6175271ec52301a138d60e983fa9c0f04441a54e0384ae18aa6fec02d003604da6fbc3e90db937c607881a29b7b04847a5488d911a194a66fc4331b79325e1718c968433086466f4def8cc645526f6c45922c9373e1bd8dc9838e04140b94dc581e214ea6dfc5af0b9d36f621286089b770f6c36d4dab8c761b126d2c459195535f60f081889af3178c31785fc9ae70eec3694d45879a463268acf2b0d59344e0f085ce9a13032c0fe4d058bce33f635d869e99f304848694cf78242429a66fc20b0c15335e0908558999309043074cc18d360d2a65dc21d069d32e6090834a996304841a747e780421f9a655c2370c21327e4a3863b12891e36010878c993b07840c24c9785de1a4264ac21105d60a62649c4a10c5532460f08a9498fb06fc0fd4c798ab231ce34e834a80070b4c0014c7184724082636c1b51f1531a607e901698cf18c48bc4c65887e458a631c0652215317e25390fe98b306ec79d4c5785b23f72628c1cb20e91e5e3548796812b00fc04a443980ca10e2627cdbf1b91312e07390ea95cb18c45724c4185ce441a143c2d9050d1dd606f8774898713cc261424d85b6093261cc1c1028530d6082918a983318bc86a48f581ce4442479c1c520891dbe06a876e821b072c08642af85da0aba11fc3c5047d23b60e5906e91bf0bac7854895899a132c2a384250add224630d8006911b1a642ce484982ce169a41cc1670b4a1aac1d9481f80fe02047e247ff8a220bbc06847f78bce194a3f5c50d21191f4e27f84ca87430e843f547cb8d721afa3dfc111069d11ce0b3835487434284041807d01020e8432e86550cb6224444a87bf0ca2194c331869b0db20a9c1e682ff107244543fb43a188e601f4040888d0cbe195c3e588f511e60a9c17f884900fe020c04086510ca6198c34d86d907420f6c40f447388e61f4c32f87fe91b70ce41bc4815823e434a3e9d09f0fa51ffe84f88908fef0f6c40a47eba1421fac32d87ff213e1fda44fc3db0db11f161f086d88f2f0ebc1da83bb1eb51e0e35486288efb0cd41dc83ae8ee70a7439d471b8a160bbc33d4007a10e001a385ced51db6192c75346fd888621ba371c77d2232381a2dac63d0c6e19045b2453d93be2ab4090893e89cf2c742218b02897f18bc31e863b15cd102657090f715b5043608686fc874b080c16e824486af038483d43558a8e1692180c1cb02750ae62f98030831f084429e40a38792446a02fc07f01f606cc7c440418c36461a010c06b0602063c0108041092e37f2020c06b00d231da010c0210146063c1808491008212542da91ba8083063c01080a3092246dc034806b16ee1b4a010c18f060201ac0348021092a0d52010c0a3237201ac034818f0602010424880c9018e02dc036805f00420e946348c65057231c429a835709a6137c61a8c75007a060c279842108121bdc389875b097e164471a8c6301f206ac7cf815705ae0e4c14c8c6a874b125c367806b09221b8c1d240a3831e0c0402084e7014516d60358e411789)) (q (ReplayFast.packedGroup 6 0x45c40fe8a1b1e9537466e885751c894e4608890ba9ba70f3c1fc4ca3a366374c78291712346328c75e882c9ba746cc7828806994722c406280b700d607f442c8ca303ca36740a38dd29c9b0524726538fa36621629c6c21d04e54e2e1128c18a71305447e648658042219422d8c671169239e22d871c9163239c4585387870a46829c2c147028a32929c1c6350d81239e8d988e70d7246cc36188e6a703196418f8690a6ff0294165537d80de01b4035862926f71aa41c0516588b6459262bc1b518ad4de60509070a5f30efc97c53778cba32aa858c65b2161025606c8094a3cb19748f2520781fa30e225bc083096d41f60d7907c9e9b0a0c7a6431da40e0ffa186c31d061a03429bac0591ea604ca9b9c62b0c4e4dc62f88486a6df08dc8e5536d8d66162c606536b809601e29b4c57d0bbd433e1e290cea6cf19e436c5365a0f21b729b1c65525a23dc29b0c60923ce113a9afc3c50da511ae02c846aa6bb03c47dd535b8db20bbc91f83b1021605ca9acc2ff07f94d5e197935582320d2a466c67311994d4e26285a2a6a3150c9a7c11b0ab144061749100a4830f941f180d0a29717ac8a54f97867a0cec8cf85eb25b2113c92093229d6f36d467481471bcd399e02a8059033d35b675b8e671ada3e5c744534d810a022c2775109810e022c2d44c4f989e44229a5c2f50d213ef67de837a88cb1954232925aa69317ac9a3c2572451038607080a6a68b17b422a86088c1f183c2d4400381b2000a9a1c80b1f7220c29a0c65508ce496a99fc21d1f714cf6197869ea6770dfc12d860b0d520dea99cc24f04354cde1e181f1034d47062a1855ca097151c2a581789a1302ec6844ea5837e05e274dc1a7034603fc8774e9580b204da731c0bb209539761e381a70346048c72e4dcb85020a9264cce691ade0a847534c559b9632648e08c549cc311542a4856e9cbb021c0184e5b810e02241d94d559aaa398414f8e5a9caf19543054d5f9d2a357c72b4d679d4a3adc14f8d6c8c1f022c3074d6383a20eba6abcd571d36359c1508e629aaf355c14e82a31ac5355e6ab829f1cb94c4e0b29312a66b0b8c14a52a181724a82999c05b0c114cc61058296a5f707240bc51d385023f126bfcb2d25f62d0a307c4250061133e26785ed084a183a62eca1b1b3631740a48d7e99430c7c1654a1b943631dc0a58dd0943705140a38ca08993286c4ba443188621322832c37d20ca0de2687ce4f23a6343a8e8c54f02ca4744997d27f0b5147462d185a50996059410751c7a3a2471c588416182c21692992d3250d214cb699186aca6570cbc88a532986fa4c9e08486ac943727241408a1aa6470cec991501580aa4052992c5050a694c8e19e80309dbf140c29a4e1d9d6a3b7c1cb8e1ca62f1a542ab5247a62e491a10cc21905314c867808031024a15aa98fc6ab06f13b16762931d9d6e0fd471b531b8a8228f2080c10102061ab298cc33d06f14c5e0e281a0a62b22ec068809916554c4e2a785a4a62342b4424930f8a9a132a986c02525e94c2e318863b142d4c1e13d9306a613059c2d453078962194a982c9bd044a2862738c24f06f939b672e8e6d0c9639c2981c42309154c0650e863d13c94bfe13b90f904e14bf63198b6ea5f712ec57a52f9871a42a297bd2db06b94bbe22192eea5eb005409b8f5ea5e727041128a1ca20f0bfc88352f1877a0fb40af83aea5df110455252e788864b9a976c3eb25d719d436c52e9888218cc8ba5219a4323c1a973c4411535238647086d6a3a3150c8e852cf8c5e1994967523f87d648fc1d645158a4e145406852e58bce193a15cc5f1057109462f98250a56f087495b52e388a215ba970d2c11f994b7e1c39154a5bb08941a7834902221a6c95b856ea5b708b411c8030a5b3095c2f884830c514b5e2428628a5ab0bd4178862a965f3c1459752d39dfe1a3c2fd86c4a5a319bc8bd8f2d0d211bde3ad86f6a59f4504341829d25654b3613d92cb8cc6193a964c3e91ee14b1e32b9182a58b198436952c38886110455151fb867247ec46d52c1829a0682811c05720454afe0a68598a57b047c63c52bb879a43ca95cc11f069d49b617f926ca56f10dc30052b58cae409a956d2ad0b9d4ace2f2864e9c7b1b642a8c5110db5144e2898e3c858b01bc162402f805e1542958c22506914abe31990d4a55b16b4955c8230db54aa61c78f6aa54f10bc24752a5888645d2951c1a10346014409b52a1819a14d294fc66324154a7612b838511b54a6e28484cca53308ec30652978b5e3da294ac5ad24894a4e932805503494a462c38f60a51f113c304528d84ba18a2945c42f0c514a260c7836d07594a1e25d915ea50b0bfc34152838a7e16a2940c11f06953bae1ed8eeaa43b0ef490e527f8a12132a93ec43d1ea949ee2d685cc84a3094431452798cc61b6293bd217029a166493ac5ad208d49ce2d686daa4e319548e5526f8caa1842936c1e507fd49ae9268596a4d316b48bd52679e0e2d7a932c1a1034a038c05352638a863c1a930c6d90ce6172292fc04f04e5223625d888ca4bb1ac42f586aca4b708f43085259816a030c29d525782860dfa8cac509232949562f386650c9d494e7828a00a4a319044f0524f875e0ec4044833ea49b16b46dd524b810e02241d852498a223ca291dc0b5017e07f48984163877a485c0b183bd242e) (ReplayFast.packedGroup 6 0x1b546358cd101f606cc2ba85930b761d944324c37811602140438c37191e5094a148c8a99130e5c9594c87a366241a642c08919893206044808718911d463a88c809907095c31486a906f1320606180c1017e02d412b86290d5231367cc838098930edc1d847518ea23dac486808b011233146738c490c9633ba624c7510116339c0438c891ed61b548a98ceb11b131160448087077242f23a8c38b0ea124263eb8909050220a23a8cc4311fa24342f28c450cc619bc489863d0c9a243462286d522a62364309808509e6108423e87510eae1be47c08c4d1f5a12ec6408593189232fc12e8261195e025466e4c81810a021c6418c3704ba09846408095190d31360458089010e32146688593249d311604280890c56097413082c10fbe3114626864b187b30f465382a3198531366268ce1054632ca622c08b010a02246228d551999310e62191b3010e32340448ccb1716030405a8d0319fe1b543378cf11a0e244c1cb86d1106245f46b9885d06561f7c17f8cd89a07021c646808b1a05493e2d388d89a0f021c646808919960074014801519e2493c1cb883099ff0224665808b19fe341c325890c99eb364446c8ce58976147c44d4c4399ca46cc0428c43011633fc47e86330c5e2204489890d284a33d4a14c4d5284f148444d54258a4200a400a889b08e2508e25d94218fe22362681c5a71a062362672c9070716339215ec461057a42c2a0fc02d0a9a4ece2d493b30b45332632e84671991507616480e50149506e2f7823121610eae1d586ac86630f1411982c2822b0cc408a834aa82f505c4fa530b8d5e1acc2c54a0fa616283c31a8a10a833164c5045417888627b2a0ac5a11e51504e7f58626a823080c124540f8d360d22a06c4e301ce13fc29b540b81ce13a484554098242251aa03c96502422c4aa02c6b10d664012a01c6b10d5e1acc58d540192a2047c4934b1b96322c843178b1c962f19d43484b158d621acc58b86350c762c5258bc6b10d662c5c3188b1aa7ff25ac317896ea7fb1abc35a93fb823e28629fcc6a301864fde88485c8a7eb07146dd53f3875623b491b53f18cca1a029f7c66325654fb604c82caa7d70fa49f4d21727cf30d41c053e58d663c4a9f1c2811ded4ca61bc837d039a4ca40a1509d87820f8484e53e18666433a180c5a90602168a9efc22522d94f763318680a053006481453d580a202aa6adc2370cba356a880c2370cba182a6b1c4610ad128562889100938f072c6b1446d88e215f4236497392e6271c1408a1481c31b440d14049809203824cfc4d50542267a860c05321814dbe02c85689a7f19749b74181a7aa060469f53db8cb618429ecc38520a94f5e04482ef26b94f560c18d3ea7a71ad435653d184d64f3e98c8fd49fb7186416e8fda9c1f020403f8e0e912313ec448444b8076107c26a844b279b035403945518aa219ea9e0c2ef05311236280848c9c03490436d4d9781e2177a6c6c63b22e935266a48d2a9b1334bc6c6817f1b3535266cb817f1b1134fe6a4817d1a7d06060c08e00a76f23f43ef82251015378678c93b70ace4f041c38dd799d205246f34cdb99b605246f04cad9bae32b29e5c02b02614f26197834ca78f00a423651ff89be47fa9e2c10102614f0e07d8158a783074c9db85671fae177a9dfc3c303454ede78c81d3276e177c9df8c5c99d7164c6754d039a06164c67f53bf8bae073c2b5854b02854ef68898f589b0305246c053bb893640ba9dcc0b9019a14da1c8c57f07214ede2eb9170a76b005c9d853b3839605c2398c205053a1cc2442c2d711091cbe6918d1d0e5e34829d8c02d08d9258e4b181e512614ebe0258136a75b03a40fe53ab8a0e10ac24753a98c2e462439687670c894e9e848847d2743002c0078f7c934313f42e6499d8caa42e2442c4391109266e2df85a4933346cc4cbc9a31e0a265a4cac05b0485260e1dc83628f7b1ef495489a28f7b0ccc1c287bd132a26723dec38506661ef43e0825706f20df49d2899b0c7618fc4d0898325b24e8411c92db133231a29d2c23b0bd60d749d1c6d10c154e861ae89998da24b424cac7bd0f8218c431c86351336260c4d0823b0caa0d84305861123ce0444227845b01fe26542198fc713314e7e09690e088671a9c2d285a9086649fa9cecf010ad14e561df9394a7370efc11d9394a733088c7dc539787061b229cac38320a94e4e1e0831f0829431e27190c69aab09ec1508d54a6fb186c30b8ed09fc701847f152ab81da01a40e88ffea3e713cc210847aa04b126c819440388061b4a432c1bb2049206e25680ed0bae3b7a3f1c7e32366230c3f9806d00d6206c8f983e107020cb41a5811f10ca22728f9c7e32366230c8f987f290371f8c8d987f32346206c75e88411162079405b80c503fa230c035806918ba1624411886580da01ac1c0937d0d5622e4432856e9baf05246eb4ca380da01a413a4a1b8cb23d02421c24304e520f606e80728fc71f8c2d691b3116220f47b492aa907b0e1c8cc47e3a2e222c465188430fc6286c41992ab0b02205441e52ab9e0a216250dca1b11610d161a2869e8fc71f8c50dc1e52555210e45880c5016e210c50d91710fc637460fe81e51ba1210e8b888b10b5e031405b806b00d2007c00981fd18ba04c409b8dd103ca203423988429ba301bc0358dd09437031405b806b00d2)))) (q (q (q (ReplayFast.packedGroup 6 0x22ac44d845720e119260458089072e05445fd864881f7231c6c888d90a8a022c04380fb19ea385c60981510c933c3c3d8889b04fb197c78940fb90ba244c06080b501121f7c1958c8e80bf017c95480fb00be0e1413e890710ba4e6c1df88fd0c5e244c13fc3e122a903ee02f83850666433c13e8c4501f601c49548831120e1f7c32483cd186e23ac13f88fd0c5e18cc4898881121a0a04626821d0a42226c3b287f6989b09e482e82f70f6207841fe427f81f6017c13e83f3255230dc4758c4510620e1419990cf0fbe01c405f80b5011217dc11d890d04f2417414082f7197e1ec40fd82a70cfa078413f84971c5130de02f8c4501f609f41f992a910620e1419990cf0fbe01c461b823b121a09e482e828105ee32fc3d882a70a4a023c44d4c3784fa241c47e862f0c66244c29588808c93017c1c283330186030405f80b50c9126760428089010e34ec1cb8d46908700d47fa93cc8c933e641bd427d80be4aa402f80fb00e2311441883850666095c867827704ea1f7c17b821d1b96243202fd1b300be21741c3827d07c2320a13ec0fb236609f43ef808900be21743c98831070e01c400a8027120e210c19282790486267448686630bce1922421d1b3120e09f43ef808900be21743c988311226243437ac5e70cca1926140864e84fb03ec8d9805f10ba0e1c0388085062e450c6ad8277122623f412b862f120d017e8d9880b010a022402f827d19660c6c662883084fb017c13e8257235109f68d987df00be022448386f504fa192448685bb10620a043468c368deb46cc00a802711fa4edc121890d23661f7c04485bb10620a0472c8615256519268d987df00be0fcc2fb86b10caa243413e82f704c219241408831198e30ea324c05f0cfa03ec04482a704fe125c750427f806a19249e687670de909f68d98907121a179c02f86550b7620c414092cb0d21017e1f980fb2366018403880c3018202d404580850112021c4898c4d0fbe0cac17f8843120e243433d86651d823afc74f8e131ad6321c2798421050209f413f80d5006a017c4188de306ee4762421c015004e095c8ce8842989b46cc48983f319a223f4317890704ae1e0c06180c1017e02d466c83cd189933668d98cb3199620c2668c65d046e322c8e58cbe9997202c042808907f23ee417b821d0581331699f82c0995f0214044912699530ef489843f783b20fda644c65b191103ee8d980fa99134964642c4592699234640e828111a130fe140881d0976205a61dc3391cb530de66286170c2a39da07dc0fb186e322c6548089121a241c3ef8c3b0b7620c41408c3f19961954657826b19a130ee07d8c3719161f7c48685bb10620a046448c3b04ba3212644c085011209946444cd58caa334678c8610999732a4483890d01860304044867b12261994662ccc51d6530de65480c3018202240438c3707123d441928317121a241c418867b12261f7c140866519aa3acc1318cc58c3239ea61bcca901f6022404391b3121a241c65f865506361f7c662860b186e1aa41d988310502332c131826d195d332e0448ccb0c2a41e466a4cc581f646cc6548cbf06361f7c483890d0112096c1348c3f050216ec4184c3781f646cc6548cbf06361f7c4868655120e1ac430586110d4e442446c8cc5113612ec61b828110623114663d1831985331621b84610d1e22aa61bc08b011233341318c36998716ec1e54cbfa366241c48680c3018202d40428025002a0224043867b0656244c11f865d220232cc11b86370cca202c41882c90c2222041e4845908b610cc3d881391156236409081511b1d32d61e491309967022404383391e9132be73986191d4132a684380fa987f332c30c8cb4987b35046a44c3b810a022461e8ca918760a7461f4ca9853e0a846544ca78caa1a42647c2ff05023a5a646c6a92745322e04280892289321e73f86191d7d31ae00a80b500f202fc0428087033e14ac9d647519a3a17ec69440fb8ea203ea621c31b05811d9637e84bb284222aa3a8d1b30ea231ac4898f71120e24342dd88310eca098c18d8c428ecb46cc2dd883118d6244c48687511ee2241c64386db010a02243b287df0582097c9e8837e8ecb46cc635891311fa1d447b889070c662204290889b0b7620c44868c87010a022414087651913097c6af4c87810a0224136826b04ca0b04621cc4305021f7a635c7510b7646cc41888fd010a0224317890719062434136826b070a0e1c16093b710ba1f7c14082ff1ca91d462dd91b31062030c06080bf016a1d4448382570c521aa46358c7f9f320df2635c085011209b413583850582202c9db8fb88ea30f842dd80bf010a009400a808911fa20c442e86330c5e2204489890d0ea2310c14087df0cb20c6c1608331058e14ac135880b079223ac9d687b10262079408c8d92988723f431789130c662204a138765986e508c3b24c378116022475786191cf11d9626988fd0052005404488ab08e2110c75586191ce91d46042808904ca098c12f82c10fbe0a046af45bb8112021c1cc40fb8112021c07d839987d2476207dc7511886022464386190c2a46cc47e88310c6618bc44089130a56243461b8c89073203ec65a4399817e02d40428089010e0e6414087df2286196418d82c106620b1c10e880b079207ec3d88c7f069903ee0458089199a331c66a84f306ee) (ReplayFast.packedGroup 6 0x44c408883bd06960cbc1a7882521ee332a13fc21f0eca02140438111033e208210fc27f043e017c78288c0843f087c4ce81d300be18ec32086350efe21cc28f85d511b91dfe3bf887710d217ac901843708c21a3c431477f8cb632121d8c05f100618ec32086350ff21fa46f687fc843f09fc450899d03a6017c0458085004a0054443821f10061fd43f6863b0c8218d43fc87e90ffa17ac400910109761ecc1d881f102621e14206808f0f2a34b21d8c7e505fe337210fc88704fe26740e9805f017e02d41d881f50eca04447af83bd0792087c31d86410efe1fec4258835023e103441f477f8222323c3dd811f081a1f0a10fc08b010a02243bf885711a6225c41487d707fe04740898fb905f20bf41fd829d0546087c1e884b71ac122ce02f88d30c76232a3b2cdc100bd0ec644381f10eca0ec400a8025114204c413f805f0f2a1034410864102321e3a410c1190f5510362be90b68763005401288a1110e07c4098899d0116022404383871b0e369c6d98821080e10341d88daf072e207440b84bb104d20860428d25011636cc0448da71b5a322c14f87d50f8e12ec4cc4765802a0094450888703e204c413f899d010e1d9446987ab02320e1c6c3815119960f6c6404765910e07c44ce81d300be18ec3cf88cb02320d2c7b6832d0eca2082453c3872139221e02f80bf016a07f40e988871e0a22ca443cc4d0ba109fe05f80b5110e07f40fb83c3070e09fa443c8a1133a074c05f80b50a4a221c45381f518d60bdc6098ce718760ef466e83ff19c220ea66ec3ff0fc930ee45088a718d6149405f80b503ea221c6098ce705ee26740e980150112021c932811118760ec466e8ce119ca1eca670c08b01120ffc422884b0f72203c4298225227530ee05f80b5114e07d4450808718d600544438c1319ce1494932811105ee30ec1e681d319c20fec3f24ce199c20ff43dc4ce7810a022481e4c13802a009c6094c6b817e02d445381f5110e228400a802718d6090c1e48cae98d702fc05a88a703ea221c45081d3010a02241608c6b0222066461d8ce50f663d2c3da4ce580be33843f287f907f618c41e68f710ff933861a5832f069e08944104cdd8fda3d2c40b4c6b817e02d445381f518d6176c13c827319a30db436d4cc78afa15aa453c325002a228444380272286090c05a852b00f20e1c13c4887910e176c8b848878a4a02fc05a81f50caa1ac436983c9230622844ce81d300be221c4538845101e214c3dc87e509760a047dc911b0ca5229e78283fb079a3dc48de88bc910f017c7828886914302fc05a8cc703ea0f1c453914f133a02fc05a8cc703ea0f1c0fe8f5f025a229c088805f114218fc668852b10c5334666380bf016a07d41e38f5f0222429c02f48a7933a331c05f80b503ea0f1c7af8111025a017c66888a10c76234c7e388a69143232c7e388a099a3267405f80b5198e07d41e38f5f025a044466888451f8e20fa668ccc7017e02d40fe81f5078e3d7c088812d047e074c02f8cd1114e1fec3e14cd199a21fec66cc7ef0d8533468a485589997017c410863b1051240e318863b1205331e1df93950706331c05f8025080e096c92b4cc787c21042647c05f0fae18ec3e64c89877e4e5a4cec0bf016a2674043808b03ee176c2d3499da2a6176c043808b0b521aac05f802502861fc405a81fd0786331c97a405f817e02d40458025010e017c8d988eb133a23643f88c89197e323c0fb83c30b524bd40a186ab198f0e0c1f0837a991f1fc44558085010e33140cf8c8f03b61ec2662c7f1003a02140148025002a009c6594cbf91d61fc445580bf003a02d40428029004a0054013885d03fa07946478cb38266397409b4c8f810a021c0cf8d9b02361ec2644c7f10b11321e00e8085005200540138e5c989b16b48b8499da36631343d8805f133a0f1c6449397022204b46434c89878e48ea643cfc7115526768d9805f189a321c41887b111d60214043880b1912067c8988cb502220f0c3ef885d03ca3d9418e899c991346cc02f8c4d190e20c406180bf016a07f46478cb305ee0c5c3ef8dcb276e0c946448538996746cc62687b1017e02d402f81fd07860f847e14c8fa3662432643c7b1077a30ea626d1b3121a46cc02f88eb03b602fc05a817b03ee31340428089010e12ec44d8c871bfe323c622883105021f7c1e2865f2241323e0bd8025002a021c40581310232360a643c8eb03b602fc05a817b03ee31342c880c3004a00542c98151106231144058131023217246ce4c4d82f6022c0428025002a021c70281511b3220c4622813098270c6c1214bfb8b5e173207dc2812565017e02f80c3005203ec88184868ecb0edc72d40fb81f6017c324c0c3005214ac24340fb81f619243ef890d1b2245c45fd88d90b5a231c801889a8c9303ec02f913d0f6202243c988310186022c01480871b222364243890d02a20a0467a8e0c81f703ec1e6890d10ba244c06080b5011602242dd88310c921d946c888d917f6226c4638545182630de36b85ad1e1d304e3318c131efe23f2609c23f19952fee02f808b010a00a4838849b2059192602f890d018600a467a848681f7017c48680c30052022404391d91062364436d88d9090e231c2d6854501f6339442e8913018202d404580890c921d963ef832b05fe0a0474c464981160214324888b1e0e)) (q (ReplayFast.packedGroup 6 0x309a3c7cbf30c2a2fb23c5c05528091e1e7a481c907591e164a6811f12451dfe2eb80f1081607140fe4765821605c2324c0ed26d515e62a28578876303ac0278078871b179c897427f83c23db211fc5eb0cde1924312421f8a8a44aa02fc12d00bd060e12b827683031e743dc405f878e3d7a00ec05f010a021c10f827f03020e3400e8183047e1fd44018801198a18d40cf87fd0f0a17ac6c2910105021eca11fc01d071a060410f805f010a009400a8087047e33143c788d30c8218d443488cf23964824070845b026508fe1c6823f03060e4c00e8181043e017c0428087033e32243c886350eca08ec8a586d10cb60d8c35591090f361f1c4228889011e1e9a0c1c01d043e060c622881d198a321c64487870f7a203a0c1c01d04fe087c02f87f50fc233148d8878a803b09fc10f8025002a164400e81830fc20ec46548130830700741c68181043e017c0428025002a021c6228829104e190431a8813104a08ec6f691cb2412205c070845b09761e1c0998182803b164400e87990763087c0428087033e060413f83b10efd1e6610f801d07260e340c0805f047e1e4431a876522961b443c0c23b27b11d960428087033e1e94480913f0fa100760c0827f043e00740428029002a009c3b28781100639743d547818eca0e3413f821f00be00740428029004a005401386410c6a1e04659478f84760e323c0c085010e1e043c287fd0fd203848b24781825a1e3c3d2823b08b648223b2c11107260e340c0805f004a00540bd8151026204cc11f86e30eca18d47b686e30b2220640ed879927361e023ccc23f0fa21f243dc85eb1bc24a623b2c7d71212228444b46e38cb61f921c6c18100be030c06080bf016a1d943cc8c4519961b8c459879f0c761fb43d581510ff2044440c8857071a0ccc12b8c7e903307640c247f983021b8c4598799188a332c02f879f0c761fb43d58151043e0e1488f47ed8f32087c643479f916e017a371c181043e017c0428087198a067c3f6863b0dc61e7a3f6c085010e33140cf86e30f551e660c0827f00be200c31d87f88f230214043819f0f5624246c2476580be1d9447b863511e11d96481805e8303060400a821f010a009c00e80291cba087c04280870302067c66280e104fe009400a87f5196a44c409b87b3077a1f8440082810eca1fe43f287ed09763c243fb866324621ff23b2c80100be18fc89c87e90a421fb20c0c21f04fe017c3b281810f171b8c3c24181843e1d94662878b0f22087c042808703b21e641c281808f33087c66287988dc733143f886bd010a021c3718d910b111ef610f8c45198a1fc440c811b03b21e661c28d928f23017c78287988f1732243c58d85188a203c45287910502214a3cec78b0f03214c422883b107e203a3b2c21f0eca1e744108781114a31143c892f910a6211441d884b2272203a3c8d2f90f711e0610f87650f3a2084622808b010e22943c087910f7a1f543e388870f691e463c88089010e222440b889302a207646ff4791810a021c04787a70f22209c0ec81511a751e9e042808911a207646a34791811e022c04284bb03b2353a3c0c79b0f0e1e7c3c887a722721e02452c08501121964894488782a2076425d8e04907f0a0445048218eca09fc10f8025002a20823cec76504fe087c01280150f3a2086098877e8f3b208432a8765043e022c0448c45047e221c45287870f221e9c3c08281097638ac41f879d03ca19443c588c18cc61f1241fc089011608fc3c087a7188a1e1c1408655016a005441f80790f1e333424c84d6914b311410f808b010e22943de87d50f6a12ec0a88e0503b242d43dc48a5988a087c0458085114a224c04788c1104e12ec6a781d9216a203a460c21f010a021c0a882811a76076485a88529127205c1408892914b311404480871142205c0a88dff03b242d441d48a1811602140448087011e358469e84bb02a2209a443cc45010a02243cd88890f8e023c4688d4703b242d442248218eca09fc10f8025002a04cc3bf8c45047e20843cd87c711a23612410c21f04fe1d9400a802502661dfc622808b011220843c387910f4e1e0425d8281070a3a8a410cc45043e02140438d85030620844528893104e1f5408d808f02a23462410cc45187e12ec3de477f8fea1e143f688010976060a3b2c27f043e017c35e8085004a005404385250cae1d943c281310dc61dfc3fc87e50a42163a3bfc27f00be18fc29087e88ecb1494290877f0eca3cc43c7476580be1494290877f043e1af431c863f0eca3cc43cf47658cae14940428025002a021c3f281330b1e1b8c3b287a48dc71b8c6c4477f80be21ac31c863f11c623743b2c23b24e109fe13f81190ec9060e0458085010e36643bf8e050306350a3cac085010e4efa13fc27f043e017c04280870f2a20840cf8eff237a087493887a48f2b09fc10f8085010e1e540cf882182221d923cac05f010a02243cf91b91dfe1e0410e8c428eff022c04280871b32362a13fc21f00be09fc1a18015004a04dc0428087033e1e546e0427f80be09fc320863510421dfc3f88343004a005409888871b8204643c787a70f4a37b420687910f3a12ec77d8798910f1e6c43bc1191b8120fe22d90cd228d208602f827f0c76087c6e08085010e044408c819f0f3d1f96230934c8eff017c13f8635043e021404380e1033e) (ReplayFast.packedGroup 6 0x1943ab80ad020a346403f82d70e121d040048d27036e30cc0068d1b0eea19fc69941b7815a041468c807f05ae02bc067802d036e34ac380c61b0dc906de24784870c26124438040098eae002469940ad815e033c05d81051a320b5c00f8025015a02c40db81ab036a34c468d8d270e3e00341788d351866347c2838d2b11122242283c00f0a0e34ca39acff11a4102be05787f51a4d1ca60da82d701ea00b41cb85d30e33057427983098b22134469640af820a346408380af1fb20f34015875518ae34820acc6431a5502be0168107021202bc0828d19036a01fc16b880f1a3e01942db80b3004a007c00784f101a21c64698873f0e520f3401580f12002346c69183f5061219f433d86131f5a056238ccb9109f234ac30f88871f9516de00f8025001e034c7dd40af820a34640da83cd020e03d400f80250056003c69a873501a60344280850309fe34ac6988d2d0b2602bc3af84c302b31d5469040af8a0634c427f8d2d0b2602bc38c874d02b216dc0bd85cb03be3cfc68d47359a6a203c68f87350ecf185c699476389f613dc4494735820a34640da83cd101e347c032810705ae00ac3aa8d21040e0e5c39a828b0c9634b42e9802d003e009400784f109f6132c695851320591cd603f82d701ea1cd47d887191fa2057427d84f70b2234ac57e8d2c8eab0a648c682928ea3185469942db87260a6216bc2d71036348c16982da8c43188435646e7a31a063c1da42d7803e347c16f8d35001e141416b4645837606dc68b8d19020a11fe0078142827f0b7c2ba861b027d03de1748fba801f03dc691800f102e30ca07bc00f186603dc2568d2e81ef02e43b18d1f05a234cc0078c3301963c6403c90f90ea2006400d80331a3a080c07b82470e4a1b9c114829b053a0a4c69040f78c26186478d8d2a801f34cc3b18d1f0c8a1d5406d8d1b0382345c0e28d310386349c0078d2b01ba348c06680b901ee34bc69a84a10bba1a3429d400f8c32125c2ba8fdb001e11fa3aac6450ec6347c0d487671a56186424b93a705ba1d5469347678ec6347c32281a90ece34b4041888701ee34d43aa8d2705ba1b9430990fc8f330b7c3cc4769a2260a62322c6451a6213e469584f51a5a1d9e4688d2e8c8b073c0e286448ec706a43b18d1b001a06fc0e281c3186634bc68c8d311a4e03dc03f8d351a4a098412e8d331a46347406e82d300721d9a3b1c763116d1d9e3b38d2b092e13e47f147678c46128424647638292209a3abc0df01ba346c0068c328e930b543ab42db9006349a07bc2db01ee34ca16dc8d31a5d03de06680b905b6347c16f86170ec6345c69781491a3606fc0e280f71a62092c394872d1e721d2c432866d0bba34ac33e87488ec70b7c0d481c11a36036c467879885b7018403881a90ec60b6c3aa8d171a4e071c0e08d191a3601fc06d87691a4a1ce43b348d389f613dc6958d2d11a3128479a48cf8922125c24c8d2b205e34a23b1c7630386346c0a488b7809a30ca3b1c04d18661d8c03f8d19037e22960a48d1a8ec730cc69382e1035205246928d1b04c209740e28d231a66347469880dd0cfe00e427e91811fc61d8c24b84990cda34ac69486131e39206e1308d248ecf098469183f50eaf19fc184475583861d5216dc0cd0172031461982db05c2348469391690eab0734322cd1b0292345a283c06f003a034487682cd05e20b9c6908d1f1a46081c452824701ba1cb43a590370c96141c69646438a1e123a252c2f30a1e19ea124cd29083a1912006c00d009b0994692400d809a00342528d2a801b34bc40d8d311e4e34a40268d1f1a66007403486190926107427c847d0eae3e047d68d2105de003468b81c126b9003668f8d330c3234bc7938d290926107440d8d3109f211f43ab8f810eaa3ce4124800d10c9013678c8d2f1a6a233c6998d1f0c2e013468e8751116e4624248872d0ece177432186bd0b1901360268f2e919f34cc33f881c916f34743a893a89167124424c8489084634a2252cd2f094a3cf400d9226914b007430c86171a56406469a413f848e1c3c09f48a1820e4c9a44bcf8500e5224e69693ab1a55222624b8d32910f1284697485790023472429c06901d60342425c1af05a61da2422cf8504950b5e16882d71a463fbc690483b88563c52414c42921d1209e69283711a2d206e07481c50bb23f4c9d683c3103612b479092b50b19208630c8d32840313e41008d30903b348c40bc26d1a490c1e14e8306901f0dc469246458c2a34a43a8849321ca462c322480386da3492382cf351a55174e04085d2855f0074699420189e634b404592aa801319fc30b8201010201fc0048d211a323d3c1d482ed05360a52100c2d100ca3df48ea87050402081c68e829b1a420abc86f8f59074e47da3ccc61700021e62283c50700de185c8768d21040e3eb47a78f8d053a1bb468e8fdf09be34a483f8c33100309ac69247f9837a06d469885a11a311fd61b78d2480030004004905a8fdb01bc699801d0cf2420a3f2c1b9186a345a3f0c25d1a4901060208d2a8faf0f2404c81a68fa3195c8b347c981a21ef628190568f730c9c07682788f670fa41dc91fa8663196418d83308f0f0eec3c347ab9bca338a3d3c41d21c91e962738b648f3f170482b479d9862309430d8bf08f37016c238479985be1c023c8cc1305911e3e3c786170c32))) (q (q (ReplayFast.packedGroup 6 0x1dc46954007892e001a0acc00d01ed013600e800f0015003640e88011a6606dc69a801d00d203b400781590a02034468e804d1a6619fc1668757001a346c30b8203048e3d3c7db829d0e7a34843ba82ed1a4d06de699801d00d203b400781590a0203443ab82f7001a346c17982ef05ea347c6908d2707ea200468e872f1e9a1cc20acc0ed1a6600740068d1b00d2003c6958159036e34d428280d105e60bbc17a8d1f1a42349c7d68fb70e7a1dcc42b41b79a5634cc33f88011e3209220acc0ed1a660074034800f0c32185468f8d3505e63eea09fc42d0add001616886f11f6e001207bc0ad186502be004847e815b036c68d87571a46003c692840f1f6a34ba031c1791a31010624b90e4801703cc07b4009805a02bc69580411a32002427884f909e608046984009827e347c0058d31015e34ac0078d2f00121d5c0568d23019e175c17482e30b9234d4690861b1f5a47ac0dd40098012345c697800b1a62010468c801f004a018c0d681b91a36349c84185d90176033c79483e302ca31f2031c0af1a5604fc68f8063036e34d40ac882105ae04fc3728d1e836f04fc68f80af1a560b5c30d86e5001634c40208d19005a020c6968509036d018e0058d310082346401680cf00c6020c100cd2d036f16842684063827e347c0048d1700c60b5c7d38fb7036e34d41778734836f02bc69582d70c36092a09fc13f05d6348404082d705ca348c3ab80091a2e018c1788d2703721c243a281b71a360fd40dc83d48377010468c80af1a5616442d084c31a5906de09f80cf0176002c69880411a32003c6978fd30bb205942e4415d8a12505209fc00b1a62002468b801f004a003c841850304a902b600f8025001e034c7ff400b815a347c00582f10012345c0dd80af1a5615d40208d1905ae03d409f870d010234841d48c94827f02bc69585b71a6a1d441e9400b801600240208d1902160dea005c0af1a5603d40048d1710ca1c443ac80ad1a3e06ec2ba82d704c204fc691847b0eae002c386413f84ca34cc24b8c32815b057469180af1a5606dc69a861b027e02bc69580091a2e03d41718d21015a219209fc3d3027d06de0ae8d230012345c0dd80af1a5615d416b80f505d216dc386815980823464016802b0102020c69081591a5905763ab813f8012345c0dd80af1a5615d416b8821027d0566285829902de134209fd09127421202020c041027e34d400f8025001e0ba47f9813f0a0a34d2020cd23008202bc69580091a2e007c012800f02b2349c0db84f10402057406841b79a4605646938757027e34d40048d17036601fc0578d2b05ae03d438685750daa34c20acc0410eae00ac1848159036e0b6c69043098012345c00f8025001e13c4068824d81da0576078824480831d5c09f8d350612347c0048d17036602bc69582d701ea00b406782f505de349c690839700821c640ac413f827e348c3ab861e827f13f406780af1a560c2468f80091a2e06cc07a800f05c60b9c6908d27040e0e5c09f824d1a6234bc39287150746057230fc0af1a5613ec0048d1703660b5c03f83090e02347a27ec0af1a5613ec1848d1f0c36002468b81b300fe0b5c37283d3815e34ac0048d1701ea007c012800f01a6034428184ff1a6231646964309815e34ac0048d1701ea007c012800f0612034c3ab8d2305ca3fac07b900109fe34d46988d2d1a66185462c43098612002468b81b300fe02bc69582d707a634d469282651a6630cc30a875287a701fc0048d1703660b5c031814d061202cc79c87090e8a02bc69580f5001e0cf4432810f1a62153c69785110b921b542ec8d2706f6346c1ea826107ea348a184c0af1a56002468b801f004a003c27884fb1a6a0bcc9ae825581a203b4122c8a5186506de0578d2b0012345c03f81b301ea0b5c3868d2f0aea34c403187090e8a3f4438a907d07a6055c68d83f302f63de20acc0af1a56002468b807f036603d416b870d1a5e15d469880630e121d147e88715207e0e5c809817b20fa0fcc7bc8d1a809b013468f40af8a0202ba002c83d000a0912000c0010dc902be0168887090d02b63878fac80cb206c68f40418e2e3edc1038244801300b40048d350082056405780091a6a0bcc68f82ef1a42081c16b80651042091a032c0af001234d41798d1f00ca041468c82f51a4e0bbc690839705d2348c3ab80ad019e01fc16b80f5005a1c947db87150e323e9a020c0af001234d41798d1f05de348410382e91a461d5c17a8d27019e041468c8109020e0b5c5c886130c3e34ac394872b048d002605780091a460b8c1728d211a3e06dc39280410c263eb2020c1b70e4a02bc0048d2305ca347c1718d21040e010405780cf005a123a0dbc1051a3202bc0048d2305ce349c1718d21072e0b9468f8207015a033c16b80f5005a3ec438a828b02ba192c1844009836e34ac0048d1f015e033c0168255091d06de0048d1f036e30cc03081051a3202bc1788d2705d634843ab80ad017601fc16b80f5001e13ec3848c6d0e8205ec27e83f307ea07d468d44fd8eae1d2469941b7820a346405780091a3e0bc469382eb1a420e5c693800d1a360fd43ab873104be3472004c757015a041468c807f001234c427e81b718661d9c3ab91d510ad13de3cc8d3280130b5c00484fb09ee1d8c6958d2d0c26409441d8d29186634cc422907e8013) (ReplayFast.packedGroup 6 0x108c09f40e381c61e823b8c0571ecd1dae06c87ce8ecf036487180908ec7124c3d3475f8256049415c475d8d3a0e723acc65927c91d5e0b1865f23051d561c3866a8ea719bc3e247518b8a415a3a6c25904351cfe39f910a8e97094c12b867a8e93485c19c83e91b9d1d160a885988e7f3c144ff473d82224b0239ac2571dcd1cc686491ff06411cbe32f8d728e5b1ac48e2472b8a0a008a394c3ef0db11c9608d917e862b170c2e083150daa23340f984168e3b19741e083171fb903de1e080f68c1f1aac19c833b02e2183a38cc12103091c5e11290d48e23023c155470f803640b2386c2cb05820eec9e047098b1214ac2c54705870a04d2380c0ef03f91b9602c85671ea604da338ce211bb2052465b4207840e2212336c3e1040519ae20886da8c8b0f6c2088dba8c3f198c8ad86de8c3746cc4d84555a81e17fa1a6c69f0aaa0d322e9c1a7033e0ef482545b7a5862acc21f8aee8b6b04ac2b3923c8a0f052462344fd8d161b4a27bc6a9067a0cec227871c89a306ec2fa8f5d003204c2261c5c10cee1b5a209c45927b510462098411142a1b620bbc17102ee072c2d144c1885e121a25fc019005604ca244c0bb209d12060948123057111fe1ac90ee885b1e1408d811913e1102698b86c287c7037c1fa83970e610ea624a83a887ab13d487843d3834601440d043a9a10a47ca0fdc0b5017e07ea1d1c38f219d0d8e1e0865920d50c4e6a984d51c850c26028907a814b038c02880a4860f10bc2454007800e16d4183863f0c722d8a183c5b516d617dc2da92fc85cb19643e842e383a23dc216dc8ef0c190b5e2a49346859f0c4c58b42cda6c2479c477844f24b50b1630686110d521b441b1428b837a1ae4591420183b20fea0dec6b9040206f44fb86970db20fa412489ad147a0f3488a8b28837b080435c86b7164e48c459282570db21b5c2e188af115a17041f780d105162adc03b852f037a18ec9ef916d135a0874157c31904e50a2e31f86c484ab0f240d0424d8c161b4482a424b9d8e3a9c1cb8e14840308043624249878a08cc9ec4203877e0ccc9ca83831f821042100c6b90d6e08040de866f164d080635c86b7164e2c8c31d82030402091e2e1824587e21b6a101d19f1191080633c86410c76007435c82010daa2c9455b86b10bd63e5c12b81098d5a0e04084814284031b6c1e68697208e14b45658a2b158e34fc88a8988837b1fbc5a441bb805a006c09841b98372046c08f89248373253c08c89f2836f06dc4a5811913dd06de08d811f124100360068d691ab20a746b2415d92de046450e41598da2104207bc31f082102c66eb8e36815f1ad49af40ad88ae15c2040c3c7111d01960ec82ff1c5e38cc3258e2480c7197c0b1404d877a41aa011c2f52209003e1e18414801b003474e82a11cc90036151829f1cbd0026174904c800f102457284bf15d9001619a8982800302bc68b824d0046001c695806f0002013468f82d1001a30cc3ab8061001e14040028d33003a03441778d21010200247d385d30de2184c83f8f1d1a51002600280071a5601bc280800f1a66007406882f51a4e06d43f28d18800b00140038d2b01ee01946968d35000e34ac280800f00de001405880ad21da3484325804d1a3e081c011800105a200247d687250e5a3ec43ae874b051619ac1c9867d0a6e134c260859102a6018a058c0651a5a020c05880071a56001407bc613091902c60118001009a347c16887570dc902b669381bd035e34c468d8fa11ee23c8a002cd35004600040268d1f05a200346198491000a34cc3b5867f0c2e19b2032c04d000e34ac0008d3500ca349c0118d1f001a30cc3ab80ad092213dc3fc8afc815b001c3824065800e34ac2808023001a141c61940239a5e02bc68b84f1000e34ac037800d1866003c4698d35004634c427a8d2d09423e4486281490ce2402c68d402391a634d40578d17000e34ac00684a1048a1fb487e40078012003c00380b10286008a003c00d186600043ab804d1a3e0b4441080071a65008e000804d1a3e0b440068c330eae345c69280230c2634cc0038f9b09f234b469882450bb60574697877f034a3f4a011c001009a347c1688757004634d430d84fb0f461b92011cd170002013468f82d1001a30cc0078d330a0a186424b87a31f361ddc6968d31048a176c0118d211f5a3e34376907f1a5e34a425384df0a69008e9eb871b004621d4290927e809b01941758d2105e634d40008757001a30cc699867f0fc234747d9804d0c961cf469686f123fe41fc694406580da003c7c88d2d015a019469540ad80da003c28080ac80cb01b400780651a62140c056c2af01a101960368d3300020034619800f003a03442828d350c2a0b543228f9a809b0b3c18340019a4634cc0328001003a003c30b86191a6a34ac17482c4800300040068c3300de34ac24b806d1a3e02b40268d1d04ce3492026d4110072225a000c04d1a6a00740068c33001e06dc0dd8d1f0c560b7c0ac8fed01a2348407b82e701023eb46938fb7040202bc68b8d2f0372234c0004201801a30cc24c8d291a5e1fac4698c631a6106ee12b81b780ca013469a800d1866003c16f81591fda348407b8fad1f1a1bb40db8d2b09f6001a0dbc00d186622cc0068c3300e600ec6948d2f08461274244415985be00740068c33001e033c2788159000e)) (q (ReplayFast.packedGroup 6 0x1a443f88f90f1a11640f288b10a560cac3ed8cda8f1b01a4309806d0f1a09cc10e8233100e3ee48d1882c8f1b0bdc18d89110f1a1a1a22cc8f90bc601a43c4806d08b209cc17b83fe88b323e4034806f004221fc95b84ae819346f40378069106612bc22d80c9118622a421b8f54819320cc406806900de12bc22c80b70192440c29c480d906614ac06280b703fa22c43c4806f00da07944064833a37a20468d98ece901b388c72286191c9d1fce0d088f5033d1eae1e482c28f1b18ec31789048aa70f24050865f0595007e31d919f1169004e7b5806f00d601a400f801323421e342a981371d6e31548e485d90f56201c461811f1af636c42ba8db68f5746dc3f9478d8f561e34782889c8f1b1eac8d0878d0fce01ac0348eb7022220343f9cf050fe52036036801f06960cb483247aba3421e347b588a90f561f9e2be87e28f571e24036806b00d2375c419478d9ed61e243d58437101a1f9c40888410f1a076441b481180d601a42c580b08fcf1f9c40691bf022200847a591a31021210609683c70ade1aac1af483780da01ac419c82306fd1eae7b587ab101b01ac036837f079a074c1fd87888f5746fc035806901623bbc03580690f551ede2c187e28f131e2442a880d109a210406380b700da01a43db8277043a0cac11b8c19108d2036420806f00da01ac3c1837c8f131e24426806d00de18ac42088588f6f210465140af8cb202ba3c4cc7d271e2104037806d00d22034318878f04ea09dc423821d05ee0c6c3db88330a4220dc32a8788901b210463e806f00da27fa3c4c2ab011e1e248c188511b96203263ec84100da216603491b49083210442a885918fa22c242cc5cb070a1f8a420c833108221641c791030fc52106593884d18fe1f2c4204c7f80de01b431d919d108d31f6295883298e30ee48204645876e0f6c925864498db2b6431e8b6098d72b7488a898c98d30bb441041e38cb6078a631c02d003e253c63893d8869b04841a64b5796ae0a045254c59992a0b0a62bca570c7a28da574cae916d23c2c5b8400382fe000a623c19f02c605e2622c5450e89310e1dd83ac987f1b0c34a85991a260a2a61ec3131c9530ee2be8570986f3c042b7474388861372241c483232d1c5603384fb1f49056e0da8c57072e1d0c38a815a98671ab42a6c54f0a9a00c2203c0ef080e0caa613c6850cc649ec36b4c138db61cac2ef4bf38da20fa490892cd0db12fb632c921107d22e461468b298aa21b62593c6b727052c5e5a2847916dd2c56590908114392bf623c8c3c95e7299c4a281e115ad2bbe2b3813495cb01cc3f280370001285646f8f7b06f11ffe04487fe933f02e4066853a8e173b546b78ea71d9639a4385899e93ff3b6c9be8e8c919f1b6450a86da88230f6c0074383a2e20f841c18410889f197446791e5089d253e1c290e081031aac2a4854b25b60202492c6a90c4d2426050865f1e7515de1e4857712a225641e28815124d1eb699f91ca8aef0f141e48927077624ac19787ad0aee24244b789250ade151c4a4895f12b227fc4b6492587920f1449383bb1d7a24aa484c577079224241e28927077624ac1978925128e15f47038570924b0f244a789690c7a1eb44a4843f124a17f24a7c577129d27fe2a290030b5a45ec682896a93e702f406681f493e316fc36d4983829a16a41aa8509112915de1e4896d077615dc0168549084a4ecc4c14577879225b42bb898392be0f243d68949130612ec4ac85450c9a22ce3318c368aef15dc2b087ad121216fc36b85a30a16132a2bbc3c912da260c3d68909078a0eec49583c112b2249c19785771d7a15aa2bbc96d129214fc2a3895f16ce12ec34f90030b5a15dc4598df8930717942f389691a7e25aa3d6c9090a4a0f244c1896912de0f1449383bb12560cbc4ac87ad12d61aec4cec62f21a24584490c43724491eb649087ac93330fbc9b349218792260c49089688f5b24241e4898312d21eb43d886cf0a3e149c4a3863d0bfa10dc9ee84c30dae1b642eb85c30ad2034435386ab05e21304316498388c2253e3688caa929b358c35390b09297208c36c492587922482484c909079217544b249218bca25b2484c3c907822296452893284ff046413f470d8e1a32aa1a6c5e50abe45cc1a685fb0d7d1c8e04a8f930e45240e2d68d1292031e8c4f048f7802a4f1a478c1191259238e11b831b24de1a44386d1e528161c3246ece350bbd234e04282c091a30d5c16048cf919e1822459c5df038222ca467c8ef04821842464c0071db122de1158235006122ce6cb81f50bbd22be2a18cd6915b500408d811913e922960f28964912f3e1c9804893823231cc9a7488f865e4a02444cd9f270a37523b2c765065205c2443c6a9067a4a3a442c44121010b7616e82d91ce521965b08c9112dd215e49681e5127920ee57985a2904f053485748218d4a1aac3b4481d9f06259a40dc6a90c4e0dcc36c472b81e21caa40bc4c7283d1e9e01587a68f471e8c7b84003836a000a407c4f32399200e32f8da4837b172c0de48018cbe02ba252c6230949002607980088ff307047da47f5962a500a3f6c0bf27f11f9601a93cc8fc313fc86347858cb21e12052c19701491f4625686488f9f0fac9ad47a7802e47423d1d1ab25a11e8606e90888f33005c6344785878232823bfc3b71dd51dde2e39186827f) (q (ReplayFast.packedGroup 6 0x2b1c56789db23722622431c153073e11642f4887d10c6195c8f7887f113b27948a6899290ff319c969865723de277445889e090c7195c347cae110e646f43d18ada8bd321f422c839f02a622742f4845f0d1e2b3c4ed8cf71275117e18d855308be082c176c29927820bb436c468f8a861a3c2ac843702222374431832f197221fa46ec3c901424de40d284b1244517a644e829b0686222c5678a5f158a17a4461c1e10b9e16b4633917b1591222e32b91ef111622fe5348947116b1de456c488b8cae47bc45a892d02a2222c45cc5ad22f6319c53248b58a86195c8f78c67116a1d143bc85ad22f62b4a45ac93d128222c693485cc913b195c5638ae115a222744ef8cf7214e24fc08883c901420c6c0d282c71153053413d8fc4913b195c8f7881d927e054440e888a91071cfc4a18cf715d521fe4a38eff0d8a17ec2ab48638a86279448f87450b5a319c8bd89e088b3054c1cf8657145e28dc50f886312ee21f451691b908b2270a43ec1530a4a0e7a43ac65708b347bc49481e10b9e16b4633845890c702bc8db89c2903b16bc55d439fa3660e7a2aac2250aa90e7e1cf881d15662ab455a886313ae18ec45393df1309218e4318480903b0e7c0a9881d003a001c00983e122e20e1c641873526ce3d140e785148eab004c1f0875490e328bc31d8a34903b0e7c420881d10da27944538993235e2baa436c881090121669c48ac2903b0e7c420866d1b562b3489a89e28bd326244ed893b0d6a09f21cfc39f08932acc5568447956a18ec36086b9154d0e7e1cf8ac7159a36ac567439f9066150c426844915d2001c41685e5073e2bb412b844713260bfc1408dcb0c9e08742fd82250cc615744f2892502220e141b044478a86092444b8fb90bf6047c2ae439f8026001c2f2801d0c76095c969889706660e14124837913220f34140839f0c9e05443318447103911260a98833109a134c362887d15da29a4575917508924f742f4865f0db2264c1e6928505fe0a049ac839f0cce19a48f682a68bd32bb49ee85e9226a27922f4c5430bd1215632f80a1059121466d5884d95c2211e7828aba90831b145704833888a28ba416ca670c7629a2403c3f10a2917a636b91ef0b5a1d144a345b18b2e16b436b4445946a36ac51b4283802642620a9d1b302a60a0c2228a9689030efc1c144459536150c54e8a25154a1114337917b0b5a2a842f28745126a211c00988610d3e0cbc4ea8257088f253c2408626888b201c552428385062b1c4208aa8850721440a98283105a2ac44318ab5097617943298281130a319c32c87a3155d0e3e3318f7e850721440a98aad15c2150c56e84bb1e0e3c3c2d6917b15b61adc2f38fe10fed055600990690db1054e419815315362a5c2a18f6b071e44cc4ea41539066054c0aa8aa925ce3dac1c7855f023e276a0aac15302aa20b4223415582a62ac48e1868e82a721445568add158e12ec2a18adf10e221b47838f0f02a2054c0aa85ad22be24fc36b8adb0cc60a1c426864d050a0a0c56885e909ae16c426c8c27088a03647c44851946628bc5138a2b0976439a419c833154a2a8c54e863b0d7e211e35c8a988707004c1c1483390662aa45588aad088f12ec7bf86630dae16b477c8aa6887718ec25d8d8d212a3dfc21d8447050a0a0c3318667108e2144783859b0d3a16b4735839c90a3054c0aa8f88908f0c0c34348339066211c4288855105a2b3242ac833108e21442218855159e363456548559066211c428844310aa48bc5744855888645d441c8aea90a32b7456384bb0a863c1c787814d02a216b449f884d15a23f1c2ea84d90222074c046819e909b004c43986d709861b6c14382f5050222ec9dc853701ce2cac4c64847946628bc51a8a370c764a92419c847088620cc2218d7915c636345734847958e2b7456f928715b521068108ab6907345ac8a8402f805600ba41bc2250bfd20ce7aa8ac0905b110c3474811865e33f2406c5e10bf9201e54e8c67153d1f9e2218d788fc71aac98447db884e168a3dbcab525de2b823c6c0130b7e364460986fe8f13502455a46ff8b7e1b5a2c1c01325ed11668bd8a308737004c41c90ad051e1532143c6db0dae0f34331839b0d36193a119cea5034d08562df8a60819311442b440c7814a065c098813502060852062c03f0542081404886ff050d01b64508142802701b48cc8012816f0f34007406f8cae41aa036c387002501a61e18fae804305240a28b74803f0ef4441400584660012009c01f002601a422c401fa37a004e010801f002601bc00980c900da22a408f8385100d01b6010801f002601b445490d3118501be1c287e6804301a4010883310e901ae32e93e480d301ac034881080db0e3c3db4069802601bc3f1838f0fc622c4036806b0f1201a40f283ff05ee46ac13982330fb501be035801f0b0615f446188a90a824e1c4549133100d01ae78291ab233e22d46d588be803f01ac037806d018e1e343158663016e3c1400f8680816f3c1445f406b80de01ac03680c71ec218ac3c188c3105a02dc36a8380816f031405b806b00d237ec4068d0d03fa3932416c789018a02dc2d6880d1ba222c2406c7890db60f3446e40c7818e3d8422c89048f1b031c0108789235621d429590971161116678288b8818f031c064c38b0025031e06491bd00421e2406380b700d6) (ReplayFast.packedGroup 6 0x261e0318153825a253a031c15300c626161ed8c81076e1d5247cc32311f1250e2e188ed02e60d0491b4937928e36ac4a244098b9e4a543654063a366018a1d1c0e50151018e0a9806307462ab455a8c6725922aba1d1c3a32522102249ac14d065a3512009c013186d1ffe00987fe9253004c619454d80261532322c0130c89247e0098c128ee3004c3b8408180260202467c013119d22de00988b6889f004c22748878026221a3afc0130ebd183e009860e8e57004c395431580260c52335c0130cd5245e0098ff88b6b004c2da42db80260b6a27bc01309ed0ae600982b89223004c7c84829802620a2005c0130015008e00980228f93004c3e4490180264cb2477c01311dd23e60098ffa91c3004c70048cd80264d8a461c013273922fe00993d6861b004c18648bb80264902458c01326b9227600988cc859b004c166489380264c8228ac0130a29220e009932290ff004c98a45138026144a435c01325b50cfe009833e90c7004c876485180263102187c013061d2126009908e8f1b004c45d47898026420a38fc0130e3d1d960098f2c8ea7004c80040d180260342296c0130a5900c600980308abb004c78044098746018c0a984090ea61d94561855d12211d962ae8f0513ca1e24869455d8eae1a94978855c8ea7102403185f902a51026426806302a61d4c2048ac28ea7150480b8409154915761f49047003e49821d1d1b300c60e8c2ae8a628bf31ad4638455d8a4a21fa224d003159d10267828c6725922af21d1c409074611244a3889313c911268db891f22ae2762204c15300c60e8c1de930d0a4a17e4204884d08922794567811f0a861edc2ae45f9802616fc3bb88e0889346dc223cc6713c11026009917b25da170c84c43a380c6054c1dc86b520820e8c42684090f6e251c08d81d90aba061429f8543029a266c567440988121b0c2218695269e24d21d1c6b50146058a031c06314b61d4c0318ab3155a296c0a98449088e24dc55983a313ae24dc08c81d904020d2c0c283cd065a05343fd918d13090e8e559833503b21fec1d189848893018c22481530d5e1d5c54b8aa7077a2ac435f85f915511afe2a2921888931124031d1b300c51a3e2df90468bf316fc4249195262117a661a837a8b6f12ec7bf4063909a1a3c03185411e0a218a031c84d0d1e15042f485b702a6018c4268f0515da29a456c85f923de27922fcc3bd0ab204444288993044a48522f4c153109a17a43c685f90d1f2b0c6d58ac08bf317e4782881513c917e635a872f1e0a2bb45348947132607643fd45e98026054c1de878d0eae1a9472d92f1247e14521cfc1c902e2153c3b2434d8b7e266c98785a682a746cc48b81530bd21a3c32b886b216a0e7c44e834d128e36f44f2434d869a1ae44a185f8869b24e455f89d9065e0d322fccc670bf21e8c55e45f98d723d5448085f90d7d21ae0a985e90d1e14941cf889d117e195c4418c6710d6230c35c89431161230e52e89391206230a458cc67116216b43d185cf12820784532486b90d623e2441c6571002220c2f28c67130e244649c8cf713b12276488868f873e17a40a9865708be47bc347889d18ce24a42f2893b130f1ae44808943803a1afa49dc98723722762480c5410d721a7c197890092533c1455f45e98bd2245e55a8f05154d244649f91571575230e63388b090ff230c52c45e9909a21fc2ab86950d8617a2482c0130db60fc447048c3a042297243fc7b708863c1454c4153a366054a403d05f0b4d1d4e84b8aaa82a70e7c0a9884d0ea620e440391710b5a16fc43ec5cd15b121d632f8f40900f2bb4534880715b249ec55a8ad910ea264c5618f5510fa4aec36f487d85fe198c9428aeb0bf6372a43acac3156a1504869811110a2218e9a7894690a3390486b4807802616fc44086ff0db60bd4403483990a220ce36186b9158120763318e6a8ea721342db8447156516de426875315da16dc204478d909a1e34551902115811e3642687539b5617a65529021158514f600984c31c0111662c5878c873f46cc5178153146e20cc1cf83e11ee2319c518439f946e289c50f839f144a14945168875138633dc494845f237225da1cfca270ea220e43188a310cde095c9b94153a366054c1cf8657103a11645548a27155a26142928aab0a7a24dc9c48aa68a7b47bc8a689d688b311641cf853d158e2b3c6338753159114f60a9839f08b2207443e88630cda150c29e85e9122e453448f453d8a7a3f1a431c153073e207432b91ef10fe2b1c4c4886313b521fe0a9839f08b2195c40e887d23de21fc44e8ae090ff230c43f48f98f462b4a461c52518ce222c457cc4d0b99222e3a98ad290ff195c8f7913513bd21f64098a2f145625dc43e8929115e12044e1487d8cae47bc4e18863844a4ae240ec8a708b117a6626874488b3054c1cf865708b22aa45138aad156a17a44c2914d13ae47bc49b875d18ce2aba3aec15122f63dc42d683cd0eba16622f4c153073e11645138a5b08be24dc5548151156a46f461f9269155d11661cf815308b221f42f48863103a2b1c5678a5f158a230c49d481d8a86207443f8a69125a22e43a2487f90fe3f1c3c4888b13c921fe2a18c6710fe22c42d68d1325a6222c48f48b1a2f61b5c4c78ae30cc603ea43fc93d15a649a43a2481d903a2b42431c5e902a60e7c32b91ef10c6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ccc3a9ccd915d91cce31d81d91c4e0a044c9824926ae225a38ac06d06fd18b602f8937109913b61c5858d09da1766531853394ce36ac53444ed80be1114084838509c2225c1979355193d138649f935713bd111602f884109c21112272c547133513863628ac3128e07641fd83cd0db616b42df8c45159d10ee185831901a1104605d82f31f3d0aee806805f80be018c359875708750ad63ff86d8831b0f6c15d82b5082206346244405a17e15ac2a58232821b32b470f405f80be0e2402f8063087614cc09284ed080a151c0868f2322e1101603186b300be10ec299812b025a21d410684ed080a4efc1e19131024a1384369817b0b1a47f422884e50062084c8898407039605e42e284870bb21b6420a82e9064603422ecc8bb0daa034c2ec82b90c5917660038ef31d263bd46bb8e6f0e663ad2203c5d90db5101603186b300be10ec299812b025a21d4106906d09da049427083c30da60fcc0bd858d23fa114427285a922e23ca4067820f0a22084c36c8405080e35b2276c06300be10ec299812509c204ac1e186b310ea02147b984ed0a92157438a86d9082a489c17482510aa11c561f0805e89db0f0c35986d309da47f2275c6d905d21052270c3c30d661b4c0f884eb277e138497d81790b861b6a270c5bf09c20c82299c3c30d661b4c2998f1707861acc36985330a8e152c11984ed088d08ce11981a48a6713ac99b443b887614ca086d3bf25f6043436d470b8db6492436c45d986424bea236c3c30ea910ee02f8063087611b22e9c179277d11b61e186b3258910ee031805f07861acc369913d07c245c47df85c10b860c32040c9d9156e2a6455f8c731e1d017e02f80810875111e2c685708877018c359875700c61acc1de92c487630444218408180be0ef403186b30da60ce41f4921717da01ee61a91e280bf46cc031807b0102007444088732476017c3f483c9131d020603d8081109a20b41d8863b212e2b5a1d8d09718d9020604083b100f6018c21d81110d8a28dc7a589e4887742fc3628a6915862b6494b8ace8863435c8eb8552876301ec2c642bf88762792138c3c910a906b613a81ad04e109be13a83b104e106b607580788103018c03d812d01023c5a084c871146d01ee03186b3109a261c03d85c10212044415f81ad000e225c3af82570c5242ac26041ad80c6042415f81ad0256213436c826f01760ba4179807904e608748a0916d15d509be426898700c601ec08482bf035a16fc2e1812502f2050c2e0887f04de0dfc7638de911be10c41258a1e84df170c0318111057e17042df887f0256111c1b4824f0aba09ba223c5c300c60afc2e085bf10fe04940a1812b07020cec12187530c9209ca218c78d1c720fd475c8853029233b215fc01d11021f2c43341ad80f61b540848063035a001c12b875f0c4d06b6426807b0b8617042df83ef10fe034436a8063021204940958111130e1acc0d686ab0aca157426091f50a2a039c2188295057e08748c9836d0e150afe41a82bf27be29a477e8aec857f111c4f241ad8b8617041f780d101a61e342df887f0daa05e403181430d664ef4707826f06e60d9c49288831c723a346f48edb1f42106c0d682df26fa1c54768426f80c61acc35685e104de17fc1128f4b12ed09be36289e4821301ec0318987109a174c15f8109003a2642084c5d300f6170c2e080630212001c9b382570f1a034416b856b0ade1fac31487830be20e0461a846c8213174c03d8987109a018c15f81091652095c13782d78d4e0b5a137c56b0ade20343f5878282131b642e180630d66094c174826f0d4e1aac084426f80c615bc4068f19067609ba236c5271cce11b215fc5c30b7e17041e4877b1ebe1b6417982ef057d174e03d85c30b7e17044c3884d0daa270c03186b30ba6001c12b862b103613022e9c06307de1dec2e980270112005404287bb048632622e9c3ef0f1a38e42e98db9101a0dd40a28de8857f1acc1e493e513121a9c3558549209606840d285d9057e027410d8892938701ec36a85c30b7e17040318987109a1acc1b683ef06ce130431580070ef620342e9899191021fa44c7d3df0f75174e3c680d101ce174a41ad16d13252036359856f0d5a10dc406477b87923d7c43f443b844a264a03dc6db00c610ec03d81990bbe159c36886d70ef6141405a934d0a6d1dee031843b00f6192409583c9130e1b5c004877b04ee09e412782428ef7270c21dc07b07921b5c331843b0dae0fbc1f8807b0792261c03185050f1a0344076800b0a2a039c2e9856f2052265413c836d0f1a0344076800b0a2a039c2e9856f205209be4ca827280f7018c35986d30dae198c4c8807b04de10ee00e883510f64a143dd426f80c61acc369899100f6263c09281430256261c36b83ef123e159c2b189c308761aa419d83731106090c137850b20cd09be06880ed001209ba21dc37d04ae093c33d82430cc202f482191f880f7018c42686b304fa275403d877b106a2184409888110f63644434843b10f12756031898f024a1b5c1f7891f0ac6270c4ea90650d520cec4eb850b0a1e16d24ebc0d101da002c13b49d58a0a1d2a4e1c0630dae247c2b183ef0d660d9c356875f20ed264603186b30da6263c36b83ef1ebe14143c68ff701a1263e0e481c3277213ac07049898ad615bc2ec81a7034213b402a93b102f1) (ReplayFast.packedGroup 6 0x21dc50882b9870a0ae22c1c75309fa18d42c18385057217e22c1c4fd0c6a160c1ec8387237617e22c1c77910ee273a15ccf37047209241dc86b50672007412b837d0f32160c15c928a89fb1d4c34a84fd0d7e292c545935714160ccc1c28249136e28545ab81f903b2389a35fc4fd0d7e0e1412b833306f20f34365875d9e0a29e235fc4fd0d7e4d5c3bc89ce8a471dec96c825700ea01dc441837906fa0fbc82944fd870e1d741c38523149e095c00e92d90e6613f2291c641108e0e1c291477b890a19dc70147338666322439980fd06f9148e12b801d07c245c43e2936719061cd498f93190a22073c7a280d12766148c7ef475d84ae0f848b88c830e6a4c7c7a290731e6a16a23a9cf0512a51cce43593948d7f3c14520469589c218d42fccf05166d13f69ab8a1089c33c1459c44098cae47ba1edc1f1001d0efe08888dc870737ac67981491c75017e8d9805e862b0ce40e781cb0dce0e0210acdc90701080e9da801280c715148cd405f80c61acc02f8203042a0afe0b182a98efe0f6c1db9171062a1f12101c20315c2017c0028a37042a264c15486d115d60a049f790b88553080c1c18947042a264c51b8ae1000a018c0378aa5077e0afc575808f05020aa21c1c38300bd080e02f800500c61acc10183b707b608540af91710f8a3d4418ad3f30f250856453805e8407085402f8005062a0f848b888a7040616b41c184091ede262c44589dd0bc618c441b4409800a017c1f08f7118ce25021c1c0050f8a0f8403186b3078613f47e1431580be00141c1917108120c521c1c38300c61acc002805f1436085418a85250f76218489c8878877f19b402f43839026001402f8315a2e21f141c3831486c71acc7884215945e017c10a89df06c621dc49f436386c62634197800500c61acc1e186d30cae2b7454e82811f8a31ac0a683cd1ee22b6c35b87f70bce12c425d869f25062b1a1b1c00506c6018a10ac38300bd057e3ac816280bf017c0bd815f03f208541df8a6915b2076427089e5023217e44c9862d863a06222fcc1190402327449a834a8bb30e1471b43bf842a017c0af83bf14c2076c272d2750b9d0efe02f80050c5a213210ac05f02f6057c10a8ad914d2076400280630d662b0c2e78dbf0b5a2b3c8bd83bf06a9085602f800509ca085431688771395085602f817b04291396272805f02be00142ec8a6103b622e42e745d9800a1394316805e89cb017c0bd815f03f2298c270c1d9070a139210ac4e1145d057e031805f000a1acc426821502be48042ec82bf05ae27922ecc62d12f6272c11282d782320d3a0afc21500be018c0af8a6913ca28dc0ec811905ae061210ac84d00c6017c00280af0bb217e410a868f15d62a9456183b90d7e2b3a10ac0af02f61acc1dc85cb0c5a1a5410a90468d2b0fa4823921712861b62316c1d907f60f347828c671ee22af22ecc84d02be018c02f817b000a1acc2ec8547133616fc8bd83be8bb328dc4c98005159e2bac89c852515490efe1cf86da82bf017c42680051e0a319c5148abd0eba19bc37f8ab680bf017c1df815f125a425c49e44e58b1a38da0afc063000a057c3ac84e514d2425c56c44e59e0a24ea0afca63212e2b4202fc3bf0d2a001402f83bd0b76485c976815f0891017e426800500c61acc051805e88930a0c482405f80be112449d8ac2889311248a68f0513c911267828992877f261c34a405f946e3c145144005800a0e2402f4383877e21cc1c144098b7e21a216bc14d02a21394567405f80be04264198aec80bf2134002862d00be36ac4f28119069e229c15f405f80be21b4002405f800a213431d86c10d2617fc10e9394800b04247b085d902123d8416b810900be0014224878300be001420481090ef6112620481f9193e215c7274005800a18b42248aed10ee278a224c2d70c5a112442640058ea6018c02f82d707721acc369884d0d2a001431d86c10d261ae45f98abe800b07641fd87fb079a264c3be8005029a04440c246958e66251a16bc2d7143e017c34a89cb11e23d2a34ac1092186176416bc1091ec20b5a30fc55d0ad50b5e02f810900c60b5c30f8a3715da2b644a391f105fe264c12489e5065e0d2c08890bf10b22b3a30fc6950212017c16b8733106618ec36086b91572078436583cd0c3e1a02399cf0512711a56084805f08120b5e02f806305ae1a5443d8a35128a2b043998acc8d2b018c16b805f0fd224dc2e58695146e22045618733159d1a5631d86c10d2a1a5c35c828b145205443f5c745252a0e723f4c06305ae017c5178873127e2aec56387338a8a1d14299c5ad088b247c36b4409881224fa16bc547217e266c2df8ee085770544896410980be018c0848a63125a14cc2bf8f3114c104260318109088a1ccc2bf805f05760b5c3bc81d907f60f343fd86d91316198c1dd8ad524264aca15dc0630e6615fc02f82ba8e6718b422281090e661dec3c1cad715da1b2c43b86c5079a278c94e80068ef736ac45a47338ea618b422281090893018c3598dab158607643fd83fb13260f343978aa515d61b6c2d685bf089113b615c86ac888b017c49f884d00c615fc204c77915a104262768f6b02110b5e579840915ad0aee49e8857255904262ec810900be213449b88391169042627682bb0c5a21342998063109a1acc22280070212266416b876915d2)) (q (ReplayFast.packedGroup 6 0x2ac2968385066608ec1b0905d0f021b4478f8059026603f41bd83f107de007428a846a81570e7c1c2800504761e04368833306c2417478f8059026603f41bd83f1123e0fbc21b8249097e3cdc14b8111003a120412686bd0b12055420986390156355c2af89a70c6a26a20aac005073e08ec1c2833320ba1e0436883611e3e016409980fd06f60934324801d112e41e40aa4923a3fe16a248fc01d0f72227445c49058b7e1bfc2a690930b4522d661a8fbc90771a9c2df883b0dfd21ce43988b48e670f2439644118db61b6459482e904a6104400b87331faa222a191c01d070e0f848b8832316520c94480c789082d0c8e23683870176032c0fb832291a3234444b439f849a1b0c35c86b7073d23c647880d08fdf1fbc35c86b70c822af247fc247003a112643b844891434ddc31cc0f30655181e77f863888a7114c901424d800a17ac30383850476093234bc21d0d25181e00292310cc6095c69f801d0bd61ac434b821d045e23fc3038423110e0b344508fbd07d21a4a47fc0050bd648c430486d10cf234fc34b90a32422087400292310cc634fc3494697800a48c433c8257233a34fc00e88cd0bd61ac48e592090da2108c24f87551f2e09cc17b832b017201b41c083cd07d20c361fc86c31e0a1a5c53e8a21222a25f20f9c30d03e60f0420a46939dfe1cfc36186930d72193c4e2828112e123c62e0844491bb2ca443d88db819601b2211c5eb233a108c91448b9803a22de0aa869090e71cfc439863513d212ec50248b58e7e194c8de8972912f09e41b6827291171834354887b8702094c594426f86de0ddc137487787de4baa3fbc4550fed1d4e22d857d0ea521c61c2823b21660b144388567129918e631c863524a118e64f18639142d0b1611d82c48ea7007443488770ad1078e32d81e327b604943a948798afa451c43488778a92152c4364069870e0c5c034487393d61cfc25d8a0690e311ac36893d890db08f4117803090d318343538568858b007430682c510cf17b42f782b890c302ec067853890b317ac00e920908ce1154915882c8fef17ac233882c8ea74d14358801d0c121a9c3a9446ba3ce00741c2833304763c7c30583610bda0ae4235479983b2258a31fd27f208d18c684682c68bf30074308860b08ce23ba2f8c461219a358a28bd3810e5603da0acc5290a2e0342002c00502b214ac31f43fda422063c3cc439f961a46dc4fe41019eba04020acc159165e17c40ac863107f905661cf80050be205640a9815f0fee46f42fc47f78c621d644308f05148645344d74159a37a1fdc2f88631000a056431f909714e629ec2a08521202e29b231fc5f100be18fc31c85f8873f0e7c8de87f78be217e21cfc6310be20e7c1fecf0516610e7e31885f107fa1fdc3bc86b30c6205642f8893103b629ec43b89d1070a09243d985cf0b5a16bc36d8a85073e0d523fbcf0512a90ff631881590be21af40fc88590b121fdc430838510ce258c1fe486783c238da430cf0513f92166539893122ae29ea3fbc6311e0a2c3467b89548bb3113444943fd83f2176449143df8b9e4a541fe43dd876e0f6496f4159800a007442c815907ba0f7c1c38861215207cc3fb4861803a1b4485c85050c55029e00b80a682b32164002801d070e0c940ac84170a0a03c429581ed01a20bcc97f485987c200141c3832522aa105c1e180f103ee07148b8450986aa142442a44d189a24f1242bc3d3014e4efa0acc1590d2121562a38300908f20341be484187be20e61ee86be906f0fc41f786be906b1acc2a386ac90670544783482d8d66157448046bf8a361afa40dc3ef01a1204e3688690901b0ccc1b7814301fa0d7a15cc12f05711d7e353875f0ad517a619c88db0bd21b9a315c53101a1143631586270a1a4dc23fbc51d01a11fa69b7856a8f773c6413947538ee215ba399c05b24bd17c60028257003a19bc8bd8f7107e20fbc313862b0be2143424386bf8a5e034234ac5470d7d130628084c089c30744068400589c2001431d8cd889c30014318863b09c23c1459e4511a2e214443e2432387c245c43e284170646144417480d089c3001431d863f1066001431d84e125b2095c002863b0d2a007478287330c76076c12b8a7f10ee2804199838510460de2399c3870ea61ccc522935714011e0e355888308ba23fa34ac0050d2a18ec78289568d2b007423680050c761a547828a7e8d2b001431d909709c33c1459942758a4609d2002c00509c10ae60938030800b18d42fc82b9003a130c4cc800507c245c42e180d109fb07cc191c3870646105a002c641000a0ae44cc869504ae1e0c3cc8f0512a629e45928a4103b23db41fd8119079a27ec1c284fc8f330ce41f490470702170c61a8143076a00ac8c84783933200743c1475d83060bd42518e028d2b1a542708641057200743ae84c3133200143c687990f7615f47828b0a8f77177c2e1852c8f331b0c35c91b713f51e0e2df86db07e214b215cc2b9165d1df619c83bd27d51d761e38333003a318c1c2825720c9160e33c867701a10ae62c182b9078600743aa46bf8d6647841064583a12e1d7227ec25706fe0de498c801d25b2220c0a18075019602e40c18275116e0caa157c077055d0ae627e858316b218d45aa82b90d7d1d4e1ec838723751afe505887712c1160e2c1896709fa1afc8de8b628d7f) (ReplayFast.packedGroup 6 0x263e0ec8f6c9237079448d495788ea004c9e98f5d12ad26362a38835131641d4180498b8fe220d485d8f5d105126268598127025e4f649cf83330d6a114415c824f20c91146368845116823fa4277498787e20dea4bfc1511c3522d690b83e9116925f683282531db216246c88904900f27c412385bf0dfe0fbc84988069237076448d493b83ca07644b248a5927622924bdc93b126525de5758aa509762b3a4b9ca93259e26024b8c08f054d259e44a832091432c645a6935112d1222644488a118c1258e99a881290cf4d3443349618476395c354836092af1ad4414836092ab14c487c4953825e230a433c4750add21665288281137510be31e885910cd083e217820f254d25368a9854d0b4925162f1861c86bb2c7c1ae8a3a92835074161493f927e250458c4943927e4abc4378b6c928310f42208afe927f10fc2208af0927b1f7c14088309277076c0ec8a8c9273157422a49379d523aec14f8d708c97192c5744935a28230645b64931a39e1562392c9c1160e2c84392896e91230c44448492d96c22c4c57c8b5b0fce2d72492c96b123f2c749a88b4e91e333b471c81491bd1238e4b78b2126a22d4a46ec505221d21e643c8cec911322240a58d8091a3390c6298cfa8a0f34e42838d50919b133494d905691434e1463d439991760e6228bcc3506fd106628b8418912321c420b45878b0e313a445c88b0c2e1864769488b9d0a18547474879a3b6379228bd1430a2d21ce016801b026521c605d80cb03ed211e199884690d73bc4774864b1d61219e4a88f3116250d7e59a81db12b10d7614089aa83ff0d741af805703fd216622085fd0d32155a425c45b10f120b615e86e308c2196c7308f3b00a6004ca0d8fe88d1f091c34785bf0dfe201c28584cb069a00b40b8470d8a8e1c3421285a8904f0ce440b888288cf42fc23390ba84eb095c13a47f784ae1fbe8bd866f0a191f3e1e3914e8f4f10dc26e479182ce10ca3b5c659011202143c882c6861f339c18793ed01a10e9e9e083a70db11d9e07c82068ea7344c4138c9c8e1f118485d470d8a8e4cbc1aa46dd843a044415e46c583b625fa35ecf33208d1a5e095812511dd040608081328d27192424a8cec8d1708ec2094677811e0a046b2463588c24f6a318c4791d610f9e85886e310ce0af218ac3e706290e6e8a9839a8c1f0f1c631423f847e2332303c02d0f4d114e2f68452874f0e9c63446038a924b8a2dac5630b6917c619e860e8b57032c3e743a980760ea206fc0df10950b7e16f88908a1309c4983937886170b2c164830b053113de42a84cb019a04ec28444718852016423844818b163b6223ac6ab0a961524435836088ab11548a3446b80fa1daa233c4570b190fb61f689c70db5115622e844d057215746634415800a1b12208c1f1266e03fc9df44078cf2189a1f2c65b0be10e7e2d6900287334d9420a434788b649ba1a0c6590d210c8e0e781cd0db505b60b683230b4e1aac4e3432382da16a218ccc5904e508ae00c822b26fd0c3605c83e503d20b9400781cb0d161b720b4c34107da05a41da416b8a9e171c0b585aa858b19543588f10807f00fc3b3429782a2498a137c4850b91096635383008157023c05541e388c2078a126c65911c5086631882c2832b1b448e541558cbe41aa08dc01d0c5502ae08d800081031ac48084077a02a4cda035c70f00f10016055800500d6116c9bb801d000a02ac0358077045e08f40aa845b058a02040ca83e9079a1d4c191855d043a15bc0888dc1061a1a4c361867f0d7228020cac01d000a02ac0358077045e08f40aa87530102116c0ca86a911de3ef407e814121762ca491c86da832b0014055801d00ee08bc11e855d0d621ab419c86d90cc60014055806b00ee116c162869682ab17ac96c882c80ef0014055806b08b60b143a98081003a104c904860d10d20c8c35385e10ade04440aa83ef07e20fa40ca807700ea034416d839901fe14246e08872832b228444b4155a412222c7eb86da81c3032c91c408188b6007443b84f724de20dc35f8fbd039e1b6a035c0ab000a1ac400e80810cba34fc11b91010c2217e435386a908c203840aa8247082220ec0358d7302ea0fbc1378219021e23442b3831911e105560028081046e197412c40e1846e197445c875906361c32040c0810156001414b821d049a21c430340818156001414b822f003a08f42ae88710d621af42f5825724624d1c0aa87f7240a3d5c8ce86790cee00b480780130b1a3cd40dd878d01021b5420390c101c1020600285eb01561af414b822f003a08f42ae87f71eae163412b86db0b7e16b40098111233a11d4902824d10e20d1c1cf8641010206544ed439f9402281c0cac54503290d1e00e800501560a5c117823d0aba1fdc009811124ba0cb41a34399803a159c09282da852f00140558859049a0a5c3f786c2852f0014055824d10b21ac435e801d0b1a21a423384551106096430186ad11ba15741f48f7b2671096600280ab10b21af42c6886908aa119c191801d23ce224c36186b90d6e29ec4aa87791661093600280ab10e21af400e8655119a4d0447f934523ce00c42ae858d0646224c32a887723ce0a4c2b580ff229e0e641e541558bd600749a28609245209643fb40ab800a00741cf8385066608ec3c0836120ba1b4478f8059026603f41bd83ef07e2))) (q (q (ReplayFast.packedGroup 6 0x7ee4b0833300ca105433686b50a42017c18383f7052e021446387b1120e07ec57e43f78a4a0192058c24901610dde2a18596860310bc02f40b1866619b403284150d6a02c410e822d047608e41808377102e201c2fa8589197e24a21bbc8a111c610d486a8924860302c411d822d06661ad44c680b1070a0ccc032866d082a08ec180837708aa049c832835b03f215941b083f1101a0fdc00e8513000d0fde12f88f086ef115c981800706ed0c0620a80b10476087419980650d6a147c4e5805f000e0c1c180893507ed115636486d110cd0fde4b78a5716a62c5c4bf430194a225a45b28b4d1676054423c8e1a81630e1419985650cda019420a86b521664f6408886d10162115425f829107ee0c0440381010a7e162402885590c72355c4d543f790e6044479586ad0bc2238c31c84cf03f2162449883f7263a29d2267c8a1086a17f421b934d08e3091c28a43f7926229d44a889ab05fe0fda22ac415070a42cc08880650cda26243f8898e81630e1485983330aca019434583e70b162ca41f88fe508aa19b40fc80650d1619240584455870a0ccc2b2806516520fc4240801d0a290dde0fc805f0b1a0ddc4bd8eec886b22844ee862f123d0f7e76886931d950dde2c68e4e86cb0bdc824412f963a2c6460c8b2080cb01940978335070a0f1c45a8f36825f09240974171816a01e2097d2a900ca0f1c1c284150d6a0ccc3c0894f02a64f64238812902460874116812f02e226bc107825f136d05c603283c727b208741b2841502a6253c1c28333142a1ad43c0847104b2163c756817101550d9603283c7070a1ad436983330f02054c9ec8661135e097c4fd406580ca0d1e19a8385219e1eca180c30120ea1ab2195c47912890ae622d8868852f0ccc859822d047608e44ab425b9e3209e212cc93f0f6d05c64a1805e825f04bc43787a518322dc458386fd164104be5b48b6b16ca02ac92a40af95fe2da45288969169a02ac0a8888c815721645b44065a55202ac35a8065066602bc439866d0d1e07e41c28589025e1d442658171135e040400b804b06c20ddc05841718476096472b412f80ca1a3c35a8333015602bc2c4866d082a044412493d503f20e1450a83df0476274449d8e2d1aa2387c15089da815f13dc5a08854815719b4032868f03f20ccc1248385082a1ad4859822d047608e487f898d135e096c7b58589015632fc762892907e210cc7ae817080cb0e147b580af022209241c283330aca105435a829700ca12fc4398f2b0d5a17d411d87810da204bc93787b926ea0b3428d80fd130e0342097c9fd11c5019620a8249052e02bc9ea81110cda0e141998a1500ca07e435a8127025e4194127820f057215745a08429086a17b4195836106ee20dc2c683470162260412f82631aad0d861bd83519faa1b6a1a3c93b0b1a38fc7248d5113d213543bc8af8865725cc49d89e913c606240478b07160628e437a8b04852f24343d888310fbe226c41f88d8815f0e1419985650cda01940fc86b5216608ec4d7825f18aa0ddc36c86db165219cc7a14065870a3dac0328297070a1ad419989af049e02bc43989a8815f1ad41998385052e26bc1248065082a19b4859821d21fe097c4fd857e80cb0a5c1c2832b00ca02bc295805f068e0ccc2b282470f3e4f5420a866d0a6203440fa81810f621f7c44d88fd087e11521a3c29700ca14ac02f83850d6a0ccc85989af048e08b411c8957060e097c012801d11ee277c0a1887880cb0e149f08297070a0cac20a866d0d6a198403286d3022204bc1a8898f135e091c1278fe51272254c00385dd0c9223c2032c297070a105433683332166091c11682392662255c0458064852f0e1411d8347052e2584937852b26e90a5e20a92a9068e0e141b0811113fa2c1c52b8b2116e22d4c14b896e86c308ec1b08c8d06c90d1e11d92a9070a105433687e70e4a258432a8e5724de4d041a391e71e32123409384cf0bf2275c4778881121a241c463899108f221aa3f3c3c50e591c9611d92a9070a10543368781066642cc12386d1024e28542679065049e1c944a98065816a07d403247258ace3c7a1efc66d082a27541c290cf0e4a27ac2b287e705fe27fc496893b07bd27fe1238d910a5925ee1af897b08f21e624c7c7b1106221744c788d88aff02ac39288a118322492195c57f1e49019605a80c1065601924fec93116222c7c5789287163921be300886f0bc62db24fdc52b0e12017c234848d189d27ae2c5800700be11a449f8ee493d324ec4ac89651b7e257a4f1c9b113c326d46df89b888ab07640478d4b0ace3542101c55d08aa080a4efc5dd0ae127564ea8a948e4b25bc0ec872493bb25ac3178968815726044998a6f015629d24b9c9731529276e2ea89b892e72a3c4b98a9093b33c347bd86d880cb030406187b110ba1f7c48689130cf601924e8c9d113011f9e4d189bd13561f9c4dd49d79eb23d6c36c49d5951e2a4453787e714e927464998a6f12f645fa4e7c45d2175272e0ba81c903961b6a0b0c5c702c127167fe8f3a89030e1411d83e70d16120223ac4750ad5114635a812f024e11424e1c247113926de38484ae935f41947ae9328935317d468a45178a2e0eba4d3c029269a14842374991801209e24a9c127025e1ad4018842912a515961f7825306f1114636884510bea00c435685652699) (ReplayFast.packedGroup 6 0x21a41e480091432211c54888771f72087443983cd0db21b6c33985ad0252171c10b48739f7208741fc903105ee09ec3d5486f92d600249ab8a1890d3002450c886916ca4c147dc486990de21a4483844890df26f44238a9116de21ae17f90f3079a1b64331868490d326f40048a19108e2a445ae8fb9043a21a49368b6e90d3002450c8e5716da17840974867879a27c242cc1d302f11ade35b86590d6635cc52980091432028c9ab896a8d6f14ac29286b690af04644b548498b5e173c0e992e085db16b410bcb4f20062cfa105cc9510ee085c288917105da27641c081cf04164e4c424878490ab33043274847920e09ba41fc00914311bde20f84d507aa1bdc04944e18a061382087c6a70d52043a416c5671d290fde22d83f68f5719643d5457f8afe284a00cc019279520a601888831ce118e631c897490370f0c0404109a366042240bc3bb242120368d98415158509062618247133203420b8c01502e108c612082310061019e033808309e63e9a403c1a7034603fc9d740b180b602c214ac163052917e62fc89e08a1345d48a08437043a14223f3c44321011ede88c82a48f6715f4056405380a623d462586d2806f00dc84447a58386071436d44c18982313a3cccf471dbd15b62ae856c8f033d2c51b4329867a0ca23a6c4ad0ad10c2e1f0830b22e10c1e1c3869284df0e1c13783870d260c1a318ce8509f23a2a247c0c30052123c00e8089120e231c44086310e7b24f4486472588b60d1c30447158d4e33242ae470f84f64952375cb6903f6457a364c65d0d623d02224c24708910e8e37583a321fe09e235bcae7167e2c7493e8b02825f0cbc097457b8b5e15ea34bc65523ce119422980308847316c12b84228d2721dc19283e1120245c2183c46d08220c1a347c243132a477a345c14d0cd70eec90b4649963a04844b546399356048448e413f837604fa315c1191239189658981db12a1183e0368f5d0285180e0dd86028bff3dbc4b645f99372076c48e45e98a2217248b845d98256273a2e9c22527c516d635386ab26510cae319832a88c703244498463025615c22bfca1d0c5e28622b2c849058d156679a902f09dd13f657a8af9129228e49c48af684df09bc36782978f8a0f84288824709fa270c14b80d08aa3015c121454f87d217a2291c089010a0b1a119c3f102b1027604e8232846b0054014846f269901d604488d280bb027411a807508ba04ac02e45178bb2230a27bc2610c4d133e2a385c526a50cde07e92a282f33d2c39e911c814f0cdc0538178897f0a340684481811e12ec6ba441187c210448b84475870e106214bc3e122e210441c38253052e1c52208c38704ae4f3c39a43a78bee104210bc217074d080e19e8202861f17cc18740c98a92032222ac0870c55114609285b483e702d40f9420d8012083221ac3f30f31031e02880c6836f05ec0db44338676221a217c08d09b1104621f805e88130ef490843f7868e18321f3cf470ffd0f1e83b86d687730ce49f4438584e60dc413c437f8d721adc45e437d8506411a1b0c24d07950d6e0b7870c86a3150499e43478d4e1a5c2b74233802e04ac11940a7814e0c0219bc1f10786215a198c339076e0f643c9818f0a2d0c3e19d874c86174c647ea837e860f0f843e288910aa10c060f884110ba50a5e1c386a907c21594594426f87c219aa12fc1cb01a1085610a918c813302646f8424991de24a211dca390976292211cc0cb07e22ca2093c66f024d08b61f8881a841f14541f786da84070fc40a0838083ff0d441c041fb95fe2d3425d8b6882a729bc54984bb151104be14091151bde193a094c659061d049e36b86d90c4a074413741238a864c6a057c70f105901964d8808f15e90026032800907720cd41c280ae82032c4c2218af880134aa400440af84ae0df4364801381fa4192004c3850666019412b837d06f207342b280090d6a050c0368c35004a153c21985a50daa144c2864009882a04041c280650cda004c124833304ae0df483293a5004a183c0a088a103fe1b443d188e306021dec29185c90306002436b401380ca105408083850d6a0924199825720ca054c9d293290056009400b81270bc2004c8598475086e08742c684570c0202ba080c10100ca0ccc1c2825706fa1ad49948c350d4e266a080c10100ca0ccc1c2825706f20df40e693a5082a1ad49949065108e3f94012860f2166087445086d104ae419401285e106fa0de40e685650f46238c2ff863d0a5a017a080c06506660e1412b837906fa07349d286b5265241947f285f3004a005c101825706f20df40e685650a2902c602a830a80cb4aa41a380650162102408083c7082a253c3c093d90222087409786b50162253c091833302520f1c9ec822d0f020e144d7825f0aca0194204810112fa083c00e8007105224142c484ae825f24c4097410182a602c61c280b10202433c198833705d904060fd83850666159403280b10d6a08e411d86570202005c02c805106c213bc1f88529122108ee1c280b103f608e411d80650cae1ee423283330266120401280fd11720dec1f8889c84730ccc032806f024e0d6c83283e7049e11420fdc3850666019405886b521662584116823903f6195c40b898b0bea269c49441fb870a42cc11c80b112c20ccc03286570d6a272c0fd852120723fa479d8b4109dd)) (q (ReplayFast.packedGroup 6 0x82c0b6409b8136454c83086968137195c04d8233045e325c11e82490b761532124c453046608f432b9109067e1a5c0b785a9076a13140e8891726960562119c2330d62395c93784650d4e1aa42f79109049205bc491420b8cae082a119c657059e1ddc0ac820b802a1fc44d3416d8cae171c1678158813708cc32b83bb0da6453c400876b02da411c105831b0d4a0eec3b58657058e310c04d871f0d2108ce82383bb0cae168426286d307761a944e3918d076614a4431420b851a05620fbc7e30765073688a8def01f506c690284610dc60d1a0d6d185100d066602880ff032204c20cbc87704661b620bec95908f2251a0adc3c901420e6c1384137941e15fa099d1b31626001436086b91611043e18f865907820f84288917110ee4e4c0e2820b0ac9041e17f80050d0d04162df86ff05ea1b6a081d01d0fc903de00687de81bf02fc0e5810f0061031605d82e92825024e3ba80df0e7101660828c3880af04d409980571e6d004e172902680173a2402c8d5d020e32dc0098e2109ce177400581f71fa607047458dd90126124425084a71d0a18c474185750399024e0838cb70026388427385dd001607dc0e181f910e201646ae8be92542267c269865701ee41648be8e7d01261dbc04a829f1ca643ec73940938026388427385dd001607dc5f481f9020e32dc0e08dd9028e368c336899f2542195c82c8e7d026a159c74184350df5002e0bd80131c42177402c8d5d020e32dc01a80d517d2002c0c581991c16317c7418d4d018a124425087e51d1a09dc74286ed0dde10743a786f921ca024c74784d311b9031602c8d5d020e32dc01a80d509ce3c8429d8e8b09fe0312005c0131c4217740838cb717d2368c0a38dd90ff20f0c00584a70a223f9c8208dc48017004c7108107196e368c0a38dd903821fe402c8d5d1d06040c24884a10fca3a3413b8e850dda007400588f9083a1d3c44584f108f9041e0098e211e323a2425687d1020717747b584470b1d029609a8131020615a202cc0131c4202940cb8da300b232dc74481471bb20c2c3fc40a58026388427380a503ee177474440a580b232dc030940b1d06004c71081a9037e07140e181c11c163a2c7408dd900fe051c6d1903b014a39f426984e301ba0b4c743841f09ea1c0c1ea4059a30a12b4744404581fa20b2009c013196e01146ec81451d121f446d14045986a004c65b84e700b23a240228017095a01e2022c4ad1faa3a2c6d184e7020e3a0c0228e0b02fa461403c8d5d0036035c37b8e871faa2fa40a180cd0b6a228a083c4ab009e06b413492fe80b3004c65b8f1901fa004c65b804b09ce00249d78079206a4c7c3a6401380b201c40e9814b1b46004c33840c58dee3a1a02cc07103a63a242208e8b0296368c33880fd01b62fa435586a9020e357401a837506720cec1998e81105a3a0c09b80c51d0a18c446d85531d1606c406d817f029a3a0401a8e8b00c2016419a8e7305ba056a19ac07d05224f0414d8e8f01220b847d440c581fa2fa40a18c35017e382c0bf86f71d0e10ac9d587710c4e394c9e080c51ce504de07e882d1d0600d4038849122ba3cd48168c351d0e06ec705817b0ded01667058e81039a3a0c02c8567026e0d4c19a8e53018a208473941cd883a210c23d410780e2074c74484410296368c33880db00c2041c0e38e0b00fe073474080cb00a2021474581b101fa0ce419d8333110604c409b841b02f625342b386491ce60b741cb815b147a164c743842b1d0a18c48ae86e082b70e5c03f874702b519267618290820f19c40838142888338842208cb68aa730d470544e781da03cc13b44418ce2052c7eb8da2886b1bc483f8e8c885b2ee436943d39e1a258a1cdc8a9034906e604080091a7e093411b88030e5a46cc0408635026a4f6c2c5839b0372371a1cdc437000a04a42bb839b0c6e2c5215ac863056906e60dc88ad164e10b21cdc3bb0aee279455a8dbd146d02061e4808086cb07841ff83651af904a61cd83d30cba1ac40948d7314a50f4e1a183b1163a2d941e9800914321924822844109ce147c57343d3801228641d88343108e2a444b58b5d03c22c741cd812914a61b2c38c83cd029a463a1d8c12914a60e6c1dd906b0e5a2db44338b648737211c54889bd07360bfc5b7800914320d0c4b583b107a6149421a862c87a726f40048a19108e2a441d8834312d62c0c04781d903110ec61a188568737211c548834312d607641ff4343908e0d0c5ae909715210d0e41f834307362d3c0948a53077a2cfc2a2927687370f34094801f14a50d0e4238a910252294c1de8343169e059c1d88b6f21e626f41fd81d307a616fc1cd43b186862d3c0948a53077a211c54886b7229e26f45b2822507f6074c3df91b086870ec42a98b65068621a442c86b3163a139c9fd91c090d304a45298b6d10cf17945f948598252460c5294553908e2a440948a53077a1ac48a78b6f21e647144de43b1908e2a441d88b6f21e626f41fd83f903a60bdc86b922d0aa50ec61a1812914a60ef435b914f258e01bc5b28b1d260a4ff41a7412990de21a40048a19065e211c54881291f720d2c10e83b08253211c54888690792002450c812905db21641fd412996da2c0c1e6812910ce0bb436d41298252211c5488b6f16ba085e1e686db0db216b433185d107ea1a12094cb6d1606) (q (ReplayFast.packedGroup 6 0xb6a092d3910695044e2e2850b064102de2c081130afa2d2c09281db12be079454483c303a60024504812b04e2292418b80b702f104ae2c08009141226d40958fb902c62922095c58114120874112812b169904962c081130afa04920c6d35512bd04962ea8b4a8227063445381130baa16040c68113047600242be8a0d151a0fec16e81bb024a1cdc794877d0e9637da0ddc3c9079a16042be8b350a8a00245068a4d1e96044436d85ad257e491a0c6c113047616042be818d03762d844dc87fb151906ee2e785af168a26c43fd8a80831b16042be800902260c2c359818d059e04647b682a904fd06361f985810afa0024089830b037607a42f441138b0200242be8113141a280c2d785cd1419044e0e9857d0b02044c0ed81e5061215dc134818d17f62a020c6c6b306c621d4138830d031a291a186c32f0696044442481a71afe10bc57a418d9df63f340a681a3031a082a184c11303ca074c2c0857d037609a65fd835e8377058c2c081bb043a3ee4511883104dd06ee2c0812b037609a43ca826e84d326048a68a22837723f41378a8e8257116c308860d0da244c41a341138b0215f435988eb022626e409581630612087411281ba825722944b281191e960aa452641138b0215f411d81d30226049413888a4824b2cd42a286b304d2158c092812b0cd604444758c3506960cb427683e910f509c618b91a484d30eec86b81a115f2053493341138b0215f459a854511d223940e98a4d065e0c241348af906960444089811912ca04742bb8271034208147484271865e0d2c088829b079205e412a814d1f8a3c1c2ce82d91f9109a62be85810d66115c43a88a5077e0d2a11dc5810afa08ec0af8759061a09a4138831286133ee452642718b0215f411d830d04d2057c3ac81e504e2231c52389b101ee0cbc59d81cd168509c618485811df61484138815284d3002450681e504d2274a186c23b061216042be8009061608ec18485810afa057c3ac830d062723ac52689b901ee45345ad430d8b02173c2d685af22e2425c54043098eb21604004815f11b228244da8a4901ee0cbc174d2b1169908ee2c0857d04760ba45a58475212e2a22174c5810afa08ec174800906120c2e5068dbf14050c262c0857d04760b74174c1d3114a450c420939285bb0b3c08c8f6d030a1a2c13f42cf92ca36fc4ac427f948e36fc526423b8b0215f4004823b114a0b7417483cb0b9e01bc27e82cf061216bc5408a03148e09fc4ac43099412257c08c917e85d316042be80090476229427282dd941a2a344b289b905070464316423b8d660aa42c0857d02360b3c16e83b104762d0c5af8b510b5e0a0a16ed17b1ee20b8c41c423b8b02230411d42cf8bf226c2141c5ff16bd08ee2f3864f0c9a0a04290823a84e315f4134c363061a17a20ddc3f716b5067608c8964823702fc2f440f78caa1c92030c09b0d7900d6399824c800714ac01a80030a4a195403085bf0b4500d632a8cdf0069024e30886090bda21b2030c547084d00d629287d2800746cc47f81bb01ee195429290eb0006392c08d8d0b006a14c420a824d015209c201ac14904d1000e08d84150caa1ac4001803523061ccc8a783d319a61cf422440358236000c07b8ca50a4a105432a86b1059e07640a98f410505000e29284150376002408d800301ee00d4088814b270a222472882691b920b3c7048119283100d629281bb0012046c295800301ee01847288d9f012605ec8a78269033a064c2ef813d1aa6382437288d101aa00d437b409381ee01846cf8415001214ac00185250612177c5778c5b0626390c2468aa5092a391a030c525082a06ec298814904d20b3c0ec81530caa1ac48a7917d080241441e082cf00c2020c33e80a907a60b744d18b0515ee28e41408937097a024c74e42dd80c2020c16e8b51137e12cc0478937012635a216ec23b097619dc4da42cf92da257c25d894885071054298852501521954875827184661122134c4150006195435891830e66453c1e986db08920dbc39e8dde8377046c32a852521d61054004852b000603dc3588ced1c723b54478814b1db236e437281bb01fa184462d860923061ccc877848f068d06ee0dd83091ade177c372902d1d960f7c26a8aa484b700244f2424980120d8210ad3330c15046e295895519a9000e29580030bae08541268655059e170c00486b10da60a0c1c38cc2800719548f385250bae08541268c970b82170c167811b01ee0e8c12486910a621b5462880028493175c10a824d0caa17042e180090d620c9448b85bb047f0f2c36942158b861954167823f1ec21ac48c187330506066e20a848e83030ce410a416d84f6443207bc5dd0bb646cc07b821d0caa1ac4292852b0a3a066c8a786db0dae1cac17a801d0302460c3e783c9047e05b48bc87fd1f7220920b6c343121a179c0b641818d62195420183cd01ee46cc10e81d303020f14900823f268600741bf86c083030fec8238180846700743ef87b1121a226c24088d8841708ec52a40f7a36603da0fac3cb229d066e39890eb0fb505b6331878d121a1cf432740f781ee1a342ed86d681ef03dc0b6825b24dd05b6205914e81ef195434884150ce619d432a86b102da460c0cd878d0e663c3400e80f682db14c40fa85c303861b6a001cec71c2a38e47538eb9000635ba04dd0470136) (ReplayFast.packedGroup 6 0xcbc1a58f130232257a083c3a3236608bc0838415159e2a2411e827511b22cb442583b1902a2c4213ac9b51696058c906895e847b46cc544810707462d344da827f02c6257a083d1b3074609d4083823d136a2d345248a89044a0ec2083d1b3074609d411e83b322de041c54143b39e0a26b211ec41507662924197823d25022c421d9c21d082a26d45248a8907630bfc6e58b5084eb46cc13a422f874646cc1178275882a2b3a117c275045e1ac415f422f845e105446c846c85733ee4524422f84ea0ec4524895f045e0cbc11e8cb9162108f605b82b8845f236410e822f047a4f240888121162202dc22d856c8763001433e851107c21f141c389cb13b23b1c753874b1c2a1c9c005427584ea232c8b8846d0eaa16b44ae86cf052e3dbc5a3427584ea00743e393df11b109d61c3864504ea0eae4da914d149109d631d916d27be087413a8c6713650e8e00491b30743282400291b3001228241d086b913ed0e8600491b30d8228221b2c11106c906f60de86c2873b0e7415082a317e90e765ef829f17c10e6e951813486d71284985836a8733070445f435988fe0d6481143858b1236d21bfc0051159097e281825e801f07c400780f3227a0f0c29e8e3d07310dd612387c507c245c428883b70f260ce491f87ff03e60ff21b9c10516b50da6904812886cf21dc123879f0a5203421b0c34f0e4635f2184c32d0611061e088815a81072a945678aeb24862b6203fc155026a028474d4061a3ba018200fc415003d01f688882dc803f46cc1b3885b003e1ebc03f807d03b2061a00fc01f020a46cc46b91b300fe020c1b9401fa36623a41b491b306c220bc00f83cd06ce216c7b288e886c346cc1b0436787120dfc3ee890b06ea23ec358836700fe19b48be880923a620ba1bfc37511f61ac41b38f4086e70dcc2ce4375a13e242a1b0c81f06c10dce2a288c486d3235c0418efb11890d9e00483a086c300244044331870e0cc21afc8ad026a36841358c5c86a70f74125c419064a0f84125869281c7038c167434d929229bc0f08af8868f09cc1b4827885530aa436c41f5801207d2125c01d010a0224043824b22b21ed21a2c5eb024d0c8654a8b611afa25ba0f5c3e1070e320a0a2cbaf0da504fe3158974809715c402580a4802f005c00d84cb276504f609f848682572144467411d8582325413940e58776485c1f49211208e072c1f386d881c73d2c0ff40ab811a1e9a02cc111000e002409b8119023e04ac002835f00b202ac1a38c3b0afa11743f98c3501c502ae0888009026e047c00280e5015617545b040e39e323172055c1290c5e0514094862f0256001c1a38cc70a8e1baa02cc0070222002409b811f02560464002835f0252039408e801d00b204f4071862f08da2a3c0f58cc7187615f4355854908ba02ac44941eb825218bc0a2c5d516b5038e0888009026e046408f811d01ca001402c813d02560d7c5a280e316c2051485d8dbf16a505165b08129168a1aec5b585e3001204dc21b85cf0c0215cc1a240e38256001c00e8cc7187615f40f886ab0a92117444980ab15290166003812b06be1fd400e80590baa2d6c6638c3b0afa07ac0f886a70d56152422e889300da2a3c055c24f10460e0202cc00702560d7c09487f50c5e2d1435d8059070e038c5b08737028a02ac5a98457246a456c19040e396e2001c09581290fea00741a38cc7187615f40f58afb0d4e15242a3845d16ce224c0368b53049e12ec6e18c751bb6127c6f940ab96c22d1485d814516a50166003835f001204dc00e8129168a1aec02c8cc7187607ac2a4854b08ba183c4144059968a12445b0814516a642fc2ec90bb08ce02ac38684ab053601640718c6f01aa34da0a2c5af1df63d8c2ca857a81cb002409b811f025604640888145029600141af8129000e03941a9857118ee379c132834c86a7001c253836081cb001c0e9800906a630d40cf825506ce0d842b08457222e02e4072814300561a3c1c2436789560d8685d80b686a7074c0568353186a067c12a804886bf4ffc4b44353825233a41b88cbd0ad6185c30c85491a22190c680434d98ee377424f86191be90d1e00387b302550d0e31d812883171e947da405781fe41b40c58056867f246c3628914866b373464d81471b290cce21f940f0c0107de0b381f6863f181c1e543178136180c057846113890296052857080c3018431f409d8792027204cc3c9013106ce0d993c28627494c50e41f3817207ca186c2a31af90c2e53482ff13250c261de83ac85bb46cc42642db88f2391a167c9f91e0a46cc50642a987d20ce491b906f242d09fe112916284e323b41d5426990ca0ffc54a41ff83fe00143e58a3e8477205409941ffa3662932082c1050dfe19e46c882470a5a07fc8d9845883ff16fc08286ff0cf2091c6c885151076090436d883506ce0dcc273406580ca25620f4cb8f0393309424a8c1e820b1bfc28281050b7e1b6c0f481c908aa0f1a0f4c6ff0a0a04142df83c70a4a0d3206ac0d51f9e2b920ddc975023e26aa095c005163504960028128815702ac2c0816312f20cbc1a5811121761c340a6839d079a176430387f1089a00c43c1824f03fd02ae30385d90fe216040b181bb043a0894095832f024a160422d870d01563a42095c12b14a106ee2a38581069e044485d845b1f724b74528412b88b6))))) (q (q (q (ReplayFast.packedGroup 6 0x2722098d17107c21cd47a281ea82470c341a7411b8e6e4022086c6bb06a102c62f691e50cba08c401880b10c2103de3de93f700dd03961f887070db5037e2e386da81af086411593c0817f087431a40bda366024e20a8128810710548d98a7480df1ef4068889d0d220b9c36c406196be26e46e581fe807f46cc001804d0b12018401f84230336195403783f10db6073c041933b04c24dec2dc408380de0fc436d81cf0396171c05c806101ae19548f389d9000600fc026932508a611944418fbd0c22395c21b901501be355c08880831302425c4dc4083800a088470e81230ab501be32a87bd00c2035c0268003007e21dc00486b1122e03440ac90eb1fce039c076842700de1aa41a3833d0c12085404181f521de311a041c5f10da616a40c98c3518b901be32a804d007e21dc3de891702b2109c06880ed01ce000c004806113b21ac435685ed01263d4c26080830c0e01ba049c65510da024c20a8d57086e26ac0dd855e80df1ac432a806101ae002411f4061809a000c01f88770caa0024358816300c216ec82383e906720c5436c889d1e8e026c8f38327084e0a4c35685a901ce17b40b7886d082a355c4d88975135633e448e403f80de00fc32a851b10ee276420a80bf0a5e0b3410180d0807f01bc06b8415007d01be29786550a3621dc03085bb00de02f201fc0030a5e063c32a851b10ee19f405f8433059a03440a083f10db63ef41bd85c71e521844209826104ca07d41c1911701ca355c086850702f60b4c01f40bf803a1cf475a406f859a05ac068404d80de0024001811b0caa46cc113851b0a5e4d1426580f7002a009405f81fd03620444098804d082a20c47a5880a81ef195411782270d22239c7ad852f023603dc32a88e70d624d040b482490da5089e8d9806f0236195400193450fa608cc2a3906b0b5216342a3800921921fa42b58227199d08ce117865500de000c99280ed0f321b6c44b8003045e1954037932501da02d49a291b30d624d048f3855d11061ab430280830b1a1302117c00303a31ef434680f30db21b5c0e882e709c21fc42e44083901a3c1404141b1810a1fc420a8087033e08ca0b4c8ef02d22272037c11b0caa002403781b1062e0f2a041c0831019089e1ad831e8237000c18387f1023508863e589a483b739849a441a9a5120ee20afc14d2435049e4568d9a803f007c7f140b3803e02ca008c01f0021045e00f8f7681cb336c71840cd8b820ad2065c3e500063e52054c3bb229d02767b582610fdd017635d832a80970b8c8bd402f8ed200bc14c404980ba10540248b530212440c1c48b49212e2a1a024c4150152017c04e86570092440c0258b47212e0e24541404b8d8e002402589f713de40844f3404ba2061b1c1c480e514ee29c48108a6a80932d34295851b0092172436b88d90a5e2272024c52b16a2195c57b8009141219644da8225165a033426680cb0bca408458880b70c0210dc2b486a70a92049c80d81db0092012c34482951cda09ac6b3409d80ba1054054805f022e2d3446c81070a562d44004852115ee076c348852f113a06a43318b4b141223540af821d044a26d43ac895f04422a241088f7f25661b2c16984b504f611ac16082c31afa422c04e422184421e141e083570631057e34888d90a5e2274295815f149200247dc8a0882bf2d2c0af895f04421de45444221a7ea4692108cb4b23e22a220edcb510012282417b831b136a08946e587111492057c4af41078012041a08bc3890d8e440c00481170012039484b82ce81cb425c0724117939a29dc40a8a7081cb08ec59140a9815246cc5448003212e2d2a054c0e50d92000c08d82c50151041e50483b1165902a629785210a360f8400180a90db22384385889d039e041c3638b4b136a257c57b808f016e076c6a84107800600240838345022e17841c4818d941204a45968a49238e204208bc3e100061c2c0048e57043a0e24192870906be105a083c655234d03961c48ace81af0e1c12540bd87d2000c36d851b062a172202ec41500b902ae1dd83e9208e0ee436c85c10e95028605d80bd10fd017608391b300ba0284524837501c902861d191b3078202ac0aa80a0815746cc1d18acf15ee0cbc0c6832f069604441c983c10156047c58840ab816e15c4055840481432c441978fb9069632e410e811102b6257a04ec1110aee048458880b70ae101768d98acf020e0e8c04e805d1f7208f202ecb51045e2d3446c805d16221bf46588af712be3ee41a48a49065a0a34978851280bb02dc46c80a100ba145c14782b881430b5c4af409da3662d441d18acf045e2d342f28a8911aa23641138221013a09ec95992550ca6198c09480a115ee12e406b8b11016e045c12b895f0c4e1a9c10881111e9629241f4818084232a246638b4b042e1b2a08bc05d0a2e1d7c108862681af007c3348667254a110c33f904509ba0fe41ff8117035e035c7c440a184f62d442f2821d0ca612c432f82b30a12028421885fb04ea04448228b108567257c1598b111b7a29241f4825703010ace32f80b70a3e115c277857116960acc1b24275816e115c0648f3a813b46cc1d18acf045e2d3410e8b51102e2924197834b013a04a431793f0813b0444524832f11b20c3c0c6811f162202dc04e861e845f2d4469f812924aa09ec117823d902e2922117c65d0d62) (ReplayFast.packedGroup 6 0x129413b400b80161abc359801b00ae055a00dc00b0d420314246801b09ee066a00dc00b00be03e424c80c50d9a3cd409285590f1640b401686a3019e4de4014850108761a94156878702ee0adc08186b300361ad409c841b091a184c367862317e210b45e8876717fd03e6062800b0d9a3cd409285590f1640b401686a3019e4de4014850108761a94156878702ee0adc08186b300361ad409c841b091a184c0d48bf917662f3c31180f9040e2faa067c0c500161b340928559011a033a0d4c0c500161b3409285590f163cd460d808d0d621abc61081a90eda307c0678bf90636192a0d4c0c5001612343508626824b1ac4359800b08d204920d1cc0709d22e6a0cdc00b0d5e4db2062c00b0d5e1acc06286b30016017c35784970b16308a038c07101d607220c8c6af0d66055e2c58b8c819f033c9dd81258016017c35786b30b16046e60e8109893230b2081c03b00722f8a067c0570016017c067901501df07a4075c0eb08ee2e2a075c493092e2e22067cba3173e125c5b9405784c609b406786a10c52002c35886af00ae303a067c0f3001601aa062c58b1859015e003800502521a343c7402980161ac435986b5004e022400a8029010a11bc02b8243018a03ac0678b9c81d7002c35986b10d9a08d406dc6af082a0962067cbe305422fe2062c0570d66002c358801d00be1f343ea91770f85015e061800b0d661ac43668235016a401a005c0570016007460740578016022400e8085092209841368bf1171e2ffc0818ba280570424067400b89221abc35986b500ae002c130826704da0314015813506fe2ea45d58ba716ea00e406d814900e606a4376836f1f1a0e945d8402b801609b4130802b00ae03145c68b7f0d421abc25080eb171500ae02b800b04da031413086a10d5e00ac5e98bdb094203ac5ec402b80ae1b3c0a4814b0056068461a8ba48057015c005814901b609b4062826704c2124435786b30d6a37f40778bc9177a162401c90630dda1c4c01580ff032220b45c9851f178a17ec22587d3178d00ae5df80db02f61a9436786b30d6a4a8c0d18bbb005603d40d5815707260e0480f82e717820ab414840ef8d9e1acc35a8c35066d031636786b30d9a1ad45ee8b8f0362052c5e5842d186a03ba005c057018a002c084cb8517aa1b3c35986cd0d6a04240a581c7028a03be07e839a80171abc60786a104c6002c2518c0901d718643148124818b1abc6078057018a033c0758263001603bc09481eb033503be0028c0e818b015c06780c50d42098c96b8852819f2f5436786cd170a04240a58fe50289015e077811b0382066c02b84850a0a46b202bc0ef02361abc0e08c0f000a066c0678491025207ac0058263170a1afc35886cf0d5e1acc36686b500b21fd40a28f9d00ae481c09a8b9b179a2f0c0bd87e50dda1c4c7e381b283d7186430b8c090a1e30420cdc0d11fd6066a0e0c6a5038607041bd411b84c2103c0f580ef0d4a1c04684811b03860e020f5c5190255011636786cd0d6a2e3c5ee8c2d029605242168045179504260848bc2836305241368b8e804306c424c802083630cd45c4814b1765031635080cf018906a635786b30d6a2f2c1bf8ba483371a94173837882132e140a48bd4815f4bcc1a7402196ee00845bd407d86720fa40d4405fa366105412d805f015e251c399819b021201f45348993220e264c0cd8109015e251c57581b1146e07d437a86d10f5a04a20d8c07d033604244c981b1061607ac08881f3043a2bac0578947154a0ef48d881a712ee023426d915f086e0da20f9c19b021202bc4a3807d14d23ee487982a5146e0f3413d8309069107ae3c080af128e0ef40d88aa506961a7490e9217159e05347838aea836302bc4a381b1146e483c02f41b180be196c3d6812915d602bc4a3805f0102264c0cd86f5021102be9ab819b021228dc057899307764844575827b0362495409441b1833604240bd8a3700be02bc4c9866b07d20eec9088aeb03620a3c13d83391102497438a8ab5024221520d8c6b10cc6199436f81290bd609c2057c17b033601f453481090536483413f8ad905ba1ac4057819387d2411c12382a8815f01f4534819b021209fc16e920d15b21b44057810507d2411c36c8acf0b5a20342a28599029a1e5c30540af843a066c03e810914d2483456c82ff101a04148238acf0b5a15141a790d90b3101f633689e50326251c0f58993015e2ad403e86b102423d2c0f98a36815f07ac4c9866d13ca07f451b81b10cda27940fe8a370326251c57580af154a080c56782bb1019080e575866d13ca07f451b832f03d6264c2a3834b23a604444c140af9d7a02ba0fec6b303e707ac15f419380be07cc51b8163010219740fe81f3146e058c0c98dba83fb07cc51b8acf12ee0d8c9358543156907ce0cd8109078619b44f281eb132607cc57581f5865e0d2c8e98fb90222053410e86f50252472c904865b252507ce0d8899283d72bac0cd810900be34fc38e870f0251066e0cd803f00bd066e0cd805f03d600d44c941eb801228dc14d803f13ca06c68a682dc821b179c086419d8e1a47f20c9c339078222044e3819d0b7a0f640c9419d8b5a21f20cdc0a900bd064e1dd83ad03e612fa06cc0d905460c120c7c6630e5105be4cc847082d7178c2f38b6882d3067416740b7816e16220a0ca51044a)) (q (ReplayFast.packedGroup 6 0x4c2a000c01b01da0004251806a800330b40008c2f184646b430a80bc8003000420a80050036099400584a317de30b435086af184618a402b400b803612b4000c023082a001400d800b0d9e1abc35986b504d646140d688ad004209943dd800080471054002801b00161b3c35786b30d9a1ad4074826b1eea01e40b89185009e0b2c00081bb115a011437482ef037e22c2000c6cd00161b3c16586b10d5e10b45d48bad176600042fd82a31375001635786b3000a16246064005803600142568c0c800b006c0028f19180d001635780050d62303c003801b01da017c00584931812188c97f40058d621abc359852b0a4a017c6078469180e001449f401b803600a401580230d4a14bc29587ed005a1b64072889c805b008c00d800b0d9a1b54348402b8056006c00586a50d9e1abc20a802d0112396c657873d170100b6005802b170600a400d852f004621dc41b8b85049e09743c4825f170e2df45bd8b7923220f8c5c0402b8d66008c00d80290a5614bc36686af0d4603dc0e781c50e1200ca014c191004600a4015802d20663072015c05f003600ac292885f021100ae35986b101b500a6014805f0d621acc234802b1dad00b6359802b80461abc016402980461abc3598029005a308a014c01b0a4a1acc02f84970f5230b2011c0290046017c01580391846125c61640398056008c02f80292776046a015d30b0047006c35786b30e1200a400d802b0db6008c6164037882a2c3a011c00b0d9a1a4428d852f003a008c019c037179100ae015836f0db500ae00d86af0d661c24606402980361abc35987091719008635986b50269006e019800b0036300a00fc62f0685006e014801b0056007c01984af17ca30742fd8021007219fc2528c2e80731ac4357800516d500ae01484910066007c00e801b0016126c010825317ca2e346018c23007220f4376874f23fe30a421087a1007601043098789185e1b540154029803e1ac43578029000d00ce019803b80760082022c00b073a2e645ca829d172d00ee00d800b19a209e2019c5d70d5e1acc2c440218036008200fc01b003e002c44b402d8bae161200fc01f0053006c005825704e5007e00f86da8043002c139401f803e0304594401f8a0616b400d800b004200a460f8b8f180a2f9c60b80dd05a6007c0788f230bb614e424884d300e61bb437786f10eb61be404a8ba30fc230ac61684a1184a019c1d4880f036a3d8a00fc00b180a2e3c00d8be701ba305c010802917ba007c01986f30e8200b4139403380e612447d0402d8016301460b83f505a61a9436787730e7603645ff829b17460bac46f80e704be0eba00fc1af0016301416980dd184a01c4039801f0de613ec2798741186230ac3b9871b17fd00ae5f28b8d182a308c5ed80dd05a606bc039801f0de613ec2798741185e30a43b9871b17f900a60818b89008e2df2010c01b00162e3c6028be701ba00e40228f230f12176c248886100e6134c27486ef17461be404a401b8042016c016801b04ba1abc3508629082a04a43588029000e129c0158619184500ae010801b04ba1a8402d802d0c521ac43578029000e129c5f740298036008412e86a100b600b431486af082a04a401485050cf60bd436d80bb0056129c616402b8a76175c61640298f1e1e72010c01b0d420084946801b0066008401586af0d661ad412e8005025200ec23f813501fa00a2015c6b10d5e00ac02c40578c3204a201dcbb50c322eaa014c005003a1ac435086a50d5e1acc12e847f06b218a41c080ff013204a43c7850505ea0fc406840218066008400d800b0d621acc35a84a1171a300c60e80dd007641fc37786f900522edc23f8359026a03f414d817b179202445d080c7006f05245ed40298076124435886af00b2184c0058c0304ba00a45f74033804200cc2508c2c80670084248801b0d9e1b345c78c1f184a00ec20e8033085a051c5e5825d0016301406e8c2517e20b7c6188037203e2ffa01bc39902962f72019c00b180a037435886b30d6a09741ac813517e211fc14d817b107a03d437784390df22ffc04882b1174500ae350928c8043017c077801b00be00845c7811b0d5e1acc1b58bcb0b1e17740a48bdc804300ac280801b00be12645c6836b00be006c35886cf0d5e1acc35a858f0bba008423f8359026a01fc07f80990a6d00ae00d86af0d662e2460e836b178a163c0a485dd17ad006e00d8b85180e016c0158c0f005a302401986130c2a304428282f30cf500ce603805b005a30240058c0101ba1ac436786b30d9a1ad4019879b084a302c01b8dfd028900ce0058c0101ba301c26f81a32246302a016c6b10d66126c802402b801609da014c2d1108a20f200dc01b001630045c28c11181e41fc24c86ed00be1d3c3b18c090942303200dc00b04ee006c28282f3005200ac016867a805710dca0687e1095e1774015402985e6082400d843700161ac436786af0d661b3435a802900ae090c8528551006630045c28c0f17362fdc0a28071053e03540bd80050c71015e00586a50d9e1b3429182c70e364f0420a861307da303c21b800b0d5e1acc075805f0a2614b43e9841b18022e14604907f0dda1bcc3a7876108fa191c27c85cd020100b63098c0f001630045c28c09181600ec3d04029886e1b3427786b10d5e095c6078b9b1816135457d401b8016) (ReplayFast.packedGroup 6 0xf344dd802b151d02be58c8009257a284a056cf4b14a102967a580a4815316bc7b4884907862a3a052c0091425028e20a8b20813f170c066409b877616aa04cd1b3082a2a0204acfb91e9608740c34091820a0012000c001032500be000802e80ff000426840538002014a03cc001098101ce000832880e30004307406d80023c42035c0010419019e000806c80b700040514057800221d2028c0010c41013e000827c809b000490040498002084a023c0010851011600086d280770004356403980121c140934033859e249c4e493891405006620a8018805b280c08c895880330004019803b08ae00649a686c70012147c13788a5008a00b41e590410d8e002401c402d88ae42ec0168355048a04ea016c019008e115c01684cf21764d342e38fd70a2610ec12983ef023a2c041c040478002115c9bb90bb00324d34004819900a20d5441384d10b8e3f5c12b838107de144a022c00908ae00649a6826f0a3e00cc30186c7000a3cec04685210092011a019c01908ae4d3423686c70a3e115c019804d1212115c00c934d0d8e147c019804d0f060014004803b13b202dc2b480ad08c61a9c088824f043608741a78044809b02dc06440338032115c9a690cb2176151c2ec81610066144c12983ef07021aa419d8883098e1284228403b800200646b9803a8093180c22b8f3b013e02dc052403b8a3e1b1c01d80050012115c00c934d04de058c3018f3b011a1484023c8a5008e01243fd815d064101264dc8dbf1361011e5408dbf1519011650182cf252e274a01dc6c70012115c00c934d04de432c04d857d02c6229401cc03912ea0b3c18989d3241a249a01cc6c7219615f422b90bb0222151c01d8039152a0c74190403b937226043a9891c80731b1c96e87fb151e32ec209401980121b1c32d865f0cae147c20a8039022200ec3f8826f008a1b4400c8975059e0c4c93689d2803300243f8826f0a8e0444023833902c600648fb814d25ba260440c891c808f04447a58a5703fe288c9368978808b000450989bb16d62d6c547920d12d23d2c3ab8a50807700e408880090d8e105432d803b14262da41a58f4b0d362fcc528403b882a1b1c01c81110012197c28f86570cb600ec0048045276e012402382ce80930d2c7a582250d3626fc5f98978808f00143688009140625d439f8fcd0bca1d545f989d3139243cc1ca81cc808b1b44004834f12ea1cfc40585e50eaa2fcc4e984c91ded00ee057831280731b1c28f841508ae15c485d80b680673f940a1854b0add00b627784ad1f4500a631b805e800b46cc002402184ae0ee2002c41500720124002802d169a2d4c31e802915ee10fc010400580522bdc0168b4d087e087400280330792196418d82cb011a137201cc02915ee00b45a6800914120ccc0244033800a058c0048a09005a0eac5a6402d96a200b400283c90066453c5a94033805a34fc09482370cba00141e4866525ca09ec16182f70d0618dc024402d96a226d40198a49007e2d4c01c8a89005a4a7c9184039800a0f0c0048a09136a00cc524803f16a607d45a8403382c60012014c029007200cc5a94039801228245248049000a00e45a6863d007626d4020821d22822d42020c1871e9500ee0248039169a18f40048555141100e608380050102078c40d89b51dfa2a22019c0010012282400292c708be29244da832f007e0ba2016c6f5025100a60008757000b012400091b3005a00a408c803900762d34020800515ee00cc9008f4b149100ce21f8b530c7a00868ba8b50800b00e48d98033000a2cb401d8b4d005a2a240ec8491001201145a9863d16a2013409e80210252011c23c86651de2122433d4021a36600e446c816f004101368d9803900762d340228b530c7a00240198603000a2cb40168a8903b212444f9804d0916011a026c4c30041011e16d8128808b14940104041a36600e401d8b4d005a00a408c90f5136900ee0168029023232ec0008005236600e40168a8903b200a408c8033001200ec57b8f4b1492062404789b50cba35ca01dc60308c2196c15e81b9138900e60de80208053002401085cb236600a45044033a36600241d0802d001206dc8d9841518f22c42016c0210b9646cc4af802985161b0a010d1b3000a008420a8a888043008420a8b4a80430084016841512be00a452480091412001405489b500660842016c415001228244af8005004219f45a682110d960b4c0168b1102421f9c1b0402d801210544af8005169a08440148a491412008401689b500670464091402d92be1b2c1e683bb1ee201240aa812918ca2bda014c00907424cfc7dc8021082a257c0148b4d044a26d432c88d9065e01243d181290c6600b459686bb16a245d449090d0805b2214588402987260024010927102522d442f3818d004709340264021804246cc20a8b528043008401180051e6224ba011c0210ef201248d9923312bd00860108009059e256c08c80e28043105401091b316a5008620a802123662d2a010c41500420fa4011802903c22464015d29f0db1008e1f483bb0e92008c0f08029a4e61742011c38b12bd008600291b31511006e000872e800b0e2420a800516a623641834005800223640248005052e04c2002c7c50cc60014340400b87d21b6c18a85bb0db219cc04d83670b91001631b86410251000600d8001095a))) (q (q (ReplayFast.packedGroup 6 0x12c8bd8003037e02740c141bf8eba1afa04ece63255501f68d982f71ee20f3404e83e100f9027604e804b0ef6245a04ed17b1ee21d9402d8003016a030c29a405b8cae1e8c02d832505ee14847b883cd013a01f61fc814480b7195c33786908007149402d91b30006006c03e8009024a265c0df914d01b106fe8d9807d02f221dc123837c80b7016c8d9852500fa040c0048125009a4d5c06c407d820a00148d98003003601f433185b7001501f629581c12366000c00d805f087e1b5c2d686d909a60414466879f000a002c25d86590da201f4764902b1d9a017c8d986590006006c00483e90fee06fc23c809280fb46cc0058105000a000c00d800900fa400c0df41c1a366002c8d981c10a56024c001801b18ca017a0e0c4d3020a233400284bb2366000c00d852b00be10fc3d1801d11ee3b8a0dfc139027a453403641b383660fec08d41bd87f603da039c54b00e5049e09392bd0249067609d9003021105960b2800482cf151c0b3819c837734fc04941b7882a501a00dc415003500ce20a80328073105401c402d882a00b20b5c41502d5050620a814080c3105403041b5882a07d20b4c41502d104fe20a813e836710541a641b1882a082a032c41500c906b620a81ba8357105445241a9882a09a20bec41502f9069620a84c883471054979419b882a18920ccc415282d054e20a8152820310540804193882a0d720c8c41518d9063620a8c56831310544564187882a15da0aec41502b9061620a861a830310549db4179882a226a0bbc415101505c620a880482c310543d8415f882a1f620abc41511c9055620a88ea829710544554149882a244a0a3c415121d051620a885c828710545a2413d882a291a09dc415166904e620a8a0282631054511412d882a2a32094c4151529049e20a8af0824b10544f64123882a2bd208dc41514dd044e20a8b068213105457c4107882a2262081c415129103fe20a896481fb10544b740f9882a247207bc41513a503be20a89c881d710544fa40e9882a26aa072c4151381038e20a89b881bf10544c040dd882a1f7a06dc41516c1036620a8a3881ab10544bc40cf882a295a058c4151475029e20a883081431054415409b882a24ca04bc415125501b620a89b080c710544ba405d882a249a020c41512b1003e20a8950801710540058a93121a09ba005c04106720fa4007918d00f6003c005804107d20ce45c88c42801f10540058b71001e25b402e8b5f241a26fa005c415001e25b402083e9121a4bb436d8315009a26fc01f801b00162c1435f808f00be10fc26e405d882a01041f480631ee204a4001801b25da1b643318b43048e243402e86bf00bd018e20a8105000a002439f804116861514007896d07d21b6436d85ad06722dc402889bf00020bfc13f86d10b32006c0a683b50f2e09ec3db405187d21b6412381050672463404d81811e0601445944041882a010420a800f12da07848ad8415001e25b492286ca80832d7c20a8105000a2d0c2a28415001e25b4082800514aa0544004873f065e1faa007c41500121cfc06d8a55065e018c549800f0162006c95889bf08be1d6458280d5163d003e20a800f137e018c54980090e7e036c52a832f06920894058801a801f10540318a9300121cfc06d8a55065e0d24007821d163e02c4020801b01aa2c12007c4151686003c0318a9316be002439f80db14aa0cbc067834906960f3410e8111008217342d685af0dbe0014089896680c71054486846c801f105405080d91526206c0368063020a036c06e83db001e170c18080a7012e436a06ec41501b20f8454940d98162028620a80db14aa002439f8063137e453400d4063882a041400280090e7e036c52a832f121a0284399801b04822d0c031812881ab40845a140b18162001406d80d481631054082921d16be037420a890d0792020430380b12201035620a80df01022c1414d8a5501b203541e78b5f0bee002439f832f06923d2c021811101c60a247e240e3879205340d28255011a074c26c85930ba1037e20a8a5501b22d7c06ec9bf007e49b45b840d9882a002439f81050e66000c00289bf16e20bfc8798f4b079a04443fd80d903a605341cb9221033d036e90e8005077a485c0a683e901b3105436d821f168503561c980090e7e033c20a80090e7e21cc7dc89bf007e089400d40cf882a29545b890f307f626fc0e983c902f10336192831108222ca2064d313000903162a3800481830ce401d40118e42004205ec22d01be034205bd0bb000902be3c88834814302e405040ad8b460012055c355000902a617d8dd2814b10f402f402b83b20a0a00dc0091426006c4b48119015a006c0048a1312d204640528a8f03b2032200dc02b14a2058c0628005014a2a3c00d8b5b03ca36fc59d401b80562944062800502f6006c05581fb24ea0302015c0c5000a05ec054802b015602ba015c0b716d6029454789bb05fe00ac1fc40b7815223f422440a98012284c062800516b644d458c8b3b016e02a2052c0a5017a25a2052c00914260464052898514a103261fd83cd030a06240a6831d231e26ea062c0c506e502ae4b4857701921d6405540c9967615140278aff0b222da40fd8f0702be1362055c0b701562942063c65f0089031605e9097151d03061bb8b18817b23f423640b7822204b47a58a128057) (ReplayFast.packedGroup 6 0x3648bf809680eb04d42c58db480df1044188832507c22ca2006c00d00de00248d9818880e7170445d84eb01a101be89e826e801b0034017c38706a50036088800d070e01bc99b81f1078646140d08c3518a900361c8811100ea01cc0058c3b0afa00bc004800d198e031400c802d023205840818533200501d60888cc70d4e30ec2be807503da019c78c8eb680eb331c2a58c3b26d212a47ea8c5480e70444663854b0afa30ec03993691faa12a462e407380320444206840b0cc20112037c391001201bc0bb826e80df0e4408c816104dd01ae2f2860122ea01340d14069a006002a02fcf4b0625017606d8efb0285016e062856a80ab04e4075915700b900f602e81d900060c4c00687fb00c5003601e80f700ba003436d83cd0401003602e800d01de00f407b85ad1a260b3c04881511ec604e201ec03d22e2012e048927b059d00f6019805d001a03bc0a881250e7e44b409c403380ae012c02e82cf01ee240c01e804b00ba00cc002853f018a4d3c0754033801a00ca025c00d01de01740bb8091027215143a285ad048e083a01ec4d3001a015c01e82cf0122091c025403d801a03bc001831300ba053414d817101ee32740f0909b007a06f48f880a907a20c0c7d585d10b6604e2029c47900bd013631e805e809716440ba40058b4a0012024c5a70009011e2d48004807f000c594403ba366032a01ac003047100be0348076804b000c43d400d8776031c0058125004a0b3c00680050976008e77d8138801b00d4006801b024a008c017803b0cc6227c01282cf008e00fc0b3404781ee1de402e403f8a8e4c240578473090649fa01dc00b001a006c7bf8035824a0094167800b097600144c280f70ef2487402e402f80060c4c005800d012604dc9f84025824a002c08280050976003400d838f0016049408280050dae0e7c09c400d8376197409280030626002c1dd8665004a03ac11b838d000a457c92a84b104f607dc4a082c900aa023400640258cba3e2a011c19909ad007614d81a5001603bc167927b050d005e90f8092802b024c00f93f0801b1d0c9bb801a800746cc00b8005002a0034049800b004a006c00e802f0006035438b92b10c661a7402f8521004622cc1c640038006009400d801d005e005c002914d01c62fec0c2402f802e0014004801d002a069401280270016006c00680930bce193c84a86630976065c011401d8016009400d8009002a007400b8005000619643488663005e3dfc25d812508be00ca017c01d0cb21a44331800b001a024c2f38017000a0054001803b079a1b6c2d68035007e02e4023802f01ae061c0a88f63225e048a017c003002a005c002800b003a00d402388770eb200bc7dc821d0f55011e0ff813d2486036201ac01500760f3436d85ad003a19643488663021e002c012801b001a024c00b80050006117c29089cb11e6017c3198035008e0e5c97240479c223d8c70483f5013100ee012801b001a024c00b8005002a00ec36d803f0396011c22f852100be3e843198edd1c3211e40be81510279011e00e86590d22198c005802500363dfc00b8003002a043c0058005097606c40a98873036500fe3de80170006172201dc015003a00ec3de800b004a006c0068093045a20dc07380ed00be18cc8a0821d023900ee03a933f014d007601291b306360074023803f064e00ea01fc01b0016002400a800d012604e407592e92042017c290802280770054013801b0006005c002803f00760534024803583fe04f42d78034809345340368fcd01c5011e00a831b004e1ef4095403f8036002401f80d50162025c0a08cb0807f45340748dbd01f100ee00a800b00060b943de88b7045a198c36d85ad006a03ec2e680e2806b17340ff40238012265c06c914d0249007600181d0802f1d4400e87f1007602e40118917002d008e01f87330045005e00a801d0fe20034039803b017221dc0ac85470ea2002401a87592766005c03f8894806b00743f8803b001a000c00486952366024c00d852f01e203b43dc805f04e618cc1b8858d1a1d007600e86550cae00d401d91b3001a000c29780ed00be12342348585189d00ee3a88877017900d632a8659002a46cc013c00900360374053914d02ed007600e8025806a00fa00ec027003a44248a986ab0636021401280890d220b0436a8fd51f79009e0048015001a00748d98093014e002c0b580dd025e05da00ec75110ee003400180270db6171c0ac86bf003a01ba013c877001a000c1f8822d106e056400ec0ed00be12342348586802b0034001801d009a21dc01f85bb07d20ce482386e702c60c5400a859f04be1afc024803b01da017c2fa91b3008e163403c401d803a0c54823401da5da01348d9801c802b05cc781810b0029007600e85bb0d7e017c00680930016009c079803f003618cc9c69140804f16ec3e4401d800616ec0ac86bf01da227476f86d6802b3d7401d4013886e47f2006cf7107c219bc03e8ca7068200240258027002a090c00e80c3016a022c0428089010e01f402d866f000614d4409800d0f8203747b0818b0026129c19f8c3c809701f402d8f71079a45ec2d6804b0cde000c00487a30da2140c04e86bf25da0bc496a84071926128c7b086a70be60384139806b0aa2005c02981a703a60fec2e8812c813b19bc8bd850d1ee20db403e805b1ee2)) (q (ReplayFast.packedGroup 6 0x425c7a580f6803f001484b811a802b00540048126802b007c002801517f600da00ac00100423ee410e801f002a002c91784bb086e110c8af80bd0035007e00080210046020c7dc821d003e0262011c00100420cbc004802303120d2a011c00524f6001400a800100420cbc1a581110046053402484b109b202340cf81d3042e0fea011c001000a008400a821722390086004812501ee03ac01080510a8204e2010c0210012008c002402180120494258807d001203dc092804b00a214fc056401580120004001811306260cbc1a4821d002a028c0a1801fa0423d5400d84372412002c0868092802b001493d80150012000c1898001065e0d2c08880b7018a02ac056814d246a44742858e6a802b00142e5805c800b000c002801501ca036c04880090626000400f800b023e028c08881430a8a0cbc0a4914d1a0a006c049884b03b5007e00180050002002402f401580060014000800906263d2c001800501b600540058733003617940048313022605240888021023e028c12080590bfa10dc61d83a6802b0014001800900020c4c008c15d1e95001601c88a70072002c00080050022006c00a801f0132002c008801b0122151400a8091097622cc7bf401f812212ec0048f7f0cc649e41e686d70b5a400c2cd813902a2061c1768040802b00040048125003e3d2c088802102f2090400a402183de1f5a00fc009024a007c0004011800200243998011024a007e9ab81028023002c0dd928701210016004800100720a6c00582cf0212055c0aa8f4b1f72010c10e8021000a006c32e91cb01264954014801122bd00160108009059e00047dc8f4b0212002c0018191003e17ec9178005111e04ca002c11102aa031402d80b7093a113422e816904a200140b280308043002416780011f7208747a58043022205540848039001600848ba8681086e04049f883a70cc6024c05b819d0b5a095c3bd86df055e08b2010c21d02aa055c084829b003619748e580930cca49548af802100230a1425c844f045203d40084039801600041c98009007a00fc1678109025a038c01c82ff0502006c0308971043a03fc1409255036a0654049403f8002002c0018091007e019406e899709763d2c034806d0a8a3be441985ad01f21b6c22283cd0afa4ee47da808880d300240d64065807e0244005800105023f1499583cd24f23c243288107023612f41e7884f0ff64e648f6403f801203dc048800b024a12ec0008393034a018c3288def21e500f601f803d00f2002c00080e300120b3c1978f4b224a04440a68065036e0314730800480cb0554236403f80f2038c084800b0976000414091371e121a6433185b0807b0004004801b00f200e6167914d01c500860148680800300042a78076800301dc0008021018a000c19c83e901821b6471e87970e964f9a010c0770002024403f838703f206ac2c48038800300f4000802100ee00fc07c81030082002c2a284bb200649ac2d680a9013500fe03f8076807b000403b800300fe03f2000c02100ee000c04583e90002051c0728113028604a42a286db0b5a00fc17e82f90b32053c2cb84b3007900fe03b83e90006000436d85ad0042050c2a280e502260ce42cc816d12e1000603b85bb07d2022c0108065048e1b6436d86630b5a000406f899702be01b42a285970b32021c259814f01a600f417d8684807b02cc7ec83d704010006000808b001200f407b400180ee0fa436d85ad0672022c000812302363d8c0a683b50ff609ec0bf884e800301dc1f480650db616b40bd800300021b4436c82470b76022c01f8069013100fe17f827f0e22021c00d821d0176472c01f406580ca01dc1f4808b001200840018109025a038c16781570276023c17f8545054e0fe4388827b040a0b64111811523b202140a681d50185019604580210b96019402e809d05fe028408d409d81be0274036405d8006044c03e805c80cb05ec010808b0b96032c06480651b7e05fc7e640cb800606a2064c08b004203244cb920d0235032603e84d8807b00240bd803c8187077425b859c812f130c2c180d107d61b62045c07700420cc203bc02101b2035403b808b0142025a045c08b014e11b2050c07d2141022e01080030116033c06a81ff24da04c2045c02101aa000c067807910d604c203bc02101aa01dc0018091019e07fc05380a108da04c4879920b0ff60b840d783d703ce3f644d080b280ef0024077802101b2000c04880cf01aa07fc04b90dd086e4834098808b00ee0e1c1f081d3019a105a045c111016e022a023d27b0159008601080d9114e000c0058131008e07fc06782171ec9011e00180cf012212ec8af80931a7e006c7bf86630dae0e7c09e4021877648441f4828d007e0fa41dd8020800b011c93f8004817b4824049401d844a007205cc5e30c0235e40d140b5a29a006a057d14d01c902960318393003a0294049817702dd02961c983130016069492a405180a203ac001804b062600f406490170036029403180a9a1e6207490540a582ee113a028c0eb014a155a000c051000102762d78d128117025c09080b081133d2c88e8111029a164c217819e810f198c2c18093071a002a042c12d0ff6036a03fc163081209ec1f4807f0036002c9f786d880ff0ef4396407d8976002a03cd17100df0e1c03783e10bb6105a03bcf4b01aa) (q (ReplayFast.packedGroup 5 0x400f804f0002007c003800900660084003801b0012000400f8033001e001404986bb003a000c0048010803b0cbc4ce4007800600140008019001e001c00f8093003a04f402986bb0036178c30e80130262000433180c7030e07644a5401f8036003c001800500020064003801d001a007c2aa80d4803f006c0048003003a003c049800d003e1aec19785e3000a02e4490869e803f050c9c5806c801f007400180090036004c0078099027204f40a1801f00da174c005401f827a002409c801f004300b47a5401f8002002404a8138801f003c00f804f0001007e00e800500020064001801b001a002c00f8021235e038c5fd8005018a47a48fe4021831a0134057401f803a0004013816e801f0024009801d000a000400c80030036003c019801f035607e42c68e4f031a0134008401f8002031c0c381191e96029c0b7400f801a002400983cb000a000400c8003003e003c0c68554801b00040018009001a03ba00fc06301aa04fc7a5401d803a00d419c83e900e2009200ec33904ae0fa41c0807b06461b643cb806680270014004801f0006000400c80570016487c00d801d02c601e43bf8dbb00d623b4009401d8006000400280570012006400d801d031a013405780a4803b006c004800100ae000c01081a3030201e400e846d0002015c071815f00160fcc07c85d50d021a1c0ef81d70cce0b5408b402180364504005401f805e01e40028001003216341f28387119100560298578801f0004022865b016900160078009000a0152007c00100fe0024007800501dd003e001800f0cbe0014006400f8006001400683c90089003600480a4800b4af401b80010006001400688150266028c0078081103603a49368082801f001440a8001001a196c2c48009031204d40cd83851b3607e42058044801b006c40a80050b120024099800d031204d40cd800f1e96366c7b780b1249a07e2006c001001201fc0588f4b1f72044410e801d02b603a2002c0010a3e001400080090b16177c2e18527013e00340c481351b52366c00a8021003e031c0c381d91e9604c2010c3e90b76025c19c91d9186a009200fcc79032500562c5806f0bbd003600080050a4e177c2e1804f001a00541e1913d00e500568698001009e000c05180e90002052c0418515031e482a006c0030012003408f81ad014621ac04140058002074c002858b002a07c4027801f00061b6c22283cd029205149ac80dc803f000c79140158b16000c004818900ea3c8c36d8d9703863e3a002c51f000300144578001000a2fec84b80988003001400a80c5000212c40234001802a001400f80090002135c21b80b70222) (ReplayFast.packedGroup 3 0x46cc003800303720002001c009000e004c00280030132003c08d8019002204a4006800b243e024c35d80530cca179c30e4011800e004c001800f0022046a007c4d30001000e0008003000e00140628d630032163404880038002001c002921f0006005c007800500da006404986bb24ea005200bc007002300ec002400f8006004403f800f01f9004677e800d800a00640038029002d000e00180d500c600440004003800200340018011865e001c002834b0dba3ee2001c13d0006000406790f3079a004425892731df1004617f8007000a118432d84ef011a02fc155400f83b21fec0158312800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32001 : (runProg 6 (evenMask 217) (s32001,get4 s32001 0) p32001).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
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
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3926 := (m.poolC true [35] [2, 4] 0 1 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3962 := (m.poolC true [55] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h44 h46 h54 h58 h61 h64 h76 h84 h91 h104 h107 h110 h116 h117 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u91 Z3057 91) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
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
  have good : Claims4 f s32001 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4300 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R Z5387 u107 107),Z811,Z811⟩,⟨Z1633,(R Z6494 u28 28),Z1633,Z1633⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7297 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4508,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1032,(R Z5623 u107 107),Z1032,Z1032⟩,⟨Z1791,Z6765,Z1791,Z1791⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z7588 u28 28),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4696 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1198,Z5744,Z1198,Z1198⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6865 u44 44),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3382⟩,⟨⟨Z657,Z5245,Z657,Z657⟩,⟨(R (R u91 Z1393 91) u123 123),Z5982,(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨Z2282,(R Z7051 u116 116),Z2282,Z2282⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4400,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z873,(R Z5512 u107 107),Z873,Z873⟩,⟨(R u1 Z1672 1),Z6626,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,(R Z7413 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z293,Z4568,Z293,Z293⟩,⟨Z1082,(R Z5659 u117 117),Z1082,Z1082⟩,⟨(R u104 Z1849 104),(R Z6789 u44 44),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z2951 121),(R Z7645 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z459,Z4944,Z459,Z459⟩,⟨Z1224,Z5786,Z1224,Z1224⟩,⟨(R u104 Z2068 104),Z6889,(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z3495⟩,⟨⟨(R Z701 u110 110),Z5265,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z6086 u44 44),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2336,(R Z7091 u44 44),Z2336,Z2336⟩,Z4102⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4434 u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z909,(R Z5553 u107 107),Z909,Z909⟩,⟨Z1726,Z6723,Z1726,Z1726⟩,⟨Z2683,Z7465,Z2683,Z2683⟩⟩,⟨⟨(R u71 Z325 71),(R Z4612 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1123,(R Z5677 u107 107),Z1123,Z1123⟩,⟨Z1895,(R Z6816 u116 116),Z1895,Z1895⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7722,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u91 Z531 91),Z4997,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨(R u121 Z1280 121),(R (R Z5811 u107 107) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2086 57),Z6925,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3550⟩,⟨⟨(R u71 Z736 71),Z5310,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1541 126),Z6186,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u127 Z2435 127),(R Z7156 u116 116),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z4212⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4472,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1001 84),Z5591,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1755,(R Z6746 u116 116),Z1755,Z1755⟩,⟨(R Z2821 u117 117),Z7516,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z361 71),Z4655,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),Z5696,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u104 Z1953 104),Z6838,(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨Z3318,(R Z7799 u44 44),Z3318,Z3318⟩⟩,⟨⟨Z629,Z5036,Z629,Z629⟩,⟨Z1338,Z5850,Z1338,Z1338⟩,⟨Z2164,Z6976,Z2164,Z2164⟩,Z3754⟩,⟨⟨Z774,Z5358,Z774,Z774⟩,⟨(R u127 (R u91 Z1586 91) 127),Z6358,(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨Z2507,(R Z7244 u44 44),Z2507,Z2507⟩,Z4260⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4307,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),Z5395,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1643,(R Z6542 u28 28),Z1643,Z1643⟩,⟨(R Z2607 u116 116),(R Z7305 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4524,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1046,Z5630,Z1046,Z1046⟩,⟨Z1814,(R Z6769 u28 28),Z1814,Z1814⟩,⟨(R u104 Z2907 104),(R (R Z7593 u28 28) u44 44),(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4712 u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1207 u20 20),(R Z5754 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u71 Z2018 71),(R Z6870 u44 44),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3388⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5250,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u91 Z1427 91),Z5998,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2291 u76 76) u107 107),Z7061,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4412,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z887 u20 20),(R Z5523 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u65 Z1695 65),(R Z6658 u44 44),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2663 u116 116) u123 123),Z7427,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨Z297,Z4582,Z297,Z297⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5664,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1857 104),Z6795,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2962 121),(R Z7658 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z483,Z4967,Z483,Z483⟩,⟨Z1228,(R (R Z5792 u107 107) u117 117),Z1228,Z1228⟩,⟨(R u104 Z2072 104),Z6893,(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3503⟩,⟨⟨Z705,Z5274,Z705,Z705⟩,⟨Z1487,Z6114,Z1487,Z1487⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7114 u44 44),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z4110⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4447,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z941 u20 20) u27 27),Z5564,(R (R Z941 u20 20) u27 27),(R (R Z941 u20 20) u27 27)⟩,⟨Z1732,Z6728,Z1732,Z1732⟩,⟨(R Z2692 u20 20),(R Z7475 u44 44),(R Z2692 u20 20),(R Z2692 u20 20)⟩⟩,⟨⟨(R u71 Z329 71),Z4626,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1127,Z5682,Z1127,Z1127⟩,⟨Z1919,Z6821,Z1919,Z1919⟩,⟨(R (R (R Z3119 u116 116) u123 123) u128 128),(R Z7742 u28 28),(R (R (R Z3119 u116 116) u123 123) u128 128),(R (R (R Z3119 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u12 Z551 12),Z5010,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5820,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2117 121),(R Z6936 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3611⟩,⟨⟨(R u71 Z745 71),Z5338,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1546 126),(R Z6218 u44 44),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2449 u107 107),(R Z7170 u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z4228⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4484,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),Z5596,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1759,Z6751,Z1759,Z1759⟩,⟨Z2829,(R (R Z7529 u28 28) u116 116),Z2829,Z2829⟩⟩,⟨⟨(R u71 Z365 71),Z4667,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1165 71),(R Z5702 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u104 Z1963 104),(R (R Z6844 u28 28) u44 44),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨Z3326,(R Z7821 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z637,Z5045,Z637,Z637⟩,⟨(R u91 Z1369 91),(R Z5858 u117 117),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R Z2183 u110 110),(R Z6990 u116 116),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3800⟩,⟨⟨Z787,Z5368,Z787,Z787⟩,⟨(R u127 (R u91 Z1592 91) 127),(R Z6410 u28 28),(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨(R u57 Z2524 57),(R (R Z7255 u28 28) u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4268⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4374,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z5405,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1654 u128 128),(R Z6566 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R Z2612 u116 116),(R Z7351 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨Z268,(R Z4539 u117 117),Z268,Z268⟩,⟨Z1070,Z5645,Z1070,Z1070⟩,⟨Z1818,(R Z6775 u44 44),Z1818,Z1818⟩,⟨(R (R Z2926 u116 116) u128 128),(R Z7614 u44 44),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨Z440,Z4722,Z440,Z440⟩,⟨(R u84 Z1213 84),Z5766,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2023 71),(R Z6880 u44 44),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3430⟩,⟨⟨Z683,Z5255,Z683,Z683⟩,⟨(R u84 Z1438 84),Z6030,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2295,Z7070,Z2295,Z2295⟩,Z4080⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4416,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z897,Z5527,Z897,Z897⟩,⟨(R u65 Z1703 65),(R Z6710 u116 116),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2668,(R Z7440 u44 44),Z2668,Z2668⟩⟩,⟨⟨(R u7 Z315 7),(R Z4594 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,(R Z5668 u117 117),Z1108,Z1108⟩,⟨Z1871,(R Z6804 u116 116),Z1871,Z1871⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7671 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z487 u76 76),Z4986,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u57 Z1245 57),(R Z5797 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u104 Z2076 104),Z6898,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3519⟩,⟨⟨(R u7 Z714 7),(R Z5283 u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1497 u125 125),Z6134,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2403,(R Z7130 u28 28),Z2403,Z2403⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4454 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z947 84),Z5575,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1743,Z6732,Z1743,Z1743⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z7486 u116 116),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4636 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),Z5687,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1923 u117 117),Z6826,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u126 Z3208 126),(R (R Z7752 u28 28) u116 116),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z609,Z5019,Z609,Z609⟩,⟨Z1320,(R Z5833 u117 117),Z1320,Z1320⟩,⟨(R Z2131 u107 107),(R Z6942 u44 44),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3644⟩,⟨⟨(R u71 Z751 71),Z5347,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1556,(R Z6286 u116 116),Z1556,Z1556⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z7198 u44 44),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,Z4236⟩⟩,⟨⟨⟨Z141,Z4491,Z141,Z141⟩,⟨(R (R u84 Z1018 84) u116 116),Z5609,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1763,Z6756,Z1763,Z1763⟩,⟨Z2858,(R Z7563 u44 44),Z2858,Z2858⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4676,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1172 71),Z5715,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,Z6849,Z1977,Z1977⟩,⟨Z3353,(R Z7832 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z646,(R Z5199 u107 107),Z646,Z646⟩,⟨(R u91 Z1375 91),(R Z5869 u117 117),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2188 u110 110),(R Z7007 u116 116),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3825⟩,⟨⟨Z800,Z5377,Z800,Z800⟩,⟨(R u127 (R u91 Z1598 91) 127),(R Z6442 u116 116),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨(R u121 Z2547 121),(R Z7270 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4276⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4384,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),Z5410,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1658 u128 128),Z6602,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2623,(R Z7368 u116 116),Z2623,Z2623⟩⟩,⟨⟨Z287,Z4545,Z287,Z287⟩,⟨(R Z1075 u117 117),(R Z5654 u107 107),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1834,(R Z6783 u28 28),Z1834,Z1834⟩,⟨(R u57 Z2945 57),Z7637,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u12 Z452 12),Z4929,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u84 Z1220 84),Z5777,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u104 Z2061 104),Z6885,(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z3446⟩,⟨⟨Z690,Z5260,Z690,Z690⟩,⟨Z1464,Z6058,Z1464,Z1464⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7076,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,(R Z4088 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4427,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z904 84),Z5540,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1713,Z6716,Z1713,Z1713⟩,⟨Z2674,(R (R Z7451 u28 28) u116 116),Z2674,Z2674⟩⟩,⟨⟨(R u71 Z320 71),(R Z4602 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1116,(R Z5673 u107 107),Z1116,Z1116⟩,⟨Z1877,Z6810,Z1877,Z1877⟩,⟨(R u57 Z3021 57),(R (R Z7695 u28 28) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z491,(R Z4993 u107 107),Z491,Z491⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5804 u107 107),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u104 Z2080 104),(R Z6913 u44 44),(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3545⟩,⟨⟨(R u7 Z722 7),Z5296,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u126 Z1533 126),(R Z6162 u116 116),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2426 u63 63),(R (R Z7135 u28 28) u116 116),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4462,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u91 Z958 91),Z5587,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1750,Z6741,Z1750,Z1750⟩,⟨(R u126 Z2813 126),Z7505,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z337 7),Z4644,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),Z5691,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z6832,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R (R Z7764 u28 28) u44 44) u116 116),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z621,(R Z5027 u107 107),Z621,Z621⟩,⟨Z1328,Z5840,Z1328,Z1328⟩,⟨(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R Z6957 u116 116),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2159 u44 44) u46 46) u58 58) u170 170)⟩,Z3651⟩,⟨⟨(R u12 Z770 12),(R Z5354 u107 107),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R u91 Z1580 91),Z6322,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2487,(R Z7217 u28 28),Z2487,Z2487⟩,Z4245⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4500 u117 117),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5619 u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1773,Z6761,Z1773,Z1773⟩,⟨(R u127 Z2869 127),Z7572,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u1 Z392 1),Z4686,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1184,Z5736,Z1184,Z1184⟩,⟨(R u7 Z1995 7),Z6860,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3373⟩,⟨⟨Z651,Z5233,Z651,Z651⟩,⟨(R (R u91 Z1389 91) u123 123),Z5966,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R (R Z2210 u44 44) u171 171),Z7040,(R (R Z2210 u44 44) u171 171),(R (R Z2210 u44 44) u171 171)⟩,Z3907⟩,⟨⟨(R Z807 u76 76),(R Z5383 u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6462,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2563,(R Z7279 u44 44),Z2563,Z2563⟩,Z4292⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4304,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z5388 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1635,(R Z6518 u44 44),Z1635,Z1635⟩,⟨Z2592,Z7300,Z2592,Z2592⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4514,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1038,Z5626,Z1038,Z1038⟩,⟨Z1794,Z6766,Z1794,Z1794⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z7589 u28 28),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z422 65),Z4700,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1202,Z5745,Z1202,Z1202⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6866,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3384⟩,⟨⟨Z663,Z5247,Z663,Z663⟩,⟨(R u91 Z1421 91),Z5986,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2285,Z7053,Z2285,Z2285⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4403,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z881,Z5519,Z881,Z881⟩,⟨(R u65 Z1689 65),(R Z6638 u44 44),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2658,(R Z7419 u44 44),Z2658,Z2658⟩⟩,⟨⟨Z294,Z4570,Z294,Z294⟩,⟨Z1088,Z5660,Z1088,Z1088⟩,⟨(R u104 Z1851 104),Z6790,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2952 121),(R Z7646 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z472,Z4947,Z472,Z472⟩,⟨(R u84 Z1225 84),(R Z5789 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u104 Z2069 104),Z6890,(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3498⟩,⟨⟨(R Z702 u110 110),Z5266,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1475,(R Z6094 u116 116),Z1475,Z1475⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7097 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z4103⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4438,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z915,(R Z5554 u107 107),Z915,Z915⟩,⟨Z1729,Z6724,Z1729,Z1729⟩,⟨(R Z2688 u20 20),(R Z7466 u116 116),(R Z2688 u20 20),(R Z2688 u20 20)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4614 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1124,(R Z5678 u107 107),Z1124,Z1124⟩,⟨Z1897,Z6818,Z1897,Z1897⟩,⟨(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R Z7728 u44 44) u116 116),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4998 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1288,(R (R Z5812 u107 107) u117 117),Z1288,Z1288⟩,⟨(R u57 Z2089 57),Z6926,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3608⟩,⟨⟨(R u71 Z739 71),Z5328,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1542 126),(R Z6194 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 Z2437 127),(R Z7159 u44 44),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z4216⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4476,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1002 84),Z5592,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1756,Z6748,Z1756,Z1756⟩,⟨Z2825,(R Z7518 u44 44),Z2825,Z2825⟩⟩,⟨⟨(R u71 Z362 71),Z4656,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1158 71),(R Z5698 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u104 Z1954 104),(R Z6840 u28 28),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨Z3319,(R Z7806 u116 116),Z3319,Z3319⟩⟩,⟨⟨Z631,Z5037,Z631,Z631⟩,⟨Z1339,Z5854,Z1339,Z1339⟩,⟨Z2166,(R Z6978 u44 44),Z2166,Z2166⟩,Z3756⟩,⟨⟨(R u12 Z776 12),Z5360,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u127 Z1588 127),Z6370,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u57 Z2509 57),Z7247,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4308,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),Z5397,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1644,(R Z6546 u28 28),Z1644,Z1644⟩,⟨(R Z2608 u116 116),(R Z7322 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4530,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1049,Z5632,Z1049,Z1049⟩,⟨(R Z1815 u107 107),Z6771,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2908,(R Z7594 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u65 Z430 65),(R Z4715 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1209 84),(R Z5755 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2019 71),(R Z6872 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3390⟩,⟨⟨Z679,Z5251,Z679,Z679⟩,⟨(R u91 (R u84 Z1429 84) 91),Z6002,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7062,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4413,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z891 84),Z5524,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1698 65),(R Z6666 u116 116),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2664 u116 116) u123 123),Z7428,(R (R Z2664 u116 116) u123 123),(R (R Z2664 u116 116) u123 123)⟩⟩,⟨⟨Z298,Z4584,Z298,Z298⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5665,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1859,Z6799,Z1859,Z1859⟩,⟨(R u121 Z2963 121),Z7660,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z484,Z4977,Z484,Z484⟩,⟨Z1232,(R Z5793 u107 107),Z1232,Z1232⟩,⟨(R u104 Z2073 104),Z6894,(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z3505⟩,⟨⟨(R u7 Z707 7),Z5275,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1490,Z6118,Z1490,Z1490⟩,⟨(R Z2347 u125 125),(R Z7116 u116 116),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z4112⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4448,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z5566,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,⟨Z1735,(R Z6729 u116 116),Z1735,Z1735⟩,⟨Z2735,(R Z7477 u116 116),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z330 71),Z4628,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1128,(R Z5683 u117 117),Z1128,Z1128⟩,⟨(R Z1920 u117 117),Z6822,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z3120 u123 123) u128 128),(R (R Z7746 u28 28) u116 116),(R (R Z3120 u123 123) u128 128),(R (R Z3120 u123 123) u128 128)⟩⟩,⟨⟨(R u12 Z557 12),Z5013,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5821,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2119 121),Z6938,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3613⟩,⟨⟨(R u71 Z746 71),Z5340,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1547,(R Z6226 u116 116),Z1547,Z1547⟩,⟨Z2454,(R Z7192 u28 28),Z2454,Z2454⟩,Z4231⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4488,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1010 84),Z5600,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1760,Z6752,Z1760,Z1760⟩,⟨Z2848,(R Z7548 u44 44),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z366 71),Z4668,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R Z5703 u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u104 Z1966 104),(R Z6845 u28 28),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z3328,(R Z7827 u44 44),Z3328,Z3328⟩⟩,⟨⟨Z638,Z5049,Z638,Z638⟩,⟨(R u91 Z1370 91),Z5860,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2185 u110 110),Z6991,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3821⟩,⟨⟨Z788,Z5370,Z788,Z788⟩,⟨(R u127 Z1594 127),Z6418,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2535 121),(R Z7261 u44 44),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4376,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z851 65),Z5406,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1655 u128 128),Z6578,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2613,Z7352,Z2613,Z2613⟩⟩,⟨⟨Z269,(R Z4540 u117 117),Z269,Z269⟩,⟨(R Z1072 u117 117),(R Z5648 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1821,(R Z6777 u116 116),Z1821,Z1821⟩,⟨(R u57 Z2939 57),(R (R Z7628 u44 44) u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u12 Z443 12),Z4724,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u84 Z1215 84),Z5772,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u104 Z2057 104),(R Z6881 u116 116),(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3441⟩,⟨⟨Z684,Z5256,Z684,Z684⟩,⟨Z1447,Z6034,Z1447,Z1447⟩,⟨Z2310,(R Z7072 u28 28),Z2310,Z2310⟩,Z4082⟩⟩,⟨⟨⟨Z35,Z4422,Z35,Z35⟩,⟨(R u84 Z901 84),(R Z5528 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1704 65),Z6713,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2669,Z7443,Z2669,Z2669⟩⟩,⟨⟨(R u7 Z317 7),(R Z4596 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1110,Z5669,Z1110,Z1110⟩,⟨Z1873,Z6805,Z1873,Z1873⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7672,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z488 u76 76),Z4989,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5799 u107 107),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u104 Z2077 104),(R Z6899 u116 116),(R u104 Z2077 104),(R u104 Z2077 104)⟩,Z3521⟩,⟨⟨(R u7 Z716 7),Z5287,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1498 u125 125),Z6138,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2406,(R Z7131 u28 28),Z2406,Z2406⟩,Z4192⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4456 u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 (R u84 Z948 84) 91),Z5579,(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,⟨Z1744,Z6735,Z1744,Z1744⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7491 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z334,Z4640,Z334,Z334⟩,⟨(R u7 Z1137 7),Z5688,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1924,(R Z6827 u116 116),Z1924,Z1924⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z7753 u28 28),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z615,(R Z5023 u107 107),Z615,Z615⟩,⟨Z1322,Z5835,Z1322,Z1322⟩,⟨Z2136,(R Z6944 u116 116),Z2136,Z2136⟩,Z3645⟩,⟨⟨Z758,Z5350,Z758,Z758⟩,⟨(R Z1574 u27 27),Z6298,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R (R (R (R Z2479 u40 40) u44 44) u64 64) u176 176),Z7199,(R (R (R (R Z2479 u40 40) u44 44) u64 64) u176 176),(R (R (R (R Z2479 u40 40) u44 44) u64 64) u176 176)⟩,(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4492,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5612,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1764,Z6757,Z1764,Z1764⟩,⟨(R u127 Z2859 127),(R Z7568 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4679 u117 117),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1174 71),(R Z5722 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1990 7),(R Z6852 u44 44),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3357,(R (R Z7838 u44 44) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z647,Z5203,Z647,Z647⟩,⟨(R u91 Z1378 91),Z5954,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2202,(R Z7018 u44 44),Z2202,Z2202⟩,Z3854⟩,⟨⟨Z804,Z5379,Z804,Z804⟩,⟨Z1606,Z6446,Z1606,Z1606⟩,⟨(R u121 Z2548 121),Z7272,(R u121 Z2548 121),(R u121 Z2548 121)⟩,(R Z4278 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4386 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z859,(R Z5413 u117 117),Z859,Z859⟩,⟨Z1659,Z6606,Z1659,Z1659⟩,⟨Z2632,(R Z7381 u116 116),Z2632,Z2632⟩⟩,⟨⟨Z289,Z4548,Z289,Z289⟩,⟨Z1076,Z5655,Z1076,Z1076⟩,⟨(R u104 Z1845 104),Z6785,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2946 57),(R Z7639 u44 44),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u12 Z453 12),Z4930,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u84 Z1221 84),Z5780,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u104 Z2062 104),Z6886,(R u104 Z2062 104),(R u104 Z2062 104)⟩,Z3447⟩,⟨⟨Z692,Z5262,Z692,Z692⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6062 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7078 u44 44),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4428,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z905 84),Z5549,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1718,Z6717,Z1718,Z1718⟩,⟨Z2677,(R Z7457 u44 44),Z2677,Z2677⟩⟩,⟨⟨(R u71 Z321 71),(R Z4603 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1118,(R Z5674 u107 107),Z1118,Z1118⟩,⟨Z1879,Z6811,Z1879,Z1879⟩,⟨(R u57 Z3032 57),(R Z7703 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z492 u76 76),Z4994,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5805 u107 107),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u104 Z2081 104),Z6917,(R u104 Z2081 104),(R u104 Z2081 104)⟩,Z3546⟩,⟨⟨(R u7 Z723 7),Z5301,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u126 Z1535 126),Z6170,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2427 u63 63),Z7145,(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z4208⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4463,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z997 84),Z5588,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1752,Z6742,Z1752,Z1752⟩,⟨(R u126 Z2815 126),Z7506,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4650,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1145 7),Z5693,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6835 u44 44),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R Z7768 u28 28) u116 116),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z623,Z5029,Z623,Z623⟩,⟨Z1331,Z5841,Z1331,Z1331⟩,⟨(R (R (R Z2160 u44 44) u58 58) u170 170),Z6959,(R (R (R Z2160 u44 44) u58 58) u170 170),(R (R (R Z2160 u44 44) u58 58) u170 170)⟩,Z3661⟩,⟨⟨(R u12 Z771 12),Z5355,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R u127 Z1583 127),(R Z6334 u44 44),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u104 Z2489 104),Z7221,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z4246⟩⟩,⟨⟨⟨Z194,Z4504,Z194,Z194⟩,⟨Z1023,(R Z5620 u107 107),Z1023,Z1023⟩,⟨Z1787,(R Z6762 u116 116),Z1787,Z1787⟩,⟨(R Z2874 u117 117),Z7577,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u1 Z398 1),Z4687,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1191,Z5738,Z1191,Z1191⟩,⟨(R u7 Z1996 7),(R Z6861 u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3375⟩,⟨⟨Z652,Z5235,Z652,Z652⟩,⟨(R (R u91 Z1390 91) u123 123),Z5970,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R (R Z2212 u44 44) u171 171),(R Z7043 u28 28),(R (R Z2212 u44 44) u171 171),(R (R Z2212 u44 44) u171 171)⟩,Z3926⟩,⟨⟨Z808,(R Z5384 u107 107),Z808,Z808⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6470,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2576,(R Z7287 u44 44),Z2576,Z2576⟩,Z4294⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4305,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z817 1),Z5392,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1638,(R Z6526 u116 116),Z1638,Z1638⟩,⟨Z2596,Z7301,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4518 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1041,Z5627,Z1041,Z1041⟩,⟨Z1797,Z6767,Z1797,Z1797⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z7590 u28 28),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z424 65),Z4702,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u20 20),(R Z5748 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),(R Z6867 u116 116),(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3385⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z5248,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R Z5990 u28 28),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,⟨(R Z2289 u107 107),Z7056,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4404,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z882,Z5521,Z882,Z882⟩,⟨(R u65 Z1692 65),(R Z6646 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2660 u116 116) u123 123),Z7423,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨Z295,(R Z4576 u117 117),Z295,Z295⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5661,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1853,(R Z6791 u116 116),Z1853,Z1853⟩,⟨(R u121 Z2953 121),(R (R Z7648 u28 28) u44 44),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z473,Z4949,Z473,Z473⟩,⟨(R u84 Z1226 84),(R Z5790 u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u104 Z2070 104),(R Z6891 u28 28),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3500⟩,⟨⟨(R Z703 u110 110),(R Z5268 u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1481,Z6102,Z1481,Z1481⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7105 u116 116),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z4104⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4440,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z5556 u107 107),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,⟨Z1730,Z6725,Z1730,Z1730⟩,⟨(R Z2689 u20 20),(R Z7470 u44 44),(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4615 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1125,Z5680,Z1125,Z1125⟩,⟨Z1899,(R Z6819 u28 28),Z1899,Z1899⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R Z7737 u28 28) u44 44),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u12 Z547 12),Z4999,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1296,(R Z5814 u107 107),Z1296,Z1296⟩,⟨(R u57 Z2095 57),(R Z6928 u44 44),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3609⟩,⟨⟨(R u71 Z740 71),(R Z5331 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1544 126),Z6202,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u127 Z2441 127),(R Z7161 u116 116),(R u127 Z2441 127),(R u127 Z2441 127)⟩,(R Z4218 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4478 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1004 84),Z5593,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1757,Z6749,Z1757,Z1757⟩,⟨Z2826,(R Z7520 u116 116),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z363 71),Z4665,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),Z5699,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1956,(R Z6841 u28 28),Z1956,Z1956⟩,⟨Z3322,(R (R Z7813 u44 44) u116 116),Z3322,Z3322⟩⟩,⟨⟨Z632,Z5040,Z632,Z632⟩,⟨Z1340,Z5855,Z1340,Z1340⟩,⟨Z2171,(R Z6980 u116 116),Z2171,Z2171⟩,Z3757⟩,⟨⟨(R u12 Z777 12),Z5361,(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R u127 Z1589 127),(R Z6386 u44 44),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u57 Z2512 57),(R Z7249 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4370,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z5401,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1646,(R (R Z6554 u28 28) u44 44),Z1646,Z1646⟩,⟨(R Z2610 u116 116),Z7337,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨Z247,Z4531,Z247,Z247⟩,⟨Z1051,Z5636,Z1051,Z1051⟩,⟨(R Z1816 u107 107),Z6772,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u104 Z2914 104),(R (R Z7595 u28 28) u116 116),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4716 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1210,(R Z5756 u107 107),Z1210,Z1210⟩,⟨(R u71 Z2021 71),(R Z6878 u44 44),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3425⟩,⟨⟨Z680,Z5252,Z680,Z680⟩,⟨(R u84 Z1431 84),(R Z6014 u44 44),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7064 u44 44),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4414,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z892 84),Z5525,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1700 65),(R (R Z6694 u44 44) u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2665 u123 123),(R Z7430 u44 44),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4590 u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,Z5666,Z1105,Z1105⟩,⟨(R u104 Z1862 104),(R Z6802 u44 44),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z7663 u44 44),(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z485,Z4979,Z485,Z485⟩,⟨Z1235,(R Z5794 u107 107),Z1235,Z1235⟩,⟨(R u104 Z2074 104),Z6895,(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3506⟩,⟨⟨(R u7 Z710 7),(R Z5277 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1495 u125 125),Z6126,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2401,(R Z7118 u28 28),Z2401,Z2401⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4450,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z943 u27 27),Z5570,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1740,Z6730,Z1740,Z1740⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7483 u44 44),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z331 71),Z4631,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,Z5684,Z1129,Z1129⟩,⟨(R Z1921 u117 117),Z6823,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u126 Z3204 126),(R Z7748 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z599,Z5016,Z599,Z599⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5826,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u121 Z2126 121),Z6939,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3633⟩,⟨⟨(R u71 Z748 71),Z5344,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1553,(R Z6254 u28 28),Z1553,Z1553⟩,⟨(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64) u176 176),Z7194,(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2475 u40 40) u44 44) u46 46) u64 64) u176 176)⟩,Z4232⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4489,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1013 84),Z5603,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1761,Z6753,Z1761,Z1761⟩,⟨(R Z2850 u63 63),(R Z7553 u44 44),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4674,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1169 71),Z5705,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1969,(R (R Z6846 u28 28) u116 116),Z1969,Z1969⟩,⟨Z3351,(R (R Z7828 u44 44) u116 116),Z3351,Z3351⟩⟩,⟨⟨Z641,(R Z5052 u117 117),Z641,Z641⟩,⟨(R u91 Z1372 91),(R Z5864 u117 117),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2186,(R (R Z6997 u28 28) u44 44),Z2186,Z2186⟩,Z3823⟩,⟨⟨Z794,Z5371,Z794,Z794⟩,⟨(R u127 Z1595 127),Z6422,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2541 121),Z7265,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4272⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4379,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R Z5408 u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1656 u128 128),(R Z6586 u44 44),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2619,(R (R Z7360 u28 28) u116 116),Z2619,Z2619⟩⟩,⟨⟨Z270,Z4543,Z270,Z270⟩,⟨(R Z1073 u117 117),Z5650,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1822,Z6780,Z1822,Z1822⟩,⟨(R u57 Z2940 57),(R Z7633 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z446,Z4924,Z446,Z446⟩,⟨Z1217,Z5774,Z1217,Z1217⟩,⟨(R u104 Z2058 104),(R Z6883 u116 116),(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3443⟩,⟨⟨Z686,Z5258,Z686,Z686⟩,⟨Z1459,Z6046,Z1459,Z1459⟩,⟨Z2313,Z7074,Z2313,Z2313⟩,Z4084⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4424,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z902 84),Z5529,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1706,Z6714,Z1706,Z1706⟩,⟨Z2671,(R Z7445 u28 28),Z2671,Z2671⟩⟩,⟨⟨(R u71 Z318 71),(R Z4598 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1112,Z5670,Z1112,Z1112⟩,⟨Z1874,Z6806,Z1874,Z1874⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z7683 u44 44) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z489 u76 76),Z4991,(R Z489 u76 76),(R Z489 u76 76)⟩,⟨(R u121 Z1268 121),(R Z5800 u107 107),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u104 Z2078 104),Z6900,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3522⟩,⟨⟨(R u7 Z719 7),Z5290,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1499 u125 125),Z6142,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2412,(R (R Z7133 u28 28) u44 44),Z2412,Z2412⟩,Z4200⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4458,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z950 84),(R Z5582 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1746,(R Z6738 u28 28),Z1746,Z1746⟩,⟨(R u126 Z2809 126),Z7501,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4641,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R Z5689 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1931,Z6828,Z1931,Z1931⟩,⟨(R u127 Z3257 127),(R (R Z7757 u28 28) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z618,(R Z5024 u107 107),Z618,Z618⟩,⟨Z1325,Z5838,Z1325,Z1325⟩,⟨Z2145,Z6953,Z2145,Z2145⟩,Z3647⟩,⟨⟨Z761,Z5352,Z761,Z761⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z6310 u28 28),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R (R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64) u176 176),(R Z7200 u116 116),(R (R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64) u176 176),(R (R (R (R (R Z2480 u40 40) u44 44) u46 46) u64 64) u176 176)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4494,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5615,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1765,Z6758,Z1765,Z1765⟩,⟨(R u127 Z2860 127),Z7570,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z387,Z4683,Z387,Z387⟩,⟨(R u71 Z1175 71),(R Z5723 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1992 7),Z6856,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3359,(R (R Z7851 u44 44) u116 116),Z3359,Z3359⟩⟩,⟨⟨Z649,Z5206,Z649,Z649⟩,⟨(R u91 Z1379 91),Z5958,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2207,(R Z7025 u116 116),Z2207,Z2207⟩,Z3866⟩,⟨⟨(R Z805 u76 76),Z5380,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1614,Z6450,Z1614,Z1614⟩,⟨(R Z2556 u117 117),(R Z7274 u44 44),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z4284⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4392,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z864,Z5415,Z864,Z864⟩,⟨(R u1 Z1663 1),(R Z6614 u44 44),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2634 u179 179),(R (R Z7393 u44 44) u116 116),(R Z2634 u179 179),(R Z2634 u179 179)⟩⟩,⟨⟨Z290,(R Z4554 u107 107),Z290,Z290⟩,⟨Z1077,Z5657,Z1077,Z1077⟩,⟨Z1846,Z6786,Z1846,Z1846⟩,⟨(R u57 Z2947 57),(R Z7641 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u12 Z454 12),Z4935,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1222,Z5781,Z1222,Z1222⟩,⟨(R u104 Z2064 104),Z6887,(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3489⟩,⟨⟨Z695,Z5263,Z695,Z695⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6070,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7079,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z4096⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4430,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z906 84),(R Z5551 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1723,Z6719,Z1723,Z1723⟩,⟨Z2678,Z7461,Z2678,Z2678⟩⟩,⟨⟨(R u71 Z322 71),(R Z4604 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1119,(R Z5675 u107 107),Z1119,Z1119⟩,⟨Z1885,(R Z6814 u44 44),Z1885,Z1885⟩,⟨Z3071,(R Z7714 u44 44),Z3071,Z3071⟩⟩,⟨⟨Z493,Z4995,Z493,Z493⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5808 u107 107),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u104 Z2082 104),Z6920,(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z3547⟩,⟨⟨(R u7 Z725 7),Z5305,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1536 126),Z6178,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2429,(R Z7154 u44 44),Z2429,Z2429⟩,Z4210⟩⟩,⟨⟨⟨Z87,Z4464,Z87,Z87⟩,⟨(R u84 Z998 84),(R Z5589 u107 107),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1753,(R Z6744 u44 44),Z1753,Z1753⟩,⟨(R u126 Z2816 126),(R Z7508 u44 44),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4652,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1146 7),(R Z5694 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z6836,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z7780 u116 116),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨Z625,Z5030,Z625,Z625⟩,⟨Z1336,Z5845,Z1336,Z1336⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6961 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3663⟩,⟨⟨Z772,Z5356,Z772,Z772⟩,⟨(R u91 Z1584 91),(R Z6342 u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u104 Z2498 104),(R Z7223 u44 44),(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z4247⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4505,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1027,(R (R Z5621 u107 107) u117 117),Z1027,Z1027⟩,⟨Z1788,Z6763,Z1788,Z1788⟩,⟨Z2878,(R Z7578 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z415 65),Z4688,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1196,Z5740,Z1196,Z1196⟩,⟨(R u7 Z1997 7),Z6862,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3376⟩,⟨⟨Z653,(R Z5238 u107 107),Z653,Z653⟩,⟨(R (R u91 Z1391 91) u123 123),Z5974,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨Z2279,Z7046,Z2279,Z2279⟩,Z3955⟩,⟨⟨(R Z809 u76 76),(R Z5385 u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z6478 u44 44),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z7288 u44 44) u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4306,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z823 1),Z5394,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1640,(R Z6538 u28 28),Z1640,Z1640⟩,⟨Z2605,(R Z7303 u44 44),Z2605,Z2605⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4520 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1044,Z5629,Z1044,Z1044⟩,⟨(R Z1813 u107 107),Z6768,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z7591 u28 28),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z427 65),Z4704,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u20 20),Z5750,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u71 Z2016 71),Z6868,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3386⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5249 u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u91 (R u84 Z1425 84) 91),Z5994,(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z7058 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z4068⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4408 u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z884,Z5522,Z884,Z884⟩,⟨(R u65 Z1694 65),Z6650,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7424 u28 28),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨Z296,Z4580,Z296,Z296⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5663 u107 107),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u104 Z1855 104),Z6794,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2961 121),(R (R Z7650 u28 28) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z476,Z4950,Z476,Z476⟩,⟨(R u84 Z1227 84),(R Z5791 u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u104 Z2071 104),Z6892,(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3501⟩,⟨⟨(R Z704 u110 110),Z5272,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1484,Z6110,Z1484,Z1484⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7108 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4446,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z940 u20 20),(R Z5557 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1731,(R Z6727 u44 44),Z1731,Z1731⟩,⟨(R Z2690 u20 20),(R Z7472 u116 116),(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4616 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1126,Z5681,Z1126,Z1126⟩,⟨Z1902,Z6820,Z1902,Z1902⟩,⟨(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R Z7739 u28 28) u116 116),(R (R (R Z3118 u116 116) u123 123) u128 128),(R (R (R Z3118 u116 116) u123 123) u128 128)⟩⟩,⟨⟨(R u12 Z548 12),Z5000,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z5817,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,⟨(R u121 Z2115 121),Z6934,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3610⟩,⟨⟨(R u71 Z742 71),Z5335,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1545 126),Z6210,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u127 Z2443 127),(R (R Z7168 u44 44) u116 116),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z4224⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4480 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1007 84),Z5595,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1758,Z6750,Z1758,Z1758⟩,⟨Z2828,(R (R Z7527 u28 28) u44 44),Z2828,Z2828⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4666,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u71 Z1163 71),Z5700,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u104 Z1962 104),(R Z6842 u28 28),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z3325,(R Z7819 u44 44),Z3325,Z3325⟩⟩,⟨⟨Z635,Z5044,Z635,Z635⟩,⟨(R u91 Z1368 91),(R Z5857 u117 117),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2177,(R Z6988 u44 44),Z2177,Z2177⟩,Z3799⟩,⟨⟨Z778,Z5365,Z778,Z778⟩,⟨(R u91 Z1591 91),(R Z6394 u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2518 57),(R (R Z7253 u28 28) u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4266⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4372,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),Z5403,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1649,(R (R Z6562 u28 28) u116 116),Z1649,Z1649⟩,⟨Z2611,(R Z7341 u116 116),Z2611,Z2611⟩⟩,⟨⟨Z267,Z4535,Z267,Z267⟩,⟨Z1054,Z5641,Z1054,Z1054⟩,⟨(R Z1817 u107 107),Z6773,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u104 Z2920 104),(R Z7596 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z436,Z4721,Z436,Z436⟩,⟨Z1212,(R Z5759 u107 107),Z1212,Z1212⟩,⟨(R u71 Z2022 71),(R (R Z6879 u44 44) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3427⟩,⟨⟨Z681,Z5253,Z681,Z681⟩,⟨(R u84 Z1435 84),(R Z6022 u116 116),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2294 u76 76),Z7067,(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4415,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z894 84),Z5526,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1701 65),(R Z6698 u44 44),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2667,Z7438,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z306 7),(R Z4592 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1107,Z5667,Z1107,Z1107⟩,⟨(R Z1868 u116 116),Z6803,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7667,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z486,Z4983,Z486,Z486⟩,⟨(R u57 Z1242 57),(R Z5796 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u104 Z2075 104),(R Z6897 u44 44),(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z3517⟩,⟨⟨(R u7 Z713 7),(R Z5280 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1496 u125 125),(R Z6130 u28 28),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2402,(R Z7128 u28 28),Z2402,Z2402⟩,Z4115⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4451,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u91 (R u84 Z945 84) 91),Z5574,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,⟨Z1741,Z6731,Z1741,Z1741⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z7484 u44 44) u116 116),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z332 71),Z4632,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),Z5685,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1922 u117 117),(R Z6825 u44 44),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u126 Z3206 126),(R (R Z7750 u28 28) u44 44),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z603,Z5018,Z603,Z603⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5830,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u121 Z2128 121),Z6940,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3642⟩,⟨⟨(R u71 Z749 71),Z5346,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1555,Z6262,Z1555,Z1555⟩,⟨(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),Z7195,(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u44 44) u46 46) u64 64) u176 176)⟩,Z4234⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4490,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1017 84),Z5606,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1762,(R Z6754 u28 28),Z1762,Z1762⟩,⟨(R u127 Z2856 127),(R (R Z7562 u44 44) u116 116),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u71 Z368 71),Z4675,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1171 71),Z5714,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z1975 u110 110),(R Z6847 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3352,(R Z7830 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z644,Z5054,Z644,Z644⟩,⟨(R u91 Z1373 91),Z5866,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2187 u110 110),(R (R Z6999 u28 28) u116 116),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3824⟩,⟨⟨Z799,Z5374,Z799,Z799⟩,⟨(R u127 (R u91 Z1597 91) 127),(R Z6434 u44 44),(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨(R u121 Z2542 121),Z7269,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4380,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),Z5409,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1657 u128 128),(R Z6594 u116 116),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2620,Z7364,Z2620,Z2620⟩⟩,⟨⟨Z284,Z4544,Z284,Z284⟩,⟨(R Z1074 u117 117),Z5653,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1828,Z6782,Z1828,Z1828⟩,⟨(R u57 Z2941 57),Z7634,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z450,Z4925,Z450,Z450⟩,⟨(R u84 Z1219 84),Z5776,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u104 Z2059 104),Z6884,(R u104 Z2059 104),(R u104 Z2059 104)⟩,Z3445⟩,⟨⟨Z689,(R Z5259 u107 107),Z689,Z689⟩,⟨Z1461,Z6054,Z1461,Z1461⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7075,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,(R Z4086 u107 107)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4426,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z903 84),Z5530,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1712,Z6715,Z1712,Z1712⟩,⟨Z2672,(R (R Z7449 u28 28) u44 44),Z2672,Z2672⟩⟩,⟨⟨(R u71 Z319 71),(R Z4600 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1114,(R Z5672 u107 107),Z1114,Z1114⟩,⟨Z1876,(R Z6808 u28 28),Z1876,Z1876⟩,⟨(R u57 Z3020 57),(R (R Z7693 u28 28) u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z490 u76 76),Z4992,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨(R u121 Z1270 121),(R Z5802 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u104 Z2079 104),(R Z6907 u28 28),(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z3524⟩,⟨⟨(R u7 Z720 7),Z5292,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u126 Z1530 126),(R Z6154 u44 44),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2425 u63 63),(R Z7134 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z4202⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4460,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 (R u84 Z952 84) 91),Z5584,(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,⟨Z1749,Z6740,Z1749,Z1749⟩,⟨(R u126 Z2812 126),(R Z7502 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z336 7),Z4643,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),Z5690,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z6831,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R Z7763 u28 28) u44 44),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨Z620,(R Z5026 u107 107),Z620,Z620⟩,⟨Z1326,(R Z5839 u117 117),Z1326,Z1326⟩,⟨(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R Z6955 u44 44),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u44 44) u46 46) u58 58) u170 170)⟩,Z3649⟩,⟨⟨Z762,Z5353,Z762,Z762⟩,⟨(R (R Z1579 u27 27) u63 63),Z6318,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R u104 Z2485 104),(R Z7211 u44 44),(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z4244⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4496,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5617 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1770,(R Z6760 u44 44),Z1770,Z1770⟩,⟨(R u127 Z2868 127),Z7571,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4684,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1182,Z5730,Z1182,Z1182⟩,⟨(R u7 Z1993 7),(R Z6859 u44 44),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3372⟩,⟨⟨Z650,Z5223,Z650,Z650⟩,⟨(R u91 Z1384 91),Z5962,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2208,(R (R Z7032 u44 44) u116 116),Z2208,Z2208⟩,Z3868⟩,⟨⟨(R Z806 u76 76),(R Z5382 u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),(R Z6454 u28 28),(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨Z2560,(R Z7276 u116 116),Z2560,Z2560⟩,Z4291⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4399,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z869,Z5509,Z869,Z869⟩,⟨(R u1 Z1666 1),(R Z6622 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2651,(R Z7407 u44 44),Z2651,Z2651⟩⟩,⟨⟨Z292,Z4566,Z292,Z292⟩,⟨Z1079,Z5658,Z1079,Z1079⟩,⟨Z1848,Z6787,Z1848,Z1848⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7642,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u12 Z456 12),Z4940,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1223,(R Z5784 u117 117),Z1223,Z1223⟩,⟨(R u104 Z2067 104),Z6888,(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3491⟩,⟨⟨(R Z700 u110 110),(R Z5264 u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6074,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2334,(R Z7080 u116 116),Z2334,Z2334⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4432,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z908,(R Z5552 u107 107),Z908,Z908⟩,⟨Z1724,Z6720,Z1724,Z1724⟩,⟨Z2680,(R Z7464 u44 44),Z2680,Z2680⟩⟩,⟨⟨(R u71 Z324 71),(R Z4610 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1121,(R (R Z5676 u107 107) u117 117),Z1121,Z1121⟩,⟨Z1893,Z6815,Z1893,Z1893⟩,⟨(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),Z7717,(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u44 44) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R Z519 u27 27),Z4996,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u121 Z1279 121),(R Z5809 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,(R Z6922 u28 28),Z2083,Z2083⟩,Z3548⟩,⟨⟨(R u71 Z733 71),(R Z5308 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1539 126),Z6182,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u127 Z2430 127),Z7155,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z4211⟩⟩,⟨⟨⟨Z88,Z4470,Z88,Z88⟩,⟨(R u84 Z999 84),Z5590,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1754,Z6745,Z1754,Z1754⟩,⟨(R u126 Z2818 126),(R Z7510 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4654,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),Z5695,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 Z1951 104),(R Z6837 u116 116),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),(R (R Z7792 u44 44) u116 116),(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z628,Z5034,Z628,Z628⟩,⟨Z1337,(R Z5848 u117 117),Z1337,Z1337⟩,⟨(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R Z6972 u28 28),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u44 44) u46 46) u58 58) u170 170)⟩,Z3666⟩,⟨⟨Z773,Z5357,Z773,Z773⟩,⟨(R u91 Z1585 91),Z6354,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7236 u116 116),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z4248⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4506,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1030,(R Z5622 u107 107),Z1030,Z1030⟩,⟨Z1790,Z6764,Z1790,Z1790⟩,⟨Z2885,Z7587,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z418 65),(R Z4695 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1197,Z5741,Z1197,Z1197⟩,⟨(R u104 (R u71 Z2007 71) 104),Z6863,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3378⟩,⟨⟨Z654,Z5240,Z654,Z654⟩,⟨(R (R u91 Z1392 91) u123 123),Z5978,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨Z2280,(R Z7049 u44 44),Z2280,Z2280⟩,Z3962⟩,⟨⟨(R Z810 u76 76),(R (R Z5386 u107 107) u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6486 u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z7295,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,(R Z4299 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32001 ok32001)
